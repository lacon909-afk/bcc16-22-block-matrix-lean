import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A counterexample to Problem BCC16.22 (DM335), Bedford–Whitaker, 1997.
Source: https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf, p. 39. -/

namespace BCC1622

open Matrix

abbrev BlockFamily (t n : ℕ) := Fin t → Fin t → Matrix (Fin n) (Fin n) ℚ

/-- The block conditions from the problem. -/
def Admissible {t n : ℕ} (B : BlockFamily t n) : Prop :=
  (∀ i r c, B i i r c = (if r = c then n else 0 : ℚ)) ∧
  ∀ i j, i ≠ j →
    (∀ r, B i j r r = 1) ∧
    (∀ r c, r ≠ c → B i j r c = 0 ∨ B i j r c = 1 ∨ B i j r c = 2) ∧
    (∀ r, ∑ c, B i j r c = n) ∧
    (∀ c, ∑ r, B i j r c = n) ∧
    (∀ r c, B i j c r = B j i r c) ∧
    (∀ r c, B i j r c + B j i r c = 2)

def assemble {t n : ℕ} (B : BlockFamily t n) :
    Matrix (Fin t × Fin n) (Fin t × Fin n) ℚ :=
  fun x y => B x.1 y.1 x.2 y.2

def C : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, -1; -1, 0, 1; 1, -1, 0]

def blocks : BlockFamily 3 3 :=
  fun i j r c => if i = j then (if r = c then 3 else 0) else 1 + C i j * C r c

theorem blocks_admissible : Admissible blocks := by
  unfold Admissible
  decide +kernel

abbrev Index := Fin 3 × Fin 3

def X : Matrix Index Index ℚ := assemble blocks

private def v : Fin 3 → ℚ := ![1, -1, 0]
private def w : Fin 3 → ℚ := ![-1, -1, 2]

/-- Two vectors constant in each block, and two with zero sum in each block. -/
def kernelVectors (k : Fin 4) (x : Index) : ℚ :=
  ![v x.1, w x.1, 3 * v x.1 * v x.2 - w x.1 * w x.2,
    v x.1 * w x.2 + w x.1 * v x.2] k

theorem kernelVectors_mem (i : Fin 4) : kernelVectors i ∈ LinearMap.ker X.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext p
  have h : ∀ (j : Fin 4) (x : Index), (X *ᵥ kernelVectors j) x = 0 := by decide +kernel
  exact h i p

theorem kernelVectors_independent : LinearIndependent ℚ kernelVectors := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h₀ := congrFun hg (0, 0)
  have h₁ := congrFun hg (0, 1)
  have h₂ := congrFun hg (0, 2)
  have h₃ := congrFun hg (1, 0)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Fin.sum_univ_four] at h₀ h₁ h₂ h₃
  norm_num [kernelVectors, v, w, Matrix.cons_val_two, Matrix.cons_val_three] at h₀ h₁ h₂ h₃
  have hz (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    fin_cases j <;> decide
  rcases hz i with rfl | rfl | rfl | rfl <;> linarith

theorem nullity_ge_four : 4 ≤ Module.finrank ℚ (LinearMap.ker X.mulVecLin) := by
  let K := LinearMap.ker X.mulVecLin
  let vectors : Fin 4 → K := fun i => ⟨kernelVectors i, kernelVectors_mem i⟩
  have h : LinearIndependent ℚ vectors :=
    LinearIndependent.of_comp K.subtype kernelVectors_independent
  simpa using h.fintype_card_le_finrank

private def freeCoordinates : Fin 4 → Index := ![(1, 2), (2, 0), (2, 1), (2, 2)]

/-- Evaluation on these four coordinates determines every vector in the kernel. -/
theorem nullity_le_four : Module.finrank ℚ (LinearMap.ker X.mulVecLin) ≤ 4 := by
  let K := LinearMap.ker X.mulVecLin
  let evaluation : K →ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun x i => x.val (freeCoordinates i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective evaluation := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hz
    have h₁₂ := congrFun hz (0 : Fin 4)
    have h₂₀ := congrFun hz (1 : Fin 4)
    have h₂₁ := congrFun hz (2 : Fin 4)
    have h₂₂ := congrFun hz (3 : Fin 4)
    change x.val (1, 2) = 0 at h₁₂
    change x.val (2, 0) = 0 at h₂₀
    change x.val (2, 1) = 0 at h₂₁
    change x.val (2, 2) = 0 at h₂₂
    have hx : X *ᵥ x.val = 0 := x.property
    have row₀ := congrFun hx (0, 0)
    have row₁ := congrFun hx (0, 1)
    have row₂ := congrFun hx (0, 2)
    have row₃ := congrFun hx (1, 0)
    have row₄ := congrFun hx (1, 1)
    norm_num [Matrix.mulVec, dotProduct, X, assemble, blocks, C, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.cons_val_two, h₁₂, h₂₀, h₂₁, h₂₂]
      at row₀ row₁ row₂ row₃ row₄
    have h₀₀ : x.val (0, 0) = 0 := by linarith only [row₀, row₁, row₂, row₃, row₄]
    have h₀₁ : x.val (0, 1) = 0 := by linarith only [row₀, row₁, row₂, row₃, row₄]
    have h₀₂ : x.val (0, 2) = 0 := by linarith only [row₀, row₁, row₂, row₃, row₄]
    have h₁₀ : x.val (1, 0) = 0 := by linarith only [row₀, row₁, row₂, row₃, row₄]
    have h₁₁ : x.val (1, 1) = 0 := by linarith only [row₀, row₁, row₂, row₃, row₄]
    apply Subtype.ext
    funext p
    obtain ⟨i, j⟩ := p
    change x.val (i, j) = 0
    fin_cases i <;> fin_cases j <;>
      first | exact h₀₀ | exact h₀₁ | exact h₀₂ | exact h₁₀ | exact h₁₁
            | exact h₁₂ | exact h₂₀ | exact h₂₁ | exact h₂₂
  simpa [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hinj

theorem nullity_eq_four : Module.finrank ℚ (LinearMap.ker X.mulVecLin) = 4 :=
  le_antisymm nullity_le_four nullity_ge_four

theorem counterexample :
    ∃ B : BlockFamily 3 3, Admissible B ∧
      Module.finrank ℚ (LinearMap.ker (assemble B).mulVecLin) ≠ 3 - 1 := by
  refine ⟨blocks, blocks_admissible, ?_⟩
  change Module.finrank ℚ (LinearMap.ker X.mulVecLin) ≠ 3 - 1
  have h := nullity_ge_four
  omega

/-- The Bedford–Whitaker statement is false over the rational numbers. -/
theorem not_conjecture :
    ¬ ∀ (t n : ℕ), 0 < t → 0 < n → ∀ B : BlockFamily t n, Admissible B →
      Module.finrank ℚ (LinearMap.ker (assemble B).mulVecLin) = t - 1 := by
  intro h
  obtain ⟨B, hB, hbad⟩ := counterexample
  exact hbad (h 3 3 (by decide) (by decide) B hB)

end BCC1622

#print axioms BCC1622.counterexample
#print axioms BCC1622.nullity_eq_four
#print axioms BCC1622.not_conjecture
