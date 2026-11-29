# BCC16.22 的九阶分块矩阵反例

David Bedford 与 Roger Whitaker 在 1997 年第十六届英国组合数学会议上提出 BCC16.22。原题断言满足指定条件的 $t\times t$ 分块矩阵的零度等于 $t-1$。[原始问题录](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=39) · [期刊版](https://doi.org/10.1016/S0012-365X(99)90151-6)

取 $n=t=3$，对角块为 $3I_3$，非对角块在 $J+C$ 与 $J-C$ 间按循环排列，其中 $J$ 全为 1，$C$ 是零行和的三阶反对称矩阵。所得九阶矩阵满足原题的全部条件，零度恰为 4，而 $t-1=2$。

- [Lean 源码](BCC1622.lean) 核验矩阵条件、精确零度和原命题的否定。
- [中文论文](BCC1622.pdf) 列出显式矩阵和核向量，并给出证明九阶最小的纸面论证。[XeLaTeX 源文件](BCC1622.tex)

沿原题编号、分块矩阵条件和作者的准正交拉丁方研究做过公开文献和 GitHub 查重。已核对的材料中未见这一反例。原作者 2001 年的相关论文只核对到公开摘要，2003 年的相关论文只核对到书目。[2001 年论文](https://doi.org/10.1016/S0012-365X(00)00307-1)

在配置了 Lean 4.21.0 和 Mathlib v4.21.0 的项目里运行以下命令。

~~~sh
lake env lean -DwarningAsError=true BCC1622.lean
~~~
