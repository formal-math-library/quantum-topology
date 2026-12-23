/-
The matrices of the fundamental solutions of the linear q-difference equations of a state integral.
-/
import Canon.FurtherTheorems.NeumannZagierIntegral

/-!
# The matrices of the fundamental solutions

Garoufalidis, Gu and Mariño write a fundamental solution of a linear q-difference equation as a
matrix `W_m(q)`. Its columns are solutions, and its rows are their values at successive integers.
Here the equations are those of the state integral of an ideal triangulation, which has an integer
parameter for each tetrahedron.

## Main definitions

* `FurtherTheorems.NeumannZagierIntegral.IsFundamentalMatrixPair`: the matrices of two fundamental
  solutions, for `|q| < 1` and for `|q| > 1`.
-/

namespace FurtherTheorems.NeumannZagierIntegral

/-- `U(q)` and `U'(q)` are **the matrices of a pair of fundamental solutions**, at the integer
vectors `l`, of the pair of linear q-difference equations of the state integral, `U(q)` for
`|q| < 1` and `U'(q)` for `|q| > 1`. They are invertible. Their columns are solutions, namely
combinations of the fundamental solutions `W` and `W'` with constant coefficients `B` and `B'`, and
their rows are the values of these solutions at the vectors `l`. In the code `U'` and `W'` stand for
series in `q`, namely `U'(q⁻¹)` and `W'(q⁻¹)`.

See more: ggm-resurgent-structure-quantum p.7
See more: ggm-resurgent-structure-quantum p.6
Convention: the state integral has several integer parameters, so the rows are the values at given integer vectors `l`, in the source at `m`, `m + 1`, …; the columns may be any combinations of the given solutions with constant coefficients that are fundamental solutions again. -/
def IsFundamentalMatrixPair {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)
    {r : ℕ} (W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (l : κ → ι → ℤ)
    (U U' : Matrix κ κ (LaurentSeries ℂ)) : Prop :=
  IsFundamentalPair D W W' ∧ Fintype.card κ = r ∧ (IsUnit U ∧ IsUnit U') ∧
    ∃ B B' : Matrix (Fin r) κ ℂ,
      U = Matrix.of (fun i j => W j (l i)) * B.map HahnSeries.C ∧
      U' = Matrix.of (fun i j => W' j (l i)) * B'.map HahnSeries.C

end FurtherTheorems.NeumannZagierIntegral
