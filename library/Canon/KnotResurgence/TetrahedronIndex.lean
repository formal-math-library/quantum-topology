/-
The tetrahedron index.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The tetrahedron index

The tetrahedron index of Dimofte, Gaiotto and Gukov is a formal Laurent series in
`t = q ^ (1 / 2)` with integer coefficients.  Garoufalidis, Hodgson, Rubinstein and Segerman
write it in a form that is symmetric in three arguments, one for each pair of opposite edges.

## Main definitions

* `ThreeDIndex.tetrahedronIndex`: the tetrahedron index.
* `ThreeDIndex.symmetricIndex`: its form symmetric in three arguments.
-/

noncomputable section

open HahnSeries Finset

namespace ThreeDIndex

/-- `1 / (q; q)_n` as a power series in `t`, where `q = t ^ 2`. -/
def invPochhammer (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (qPochhammerSelf ((PowerSeries.X : PowerSeries ℤ) ^ 2) n) 1

/-- The exponent of `t` that leads the `n`-th term of the tetrahedron index. -/
def exponent (m e : ℤ) (n : ℕ) : ℤ :=
  n * (n + 1) - (2 * n + e) * m

/-- The `n`-th term of the tetrahedron index, `0` when `n + e < 0`. -/
def term (m e : ℤ) (n : ℕ) : LaurentSeries ℤ :=
  if 0 ≤ n + e then
    single (exponent m e n) ((-1) ^ n) *
      ((invPochhammer n * invPochhammer (n + e).toNat : PowerSeries ℤ) : LaurentSeries ℤ)
  else 0

theorem coeff_term_eq_zero {m e d : ℤ} {n : ℕ} (h : d < exponent m e n) :
    (term m e n).coeff d = 0 := by
  rw [term]
  split_ifs
  · rw [coeff_single_mul, PowerSeries.coeff_coe, if_pos (by linarith), mul_zero]
  · rfl

theorem exponent_add_sq_le (m e : ℤ) (n : ℕ) :
    (n : ℤ) - m ^ 2 - e * m ≤ exponent m e n := by
  simp only [exponent]
  nlinarith [sq_nonneg ((n : ℤ) - m)]

/-- The terms of the tetrahedron index form a summable family. -/
def terms (m e : ℤ) : SummableFamily ℤ ℤ ℕ where
  toFun := term m e
  isPWO_iUnion_support' := by
    refine BddBelow.isWF ⟨-m ^ 2 - e * m, ?_⟩ |>.isPWO
    rintro d ⟨_, ⟨n, rfl⟩, hd⟩
    by_contra h
    exact hd (coeff_term_eq_zero (by have := exponent_add_sq_le m e n; omega))
  finite_co_support' d := by
    refine (Set.finite_le_nat (d + m ^ 2 + e * m).toNat).subset fun n hn => ?_
    by_contra h
    exact hn (coeff_term_eq_zero (by
      have := exponent_add_sq_le m e n
      simp only [Set.mem_ofPred_eq, not_le] at h
      omega))

/-- The **tetrahedron index** `I_Δ(m, e)`, a formal Laurent series in `t = q ^ (1 / 2)`: the sum
over `n ≥ max 0 (-e)` of `(-1)ⁿ q ^ (n (n + 1) / 2 - (n + e / 2) m) / ((q; q)_n (q; q)_(n + e))`. It
is the coefficient of `ζ ^ e` in the product of Dimofte, Gaiotto and Gukov
(theorem `ThreeDIndex.forall_coeff_eq_tetrahedronIndex_iff`).

See more: standard textbooks
Convention: the variable of the series is `t`, so the coefficient of `q ^ d` is that of `t ^ (2d)`. -/
def tetrahedronIndex (m e : ℤ) : LaurentSeries ℤ :=
  (terms m e).hsum

/-- `(-t) ^ b` for an integer `b`. -/
def negVarPow (b : ℤ) : LaurentSeries ℤ :=
  single b (b.negOnePow : ℤ)

theorem negVarPow_add (a b : ℤ) : negVarPow (a + b) = negVarPow a * negVarPow b := by
  simp [negVarPow, single_mul_single, Int.negOnePow_add]

/-- The tetrahedron index in symmetric form,
`J_Δ(a, b, c) = (-q ^ (1 / 2)) ^ (-b) I_Δ(b - c, a - b)`; the arguments stand at the three pairs
of opposite edges. It does not change when the arguments are permuted
(`ThreeDIndex.symmetricIndex_comm_left`, `ThreeDIndex.symmetricIndex_rotate`).

See more: standard textbooks -/
def symmetricIndex (a b c : ℤ) : LaurentSeries ℤ :=
  negVarPow (-b) * tetrahedronIndex (b - c) (a - b)

theorem symmetricIndex_add (a b c s : ℤ) :
    symmetricIndex (a + s) (b + s) (c + s) = negVarPow (-s) * symmetricIndex a b c := by
  simp only [symmetricIndex, ← mul_assoc, ← negVarPow_add, add_sub_add_right_eq_sub]
  rw [show -(b + s) = -s + -b by ring]

end ThreeDIndex

end
