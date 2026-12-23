/-
A family of central elements of a power of `SL₂(ℂ)` whose ordered products are told apart by
the coordinate projections.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
# The family of signs in a power of `SL₂(ℂ)`

In the group of families `ι → SL₂(ℂ)`, let `signFamily j` be the family that is `-1` at `j` and
`1` elsewhere.  The `j`-th coordinate of a product of distinct members of the family is `-1` or
`1` according to whether `signFamily j` is a factor, so its trace is `-2` or `2`: the coordinate
projections tell which members occur in a product.

* `CharacterVariety.signFamily`: the family.
* `CharacterVariety.prod_map_signFamily_apply`: the coordinates of a product of distinct
  members.
* `CharacterVariety.trace_prod_map_signFamily_apply`: their traces.
-/

namespace CharacterVariety

variable {ι : Type*} [DecidableEq ι]

/-- The family of elements of `ι → SL₂(ℂ)` whose `j`-th member is `-1` at `j` and `1`
elsewhere. -/
def signFamily (j : ι) : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Pi.mulSingle j (-1)

/-- The `j`-th coordinate of the product of the members of the sign family over a list of
distinct indices is `-1` if `j` is in the list and `1` otherwise. -/
theorem prod_map_signFamily_apply (j : ι) {l : List ι} (hl : l.Nodup) :
    (l.map signFamily).prod j = if j ∈ l then -1 else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hl.2]
    by_cases hji : j = i
    · subst hji
      simp [signFamily, hl.1]
    · have h1 : signFamily i j = 1 := by
        simp [signFamily, hji]
      simp [h1, hji]

/-- The trace of the `j`-th coordinate of the product of the members of the sign family over a
list of distinct indices is `-2` if `j` is in the list and `2` otherwise. -/
theorem trace_prod_map_signFamily_apply (j : ι) {l : List ι} (hl : l.Nodup) :
    Matrix.trace ((l.map signFamily).prod j).1 = if j ∈ l then -2 else 2 := by
  rw [prod_map_signFamily_apply j hl]
  split_ifs <;> simp

end CharacterVariety
