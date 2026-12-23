/-
Superalgebras: algebras with a grading by `ℤ/2`, as bundled objects.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Superalgebras

A superalgebra over a commutative ring `𝕜` is a `𝕜`-algebra with a grading by `ℤ/2`, into an even
and an odd part, for which it is a graded algebra: the unit is even, the product of homogeneous
elements of degrees `i` and `j` has degree `i + j`, and the algebra is the direct sum of its two
parts.

* `TenfoldWay.SuperAlgebra 𝕜`: the superalgebras over `𝕜`, each bundled with its grading.
* `TenfoldWay.pureEvenGrading R B`: the grading of an algebra `B` in which everything is even.
-/

noncomputable section

namespace TenfoldWay

def pureEvenGrading (R B : Type*) [CommRing R] [Ring B] [Algebra R B] (i : ZMod 2) :
    Submodule R B :=
  if i = 0 then ⊤ else ⊥

section PureEvenGrading

variable (R B : Type*) [CommRing R] [Ring B] [Algebra R B]

instance : SetLike.GradedMonoid (pureEvenGrading R B) where
  one_mem := by simp only [pureEvenGrading, ↓reduceIte, Submodule.mem_top]
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp only [pureEvenGrading, hi, hj, add_zero, ↓reduceIte, Submodule.mem_top]
      · simp only [pureEvenGrading, hj, if_false, Submodule.mem_bot] at hb
        rw [hb, mul_zero]; exact Submodule.zero_mem _
    · simp only [pureEvenGrading, hi, if_false, Submodule.mem_bot] at ha
      rw [ha, zero_mul]; exact Submodule.zero_mem _

instance : GradedAlgebra (pureEvenGrading R B) :=
  { (inferInstance : SetLike.GradedMonoid (pureEvenGrading R B)),
    DirectSum.IsInternal.chooseDecomposition _
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨fun i => by
          by_cases hi : i = 0
          · subst hi
            exact Disjoint.mono_right
              (iSup₂_le fun j hj => by rw [pureEvenGrading, if_neg hj]) disjoint_bot_right
          · rw [pureEvenGrading, if_neg hi]; exact disjoint_bot_left,
         eq_top_iff.2 (le_iSup_of_le 0 (by rw [pureEvenGrading, if_pos rfl]))⟩) with }

end PureEvenGrading

/-- A superalgebra over `𝕜`: a `𝕜`-algebra with a grading by `ZMod 2`, into an even part
`grading 0` and an odd part `grading 1`. -/
structure SuperAlgebra (𝕜 : Type) [CommRing 𝕜] where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra 𝕜 carrier]
  grading : ZMod 2 → Submodule 𝕜 carrier
  [gradedAlgebra : GradedAlgebra grading]

namespace SuperAlgebra

variable {𝕜 : Type} [CommRing 𝕜] (A : SuperAlgebra 𝕜)

instance : Ring A.carrier := A.ring

instance : Algebra 𝕜 A.carrier := A.algebra

instance : GradedAlgebra A.grading := A.gradedAlgebra

end SuperAlgebra

end TenfoldWay

end
