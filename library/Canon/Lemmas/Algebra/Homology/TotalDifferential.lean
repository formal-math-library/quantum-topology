import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.ComplexShapeSigns

/-!
# The differential of the total complex of a bicomplex indexed by the integers

## Main results

* `HomologicalComplex₂.ι_total_d`: the differential out of one summand.
-/

open CategoryTheory ComplexShape

universe v u

noncomputable section

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

set_option backward.isDefEq.respectTransparency false in
/-- The differential out of the summand `(a, b)`, with the sign `(-1) ^ a` on the second
direction. -/
lemma ι_total_d (X : HomologicalComplex₂ C (up ℤ) (up ℤ)) [X.HasTotal (up ℤ)] (a a' b p p' : ℤ)
    (ha : a + 1 = a') (h : a + b = p) (hp : p + 1 = p') :
    X.ιTotal (up ℤ) a b p h ≫ (X.total (up ℤ)).d p p' =
      (X.d a a').f b ≫ X.ιTotal (up ℤ) a' b p' (show a' + b = p' by omega) +
        (a.negOnePow : ℤ) • ((X.X a).d b (b + 1) ≫ X.ιTotal (up ℤ) a (b + 1) p'
          (show a + (b + 1) = p' by omega)) := by
  subst ha hp
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show (up ℤ).Rel a (a + 1) from rfl) b (p + 1)
      (show a + 1 + b = p + 1 by omega),
    HomologicalComplex₂.d₂_eq _ _ a (show (up ℤ).Rel b (b + 1) from rfl) (p + 1)
      (show a + (b + 1) = p + 1 by omega)]
  simp [Units.smul_def]

end HomologicalComplex₂
