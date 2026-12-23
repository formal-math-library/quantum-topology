/-
Existence of scalar multiples in the fully dualizable part of a target containing `Fus`.
-/
import Canon.HigherFusion.GappedBoundary.Scalars.Sanity

/-!
# Scalar multiples exist

## Main results

* `HigherFusion.FusEmbedding.exists_isScalarMultiple`: every 3-morphism of the fully dualizable part
  has a multiple by every complex number.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {x y : (E.part.obj (1 : ℕ)).Obj} {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')}

/-- Every 3-morphism of the part has a multiple by every complex number. -/
theorem exists_isScalarMultiple (z : ℂ) (η : g ⟶ h) : ∃ θ, E.IsScalarMultiple z η θ :=
  ScalarsTests.exists_isScalarMultiple E z η

end HigherFusion.FusEmbedding
