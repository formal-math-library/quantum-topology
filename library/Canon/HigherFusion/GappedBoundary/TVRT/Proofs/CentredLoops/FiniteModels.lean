import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.IndFunctors
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.VectBimodule
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentredLoops.VectFunctors
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Finite models of the bimodule categories over the vector spaces

The category of a 2-endomorphism of the identity of the vector spaces in `BrFus` is the
ind-completion of a semisimple bimodule category over the finite-dimensional vector spaces.

## Main definitions and results

* `FurtherNotions.CentredLoops.FiniteModel N`: such a bimodule category.
* `FurtherNotions.CentredLoops.unitModel`: for the identity, the finite-dimensional vector spaces.
* `FurtherNotions.CentredLoops.nonempty_finiteModel`: it exists.
-/

open CategoryTheory PrTensor TensorCat FurtherProofs.WittPowers

universe u

noncomputable section

namespace FurtherNotions.CentredLoops

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- A semisimple bimodule category over the finite-dimensional vector spaces whose ind-completion is
the category of the 2-morphism `N`. -/
structure FiniteModel (N : S.Two (unitOne S) (unitOne S)) where
  /-- The bimodule category. -/
  cat : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)
  /-- Its objects as compact objects. -/
  incl : cat.carrier ⥤ N.1.carrier
  isSemisimple : IsSemisimple cat.carrier
  additive : incl.Additive
  linear : incl.Linear k
  isIndCompletion : IsIndCompletion incl

/-- The finite-dimensional vector spaces as a model of the identity. -/
def unitModel : FiniteModel (unitTwo S) where
  cat := FinBimodCat.regular (FinTensorCat.vect k)
  incl := forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)
  isSemisimple := fgModuleCat_isSemisimple
  additive := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Additive
  linear := inferInstanceAs ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Linear k)
  isIndCompletion :=
    { full := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Full
      faithful := inferInstanceAs (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).Faithful
      isFinitelyPresentable_obj := fun X =>
        have : Module.Finite k X.obj := X.property
        PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj
      hasFilteredColimits := inferInstanceAs
        (Limits.HasFilteredColimitsOfSize.{u, u} (ModuleCat.{u} k))
      exists_isColimit := fun Y => by
        obtain ⟨J, hJ, hJ', F, c, hc, h⟩ :=
          PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k Y
        exact ⟨J, hJ, hJ', F, c, hc, ⟨eqToIso h⟩⟩ }

/-- Every 2-endomorphism of the identity of the vector spaces in `BrFus` has a finite model. -/
theorem nonempty_finiteModel (hS : S.IsBrFus) (N : S.Two (unitOne S) (unitOne S)) :
    Nonempty (FiniteModel N) := by
  obtain ⟨M, _, _, _, I, hI, hM, hs, hl, h⟩ := ((hS.2.2.2.1 N.1).1 N.2).exists_isIndCompletion
  exact ⟨⟨vectBimodule k M, I, hs, hI, hl, h⟩⟩

end FurtherNotions.CentredLoops
