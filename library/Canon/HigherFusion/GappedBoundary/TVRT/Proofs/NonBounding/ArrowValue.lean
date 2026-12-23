/-
The category underlying the value of a bimodule category over vector spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.FusSplitting
import Canon.Lemmas.FurtherNotions.FusTheories.UnderlyingLabel

/-!
# The category underlying the value of a bimodule category

A bimodule category `Q` over vector spaces that labels a 1-morphism of the model of `Fus` is the
linear category underlying the image of that 1-morphism.

* `FurtherProofs.TVRT.isUnderlyingCategory_of_label`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismProgram

noncomputable section

namespace FurtherProofs.TVRT

/-- A 1-morphism of the model in the class labelled by `Q` has `Q` as the linear category that
underlies its image. -/
theorem isUnderlyingCategory_of_label {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {Q : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (q : ((E.model.obj (1 : ℕ)).curry _⦋1⦌).Obj)
    (hq : SSet.mapπ₀ (edgeLevelMap (E.tc.obj (1 : ℕ))) (SSet.π₀.mk (objMap
      ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) q)) =
        labelEdge E.pres Q) :
    E.IsUnderlyingCategory Q.carrier
      (objMap ((curryMap ((E.incl ≫ E.partι).app (1 : ℕ))).app (op ⦋1⦌)) q) :=
  FurtherNotions.FusTheories.isUnderlyingCategory_of_isArrowValue E
    ⟨q, isEquivalentObj_arrows_of_π₀_mk_eq E.pres.monoidal
      ((isWeakEquivalence_of_isIso ((E.tc.obj (1 : ℕ)).map
        (columnIndex.hom.app ⦋1⦌).op)).bijective_mapπ₀.1 (hq.trans
          ((π₀_mk_labelPoint E.pres Q).symm.trans (SSet.mapπ₀_mk _ _).symm))),
      IsEquivalentObj.refl _ _⟩

end FurtherProofs.TVRT

end
