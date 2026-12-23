/-
Values of theories in the model of `Fus`.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.ComponentNCategory
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.PresentationNCategory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CentreLoops
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory.Witnesses.FullyFaithful
import Canon.Lemmas.FurtherTheory.ImageTheory

/-!
# Theories with values in the model of `Fus`

A Turaev–Viro theory has values in a model of `Fus`, a symmetric monoidal 3-category. At the
bounding circle its value is the Drinfeld centre of its value at the point, and in the model itself
the double loops at the value at the point are this centre.

## Main results

* `FurtherProofs.TVRT.isNCategory_model`: the model is a 3-category.
* `FurtherProofs.TVRT.isCircleValue_drinfeldCenter`: the value at the bounding circle.
* `FurtherNotions.nonempty_loopComparisons_model`: the double loops in the model.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat HigherFusion
open HigherFusion.Condensation (isTruncatedMap_id_iff_isNCategory isTruncatedMap_id_of_levelwise)

noncomputable section

namespace FurtherProofs.TVRT

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The model of `Fus` is a 3-category. -/
theorem isNCategory_model : IsNCategory (E.model.obj (1 : ℕ)) := by
  have hF := (isFullyDualizableCategory_fusGamma E.pres).1.2 (1 : ℕ)
  have hM := E.model_complete.2 (1 : ℕ)
  refine (isTruncatedMap_id_iff_isNCategory hM).1
    (isTruncatedMap_id_of_levelwise (E.toFus.app (1 : ℕ)) (fun K => hM.2.1 K.unop)
      (fun K => hF.2.1 K.unop) (fun K => E.toFus_weakEquivalence (1 : ℕ) K)
      ((isTruncatedMap_id_iff_isNCategory hF).2 ?_))
  exact isNCategory_of_componentInclusion ((fusGamma.ι E.pres).app (1 : ℕ))
    (fun K => (fusGamma_part E.pres (1 : ℕ) K).1) hF (E.pres.monoidal.2 (1 : ℕ))
    (isNCategory_of_tcPresentation E.pres)

variable {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- The Drinfeld centre of a fusion category is the value at the bounding circle of every theory
with that category at the point. -/
theorem isCircleValue_drinfeldCenter (hΦ : IsFusionCat Φ)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    E.IsCircleValue T (DrinfeldCenter Φ.carrier) := by
  have := hΦ.1
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  obtain ⟨c, hc⟩ := exists_loopComparisons_centre E.pres Φ
  obtain ⟨x, hx, hl⟩ := E.exists_isObjLift_isLoopCategory c hc hT
  exact E.isCircleValue_of_isLoopCategory T hx hl

end FurtherProofs.TVRT

namespace FurtherNotions

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- In the model of `Fus` the double loops at the value at the point of a theory are the Drinfeld
centre of that value. -/
theorem nonempty_loopComparisons_model {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj)
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T))) :
    Nonempty (GridComparisons (E.model.obj (1 : ℕ))
      ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T) (DrinfeldCenter Φ.carrier)) := by
  have := hΦ.1
  obtain ⟨y, hy, hyT⟩ := hT
  have h : IsEquivalentObj (E.model.obj (1 : ℕ)) y
      ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T) :=
    isEquivalentObj_of_isDwyerKanEquivalence_homSpaceMap (E.model_complete.2 _)
      (E.part_complete.2 _) (E.incl.app (1 : ℕ)) E.fullyFaithful
      (E.isEquivalentObj_of_objMap (evalPoint_imageTheory (E.incl ≫ E.partι) T ▸ hyT))
  obtain ⟨c, -⟩ := FurtherProofs.TVRT.exists_loopComparisons_centre E.pres Φ
  obtain ⟨-, -, -, c', -⟩ :=
    exists_loopComparisons_of_isEquivalentObj E.pres.complete (isEquivalentObj_symm hy) c
  have := E.isEquivalence_loopMap_toTC y
  obtain ⟨-, -, -, c'', -⟩ := exists_loopComparisons_of_isEquivalentObj (E.model_complete.2 _) h
    (c'.pullback ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) rfl)
  exact ⟨c''⟩

end FurtherNotions

end
