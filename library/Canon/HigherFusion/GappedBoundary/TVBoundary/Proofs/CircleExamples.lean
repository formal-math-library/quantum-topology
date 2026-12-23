/-
Computed values at the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.TVBoundary.Proofs
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.EmbeddingExistence
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.SurfaceDefectModels
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.ExternalToric

/-!
# Computed values at the bounding circle

A theory with a fusion category at the point has the Drinfeld centre of that category as value at
the bounding circle. So there are theories with vector spaces as value and theories with the
toric code as value.

## Main results

* `HigherFusion.FusEmbedding.isCircleValue_drinfeldCenter`: the centre is the value.
* `HigherFusion.FusEmbedding.isCircleValue_vect_of_isUnitObj`: over a unit the value is vector
  spaces.
* `HigherFusion.exists_isCircleValue_vect`: vector spaces are a value.
* `HigherFusion.exists_isCircleValue_toricCode`: the toric code is a value.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat

noncomputable section

namespace HigherFusion

/-- **The value at the bounding circle of a theory with the fusion category `Φ` at the point is
the Drinfeld centre of `Φ`.** -/
theorem FusEmbedding.isCircleValue_drinfeldCenter {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    E.IsCircleValue T (DrinfeldCenter Φ.carrier) := by
  have := hΦ.1
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  obtain ⟨c, hc⟩ := exists_loopComparisons_centre_of_labels E.pres Φ
    fun c => hasLabelFunctor E.pres Φ c
  obtain ⟨x, hx, hl⟩ := E.exists_isObjLift_isLoopCategory c hc hT
  exact E.isCircleValue_of_isLoopCategory T hx hl

/-- A braided category equivalent to the centre of a fusion category `Φ` is the value at the
bounding circle of every theory with `Φ` at the point. -/
theorem FusEmbedding.isCircleValue_of_isCentreOf {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (h : IsCentreOf B Φ) {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    E.IsCircleValue T B :=
  (E.isCircleValue_drinfeldCenter hΦ hT).of_isBraidedEquivalent (IsBraidedEquivalent.symm h)

/-- A braided category equivalent to the centre of a fusion category is the value at the bounding
circle of some theory. -/
theorem exists_isCircleValue_of_isCentreOf {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (h : IsCentreOf B Φ) :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (E : FusEmbedding C)
      (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj), E.IsCircleValue T B := by
  obtain ⟨C, -, ⟨E⟩⟩ := exists_isNCategory_fusEmbedding
  obtain ⟨T, hT⟩ := E.exists_isObjValue_evalPoint hΦ
  exact ⟨C, E, T, E.isCircleValue_of_isCentreOf hΦ h hT⟩

/-- Vector spaces are the Drinfeld centre of vector spaces. -/
theorem isCentreOf_vect : IsCentreOf (FinTensorCat.vect ℂ).carrier (FinTensorCat.vect ℂ) :=
  IsBraidedEquivalent.symm ⟨DrinfeldCenter.forget _, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩

/-- Where a unit object lies over the value at the point, vector spaces are the value at the
bounding circle. -/
theorem FusEmbedding.isCircleValue_vect_of_isUnitObj
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T))
    (hu : IsUnitObj E.part x) : E.IsCircleValue T (FinTensorCat.vect ℂ).carrier := by
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨-, e₁, he₁⟩ := E.pres.obj_vect
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  refine E.isCircleValue_of_isCentreOf isFusionCat_vectCat isCentreOf_vect
    ⟨objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e,
      isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
        (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
          (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image E.pres.monoidal _ e₁) he₁,
      isEquivalentObj_trans_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ))
        (isEquivalentObj_objMap (E.partι.app (1 : ℕ))
          (x := objMap (E.incl.app (1 : ℕ))
            (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)) ?_) hx⟩
  refine isEquivalentObj_trans_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ)) ?_ he'
  exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
    isEquivalentObj_unit_image E.part_complete _ e'

/-- Some theory has vector spaces as value at the bounding circle. -/
theorem exists_isCircleValue_vect :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (E : FusEmbedding C)
      (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj),
      E.IsCircleValue T (FinTensorCat.vect ℂ).carrier :=
  exists_isCircleValue_of_isCentreOf isFusionCat_vectCat isCentreOf_vect

open TensorCat.VecG groupCohomology in
/-- Some theory has the toric code as value at the bounding circle. -/
theorem exists_isCircleValue_toricCode :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (E : FusEmbedding C)
      (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj),
      E.IsCircleValue T (VecG ℂ (mulAbelianCocycles₃.toCocycle centerToricCocycle)) :=
  exists_isCircleValue_of_isCentreOf
    (Φ := FinTensorCat.vecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    (have h : IsFusion ℂ
        (FinTensorCat.vecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)).carrier :=
      VecG.isFusion (k := ℂ) (ω := 1)
    ⟨h.toIsMultifusion, fun hz => one_ne_zero (h.unit_end.1 (hz.eq_of_src _ _))⟩)
    isBraidedEquivalent_centerToric

end HigherFusion

end
