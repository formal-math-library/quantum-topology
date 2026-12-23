/-
The value of a Turaev–Viro theory at the non-bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.ArrowValue
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.CentreModule
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.CircleDimension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.NonBounding.Dimension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.PointTheory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.SphericalComparison
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.ExactPairing

/-!
# The non-bounding circle and the Drinfeld cocentre

A theory with the fusion category `Φ` at the point takes the Drinfeld cocentre of `Φ` at the circle
whose framing does not extend over the disc. It is a module category over the value at the bounding
circle, and for a spherical `Φ` the two are linearly equivalent.

## Main results

* `FurtherProofs.TVRT.exists_modelTheory`: the theory comes from one in the model of `Fus`.
* `FurtherProofs.TVRT.isUnderlyingCategory_nonBoundingCircle`: there the circle takes the
  dimension of `Φ`, composed of its coevaluation and its evaluation.
* `FurtherProofs.TVRT.isNonBoundingCircleValue_cocentre`: so the value is the cocentre.
* `FurtherProofs.TVRT.exists_nonBoundingCircleValue`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace TensorCat HigherBord HigherFusion Simplicial
open FusionFieldTheory.Dualizable
open TensorCat.DrinfeldCocenter (ofRigid forget)

noncomputable section

namespace FurtherProofs.TVRT

attribute [local instance] FieldTheoryResults.TVRT.cocentrePreadditive FieldTheoryResults.TVRT.cocentreLinear

/-- The value at the point of the image of a theory is the image of its value. -/
theorem π₀_mk_evalPoint_postcompObj {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj} {y : (A.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) T) = SSet.π₀.mk y) (τ : A ⟶ D) :
    SSet.π₀.mk ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) (symmMonoidalFun.postcompObj τ T)) =
      SSet.π₀.mk (objMap (τ.app (1 : ℕ)) y) := by
  refine (congrArg SSet.π₀.mk ?_).trans
    (π₀_mk_app_eq ((τ.app (1 : ℕ)).app (op (zeroIndex 3))) h)
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (symmMonoidalFun.postcompObj τ T))
    (symmMonoidalFun.evalObj_eq _ (PBordFrGamma.point 3))).trans ?_
  refine (symmMonoidalFun.evalAt_postcompObj A τ T _ _).trans ?_
  exact congrArg (objMap (τ.app (1 : ℕ))) (congrArg (fun φ => φ.app (op ⦋0⦌) T)
    (symmMonoidalFun.evalObj_eq A (PBordFrGamma.point 3))).symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A theory whose value at the point is the image of `Φ` comes from a theory in the model of `Fus`
whose value at the point has the label of `Φ`. -/
theorem exists_modelTheory {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {Z : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (hZ : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z)) :
    ∃ T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj,
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 _).app (op ⦋0⦌)
        (symmMonoidalFun.postcompObj (E.toFus ≫ fusGamma.ι E.pres) T)) =
          SSet.π₀.mk (E.pres.obj Φ) ∧
      SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) C).core)
        (symmMonoidalFun.postcompObj (E.incl ≫ E.partι) T) = SSet.π₀.mk Z := by
  obtain ⟨y, hy, hyZ⟩ := hZ
  obtain ⟨T, hT⟩ := FieldTheoryResults.TVRT.exists_theory_evalPoint E.model_complete E.hasDuals_model y
  have hev := fun {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (τ : E.model ⟶ F) =>
    π₀_mk_evalPoint_postcompObj
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.model_complete.2 (1 : ℕ)) _ _).1 hT) τ
  obtain ⟨hC, -⟩ := E.isPart
  have hc := hC.2 (1 : ℕ)
  exact ⟨T, (hev _).trans
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).1 hy),
    FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by decide) hC _ _
      (isEquivalentObj_trans_of_isCompleteNFoldSegal hc
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 (hev _)) hyZ)⟩

/-- A linear category underlying a 1-morphism may be replaced by a linearly equivalent one, and the
1-morphism by one in the same component. -/
theorem isUnderlyingCategory_of_equivalence {p q : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hpq : SSet.π₀.mk p = SSet.π₀.mk q) {M A : Type 1} [Category.{0} M] [Preadditive M]
    [Linear ℂ M] [Category.{0} A] [Preadditive A] [Linear ℂ A] (e : M ⥤ A) [e.IsEquivalence]
    [e.Linear ℂ] (h : E.IsUnderlyingCategory M p) : E.IsUnderlyingCategory A q := by
  obtain ⟨u, w, hu, hw, G, hG, hGl⟩ := h
  obtain ⟨hC, -⟩ := E.isPart
  have hc := FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj (hC.2 (1 : ℕ)) ⦋1⦌
  exact ⟨u, w, hu, isEquivalentObj_trans_of_isCompleteNFoldSegal hc hw
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 hpq), G ⋙ e, inferInstance,
    fun z g h η θ hm => by rw [Functor.comp_map, Functor.comp_map, hGl z η θ hm, e.map_smul]⟩

/-- A theory in the model of `Fus` with the label of `Φ` at the point takes at the non-bounding
circle the dimension of `Φ`: the coevaluation composed, in the other order of the factors, with the
evaluation. -/
theorem isUnderlyingCategory_nonBoundingCircle {Φ D : FinTensorCat.{0, 0, 1} ℂ}
    [IsMultifusion ℂ Φ.carrier] (P : Φ.Product Φ.mop D)
    {Q : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (c : P.swap.coevaluation.Composite P.evaluation Q)
    {T : (symmMonoidalFun (PBordFrGamma 3 3) E.model).Obj}
    (hT : SSet.π₀.mk ((PBordFrGamma.evalPoint 3 _).app (op ⦋0⦌)
      (symmMonoidalFun.postcompObj (E.toFus ≫ fusGamma.ι E.pres) T)) =
        SSet.π₀.mk (E.pres.obj Φ)) :
    E.IsUnderlyingCategory Q.carrier ((symmMonoidalFun.evalAt C (op _) nonBoundingCircle).app
      (op ⦋0⦌) (symmMonoidalFun.postcompObj (E.incl ≫ E.partι) T)) := by
  let σ := E.toFus ≫ fusGamma.ι E.pres
  have hA := E.pres.monoidal
  have hS := (isSymmetricMonoidalComplete_truncOne hA).1
  let m := hoMonoidal hS
  let s := hoSymmetric hS
  have hI := hS.nonempty_inducedComparisons_hoMonoidal
  obtain ⟨X, Y, p, hX, hd⟩ := exists_truncArrowClass_dimension hA E.pres hI P
    (fun R => Multifusion.exists_exactPairing R P) c
  have h := truncArrowClass_nonBoundingCircle hA hI (symmMonoidalFun.postcompObj σ T) p
    (hX.trans hT.symm)
  have hq := isUnderlyingCategory_of_label (Q := Q) E
    ((symmMonoidalFun.evalAt E.model (op _) nonBoundingCircle).app (op ⦋0⦌) T) (by
      rw [← hd, h]
      exact congrArg (fun t => SSet.mapπ₀ _ (SSet.π₀.mk t))
        (symmMonoidalFun.evalAt_postcompObj E.model σ T _ nonBoundingCircle).symm)
  exact (congrArg (E.IsUnderlyingCategory Q.carrier)
    (symmMonoidalFun.evalAt_postcompObj E.model (E.incl ≫ E.partι) T _ nonBoundingCircle)).mpr hq

/-- A theory with value `Φ` at the point has the Drinfeld cocentre of `Φ` as its value at the
non-bounding circle. -/
theorem isNonBoundingCircleValue_cocentre {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    [RigidCategory Φ.carrier] {Z : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (hZ : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z)) :
    E.IsNonBoundingCircleValue Z (ofRigid Φ.carrier) := by
  have hmf := hΦ.1
  have hss : IsSemisimple Φ.carrier := inferInstance
  obtain ⟨D, ⟨P⟩⟩ := FinTensorCat.exists_product Φ Φ.mop
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite P.swap.coevaluation P.evaluation
  obtain ⟨T, hT, hTZ⟩ := exists_modelTheory E hZ
  -- the composite bimodule category is the cocentre
  have hsep := hΦ.isSplitSeparable.separable
  have : IsSemisimple P.swap.coevaluation.carrier := inferInstanceAs (IsSemisimple Φ.carrier)
  have : IsSemisimple P.evaluation.carrier := inferInstanceAs (IsSemisimple Φ.carrier)
  have : IsSemisimple Q.carrier := FusionFieldTheory.Separable.isSemisimple_composite
    (P.isSeparable hsep (Φ.isSeparable_mop hsep)) c
  obtain ⟨e, hadd, hlin⟩ := exists_equivalence_cocentre P c.functor c.isRelativeDeligneProduct
  have := FieldTheoryResults.TVRT.forget_additive (C := Φ.carrier)
  have := FieldTheoryResults.TVRT.forget_linear (C := Φ.carrier) (k := ℂ)
  obtain ⟨_, hl⟩ := FieldTheoryResults.TVRT.linear_of_comp_faithful e.functor (forget Φ.carrier)
  exact isUnderlyingCategory_of_equivalence E
    (π₀_mk_app_eq (symmMonoidalFun.evalAt C (op _) nonBoundingCircle) hTZ) e.functor
    (isUnderlyingCategory_nonBoundingCircle E P c hT)

/-- A theory in `Fus` with value `Φ` at the point has a value at the non-bounding circle that is the
cocentre of `Φ` as a module category over every form `B` of the centre, and that is linearly
equivalent to `B` when `Φ` is spherical. -/
theorem exists_nonBoundingCircleValue {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) E.embedding.model).Obj)
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)))
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (hB : IsCentreOf B Φ) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A),
      E.IsNonBoundingCircleValue (E.theoryIn T) A ∧ (∃ m, IsCocentreModule B A Φ m) ∧
        ∀ [RightRigidCategory Φ.carrier] [PivotalCategoryB Φ.carrier] [IsSpherical Φ.carrier],
          ∃ (S : A ⥤ B) (_ : S.Additive), S.Linear ℂ ∧ S.IsEquivalence := by
  obtain ⟨r⟩ := Φ.rigid
  obtain ⟨m, h⟩ := exists_isCocentreModule_of_isCentreOf hB
  exact ⟨ofRigid Φ.carrier, inferInstance, inferInstance, inferInstance,
    isNonBoundingCircleValue_cocentre E hΦ hT, ⟨m, h⟩,
    FieldTheoryResults.TVRT.exists_linear_equivalence_acting_of_pivotal h⟩

end FurtherProofs.TVRT

end
