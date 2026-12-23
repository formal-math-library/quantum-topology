/-
Adjoint elbows at graded vector spaces in the part of a presentation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GraphEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartAdjoints
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartUnit
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.AdjointElbowsTwisted
import Canon.FusionFieldTheory.Proofs.Caps.UnitTwist
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer

/-!
# Adjoint elbows in the part of a presentation

Let a part of a presented 3-category contain the split separable tensor categories and the
classes of bimodule categories with adjoints. The map of models of its inclusion, truncated to
two directions, reads bimodule categories and detects identities, so at the lifts of `Vec_G` and,
over an algebraically closed field, of `Vec_G^ω` the cup is left adjoint to the cap.

## Main results

* `FusionFieldTheory.hasAdjointElbows_part`: at `Vec_G`.
* `FusionFieldTheory.hasAdjointElbows_twisted_part`: at `Vec_G^ω`.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Slices (HasAdjointElbows)
open CobordismLow.Local (model)
open FusionFieldTheory.Extension
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory

section Generic

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {k : Type} [Field k] (F : C ⟶ C') (R : TCReading k (LabelBicat hC' oneLabel))

variable (hM') in
/-- A reading carried to the model. -/
def toModelReading : TCReading k (LabelBicat hM' oneLabel) :=
  haveI : ∀ a b, ((targetMap hC' hM' (toModel C') oneLabel).mapFunctor a b).Full :=
    fun a b => (isEquivalence_mapFunctor_toModel a b).full
  haveI : ∀ a b, ((targetMap hC' hM' (toModel C') oneLabel).mapFunctor a b).Faithful :=
    fun a b => (isEquivalence_mapFunctor_toModel a b).faithful
  R.push (targetMap hC' hM' (toModel C') oneLabel)

/-- A reading that is essentially surjective on 1-morphisms stays so in the model. -/
theorem exists_toModelReading_one_iso {A B : FinTensorCat.{0, 0, 1} k}
    (h : ∀ T : R.pt A ⟶ R.pt B, ∃ Z, Nonempty (R.one Z ≅ T))
    (T : (toModelReading hM' R).pt A ⟶ (toModelReading hM' R).pt B) :
    ∃ Z, Nonempty ((toModelReading hM' R).one Z ≅ T) := by
  let G := (targetMap hC' hM' (toModel C') oneLabel).mapFunctor (R.pt A) (R.pt B)
  have : G.IsEquivalence := isEquivalence_mapFunctor_toModel _ _
  obtain ⟨Z, ⟨i⟩⟩ := h (G.objPreimage T)
  exact ⟨Z, ⟨G.mapIso i ≪≫ G.objObjPreimageIso T⟩⟩

/-- The map of models takes a lift of an object to the object read in the model. -/
theorem targetMap_obj_eq_toModelReading_pt {x : LabelBicat hC oneLabel}
    {A : FinTensorCat.{0, 0, 1} k} (hx : (targetMap hC hC' F oneLabel).obj x = R.pt A) :
    (targetMap hM hM' (modelMap F) oneLabel).obj ((targetMap hC hM (toModel C) oneLabel).obj x) =
      (toModelReading hM' R).pt A :=
  (targetMap_modelMap_obj F x).trans (congrArg _ hx)

/-- A lift with adjoints on both sides has one in the model. -/
theorem hasPartnerLift_modelMap {x y : LabelBicat hC oneLabel} {A B : FinTensorCat.{0, 0, 1} k}
    (hx : (targetMap hC hC' F oneLabel).obj x = R.pt A)
    (hy : (targetMap hC hC' F oneLabel).obj y = R.pt B) {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g)
    (adj' : g ⊣ f) {M : FinBimodCat k A B} (i : (targetHom F hx hy).obj f ≅ R.one M) :
    HasPartnerLift (modelMap F) (toModelReading hM' R)
      (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) F R hx))
      (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) F R hy)) M :=
  ⟨_, _, ⟨(targetMap hC hM (toModel C) oneLabel).mapAdjunction adj⟩,
    ⟨(targetMap hC hM (toModel C) oneLabel).mapAdjunction adj'⟩,
    nonempty_modelMap_iso (hM := hM) (hM' := hM') F hx hy i⟩

end Generic

/-- Equalities of objects give invertible 1-morphisms. -/
theorem isInvertible_eqToHom {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {m : SegalGamma} {a b : LabelBicat hC m} (h : a = b) :
    IsInvertible (eqToHom h) := by
  subst h
  exact ⟨𝟙 a, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
  {F : Set (EdgeClasses A)} (hF : IsClosedEdges F)
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hGF : adjointEdges P ⊆ F)
  (hS : ∀ C : FinTensorCat.{0, 0, 1} k, IsSplitSeparable C → idClass (SSet.π₀.mk (P.obj C)) ∈ F)
  {hD₂ : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}

include hF hι hGF in
/-- A bimodule category with adjoints in the classes has a lift with adjoints in the model. -/
theorem hasPartnerLift_part {C E : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k C E}
    (hM₁ : labelEdge P M ∈ adjointEdges P) {x y : LabelBicat hD₂ oneLabel}
    (hx : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      (labelReading P hA₂).pt C)
    (hy : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt E) :
    HasPartnerLift (modelMap (Functor.whiskerRight ι (truncation 2 1)))
      (toModelReading hM' (labelReading P hA₂))
      (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) _ _ hx))
      (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) _ _ hy)) M := by
  obtain ⟨f, g, ⟨adj⟩, ⟨adj'⟩, hf⟩ := exists_adjoint_lifts P hA₂ hF hι hD₂ hGF hM₁ hx hy
  exact hasPartnerLift_modelMap _ _ hx hy adj adj' (eqToIso hf)

include hι in
/-- Serre twists at lifts of vector spaces are identities in the model. -/
theorem nonempty_iso_id_of_isSerreTwist_vect (hd : HasDuals (D ⋙ truncation 2 1))
    {y : LabelBicat hD₂ oneLabel}
    (hy : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt (FinTensorCat.vect k))
    (S : (targetMap hD₂ hM (toModel _) oneLabel).obj y ⟶
      (targetMap hD₂ hM (toModel _) oneLabel).obj y)
    (h : IsSerreTwist ((targetMap hD₂ hM (toModel _) oneLabel).obj y) S) :
    Nonempty (S ≅ 𝟙 _) := by
  obtain ⟨o, ho⟩ := exists_π₀_unit_eq_of_vect hι hD₂ hA₂ P hy
  refine h.nonempty_iso_id_of_unit (fun f => isAdjointable_model hD₂ hd f)
    ((targetMap hD₂ hM (toModel _) noLabel).obj o) ?_
  exact (congrArg (fun x => SSet.π₀.mk x.mark) (labelMap_obj_targetMap (hC := hD₂) (hC' := hM)
    (toModel (D ⋙ truncation 2 1)) (SegalGamma.unitHom oneLabel) o)).trans
      (π₀_mk_app_eq (((Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel)).app
        (op ⦋0⦌)).app (op ⦋0⦌)) ho)

include hι in
/-- Lifts of objects are unique. -/
theorem eq_of_targetMap_obj_eq {x y : LabelBicat hD₂ oneLabel}
    (h : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y) : x = y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  exact congrArg MarkedBicat.mk ((hι _ _).1.injective _ (congrArg (fun z => z.mark) h))

include hF hι hGF in
/-- The regular module categories of split separable tensor categories have lifts with adjoints
in the model. -/
theorem hasPartnerLift_regular {C : FinTensorCat.{0, 0, 1} k} (hC : IsSplitSeparable C)
    {x₀ x : LabelBicat hD₂ oneLabel}
    (hx₀ : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x₀ =
      (labelReading P hA₂).pt (FinTensorCat.vect k))
    (hx : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj x =
      (labelReading P hA₂).pt C) :
    HasPartnerLift (modelMap (Functor.whiskerRight ι (truncation 2 1)))
        (toModelReading hM' (labelReading P hA₂))
        (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) _ _ hx₀))
        (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) _ _ hx)) (vectRegular C) ∧
      HasPartnerLift (modelMap (Functor.whiskerRight ι (truncation 2 1)))
        (toModelReading hM' (labelReading P hA₂))
        (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) _ _ hx))
        (eqToHom (targetMap_obj_eq_toModelReading_pt (hM := hM) _ _ hx₀)) (regularVect C) := by
  have : IsSemisimple (vectRegular C).carrier := hC.separable.2.1.toIsSemisimple
  have : IsSemisimple (regularVect C).carrier := hC.separable.2.1.toIsSemisimple
  exact ⟨hasPartnerLift_part P hF hι hGF hA₂
      (labelEdge_mem_adjointEdges_fromVect P hC _ hC.scalar) hx₀ hx,
    hasPartnerLift_part P hF hι hGF hA₂
      (labelEdge_mem_adjointEdges_toVect P hC _ hC.scalar) hx hx₀⟩

include hF hι hGF hS in
/-- **Adjoint elbows at `Vec_G` in the part.** -/
theorem hasAdjointElbows_part (hd : HasDuals (D ⋙ truncation 2 1))
    (hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
    (G : Type) [Group G] [Finite G] {y : LabelBicat hD₂ oneLabel}
    (hy : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt (gradedVect k G))
    {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0}
    (hx : SSet.π₀.mk x =
      SSet.π₀.mk ((targetMap hD₂ hM (toModel _) oneLabel).obj y).mark) :
    HasAdjointElbows hM x := by
  choose p hp using fun (H : Type) [Group H] [Finite H] =>
    exists_targetMap_obj_eq_pt hF hι hD₂ hA₂ P
      (hS _ (isSplitSeparable_gradedVect (k := k) H))
  obtain ⟨p₀, hp₀⟩ := exists_targetMap_obj_eq_pt hF hι hD₂ hA₂ P
    (hS _ (isSplitSeparable_vect (k := k)))
  obtain rfl := eq_of_targetMap_obj_eq hι hA₂ (hy.trans (hp G).symm)
  exact hasAdjointElbows_of_reading (modelMap (Functor.whiskerRight ι (truncation 2 1)))
    (toModelReading hM' (labelReading P hA₂)) hD₂ hd
    (fun H _ _ => exists_toModelReading_one_iso _ (exists_labelReading_one_iso P hA₂))
    (fun H _ _ => (targetMap hD₂ hM (toModel _) oneLabel).obj (p H))
    (fun H _ _ => eqToHom (targetMap_obj_eq_toModelReading_pt _ _ (hp H)))
    (fun H _ _ => isInvertible_eqToHom _)
    ((targetMap hD₂ hM (toModel _) oneLabel).obj p₀)
    (eqToHom (targetMap_obj_eq_toModelReading_pt _ _ hp₀)) (isInvertible_eqToHom _)
    (nonempty_iso_id_of_isSerreTwist_vect P hι hA₂ hd hp₀)
    (fun {H K} _ _ _ _ f => hasPartnerLift_part P hF hι hGF hA₂
      (labelEdge_graphBimod_mem_adjointEdges P (isSplitSeparable_gradedVect H) 1
        (changeOfGroup f) (isRightExactLinear_changeOfGroup f)) (hp H) (hp K))
    (fun H _ _ => (hasPartnerLift_regular P hF hι hGF hA₂
      (isSplitSeparable_gradedVect H) hp₀ (hp H)).1)
    (fun H _ _ => (hasPartnerLift_regular P hF hι hGF hA₂
      (isSplitSeparable_gradedVect H) hp₀ (hp H)).2) G
    (fun S h => nonempty_iso_id_of_modelMap _ (full_faithful_targetMap_part hι hD₂ hA₂) S h) hx

include hF hι hGF hS in
/-- **Adjoint elbows at `Vec_G^ω` in the part**, over an algebraically closed field. -/
theorem hasAdjointElbows_twisted_part [IsAlgClosed k] (hd : HasDuals (D ⋙ truncation 2 1))
    (hM' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
    {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ)
    {y : LabelBicat hD₂ oneLabel}
    (hy : (targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt (VecG.finTensorCat k ω))
    {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0}
    (hx : SSet.π₀.mk x =
      SSet.π₀.mk ((targetMap hD₂ hM (toModel _) oneLabel).obj y).mark) :
    HasAdjointElbows hM x := by
  choose p hp using fun (H : Type) [Group H] [Finite H] =>
    exists_targetMap_obj_eq_pt hF hι hD₂ hA₂ P
      (hS _ (isSplitSeparable_gradedVect (k := k) H))
  obtain ⟨p₀, hp₀⟩ := exists_targetMap_obj_eq_pt hF hι hD₂ hA₂ P
    (hS _ (isSplitSeparable_vect (k := k)))
  exact hasAdjointElbows_twisted_of_reading (modelMap (Functor.whiskerRight ι (truncation 2 1)))
    (toModelReading hM' (labelReading P hA₂)) hD₂ hd
    (fun S h => nonempty_iso_id_of_modelMap _ (full_faithful_targetMap_part hι hD₂ hA₂) S h)
    (fun H _ _ => exists_toModelReading_one_iso _ (exists_labelReading_one_iso P hA₂))
    (fun H _ _ => (targetMap hD₂ hM (toModel _) oneLabel).obj (p H))
    (fun H _ _ => eqToHom (targetMap_obj_eq_toModelReading_pt _ _ (hp H)))
    (fun H _ _ => isInvertible_eqToHom _)
    ((targetMap hD₂ hM (toModel _) oneLabel).obj p₀)
    (eqToHom (targetMap_obj_eq_toModelReading_pt _ _ hp₀)) (isInvertible_eqToHom _)
    (nonempty_iso_id_of_isSerreTwist_vect P hι hA₂ hd hp₀)
    (fun {H K} _ _ _ _ f => hasPartnerLift_part P hF hι hGF hA₂
      (labelEdge_graphBimod_mem_adjointEdges P (isSplitSeparable_gradedVect H) 1
        (changeOfGroup f) (isRightExactLinear_changeOfGroup f)) (hp H) (hp K))
    (fun H _ _ => (hasPartnerLift_regular P hF hι hGF hA₂
      (isSplitSeparable_gradedVect H) hp₀ (hp H)).1)
    (fun H _ _ => (hasPartnerLift_regular P hF hι hGF hA₂
      (isSplitSeparable_gradedVect H) hp₀ (hp H)).2)
    ω (exists_toModelReading_one_iso _ (exists_labelReading_one_iso P hA₂)) _
    (eqToHom (targetMap_obj_eq_toModelReading_pt _ _ hy)) (isInvertible_eqToHom _)
    (fun H _ _ F _ hF' _ => hasPartnerLift_part P hF hι hGF hA₂
      (labelEdge_graphBimod_mem_adjointEdges P (isSplitSeparable_gradedVect H) ω F hF')
      (hp H) hy) hx

end FusionFieldTheory
