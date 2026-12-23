import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveEvaluation
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.NonEmpty
import Canon.FusionFieldTheory.Proofs.Caps.ListSerre
import Canon.FusionFieldTheory.Proofs.Caps.SerreNatural
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap
import Canon.FusionFieldTheory.Proofs.Pivotal.ReadingRegular

/-!
# Adjoint elbows at graded vector spaces

Let a map of targets out of the model of a target with duals read finite tensor categories in the
bicategory of its codomain, detecting identities, and let the graphs of all changes of group and
the two regular module categories have lifts with adjoints on both sides. As the Serre twists of
the model are carried to endomorphisms that commute with these, they are identities at every
`Vec_G`: there the cup is left adjoint to the cap.

## Main definitions and results

* `FusionFieldTheory.exists_listTheory_value`: every object is the value of a theory of lists.
* `FusionFieldTheory.HasPartnerLift`: a bimodule category has a lift adjoint on both sides.
* `FusionFieldTheory.nonempty_readingConj_comm`: Serre twists, read, commute with such bimodule
  categories.
* `FusionFieldTheory.hasAdjointElbows_of_reading`: the adjoint elbows at `Vec_G`.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherBord TensorCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.DimensionOne (openBordι framesFieldIso)
open CobordismLow.DimensionOne.Lists (listsDiagram singlePoint posName)
open CobordismLow.Local (model)
open Canon (mapSpace)
open FusionFieldTheory.Dualizable (TCReading)
open FusionFieldTheory.TwoDim (objectCell isIso_objectCell π₀_app_eq_of_π₀_ofHom_eq)

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Every object of a target with duals for objects is the value of a theory of lists at the
positive point.** -/
theorem exists_listTheory_value (hC : IsSymmetricMonoidalComplete C)
    (hd : AdmitsAdjoints 1 (deloopingSpace C))
    (x : Bridge.levelPoint (labelCells (model C) 1) 0) :
    ∃ z : forgetLast ⋙ listsDiagram ⟶ model C,
      SSet.π₀.mk (familyValue z (singlePoint true posName)) = SSet.π₀.mk x := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := CobordismLow.Local.isInjectivelyFibrant_model hT
  let y := (Canon.InjectiveReplacement.counit (Functor.uncurry.obj C)
    (CobordismLow.objectIndex 2)).app (op ⦋0⦌) (((model C).map objectCell).app (op ⦋0⦌) x)
  obtain ⟨c, hc⟩ := (TwoDim.isWeakEquivalence_evalAt_curves hC hd).bijective_mapπ₀.2
    (SSet.π₀.mk y)
  obtain ⟨c', rfl⟩ :=
    (RotationSphere.isWeakEquivalence_smoothTheory hC).bijective_mapπ₀.2 c
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hc
  obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective ((Bridge.coherentNatIso
    (forgetLast ⋙ CobordismLow.Opens.fieldBord (Canon.Bordism.frameType 1 1))
      (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) u)
  let g : forgetLast ⋙ CobordismLow.DimensionOne.openBord ⟶ model C :=
    Functor.whiskerLeft forgetLast (openBordι ≫ framesFieldIso.hom) ≫ f
  have hw := mapSpace.isWeakEquivalence_precomp_of_levelwise
    (f := Functor.whiskerLeft forgetLast CobordismLow.DimensionOne.toListBord)
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
      (CobordismLow.DimensionOne.isWeakEquivalence_toListBord_app (forgetLast.obj d))) hF
  obtain ⟨z, hz⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom g))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨z, rfl⟩ := mapSpace.ofHom_surjective z
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hz
  refine ⟨z, ?_⟩
  let p : ((forgetLast ⋙ CobordismLow.DimensionOne.openBord).obj
      (CobordismLow.Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌ :=
    (CobordismLow.DimensionOne.openBord.map (CobordismLow.Slices.cellRead 1 0)).app (op ⦋0⦌)
      CobordismLow.DimensionOne.openPoint
  have e₁ : CobordismLow.Slices.curveCell
      (Functor.whiskerLeft forgetLast CobordismLow.DimensionOne.toListBord ≫ z)
        CobordismLow.DimensionOne.openPoint = familyValue z (singlePoint true posName) :=
    (CobordismLow.Slices.curveCell_comp _ _ _).trans
      ((congrArg (CobordismLow.Slices.curveCell z)
        CobordismLow.DimensionOne.toListBord_openPoint).trans
          (CobordismLow.Slices.curveCell_familyVertex z _))
  refine (congrArg SSet.π₀.mk e₁).symm.trans
    ((π₀_app_eq_of_π₀_ofHom_eq hz (CobordismLow.Local.Index.mk 1 (cellIndex 0 0)) p).trans ?_)
  have := isIso_objectCell
  refine (Canon.IsWeakEquivalence.of_isIso ((model C).map objectCell)).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine (CobordismLow.DimensionOne.isWeakEquivalence_counit
    (Functor.uncurry.obj C) (CobordismLow.objectIndex 2)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans (congrArg SSet.π₀.mk ?_) hc
  rw [← NatTrans.comp_app_apply (g.app _), ← g.naturality, NatTrans.comp_app_apply]
  refine (TwoDim.counit_app_coherentNatIso hf.symm _ _).trans ?_
  refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋0⦌) u)
    (coherentNat.precomp_evalAt RotationSphere.continuousCurves (CobordismLow.objectIndex 2)
      (PBordFrGamma.point 1))).symm
  refine congrArg (fun q ↦ (coherentNat.evalAt (G := Functor.uncurry.obj C)
    (CobordismLow.objectIndex 2) q).app (op ⦋0⦌) u) ?_
  have hid : CobordismLow.Slices.cellRead 1 0 ≫ forgetLast.map objectCell =
      𝟙 (CobordismLow.DimensionOne.Index.mk 1 0) :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun _ ↦
      Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))
  refine (congrArg (fun c ↦ ((openBordι ≫ framesFieldIso.hom).app
    (CobordismLow.DimensionOne.Index.mk 1 0)).app (op ⦋0⦌) c) ?_).trans
      (congrArg (fun c ↦ (framesFieldIso.hom.app (CobordismLow.DimensionOne.Index.mk 1 0)).app
        (op ⦋0⦌) c) CobordismLow.DimensionOne.toContBord_app_point.symm)
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((CobordismLow.DimensionOne.openBord.map_comp _ _).symm.trans
      ((congrArg _ hid).trans (CategoryTheory.Functor.map_id _ _))) (op ⦋0⦌)) _)

variable {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC' : IsSymmetricMonoidalComplete C'}
  {hC : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  (Φ : Functor.curry.obj (model C) ⟶ C')

/-- The functor of a map of targets on 1-morphisms over one label. -/
abbrev readHom (a b : LabelBicat hC oneLabel) :
    (a ⟶ b) ⥤ ((Extension.targetMap hC hC' Φ oneLabel).obj a ⟶
      (Extension.targetMap hC hC' Φ oneLabel).obj b) :=
  Extension.targetHom (hC := hC) (hC' := hC') Φ (x := a) (y := b) rfl rfl

variable {k : Type} [Field k] (R : TCReading k (LabelBicat hC' oneLabel))

/-- A bimodule category has, between chosen lifts of its ends, a lift with adjoints on both
sides by one and the same 1-morphism. -/
def HasPartnerLift {a b : LabelBicat hC oneLabel} {A B : FinTensorCat.{0, 0, 1} k}
    (ea : (Extension.targetMap hC hC' Φ oneLabel).obj a ⟶ R.pt A)
    (eb : (Extension.targetMap hC hC' Φ oneLabel).obj b ⟶ R.pt B) (M : FinBimodCat k A B) :
    Prop :=
  ∃ (f : a ⟶ b) (g : b ⟶ a), Nonempty (f ⊣ g) ∧ Nonempty (g ⊣ f) ∧
    Nonempty ((readHom Φ a b).obj f ≫ eb ≅ ea ≫ R.one M)

/-- An endomorphism read at an object equivalent to its own. -/
abbrev readingConj {a : LabelBicat hC oneLabel} {A : FinTensorCat.{0, 0, 1} k}
    (ea : (Extension.targetMap hC hC' Φ oneLabel).obj a ⟶ R.pt A)
    (ea' : R.pt A ⟶ (Extension.targetMap hC hC' Φ oneLabel).obj a) (S : a ⟶ a) :
    R.pt A ⟶ R.pt A :=
  ea' ≫ (readHom Φ a a).obj S ≫ ea

/-- **Serre twists, read, commute with bimodule categories with lifts adjoint on both sides.** -/
theorem nonempty_readingConj_comm
    (hadj : ∀ f : Bridge.levelPoint (labelCells (model C) 1) 1,
      IsAdjointable (labelCells (model C) 1) f)
    {a b : LabelBicat hC oneLabel} {A B : FinTensorCat.{0, 0, 1} k}
    {ea : (Extension.targetMap hC hC' Φ oneLabel).obj a ⟶ R.pt A}
    {eb : (Extension.targetMap hC hC' Φ oneLabel).obj b ⟶ R.pt B}
    {ea' : R.pt A ⟶ (Extension.targetMap hC hC' Φ oneLabel).obj a}
    {eb' : R.pt B ⟶ (Extension.targetMap hC hC' Φ oneLabel).obj b}
    (ia : ea' ≫ ea ≅ 𝟙 _) (ib : 𝟙 _ ≅ eb ≫ eb') {M : FinBimodCat k A B}
    (hM : HasPartnerLift Φ R ea eb M) {S : a ⟶ a} {S' : b ⟶ b}
    (hS : IsSerreTwist a S) (hS' : IsSerreTwist b S') :
    Nonempty (readingConj Φ R ea ea' S ≫ R.one M ≅
      R.one M ≫ readingConj Φ R eb eb' S') := by
  obtain ⟨f, g, ⟨adj⟩, ⟨adj'⟩, ⟨i⟩⟩ := hM
  obtain ⟨n⟩ := hS.natural hadj hS' adj adj'
  let comm : (readHom (hC' := hC') Φ _ _).obj S ≫ (readHom (hC' := hC') Φ _ _).obj f ≅
      (readHom (hC' := hC') Φ _ _).obj f ≫ (readHom (hC' := hC') Φ _ _).obj S' :=
    ((Extension.targetHomCompNat (hC' := hC') Φ rfl rfl rfl).app (S, f)).symm ≪≫
      (readHom (hC' := hC') Φ _ _).mapIso n ≪≫
      (Extension.targetHomCompNat (hC' := hC') Φ rfl rfl rfl).app (f, S')
  exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso ea' (α_ _ _ _ ≪≫
      whiskerLeftIso _ i.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso comm eb) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (ea' ≫ (readHom (hC' := hC') Φ _ _).obj f) ib)
      ((readHom (hC' := hC') Φ _ _).obj S' ≫ eb) ≪⊗≫
    whiskerRightIso (whiskerLeftIso ea' i)
      (eb' ≫ (readHom (hC' := hC') Φ _ _).obj S' ≫ eb) ≪⊗≫
    whiskerRightIso ia (R.one M ≫ eb' ≫ (readHom (hC' := hC') Φ _ _).obj S' ≫ eb) ≪≫
    ⊗𝟙⟩

/-- **Adjoint elbows at `Vec_G`.** If a map of targets out of the model reads bimodule categories,
detects identities, the unit has trivial Serre twist and the graphs of changes of group and the
regular module categories have lifts adjoint on both sides, then at every lift of `Vec_G` the cup
is left adjoint to the cap. -/
theorem hasAdjointElbows_of_reading (hC₀ : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (hsurj : ∀ (H : Type) [Group H] [Finite H]
      (T : R.pt (gradedVect k H) ⟶ R.pt (gradedVect k H)), ∃ Z, Nonempty (R.one Z ≅ T))
    (p : ∀ (H : Type) [Group H] [Finite H], LabelBicat hC oneLabel)
    (e : ∀ (H : Type) [Group H] [Finite H],
      (Extension.targetMap hC hC' Φ oneLabel).obj (p H) ⟶ R.pt (gradedVect k H))
    (he : ∀ (H : Type) [Group H] [Finite H], IsInvertible (e H))
    (p₀ : LabelBicat hC oneLabel)
    (e₀ : (Extension.targetMap hC hC' Φ oneLabel).obj p₀ ⟶ R.pt (FinTensorCat.vect k))
    (he₀ : IsInvertible e₀)
    (hunit : ∀ S, IsSerreTwist p₀ S → Nonempty (S ≅ 𝟙 p₀))
    (hgraph : ∀ {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K),
      HasPartnerLift Φ R (e H) (e K) (homGraph f))
    (hright : ∀ (H : Type) [Group H] [Finite H],
      HasPartnerLift Φ R e₀ (e H) (vectRegular (gradedVect k H)))
    (hleft : ∀ (H : Type) [Group H] [Finite H],
      HasPartnerLift Φ R (e H) e₀ (regularVect (gradedVect k H)))
    (G : Type) [Group G] [Finite G]
    (hrefl : ∀ S : p G ⟶ p G, Nonempty ((readHom (hC' := hC') Φ (p G) (p G)).obj S ≅ 𝟙 _) →
      Nonempty (S ≅ 𝟙 (p G)))
    {x : Bridge.levelPoint (labelCells (model C) 1) 0}
    (hx : SSet.π₀.mk x = SSet.π₀.mk (p G).mark) :
    HasAdjointElbows hC x := by
  let hadj : ∀ f : Bridge.levelPoint (labelCells (model C) 1) 1,
      IsAdjointable (labelCells (model C) 1) f := fun f ↦ isAdjointable_model hC₀ hd f
  suffices h : HasAdjointElbows hC (p G).mark from
    fun z _ _ hab hz ↦ h z hab (hz.trans hx)
  have htwist : ∀ a : LabelBicat hC oneLabel, ∃ S, IsSerreTwist a S := fun a ↦ by
    obtain ⟨z, hz⟩ := exists_listTheory_value hC₀ hd.1 a.mark
    exact CobordismLow.Slices.exists_isSerreTwist hC hadj z
      CobordismLow.Slices.sideName_true_ne_false hz
  choose T hT using fun (H : Type) [Group H] [Finite H] ↦ htwist (p H)
  choose e' hi hi' using fun (H : Type) [Group H] [Finite H] ↦ he H
  obtain ⟨e₀', ⟨i₀⟩, ⟨i₀'⟩⟩ := he₀
  obtain ⟨T₀, hT₀⟩ := htwist p₀
  obtain ⟨t₀⟩ := hunit T₀ hT₀
  let c₀ : readingConj Φ R e₀ e₀' T₀ ≅ 𝟙 _ :=
    whiskerLeftIso e₀' (whiskerRightIso ((readHom (hC' := hC') Φ _ _).mapIso t₀ ≪≫
      Extension.targetHomId (hC' := hC') Φ rfl) e₀ ≪≫ λ_ e₀) ≪≫ i₀'
  refine CobordismLow.Slices.hasAdjointElbows_of_isSerreTwist hC hadj fun S hS ↦ hrefl S ?_
  obtain ⟨i⟩ := hi G
  obtain ⟨j⟩ := R.nonempty_iso_id_of_natural hsurj
    (fun H _ _ ↦ readingConj Φ R (e H) (e' H) (T H))
    (fun {H K} _ _ _ _ f ↦ nonempty_readingConj_comm Φ R hadj (hi' H).some (hi K).some
      (hgraph f) (hT H) (hT K))
    (fun H _ _ ↦ by
      obtain ⟨n⟩ := nonempty_readingConj_comm Φ R hadj i₀' (hi H).some (hright H) hT₀ (hT H)
      exact ⟨whiskerRightIso c₀.symm _ ≪≫ n⟩)
    (fun H _ _ ↦ by
      obtain ⟨n⟩ := nonempty_readingConj_comm Φ R hadj (hi' H).some i₀ (hleft H) (hT H) hT₀
      exact ⟨n ≪≫ whiskerLeftIso _ c₀⟩) G
  -- any twist at `p G` is the chosen one
  obtain ⟨s⟩ := hS.natural hadj (hT G) (Bicategory.Adjunction.id _) (Bicategory.Adjunction.id _)
  exact ⟨(readHom (hC' := hC') Φ _ _).mapIso ((ρ_ S).symm ≪≫ s ≪≫ λ_ _) ≪≫
    (ρ_ _).symm ≪≫ whiskerLeftIso _ i ≪≫ (α_ _ _ _).symm ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso i _ ≪⊗≫ whiskerLeftIso (e G) (whiskerRightIso j (e' G)) ≪⊗≫ i.symm⟩

end FusionFieldTheory
