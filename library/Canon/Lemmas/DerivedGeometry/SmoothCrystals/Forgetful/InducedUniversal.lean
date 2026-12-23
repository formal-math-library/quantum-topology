import Canon.Lemmas.CategoryTheory.Localization.UniversalMorphism
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.KFlatModel
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionExact
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.ScalarPullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationDescent

/-!
# Induced D-modules give universal morphisms to pullback along the map to the de Rham prestack

Let compatible localisations identify complexes of quasi-coherent D-modules and of quasi-coherent
sheaves on a smooth scheme with D-modules and quasi-coherent sheaves on a prestack, so that pullback
along `q` forgets the action.  Then on homotopy categories pullback is forgetting the action of all
complexes, and a map of complexes `K₀ ⟶ forget K` whose adjunct out of the induced complex is a
quasi-isomorphism is universal among the maps to pulled back D-modules.  So the left adjoint of
pullback is induction.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Section 5.

## Main results

* `DerivedGeometry.quasiIso_map_induceQuasicoherent`: induction keeps quasi-isomorphisms.
* `DerivedGeometry.IsForgetfulSquare.nonempty_iso_forget`: the square on all complexes.
* `DerivedGeometry.IsCompatibleLocalization.bijective_comp_map_of_quasiIso_adjunct`: universality.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The nerve of a composite of functors is the composite of their nerves, before a further map. -/
theorem nerveMap_functor_comp_assoc {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] (F : A ⥤ B) (G : B ⥤ C) {Z : SSet.{u + 1}} (h : nerve C ⟶ Z) :
    nerveMap (F ⋙ G) ≫ h = nerveMap F ≫ nerveMap G ≫ h :=
  rfl

/-- Naturally equivalent composites of nerves of functors with maps to quasicategories give
isomorphic functors to homotopy categories. -/
theorem nonempty_iso_nerveToHo_of_areNaturallyEquivalent {A B C : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] [Category.{u} C] {D E : SSet.{u + 1}} [Quasicategory D] [Quasicategory E]
    (F : A ⥤ B) (G : A ⥤ C) {L : nerve B ⟶ D} {f : D ⟶ E} {L' : nerve C ⟶ E}
    (h : AreNaturallyEquivalent (nerveMap F ≫ L ≫ f) (nerveMap G ≫ L')) :
    Nonempty (F ⋙ (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) ⋙
        mapHomotopyCategory ((truncation 2).map f) ≅
      G ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L')) := by
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp] at η
  exact ⟨Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap F).symm)
        (mapHomotopyCategory ((truncation 2).map L) ⋙ mapHomotopyCategory ((truncation 2).map f)) ≪≫
      Functor.isoWhiskerLeft nerveToHo η ≪≫
      Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap G))
        (mapHomotopyCategory ((truncation 2).map L'))⟩

end InfinityCat

namespace DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Prestack SmoothCrystals ClassicalLanglands

variable {k : Type u} [Field k]

/-- Forgetting the action of a complex of quasi-coherent D-modules is forgetting that of the
complex of sheaves of D-modules. -/
def forgetQuasicoherentComplexIso (X : Over (Spec (CommRingCat.of k))) :
    (forgetQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (Scheme.Modules.qcProp X.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      qcInclusion X ⋙ forgetActionComplex X :=
  NatIso.ofComponents fun _ => HomologicalComplex.Hom.isoOfComponents fun _ => Iso.refl _

/-- Forgetting the action of a K-flat complex, on complexes of quasi-coherent modules. -/
def fromKFlatForgetIso {X : Over (Spec (CommRingCat.of k))}
    {i₀ : (Scheme.isKFlatQuasicoherent X.left).FullSubcategory ⥤
      CochainComplex (Scheme.Modules.qcProp X.left).FullSubcategory ℤ}
    (φ₀ : i₀ ⋙ (Scheme.Modules.qcProp X.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (Scheme.isKFlatQuasicoherent X.left).ι) :
    fromKFlat X ⋙ (forgetQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      underlyingKFlat X ⋙ i₀ :=
  Functor.fullyFaithfulCancelRight
    ((Scheme.Modules.qcProp X.left).ι.mapHomologicalComplex (ComplexShape.up ℤ))
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (fromKFlat X) (forgetQuasicoherentComplexIso X) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (fromKFlatIso X) (forgetActionComplex X) ≪≫
      (Functor.isoWhiskerLeft (underlyingKFlat X) φ₀).symm)

/-- A quasi-isomorphism of complexes of quasi-coherent D-modules is one of complexes of sheaves of
D-modules. -/
theorem qcQuasiIso_eq_quasiIso [CharZero k] (X : Over (Spec (CommRingCat.of k))) :
    qcQuasiIso X = HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ) := by
  have : (isQuasicoherentDModule X).ι.PreservesHomology :=
    { preservesKernels := fun {_ _} _ => (isQuasicoherentDModule X).preservesKernels_ι _
      preservesCokernels := fun {_ _} _ => (isQuasicoherentDModule X).preservesCokernels_ι _ }
  ext K L f
  exact (HomologicalComplex.mem_quasiIso_iff _).trans
    ((HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
      (isQuasicoherentDModule X).ι).trans (HomologicalComplex.mem_quasiIso_iff _).symm)

variable [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} [Smooth X.obj.hom] {Y : Prestack k}

/-- Induction of complexes of quasi-coherent modules keeps quasi-isomorphisms. -/
theorem quasiIso_map_induceQuasicoherent (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom]
    {K L : CochainComplex (Scheme.Modules.qcProp Z.left).FullSubcategory ℤ} (f : K ⟶ L)
    [QuasiIso f] :
    QuasiIso (((induceQuasicoherent Z).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
  inferInstance

variable {Λ : (dModuleOver X).toSSet ⟶ DModTensor Y} {Λ₀ : kFlatFibre X ⟶ QCohTensor Y}
  {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod Y}
  {L₀ : nerve (CochainComplex (Scheme.Modules.qcProp X.obj.left).FullSubcategory ℤ) ⟶ QCoh Y}
  {q : Y ⟶ deRham Y}

omit [Smooth X.obj.hom] in
/-- A compatible localisation of complexes of D-modules is a localisation of categories on
homotopy categories. -/
theorem IsCompatibleLocalization.isLocalization_ho (hL : IsCompatibleLocalization Λ L) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)).IsLocalization (qcQuasiIso X.obj) := by
  have : Quasicategory (DMod Y : SSet.{u + 1}) := quasicategory_qcoh (deRham Y)
  exact isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization hL.1)

variable [X.obj.left.IsSeparated] [CompactSpace X.obj.left]

omit [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Smooth X.obj.hom] [CharZero k] in
/-- Forgetting the action of a tuple of one complex gives the tuple of its underlying complex. -/
theorem single_comp_forget :
    DModuleTuple.single X ⋙ DModuleTuple.forget =
      underlyingKFlat X.obj ⋙ Scheme.KFlatTuple.single X :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

omit [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Smooth X.obj.hom] in
/-- On K-flat complexes pullback forgets the action, among the sheaves. -/
theorem IsForgetfulSquare.areNaturallyEquivalent_single (hq : IsForgetfulSquare q Λ Λ₀)
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    (hs : s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι = nerveMap (DModuleTuple.single X))
    {i : (isKFlatDModuleComplex X.obj).FullSubcategory ⥤ CochainComplex (DModule X.obj) ℤ}
    (hnat : AreNaturallyEquivalentOver (qcohProj (deRham Y)) (nerveMap i ≫ L ≫ (DMod Y).ι)
      (s ≫ Λ))
    {s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs₀ : s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X))
    {i₀ : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      CochainComplex (Scheme.Modules.qcProp X.obj.left).FullSubcategory ℤ}
    (h₀ : AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap i₀ ≫ L₀ ≫ (QCoh Y).ι) (s₀ ≫ Λ₀)) :
    AreNaturallyEquivalent (nerveMap i ≫ L ≫ underlyingPullback q)
      (nerveMap (underlyingKFlat X.obj ⋙ i₀) ≫ L₀) := by
  obtain ⟨v, hv, hvn⟩ := hq
  have := quasicategory_dgAlgebra k
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hpD := (isSymmetricMonoidal_qcohProj hM (deRham Y)).isCoCartesianFibration
  have hpY := (isSymmetricMonoidal_qcohProj hM Y).isCoCartesianFibration
  have := hpD.1
  have := hpY.1
  have hvs : s ≫ v = nerveMap (underlyingKFlat X.obj) ≫ s₀ := by
    refine (cancel_mono (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι).1 ?_
    rw [Category.assoc, hv, reassoc_of% hs, Category.assoc, hs₀]
    have e₁ := nerveMap_functor_comp_assoc (DModuleTuple.single X) DModuleTuple.forget (𝟙 _)
    have e₂ := nerveMap_functor_comp_assoc (underlyingKFlat X.obj)
      (Scheme.KFlatTuple.single X) (𝟙 _)
    simp only [Category.comp_id] at e₁ e₂
    rw [← e₁, ← e₂, single_comp_forget]
  have hL₀s : (nerveMap (underlyingKFlat X.obj ⋙ i₀) ≫ L₀ ≫ (QCoh Y).ι) ≫ qcohProj Y =
      SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc, Category.assoc, InfinityCat.fibre_ι_comp, comp_const, comp_const]
  have hus : (nerveMap i ≫ L ≫ underlyingPullback q ≫ (QCoh Y).ι) ≫ qcohProj Y =
      SSet.const (NFin.pt.{u + 1} 1) := by
    simp only [Category.assoc, InfinityCat.fibre_ι_comp, comp_const]
  have hover : AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap i ≫ L ≫ underlyingPullback q ≫ (QCoh Y).ι)
      (nerveMap (underlyingKFlat X.obj ⋙ i₀) ≫ L₀ ≫ (QCoh Y).ι) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right
      (pullback q) (pullback_proj q) hnat
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left s hvn
    have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (underlyingKFlat X.obj)) h₀
    have h₁' : AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap i ≫ L ≫ underlyingPullback q ≫ (QCoh Y).ι) (s ≫ Λ ≫ pullback q) := by
      simpa only [Category.assoc, underlyingPullback, Subcomplex.lift_ι] using h₁
    have h₂' : AreNaturallyEquivalentOver (qcohProj Y) (s ≫ Λ ≫ pullback q)
        (nerveMap (underlyingKFlat X.obj) ≫ s₀ ≫ Λ₀) := by
      simpa only [reassoc_of% hvs] using h₂
    rw [nerveMap_functor_comp_assoc]
    exact CatTransfer.areNaturallyEquivalentOver_trans hpY h₁'
      (CatTransfer.areNaturallyEquivalentOver_trans hpY h₂'
        (CatTransfer.areNaturallyEquivalentOver_symm hpY h₃))
  have h := hover.lift_fibre hus hL₀s
  have e₁ : Subcomplex.lift _ (range_le_fibre _ _ _ hus) =
      nerveMap i ≫ L ≫ underlyingPullback q :=
    (cancel_mono (QCoh Y).ι).1 ((Subcomplex.lift_ι _ _).trans (by simp only [Category.assoc]))
  have e₂ : Subcomplex.lift _ (range_le_fibre _ _ _ hL₀s) =
      nerveMap (underlyingKFlat X.obj ⋙ i₀) ≫ L₀ :=
    (cancel_mono (QCoh Y).ι).1 ((Subcomplex.lift_ι _ _).trans (by simp only [Category.assoc]))
  exact e₁ ▸ e₂ ▸ h

/-- **Pullback forgets the action of all complexes**, on homotopy categories. -/
theorem IsForgetfulSquare.nonempty_iso_forget (hq : IsForgetfulSquare q Λ Λ₀)
    (hL : IsCompatibleLocalization Λ L)
    (hL₀ : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))) L₀)
    {s₀ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs₀ : s₀ ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X))
    {i₀ : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      CochainComplex (Scheme.Modules.qcProp X.obj.left).FullSubcategory ℤ}
    (φ₀ : i₀ ⋙ (Scheme.Modules.qcProp X.obj.left).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (Scheme.isKFlatQuasicoherent X.obj.left).ι)
    (h₀ : AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap i₀ ≫ L₀ ≫ (QCoh Y).ι) (s₀ ≫ Λ₀)) :
    Nonempty ((forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀) ≅
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) ⋙
        mapHomotopyCategory ((truncation 2).map (underlyingPullback q))) := by
  have := hL.isLocalization_ho
  obtain ⟨-, s, i, ⟨φ⟩, hs, hnat⟩ := hL
  have : Quasicategory (DMod Y : SSet.{u + 1}) := quasicategory_qcoh (deRham Y)
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
  obtain ⟨e₁⟩ := nonempty_iso_nerveToHo_of_areNaturallyEquivalent i (underlyingKFlat X.obj ⋙ i₀)
    (hq.areNaturallyEquivalent_single hs hnat hs₀ h₀)
  let H := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
  let H₀ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀)
  let U := mapHomotopyCategory ((truncation 2).map (underlyingPullback q))
  let fc := (forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ)
  let a : i ≅ fromKFlat X.obj :=
    Functor.fullyFaithfulCancelRight (qcInclusion X.obj) (φ ≪≫ (fromKFlatIso X.obj).symm)
  have e : fromKFlat X.obj ⋙ fc ⋙ H₀ ≅ fromKFlat X.obj ⋙ H ⋙ U :=
    Functor.isoWhiskerRight (fromKFlatForgetIso φ₀) H₀ ≪≫ e₁.symm ≪≫
      Functor.isoWhiskerRight a (H ⋙ U)
  obtain ⟨R, S, r, t, -, hr, ht⟩ := exists_kFlatResolution_zigzag (X := X.obj)
  have : H₀.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hL₀
  have hF : (qcQuasiIso X.obj).IsInvertedBy (fc ⋙ H₀) := fun K K' f hf => by
    have : QuasiIso f := by
      rw [← HomologicalComplex.mem_quasiIso_iff, ← qcQuasiIso_eq_quasiIso]
      exact hf
    exact Localization.inverts H₀ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (fc.map f)
      ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)
  have hG : (qcQuasiIso X.obj).IsInvertedBy (H ⋙ U) := fun K K' f hf => by
    have := Localization.inverts H (qcQuasiIso X.obj) f hf
    change IsIso (U.map (H.map f))
    infer_instance
  exact Localization.nonempty_iso_of_resolution hF hG r t hr ht e

omit [X.obj.left.IsSeparated] [CompactSpace X.obj.left] in
/-- **Induced complexes give universal morphisms to pullback.**  If the adjunct of `φ` out of the
induced complex is a quasi-isomorphism, `φ` followed by the forgetful square induces bijections of
maps of D-modules out of `K` with maps to pulled back D-modules. -/
theorem IsCompatibleLocalization.bijective_comp_map_of_quasiIso_adjunct
    (hL : IsCompatibleLocalization Λ L)
    (hL₀ : IsLocalizationAt
      (nerveEdges (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))) L₀)
    (θ : (forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀) ≅
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) ⋙
        mapHomotopyCategory ((truncation 2).map (underlyingPullback q)))
    {K₀ : CochainComplex (Scheme.Modules.qcProp X.obj.left).FullSubcategory ℤ}
    {K : CochainComplex (DModule X.obj) ℤ}
    (φ : K₀ ⟶ ((forgetQuasicoherent X.obj).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hφ : QuasiIso (((induceQuasicoherentAdjunction X.obj).mapComplexes.homEquiv K₀ K).symm φ))
    (z : ((truncation 2).obj (DMod Y : SSet.{u + 1})).HomotopyCategory) :
    Function.Bijective
      fun m : (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)).obj K ⟶ z =>
        (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀)).map φ ≫ θ.hom.app K ≫
          (mapHomotopyCategory ((truncation 2).map (underlyingPullback q))).map m := by
  have := hL.isLocalization_ho
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
  let H₀ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L₀)
  have : H₀.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hL₀
  have hinv : ∀ {K K' : CochainComplex (DModule X.obj) ℤ} (f : K ⟶ K') [QuasiIso f],
      IsIso ((nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)).map f) := fun f _ =>
    Localization.inverts _ (qcQuasiIso X.obj) f
      (by rw [qcQuasiIso_eq_quasiIso]; exact (HomologicalComplex.mem_quasiIso_iff _).2 ‹_›)
  refine Adjunction.bijective_comp_map_of_isIso_adjunct
    (induceQuasicoherentAdjunction X.obj).mapComplexes _ (qcQuasiIso X.obj) H₀
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (fun A B f hf => ?_) _ θ φ (hinv _) z
  have : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff _).1 hf
  have := quasiIso_map_induceQuasicoherent X.obj f
  exact hinv _

end DerivedGeometry

end
