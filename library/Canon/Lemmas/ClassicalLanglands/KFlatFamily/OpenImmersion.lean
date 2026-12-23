import Canon.Lemmas.ClassicalLanglands.Coherent.KFlat.OpenImmersion
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ComplexHomology
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelKernelFunctors
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafExact
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.LocalizationAdjunctionOfAdjoint
import Canon.Lemmas.InfinityCat.LocalizationDescent

/-!
# Derived pullback along affine open immersions

In a family of derived categories of quasi-coherent sheaves, derived pullback along an affine open
immersion has a fully faithful right adjoint, this commutes with derived pullback, and the
pullbacks along a cover detect zero objects.

## Main results

* `AlgebraicGeometry.Scheme.IsFamilyPullback.exists_adjunction_isIso_counit`
* `AlgebraicGeometry.Scheme.IsFamilyPullback.exists_hoObj_iso_baseChange`
* `AlgebraicGeometry.Scheme.IsFamilyPullback.isZero_of_cover`
-/

universe u

open scoped ZeroObject
open CategoryTheory Limits Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

open Modules

variable {S : Scheme.{u}} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)} [InnerFibration q]
  (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)

namespace IsFamilyPullback

variable {X Y : (quasicompactSeparated S).FullSubcategory} {f : Y ⟶ X}
  [IsOpenImmersion f.hom.left] [IsAffineHom f.hom.left]
  {T : derivedQCat (q := q) X ⟶ derivedQCat Y} (hT : IsFamilyPullback q f T.hom)

include h hT in
/-- Derived pullback along an affine open immersion has a fully faithful right adjoint, computed by
the direct image of K-flat complexes. -/
theorem exists_adjunction_kFlatPushforward :
    ∃ (R : derivedQCat (q := q) Y ⟶ derivedQCat X) (a : InfinityCat.Adjunction T R),
      IsIso a.homotopyCategoryAdjunction.counit ∧
        AreNaturallyEquivalent (h.modelLocalization Y ≫ R.hom)
          (nerveMap (kFlatPushforward f.hom.left) ≫ h.modelLocalization X) := by
  let lX : nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ derivedQCat (q := q) X :=
    ObjectProperty.homMk (h.modelLocalization X)
  let lY : nerveQCat (isKFlatQuasicoherent Y.obj.left).FullSubcategory ⟶ derivedQCat (q := q) Y :=
    ObjectProperty.homMk (h.modelLocalization Y)
  have hX := h.isLocalizationAt_modelLocalization X
  have hY := h.isLocalizationAt_modelLocalization Y
  have := isIso_kFlatPullbackPushforwardAdjunction_counit f.hom.left
  obtain ⟨L₀, R, hL, hR, a, ha⟩ := exists_adjunction_fullyFaithful_of_adjoint
    (i := lX) (j := lY) hX hY (kFlatPullbackPushforwardAdjunction f.hom.left)
    (fun _ _ φ hφ => hY.1 _ (kFlatQuasiIso_map_kFlatPullback f.hom.left φ hφ))
    (fun _ _ φ hφ => hX.1 _ (kFlatQuasiIso_map_kFlatPushforward f.hom.left φ hφ))
    fun K => (inferInstance : QuasiIso ((isKFlatQuasicoherent Y.obj.left).ι.map
      ((kFlatPullbackPushforwardAdjunction f.hom.left).counit.app K)))
  have := (derivedQCat (q := q) X).property
  have := (derivedQCat (q := q) Y).property
  have := (nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory).property
  have e : AreNaturallyEquivalent L₀.hom T.hom :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hX inferInstance
      (natEquiv_of_areNaturallyEquivalent
        (hL.trans (hT.areNaturallyEquivalent_modelLocalization h).symm)))
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent e
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory L₀ R).1 ⟨a⟩
  obtain ⟨a'⟩ := (Adjunction.nonempty_iff_bicategory T R).2 (b.nonempty_of_isoLeft i)
  refine ⟨R, a', ?_, hR⟩
  let ff := a.homotopyCategoryAdjunction.fullyFaithfulROfIsIsoCounit
  have := ff.full
  have := ff.faithful
  exact a'.homotopyCategoryAdjunction.counit_isIso_of_R_fully_faithful

include h hT in
/-- **Derived pullback along an affine open immersion has a fully faithful right adjoint.** -/
theorem exists_adjunction_isIso_counit :
    ∃ (R : derivedQCat (q := q) Y ⟶ derivedQCat X) (a : InfinityCat.Adjunction T R),
      IsIso a.homotopyCategoryAdjunction.counit :=
  let ⟨R, a, ha, _⟩ := exists_adjunction_kFlatPushforward h hT
  ⟨R, a, ha⟩

include h hT in
/-- Any right adjoint of derived pullback along an affine open immersion is the direct image on
K-flat complexes. -/
theorem areNaturallyEquivalent_kFlatPushforward {R : derivedQCat (q := q) Y ⟶ derivedQCat X}
    (a : InfinityCat.Adjunction T R) :
    AreNaturallyEquivalent (h.modelLocalization Y ≫ R.hom)
      (nerveMap (kFlatPushforward f.hom.left) ≫ h.modelLocalization X) := by
  obtain ⟨R₀, a₀, -, hR₀⟩ := exists_adjunction_kFlatPushforward h hT
  have := (derivedQCat (q := q) X).property
  have := (derivedQCat (q := q) Y).property
  exact ((a.areNaturallyEquivalent_right a₀
    (areNaturallyEquivalent_refl _)).comp_left _).trans hR₀

include h hT in
/-- The counit of every right adjoint of derived pullback along an affine open immersion is
invertible. -/
theorem isIso_counit {R : derivedQCat (q := q) Y ⟶ derivedQCat X}
    (a : InfinityCat.Adjunction T R) : IsIso a.homotopyCategoryAdjunction.counit := by
  obtain ⟨R₀, a₀, ha₀, -⟩ := exists_adjunction_kFlatPushforward h hT
  have := (derivedQCat (q := q) X).property
  have := (derivedQCat (q := q) Y).property
  obtain ⟨i⟩ :=
    (a.areNaturallyEquivalent_right a₀ (areNaturallyEquivalent_refl _)).nonempty_iso_hoFunctor
  let ff := a₀.homotopyCategoryAdjunction.fullyFaithfulROfIsIsoCounit
  have := ff.full
  have := ff.faithful
  have : (HoCat.functor R).Full := Functor.Full.of_iso (F := HoCat.functor R₀) i.symm
  have : (HoCat.functor R).Faithful := Functor.Faithful.of_iso (F := HoCat.functor R₀) i.symm
  exact a.homotopyCategoryAdjunction.counit_isIso_of_R_fully_faithful

end IsFamilyPullback

/-- Naturally equivalent functors have isomorphic values. -/
theorem nonempty_hoObj_iso_app {C D : SSet.{u + 1}} [Quasicategory C] [Quasicategory D]
    {F G : C ⟶ D} (e : AreNaturallyEquivalent F G) (x : C _⦋0⦌) :
    Nonempty (hoObj (F.app _ x) ≅ hoObj (G.app _ x)) :=
  let ⟨i⟩ := e.nonempty_iso_hoFunctor
  ⟨i.app (hoObj x)⟩

/-- A functor sends isomorphic objects to isomorphic values. -/
theorem nonempty_hoObj_iso_map {C D : SSet.{u + 1}} (F : C ⟶ D) {x y : C _⦋0⦌}
    (e : hoObj x ≅ hoObj y) : Nonempty (hoObj (F.app _ x) ≅ hoObj (F.app _ y)) :=
  ⟨(Truncated.mapHomotopyCategory ((truncation 2).map F)).mapIso e⟩

omit [InnerFibration q] in
include h in
/-- Every object of a fibre is a K-flat complex up to isomorphism. -/
theorem IsDerivedQCohFamily.exists_hoObj_iso {X : (quasicompactSeparated S).FullSubcategory}
    (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌) :
    ∃ K, Nonempty (hoObj x ≅ hoObj ((h.modelLocalization X).app _ (nerveEquiv.symm K))) := by
  have := h.quasicategory_derivedQCoh X
  obtain ⟨a, ⟨i⟩⟩ :=
    exists_vertexIso_of_isLocalizationAt (h.isLocalizationAt_modelLocalization X) x
  obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective a
  exact ⟨K, ⟨i.symm⟩⟩

include h in
/-- **Base change**: derived pullback of an object in the image of the right adjoint along an affine
open immersion lies in the image of that along its base change. -/
theorem IsFamilyPullback.exists_hoObj_iso_baseChange
    {X Y X' Y' : (quasicompactSeparated S).FullSubcategory} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} [IsOpenImmersion f.hom.left] [IsAffineHom f.hom.left]
    [IsOpenImmersion f'.hom.left] [IsAffineHom f'.hom.left]
    (H : IsPullback f'.hom.left g'.hom.left g.hom.left f.hom.left)
    {Tf : derivedQCat (q := q) X ⟶ derivedQCat Y} (hTf : IsFamilyPullback q f Tf.hom)
    {Tg : derivedQCat (q := q) X ⟶ derivedQCat X'} (hTg : IsFamilyPullback q g Tg.hom)
    {Tf' : derivedQCat (q := q) X' ⟶ derivedQCat Y'} (hTf' : IsFamilyPullback q f' Tf'.hom)
    {R : derivedQCat (q := q) Y ⟶ derivedQCat X} (a : InfinityCat.Adjunction Tf R)
    {R' : derivedQCat (q := q) Y' ⟶ derivedQCat X'} (a' : InfinityCat.Adjunction Tf' R')
    (M : (familyValue q Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ N, Nonempty (hoObj (Tg.hom.app _ (R.hom.app _ M)) ≅ hoObj (R'.hom.app _ N)) := by
  have hR := hTf.areNaturallyEquivalent_kFlatPushforward h a
  have hR' := hTf'.areNaturallyEquivalent_kFlatPushforward h a'
  let r := kFlatPushforward f.hom.left
  let e : r ⋙ kFlatPullback g.hom.left ≅
      kFlatPullback g'.hom.left ⋙ kFlatPushforward f'.hom.left :=
    kFlatBaseChangeIso f.hom.left H
  have := fun Z => h.quasicategory_derivedQCoh Z
  obtain ⟨K, ⟨i⟩⟩ := h.exists_hoObj_iso M
  obtain ⟨a⟩ := nonempty_hoObj_iso_map (R.hom ≫ Tg.hom) i
  obtain ⟨b⟩ := nonempty_hoObj_iso_app hR (nerveEquiv.symm K)
  obtain ⟨b'⟩ := nonempty_hoObj_iso_map Tg.hom b
  obtain ⟨c⟩ := nonempty_hoObj_iso_app (hTg.areNaturallyEquivalent_modelLocalization h)
    (nerveEquiv.symm (r.obj K))
  obtain ⟨d⟩ := nonempty_hoObj_iso_map (h.modelLocalization X')
    (nerveToHo.mapIso (e.app K))
  obtain ⟨c'⟩ := nonempty_hoObj_iso_app hR'
    (nerveEquiv.symm ((kFlatPullback g'.hom.left).obj K))
  have hv : ∀ {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] (G : A ⥤ B) (K : A),
      (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm K) = nerveEquiv.symm (G.obj K) :=
    fun G K => nerveEquiv.injective rfl
  simp only [NatTrans.comp_app_apply, hv] at a b' c c'
  exact ⟨_, ⟨a ≪≫ b' ≪≫ c ≪≫ d ≪≫ c'.symm⟩⟩

section Detection

/-- An equivalence of categories sends zero objects to zero objects. -/
theorem isZero_obj_of_isEquivalence {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.IsEquivalence] {Z : C} (hZ : IsZero Z) : IsZero (F.obj Z) :=
  let hi := hZ.isInitial.isInitialObj F Z
  let ht := hZ.isTerminal.isTerminalObj F Z
  ⟨fun _ => ⟨⟨⟨hi.to _⟩, fun _ => hi.hom_ext _ _⟩⟩,
    fun _ => ⟨⟨⟨ht.from _⟩, fun _ => ht.hom_ext _ _⟩⟩⟩

/-- The inverse image along an open immersion is exact. -/
theorem preservesHomology_pullback_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : (Modules.pullback j).PreservesHomology := by
  have : PreservesFiniteLimits (Modules.restrictFunctor j) := inferInstance
  have := preservesFiniteLimits_of_natIso (Modules.restrictFunctorIsoPullback j)
  have : (Modules.pullback j).IsLeftAdjoint := (pullbackPushforwardAdjunction j).isLeftAdjoint
  infer_instance

/-- A module is zero when its inverse images along a jointly surjective family of open immersions
are. -/
theorem isZero_of_pullback {X : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}}
    (j : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ Set.range (j i)) (M : X.Modules)
    (hM : ∀ i, IsZero ((Modules.pullback (j i)).obj M)) : IsZero M := by
  refine isZero_of_restrict M (fun i => (j i).opensRange) hj fun i => ?_
  let e₁ := (Modules.pullbackComp (j i).isoOpensRange.inv (j i)).app M
  let e₂ := (Modules.pullbackCongr (Scheme.Hom.isoOpensRange_inv_comp (j i))).app M
  let e₃ := (Modules.restrictFunctorIsoPullback (j i).opensRange.ι).app M
  exact IsZero.of_iso ((Modules.pullback (j i).isoOpensRange.inv).map_isZero (hM i))
    (e₃ ≪≫ e₂.symm ≪≫ e₁.symm)

variable [S.IsSeparated] [CompactSpace S]

omit [InnerFibration q] in
include h in
/-- A K-flat complex gives a zero object exactly when it is acyclic. -/
theorem IsDerivedQCohFamily.isZero_hoObj_iff {X : (quasicompactSeparated S).FullSubcategory}
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    IsZero (hoObj ((h.modelLocalization X).app _ (nerveEquiv.symm K))) ↔
      ∀ n : ℤ, IsZero (K.obj.homology n) := by
  have := h.quasicategory_derivedQCoh X
  have := X.property.1
  have := X.property.2
  have : X.obj.left.IsSeparated := isSeparated_left X.obj
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  let : HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let W := kFlatQuasiIso X.obj.left
  let G := nerveToHo ⋙ Truncated.mapHomotopyCategory
    ((truncation 2).map (h.modelLocalization X))
  have : G.IsLocalization W :=
    isLocalization_nerveToHo_comp (h.isLocalizationAt_modelLocalization X)
  have : (kFlatToDerived X.obj.left).IsLocalization W := isLocalization_kFlatToDerived
  let F := Localization.uniq G (kFlatToDerived X.obj.left) W
  let i : F.functor.obj (G.obj K) ≅ (kFlatToDerived X.obj.left).obj K :=
    (Localization.compUniqFunctor G (kFlatToDerived X.obj.left) W).app K
  let A := Scheme.liftQuasicoherent K.obj K.property.1
  have hA : ∀ n : ℤ, IsZero (A.homology n) ↔ IsZero (K.obj.homology n) := fun n =>
    ⟨fun hz => ((qcProp X.obj.left).ι.map_isZero hz).of_iso
      (homologyLiftIso K.obj K.property.1 n).symm,
    fun hz => by
      rw [IsZero.iff_id_eq_zero]
      exact ObjectProperty.hom_ext _
        ((hz.of_iso (homologyLiftIso K.obj K.property.1 n)).eq_of_src _ _)⟩
  constructor
  · intro hz n
    refine (hA n).1 (IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors _ n).app A).symm)
    exact (DerivedCategory.homologyFunctor _ n).map_isZero
      (IsZero.of_iso (isZero_obj_of_isEquivalence F.functor hz) i.symm)
  · intro hz
    have h₀ : QuasiIso (0 : A ⟶ 0) := by
      refine ⟨fun n => ?_⟩
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact isIso_of_isTerminal
        (((hA n).2 (hz n)).isTerminal)
        (((HomologicalComplex.homologyFunctor _ _ n).map_isZero (isZero_zero _)).isTerminal) _
    have hQ : IsIso (DerivedCategory.Q.map (0 : A ⟶ 0)) :=
      Localization.inverts DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (.up ℤ)) _ h₀
    have hz' : IsZero ((kFlatToDerived X.obj.left).obj K) :=
      (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso
        (asIso (DerivedCategory.Q.map (0 : A ⟶ 0)))
    exact IsZero.of_iso (isZero_obj_of_isEquivalence F.inverse (IsZero.of_iso hz' i))
      (F.unitIso.app (G.obj K))

omit [InnerFibration q] in
include h in
/-- **Derived pullbacks along a cover by open immersions detect zero objects.** -/
theorem IsFamilyPullback.isZero_of_cover {ι : Type*}
    {X : (quasicompactSeparated S).FullSubcategory}
    {U : ι → (quasicompactSeparated S).FullSubcategory} (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i).hom.left]
    (hf : ∀ x : X.obj.left, ∃ i, x ∈ Set.range (f i).hom.left)
    {T : ∀ i, (familyValue q X : SSet.{u + 1}) ⟶ familyValue q (U i)}
    (hT : ∀ i, IsFamilyPullback q (f i) (T i)) (x : (familyValue q X : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ i, IsZero (hoObj ((T i).app _ x))) : IsZero (hoObj x) := by
  have := fun Z => h.quasicategory_derivedQCoh Z
  obtain ⟨K, ⟨e⟩⟩ := h.exists_hoObj_iso x
  refine IsZero.of_iso ((h.isZero_hoObj_iff K).2 fun n => ?_) e
  refine isZero_of_pullback (fun i => (f i).hom.left) hf _ fun i => ?_
  obtain ⟨a⟩ := nonempty_hoObj_iso_map (T i) e
  obtain ⟨b⟩ := nonempty_hoObj_iso_app ((hT i).areNaturallyEquivalent_modelLocalization h)
    (nerveEquiv.symm K)
  have := preservesHomology_pullback_of_isOpenImmersion (f i).hom.left
  let K' := (kFlatPullback (f i).hom.left).obj K
  have hz : IsZero (hoObj ((h.modelLocalization (U i)).app _ (nerveEquiv.symm K'))) := by
    have hv : (nerveMap (kFlatPullback (f i).hom.left)).app (op ⦋0⦌) (nerveEquiv.symm K) =
        nerveEquiv.symm K' := nerveEquiv.injective rfl
    simp only [NatTrans.comp_app_apply, hv] at b
    exact (hx i).of_iso (a ≪≫ b).symm
  exact ((h.isZero_hoObj_iff K').1 hz n).of_iso
    ((K.obj.sc n).mapHomologyIso (Modules.pullback (f i).hom.left)).symm

end Detection

end AlgebraicGeometry.Scheme
