import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory
import Canon.Models.GradedHomotopySetting

open CategoryTheory

universe w v v' u u'

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)

theorem gradedSphere_zero : S.gradedSphere 0 = S.sphere := rfl

theorem gradedSphere_two : S.gradedSphere 2 = S.free 0 2 := rfl

theorem gradedSphere_neg_two : S.gradedSphere (-2) = S.free 2 0 := rfl

theorem gradedFundamentalClass_zero : S.gradedFundamentalClass 0 = S.sphereFundamentalClass := rfl

theorem gradedFundamentalClass_two : S.gradedFundamentalClass 2 = S.fundamentalClass 0 2 := rfl

theorem gradedNaiveFundamentalClass_neg_two :
    S.gradedNaiveFundamentalClass (-2) = S.naiveFundamentalClass 2 0 := rfl

variable {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

theorem evalFundamentalClass_id (n : ℤ) :
    S.evalFundamentalClass L n (𝟙 (L.obj (S.gradedSphere n))) = S.gradedFundamentalClass n := by
  simp only [evalFundamentalClass]
  exact (congrArg (ConcreteCategory.hom ((Localization.Lifting.iso L S.stableEquivalence
      (S.trueHomotopy n) (S.trueHomotopyLift L n)).hom.app (S.gradedSphere n)))
    (ConcreteCategory.congr_hom ((S.trueHomotopyLift L n).map_id (L.obj (S.gradedSphere n)))
      ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy n)
        (S.trueHomotopyLift L n)).inv.app (S.gradedSphere n) (S.gradedFundamentalClass n)))).trans
    (ConcreteCategory.congr_hom (Iso.inv_hom_id_app (Localization.Lifting.iso L
      S.stableEquivalence (S.trueHomotopy n) (S.trueHomotopyLift L n)) (S.gradedSphere n))
      (S.gradedFundamentalClass n))

end SymmetricSpectrum.HomotopySetting

namespace SymmetricSpectrum.HomotopySetting

theorem isZero_punit : Limits.IsZero (AddCommGrpCat.of PUnit) :=
  AddCommGrpCat.isZero_of_subsingleton _

abbrev BgCat : Type := SingleObj (Multiplicative (ZMod 2))

noncomputable def bgSetting : HomotopySetting.{0} BgCat where
  naive _ := (Functor.const _).obj (AddCommGrpCat.of PUnit)
  stableEquivalence := ⊤
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty BgCat).HasTwoOutOfThreeProperty
  stableEquivalence_of_isIso_naive _ _ := trivial
  Q := 𝟭 _
  η := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η _ := trivial
  stableEquivalence_Q _ _ := trivial
  isIso_naive _ _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit)))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ _ := trivial
  stableEquivalence_loop _ _ := trivial
  stableEquivalence_unit _ := trivial
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := AddCommGrpCat.ext fun _ => rfl
  free _ _ := SingleObj.star _
  freeClass _ _ _ _ := 0
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ _ _ _ := ⟨𝟙 _, rfl⟩
  sphere := SingleObj.star _
  sphereIso := Iso.refl _
  fiber := Arrow.leftFunc
  fiberIncl :=
    { app := fun f => inv f.hom
      naturality := fun f g φ => by
        rw [IsIso.eq_inv_comp, ← Category.assoc]
        exact (IsIso.comp_inv_eq _).2 φ.w.symm }
  fiberProj := 𝟙 _
  exact_naive_fiber _ _ _ _ :=
    ComposableArrows.exact_of_δ₀
      (ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
        (ShortComplex.exact_of_isZero_X₂ _ isZero_punit))
      (ComposableArrows.exact_of_δ₀
        (ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
          (ShortComplex.exact_of_isZero_X₂ _ isZero_punit))
        (ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
          (ShortComplex.exact_of_isZero_X₂ _ isZero_punit)))
  stableEquivalence_fiber_map _ _ _ := trivial
  isOmegaSpectrum_fiber _ _ := trivial
  cone := Arrow.rightFunc
  coneIncl := 𝟙 _
  coneProj :=
    { app := fun f => inv f.hom
      naturality := fun f g φ => by
        rw [IsIso.eq_inv_comp, ← Category.assoc]
        exact (IsIso.comp_inv_eq _).2 φ.w.symm }
  exact_naive_cone _ _ _ _ :=
    ComposableArrows.exact_of_δ₀
      (ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
        (ShortComplex.exact_of_isZero_X₂ _ isZero_punit))
      (ComposableArrows.exact_of_δ₀
        (ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
          (ShortComplex.exact_of_isZero_X₂ _ isZero_punit))
        (ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext fun _ => rfl)
          (ShortComplex.exact_of_isZero_X₂ _ isZero_punit)))
  stableEquivalence_cone_map _ _ _ := trivial
  fiberToLoopCone :=
    { app := fun f => f.hom
      naturality := fun _ _ φ => φ.w }
  stableEquivalence_fiberToLoopCone _ := trivial
  map_fiberIncl_comp_fiberToLoopCone _ _ := AddCommGrpCat.ext fun _ => rfl
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := AddCommGrpCat.ext fun _ => rfl

local instance bgLocalization : (𝟭 BgCat).IsLocalization bgSetting.stableEquivalence :=
  Functor.IsLocalization.for_id _ fun _ _ f _ => (inferInstance : IsIso f)

theorem Q_map_surjective_of_le_isomorphisms {C : Type*} [Category C] (W : MorphismProperty C)
    (hW : W ≤ MorphismProperty.isomorphisms C) {A X : C} :
    Function.Surjective (fun f : A ⟶ X => W.Q.map f) := fun φ => by
  have := Functor.IsLocalization.for_id W hW
  let E := Localization.uniq W.Q (𝟭 C) W
  let e := Localization.compUniqFunctor W.Q (𝟭 C) W
  refine ⟨e.inv.app A ≫ E.functor.map φ ≫ e.hom.app X, E.functor.map_injective ?_⟩
  rw [← cancel_mono (e.hom.app X)]
  have h₁ := e.hom.naturality (e.inv.app A ≫ E.functor.map φ ≫ e.hom.app X)
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at h₁ ⊢
  exact h₁.trans (Iso.hom_inv_id_app_assoc e A _)

theorem gradedSetting_free_hom_ext (m n : ℕ) {X : Canon.Models.GradedHomotopySetting.Gr}
    (f g : Canon.Models.GradedHomotopySetting.free m n ⟶ X)
    (h : f.app ⟨(n : ℤ) - m⟩ (Canon.Models.GradedHomotopySetting.freeGen m n) =
      g.app ⟨(n : ℤ) - m⟩ (Canon.Models.GradedHomotopySetting.freeGen m n)) : f = g := by
  ext ⟨j⟩ z
  by_cases hj : j = (n : ℤ) - m
  · subst hj
    let z' : Canon.Models.GradedHomotopySetting.freeSub m n ((n : ℤ) - m) := z
    have hz : z = (z'.1 : ℤ) • Canon.Models.GradedHomotopySetting.freeGen m n :=
      Subtype.ext (by simp [Canon.Models.GradedHomotopySetting.freeGen, z'])
    rw [hz]
    exact (map_zsmul (f.app _).hom (z'.1 : ℤ)
      (Canon.Models.GradedHomotopySetting.freeGen m n)).trans
      ((congrArg ((z'.1 : ℤ) • ·) h).trans (map_zsmul (g.app _).hom _ _).symm)
  · have hz : z = 0 := Subtype.ext (z.2 hj)
    rw [hz, map_zero, map_zero]

local instance gradedFreeRepresentable :
    Canon.Models.GradedHomotopySetting.gradedSetting.FreeRepresentable :=
  ⟨fun m n _ _ f g h => congrArg _ (gradedSetting_free_hom_ext m n f g h),
    fun _ _ _ _ => Q_map_surjective_of_le_isomorphisms
      (MorphismProperty.isomorphisms Canon.Models.GradedHomotopySetting.Gr) le_rfl⟩

local instance gradedLocalization : (𝟭 Canon.Models.GradedHomotopySetting.Gr).IsLocalization
    Canon.Models.GradedHomotopySetting.gradedSetting.stableEquivalence :=
  Functor.IsLocalization.for_id _ le_rfl

theorem gradedSetting_evalFundamentalClass_map {n : ℤ} {X : Canon.Models.GradedHomotopySetting.Gr}
    (g : Canon.Models.GradedHomotopySetting.gradedSetting.gradedSphere n ⟶ X) :
    Canon.Models.GradedHomotopySetting.gradedSetting.evalFundamentalClass
      (𝟭 Canon.Models.GradedHomotopySetting.Gr) n g =
      (Canon.Models.GradedHomotopySetting.gradedSetting.trueHomotopy n).map g
        (Canon.Models.GradedHomotopySetting.gradedSetting.gradedFundamentalClass n) :=
  Canon.Models.GradedHomotopySetting.gradedSetting.evalAt_map
    (𝟭 Canon.Models.GradedHomotopySetting.Gr) n _ g

theorem comparison_trueSusp {C : Type*} [Category C] (S : HomotopySetting.{0} C) (k : ℤ) (X : C)
    (x : (S.naive k).obj X) :
    (S.trueSusp k).app X ((S.comparison k).app X x) =
      (S.comparison (1 + k)).app (S.susp.obj X) ((S.naiveSusp k).app X x) := by
  have hG : IsIso ((S.susp ⋙ S.trueHomotopy (1 + k)).map (S.η.app X)) :=
    S.isIso_naive (1 + k) _ (S.stableEquivalence_Q _
      (S.stableEquivalence_susp _ (S.stableEquivalence_η X)))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)
  have e : (S.comparison k).app X ≫ (S.trueSusp k).app X =
      (S.naiveSusp k ≫ Functor.whiskerLeft S.susp (S.comparison (1 + k))).app X := by
    show (S.naive k).map (S.η.app X) ≫ (S.naiveSusp k ≫
      Functor.whiskerLeft S.susp (S.comparison (1 + k))).app (S.Q.obj X) ≫
        inv ((S.susp ⋙ S.trueHomotopy (1 + k)).map (S.η.app X)) = _
    rw [reassoc_of% ((S.naiveSusp k ≫ Functor.whiskerLeft S.susp
      (S.comparison (1 + k))).naturality (S.η.app X))]
    erw [IsIso.hom_inv_id, Category.comp_id]
  exact ConcreteCategory.congr_hom e x

theorem bgSetting_not_bijective : ¬ Function.Bijective
    (bgSetting.evalFundamentalClass (𝟭 BgCat) (1 + 0)
      (X := bgSetting.susp.obj (bgSetting.gradedSphere 0))) := fun h =>
  absurd (congrArg Multiplicative.toAdd
    (h.1 (a₁ := (1 : Multiplicative (ZMod 2))) (a₂ := Multiplicative.ofAdd 1) rfl))
    (by decide)

theorem bg_not_freeClass_injective_Q : ¬ ∀ f g : (SingleObj.star _ : BgCat) ⟶ SingleObj.star _,
    (0 : PUnit.{1}) = 0 →
      (⊤ : MorphismProperty BgCat).Q.map f = (⊤ : MorphismProperty BgCat).Q.map g :=
  fun h => absurd (congrArg Multiplicative.toAdd (bgSetting.map_eq_of_Q_map_eq (𝟭 BgCat)
    (1 : Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) (h _ _ rfl))) (by decide)

theorem bgSetting_not_freeRepresentable : ¬ bgSetting.FreeRepresentable := fun h =>
  bg_not_freeClass_injective_Q fun f g _ => h.freeClass_injective_Q 0 0 trivial f g rfl

open Canon.Models.GradedHomotopySetting in
theorem gradedSetting_freeRepresentable : gradedSetting.FreeRepresentable :=
  ⟨fun m n _ _ f g h => congrArg _ (gradedSetting_free_hom_ext m n f g h),
    fun _ _ _ _ => Q_map_surjective_of_le_isomorphisms (MorphismProperty.isomorphisms Gr) le_rfl⟩

theorem evalFundamentalClass_injective_of_freeRepresentable {C : Type} [Category.{0} C]
    (S : HomotopySetting.{0} C) [S.FreeRepresentable] {D : Type} [Category.{0} D] (L : C ⥤ D)
    [L.IsLocalization S.stableEquivalence] (n : ℤ) (X : C) :
    Function.Injective (S.evalFundamentalClass L n (X := X)) :=
  (S.evalFundamentalClass_bijective L n X).1

open Canon.Models.GradedHomotopySetting in
theorem comparisonMorphism_gradedSetting_zero_one :
    (id (α := freeSub 0 0 (1 - 1))
      ((gradedSetting.comparisonMorphism (𝟭 Gr) 0).app ⟨1⟩ (freeGen 0 1))).1 = 1 := by
  have hb := gradedSetting.evalFundamentalClass_bijective (𝟭 Gr) (1 + 0)
    (gradedSetting.susp.obj (gradedSetting.gradedSphere 0))
  have hg : gradedSetting.evalFundamentalClass (𝟭 Gr) (1 + 0)
      (freeMap 0 1 (gradedSetting.susp.obj (Canon.Models.GradedHomotopySetting.free 0 0))
        ((gradedSetting.trueSusp 0).app _ (gradedSetting.gradedFundamentalClass 0))) =
      (gradedSetting.trueSusp 0).app _ (gradedSetting.gradedFundamentalClass 0) := by
    refine (gradedSetting_evalFundamentalClass_map _).trans ?_
    simp only [gradedFundamentalClass]
    rw [comparison_trueSusp]
    rfl
  have hβ : gradedSetting.comparisonMorphism (𝟭 Gr) 0 =
      freeMap 0 1 (gradedSetting.susp.obj (Canon.Models.GradedHomotopySetting.free 0 0))
        ((gradedSetting.trueSusp 0).app _ (gradedSetting.gradedFundamentalClass 0)) :=
    hb.1 ((Equiv.ofBijective_apply_symm_apply _ hb _).trans hg.symm)
  rw [hβ, gradedFundamentalClass, comparison_trueSusp]
  rfl

section

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) [S.FreeRepresentable]
  {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

theorem evalFundamentalClass_comparisonMorphism_mixin (n : ℤ) :
    S.evalFundamentalClass L (1 + n) (S.comparisonMorphism L n) =
      (S.trueSusp n).app _ (S.gradedFundamentalClass n) :=
  Equiv.ofBijective_apply_symm_apply _ (S.evalFundamentalClass_bijective L (1 + n) _) _

theorem comparisonMorphism_unique_mixin (n : ℤ)
    (α : L.obj (S.gradedSphere (1 + n)) ⟶ L.obj (S.susp.obj (S.gradedSphere n)))
    (hα : S.evalFundamentalClass L (1 + n) α = (S.trueSusp n).app _ (S.gradedFundamentalClass n)) :
    α = S.comparisonMorphism L n :=
  (S.evalFundamentalClass_bijective L (1 + n) _).1
    (hα.trans (S.evalFundamentalClass_comparisonMorphism_mixin L n).symm)

end

end SymmetricSpectrum.HomotopySetting
