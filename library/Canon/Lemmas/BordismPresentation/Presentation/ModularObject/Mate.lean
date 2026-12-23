/-
The mate of a commuting square is invertible, with inverse the mate of the transposes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Dagger
import Canon.Lemmas.LinearGenerators.Basic

/-!
# Mates and their transposes

Let `F ⊣ R` be an adjunction between categories with traces and `σ : T ⋙ F ≅ F ⋙ L`.  The mate
of `σ` is a morphism `T (R y) ⟶ R (L y)`; the transposes of the unit and of the counit give one
in the other direction.  They are inverse to each other when the trace over `T` of a morphism is
compatible with `σ` (`LinearTrace.mateApp_comp_mateInvApp`) and every morphism `F P ⟶ L y` comes
through `σ` from a morphism `P ⟶ T Z`, for `P` in a generating family
(`LinearTrace.mateInvApp_comp_mateApp`).

This is the categorical content of the Rigidity relations: the Frobeniusators are such mates.
-/

universe w v u v' u' t₀

open CategoryTheory CategoryTheory.Limits

namespace BordismPresentation

namespace LinearTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  (t : LinearTrace k C) (t' : LinearTrace k D) {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)
  {T : C ⥤ C} {L : D ⥤ D} (σ : T ⋙ F ≅ F ⋙ L)

/-- The mate of a commuting square. -/
def mateApp (y : D) : T.obj (R.obj y) ⟶ R.obj (L.obj y) :=
  adj.unit.app (T.obj (R.obj y)) ≫ R.map (σ.hom.app (R.obj y) ≫ L.map (adj.counit.app y))

/-- The trace over `T` is compatible with the square `σ`: every morphism `T Z ⟶ T Z'` has a
partial trace `Z ⟶ Z'` for both traces. -/
def HasPartialTraces : Prop :=
  ∀ (Z Z' : C) (q : T.obj Z ⟶ T.obj Z'), ∃ p : Z ⟶ Z',
    (∀ a : Z' ⟶ Z, t.tr (T.obj Z) (q ≫ T.map a) = t.tr Z (p ≫ a)) ∧
      ∀ b : F.obj Z' ⟶ F.obj Z,
        t'.tr (F.obj (T.obj Z)) (F.map q ≫ σ.hom.app Z' ≫ L.map b ≫ σ.inv.app Z) =
          t'.tr (F.obj Z) (F.map p ≫ b)

section Generators

variable [F.Additive] [T.Additive]

/-- Partial traces exist as soon as they exist between the members of a generating family. -/
theorem hasPartialTraces_of_generates {J : Type t₀} {G : J → C} (hG : GeneratesSummands G)
    (h : ∀ (i i' : J) (q : T.obj (G i) ⟶ T.obj (G i')), ∃ p : G i ⟶ G i',
      (∀ a : G i' ⟶ G i, t.tr (T.obj (G i)) (q ≫ T.map a) = t.tr (G i) (p ≫ a)) ∧
        ∀ b : F.obj (G i') ⟶ F.obj (G i),
          t'.tr (F.obj (T.obj (G i))) (F.map q ≫ σ.hom.app (G i') ≫ L.map b ≫ σ.inv.app (G i)) =
            t'.tr (F.obj (G i)) (F.map p ≫ b)) :
    HasPartialTraces t t' σ := by
  intro Z Z' q
  obtain ⟨n, j, pr, sc, hps⟩ := hG Z
  obtain ⟨n', j', pr', sc', hps'⟩ := hG Z'
  choose p hp₁ hp₂ using fun i l => h (j i) (j' l) (T.map (sc i) ≫ q ≫ T.map (pr' l))
  refine ⟨∑ i, ∑ l, pr i ≫ p i l ≫ sc' l, fun a => ?_, fun b => ?_⟩
  · calc t.tr _ (q ≫ T.map a)
        = t.tr _ (T.map (∑ i, pr i ≫ sc i) ≫ q ≫ T.map (∑ l, pr' l ≫ sc' l) ≫ T.map a) := by
          rw [hps, hps', T.map_id, T.map_id, Category.id_comp, Category.id_comp]
      _ = ∑ i, ∑ l, t.tr _ ((T.map (sc i) ≫ q ≫ T.map (pr' l)) ≫
            T.map (sc' l ≫ a ≫ pr i)) := by
          simp only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, map_sum,
            Functor.map_comp, Category.assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [t.comm (T.map (pr i))]
          simp only [Category.assoc]
      _ = ∑ i, ∑ l, t.tr _ (p i l ≫ sc' l ≫ a ≫ pr i) := by simp only [hp₁]
      _ = _ := by
          simp only [Preadditive.sum_comp, map_sum, Category.assoc]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [t.comm (pr i)]
          simp only [Category.assoc]
  · calc t'.tr _ (F.map q ≫ σ.hom.app Z' ≫ L.map b ≫ σ.inv.app Z)
        = t'.tr _ (F.map (T.map (∑ i, pr i ≫ sc i)) ≫ F.map q ≫
            F.map (T.map (∑ l, pr' l ≫ sc' l)) ≫ σ.hom.app Z' ≫ L.map b ≫ σ.inv.app Z) := by
          rw [hps, hps', T.map_id, T.map_id, F.map_id, F.map_id, Category.id_comp,
            Category.id_comp]
      _ = ∑ i, ∑ l, t'.tr _ (F.map (T.map (sc i) ≫ q ≫ T.map (pr' l)) ≫
            σ.hom.app (G (j' l)) ≫ L.map (F.map (sc' l) ≫ b ≫ F.map (pr i)) ≫
              σ.inv.app (G (j i))) := by
          simp only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, map_sum,
            Functor.map_comp, Category.assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [t'.comm (F.map (T.map (pr i)))]
          have h1 := σ.hom.naturality (sc' l)
          have h2 := σ.inv.naturality (pr i)
          simp only [Functor.comp_obj, Functor.comp_map] at h1 h2
          simp only [Category.assoc]
          rw [reassoc_of% h1, h2]
      _ = ∑ i, ∑ l, t'.tr _ (F.map (p i l) ≫ F.map (sc' l) ≫ b ≫ F.map (pr i)) := by
          simp only [hp₂]
      _ = _ := by
          simp only [Functor.map_sum, Preadditive.sum_comp, map_sum, Functor.map_comp,
            Category.assoc]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [t'.comm (F.map (pr i))]
          simp only [Category.assoc]

end Generators

variable [Linear.HomFinite k C] [Linear.HomFinite k D] [F.Additive] [F.Linear k] [R.Additive]
  [R.Linear k]

/-- The mate of a commuting square built from the transposes of the unit and of the counit. -/
noncomputable def mateInvApp (y : D) : R.obj (L.obj y) ⟶ T.obj (R.obj y) :=
  R.map (L.map ((counitDagger t t' adj).app y) ≫ σ.inv.app (R.obj y)) ≫
    (unitDagger t t' adj).app (T.obj (R.obj y))

/-- With partial traces, the mate followed by the transposed mate is the identity. -/
theorem mateApp_comp_mateInvApp (hσ : HasPartialTraces t t' σ) (y : D) :
    mateApp adj σ y ≫ mateInvApp t t' adj σ y = 𝟙 (T.obj (R.obj y)) := by
  refine t.ext_left fun q => ?_
  obtain ⟨p, hp₁, hp₂⟩ := hσ (R.obj y) (R.obj y) q
  have hp : t.tr _ q = t.tr _ p := by
    simpa using hp₁ (𝟙 (R.obj y))
  let e := σ.hom.app (R.obj y) ≫ L.map (adj.counit.app y ≫ (counitDagger t t' adj).app y) ≫
    σ.inv.app (R.obj y)
  calc t.tr _ (q ≫ mateApp adj σ y ≫ mateInvApp t t' adj σ y)
      = t.tr _ ((q ≫ adj.unit.app _ ≫ R.map e) ≫
          unitDaggerApp t t' adj (T.obj (R.obj y))) := by
        dsimp [mateApp, mateInvApp, unitDagger, e]
        simp only [Functor.map_comp, Category.assoc]
    _ = t'.tr _ (F.map q ≫ e) := by
        rw [tr_comp_unitDaggerApp, F.map_comp, F.map_comp]
        simp
    _ = t'.tr _ (F.map p ≫ adj.counit.app y ≫ (counitDagger t t' adj).app y) := hp₂ _
    _ = t.tr _ q := by
        rw [hp, ← Category.assoc, t'.comm]
        have h := tr_counitDagger_comp t t' adj p (𝟙 y)
        erw [Category.comp_id, R.map_id, Category.comp_id] at h
        exact h
    _ = t.tr _ (q ≫ 𝟙 _) := by rw [Category.comp_id]

/-- When moreover every morphism `F P ⟶ L y`, with `P` in a generating family, comes through
`σ`, the transposed mate followed by the mate is the identity. -/
theorem mateInvApp_comp_mateApp (hσ : HasPartialTraces t t' σ) {J : Type t₀} {G : J → C}
    (hG : GeneratesSummands G) (y : D)
    (hlift : ∀ (i : J) (r : F.obj (G i) ⟶ L.obj y), ∃ (Z : C) (c : G i ⟶ T.obj Z)
      (s : F.obj Z ⟶ y), F.map c ≫ σ.hom.app Z ≫ L.map s = r) :
    mateInvApp t t' adj σ y ≫ mateApp adj σ y = 𝟙 (R.obj (L.obj y)) := by
  obtain ⟨n, j, pr, sc, hps⟩ := hG (R.obj (L.obj y))
  have key : ∀ i, sc i ≫ mateInvApp t t' adj σ y ≫ mateApp adj σ y = sc i := by
    intro i
    obtain ⟨Z, c, s, hcs⟩ := hlift (j i) (F.map (sc i) ≫ adj.counit.app (L.obj y))
    obtain ⟨a, rfl⟩ : ∃ a : Z ⟶ R.obj y, F.map a ≫ adj.counit.app y = s :=
      ⟨adj.homEquiv Z y s, by simp [Adjunction.homEquiv_unit]⟩
    have hs : c ≫ T.map a ≫ mateApp adj σ y = sc i := by
      refine (adj.homEquiv _ _).symm.injective ?_
      simp only [Adjunction.homEquiv_counit]
      rw [← hcs]
      simp [mateApp, Functor.map_comp]
      have h1 := σ.hom.naturality a
      simp only [Functor.comp_obj, Functor.comp_map] at h1
      rw [reassoc_of% h1]
    conv_lhs => rw [← hs]
    simp only [Category.assoc]
    rw [reassoc_of% (mateApp_comp_mateInvApp t t' adj σ hσ y), hs]
  calc mateInvApp t t' adj σ y ≫ mateApp adj σ y
      = (∑ i, pr i ≫ sc i) ≫ mateInvApp t t' adj σ y ≫ mateApp adj σ y := by
        rw [hps, Category.id_comp]
    _ = _ := by
        rw [Preadditive.sum_comp]
        simp only [Category.assoc, key]
        exact hps

end LinearTrace

end BordismPresentation
