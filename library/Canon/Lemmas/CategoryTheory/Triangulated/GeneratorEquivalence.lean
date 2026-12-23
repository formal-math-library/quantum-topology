import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Equivalences of triangulated categories are detected on generators

Say that a property `P` of objects generates a pretriangulated category when every triangulated
property closed under isomorphisms that contains `P` contains all objects. A triangulated functor
that is bijective on all morphisms between generators and their shifts is fully faithful, and it
is an equivalence if moreover its essential image contains generators of the target. No coproducts
or idempotent completeness are needed.

## Main definitions

* `CategoryTheory.ObjectProperty.TriangulatedGenerates`: the notion of generation used here.

## Main results

* `CategoryTheory.Functor.full_and_faithful_of_triangulatedGenerates`: full faithfulness.
* `CategoryTheory.Functor.isEquivalence_of_triangulatedGenerates`: equivalence.
-/

universe v v' u u'

namespace CategoryTheory

open Category Limits Pretriangulated ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Every triangulated property closed under isomorphisms that contains `P` contains all
objects. -/
def ObjectProperty.TriangulatedGenerates (P : ObjectProperty C) : Prop :=
  ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms], P ≤ Q → ∀ X, Q X

namespace Functor

variable (F : C ⥤ D)

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Bijectivity on a set of morphisms is invariant under isomorphisms of both objects. -/
theorem map_bijective_of_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X' ⟶ Y') → _) := by
  constructor
  · intro f g hfg
    have := h.1 (a₁ := e.hom ≫ f ≫ e'.inv) (a₂ := e.hom ≫ g ≫ e'.inv) (by simp [hfg])
    simpa using this
  · intro φ
    obtain ⟨f, hf⟩ := h.2 (F.map e.hom ≫ φ ≫ F.map e'.inv)
    exact ⟨e.inv ≫ f ≫ e'.hom, by simp [hf, ← F.map_comp]⟩

variable [F.CommShift ℤ] [F.IsTriangulated]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated] in
/-- Bijectivity on a set of morphisms is invariant under shifting both objects. -/
theorem map_bijective_shift {X Y : C} (h : Function.Bijective (F.map : (X ⟶ Y) → _)) (n : ℤ) :
    Function.Bijective (F.map : (X⟦n⟧ ⟶ Y⟦n⟧) → _) := by
  constructor
  · intro f g hfg
    obtain ⟨f', rfl⟩ := (shiftFunctor C n).map_surjective f
    obtain ⟨g', rfl⟩ := (shiftFunctor C n).map_surjective g
    refine congrArg _ (h.1 ((shiftFunctor D n).map_injective ?_))
    rw [← cancel_epi ((F.commShiftIso n).hom.app X), ← F.commShiftIso_hom_naturality,
      ← F.commShiftIso_hom_naturality, hfg]
  · intro φ
    obtain ⟨ψ, hψ⟩ := (shiftFunctor D n).map_surjective
      ((F.commShiftIso n).inv.app X ≫ φ ≫ (F.commShiftIso n).hom.app Y)
    obtain ⟨f, rfl⟩ := h.2 ψ
    refine ⟨f⟦n⟧' , ?_⟩
    rw [← cancel_mono ((F.commShiftIso n).hom.app Y), F.commShiftIso_hom_naturality, hψ,
      Iso.hom_inv_id_app_assoc]

/-- The objects towards which `F` is bijective on morphisms from `X` in every degree. -/
def homBijectiveFrom (X : C) : ObjectProperty C :=
  fun Y => ∀ n : ℤ, Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → _)

/-- The objects from which `F` is bijective on morphisms. -/
def homBijective : ObjectProperty C :=
  fun X => ∀ Y : C, Function.Bijective (F.map : (X ⟶ Y) → _)

instance isClosedUnderIsomorphisms_homBijectiveFrom (X : C) :
    (F.homBijectiveFrom X).IsClosedUnderIsomorphisms where
  of_iso e h n := F.map_bijective_of_iso (Iso.refl X) ((shiftFunctor C n).mapIso e) (h n)

instance isClosedUnderIsomorphisms_homBijective : F.homBijective.IsClosedUnderIsomorphisms where
  of_iso e h Y := F.map_bijective_of_iso e (Iso.refl Y) (h Y)

/-- The five lemma for morphisms into a distinguished triangle. -/
theorem map_bijective_obj₂_right {X : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : Function.Bijective (F.map : (X ⟶ T.obj₁) → _))
    (h₁' : Function.Injective (F.map : (X ⟶ T.obj₁⟦(1 : ℤ)⟧) → _))
    (h₃ : Function.Bijective (F.map : (X ⟶ T.obj₃) → _))
    (h₃' : Function.Surjective (F.map : (X ⟶ T.obj₃⟦(-1 : ℤ)⟧) → _)) :
    Function.Bijective (F.map : (X ⟶ T.obj₂) → _) := by
  have hT' := inv_rot_of_distTriang _ hT
  constructor
  · refine fun f g hfg => sub_eq_zero.1 ?_
    have hd : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    generalize f - g = d at hd ⊢
    have hd₂ : d ≫ T.mor₂ = 0 := h₃.1 (by rw [F.map_comp, hd, zero_comp, F.map_zero])
    obtain ⟨a, ha⟩ := T.coyoneda_exact₂ hT d hd₂
    obtain ⟨b, hb⟩ := (F.mapTriangle.obj T.invRotate).coyoneda_exact₂
      (F.map_distinguished _ hT') (F.map a) (by
        change F.map a ≫ F.map T.mor₁ = 0
        rw [← F.map_comp, ← ha, hd])
    obtain ⟨c, rfl⟩ := h₃' b
    let δ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have hac : a = c ≫ δ := h₁.1 (hb.trans (F.map_comp c δ).symm)
    have hw : δ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    rw [ha, hac, Category.assoc, hw, comp_zero]
  · intro φ
    obtain ⟨a, ha⟩ := h₃.2 (φ ≫ F.map T.mor₂)
    have ha₃ : a ≫ T.mor₃ = 0 := h₁' (by
      rw [F.map_comp, ha, Category.assoc, ← F.map_comp, comp_distTriang_mor_zero₂₃ _ hT,
        F.map_zero, comp_zero, F.map_zero])
    obtain ⟨b, rfl⟩ := T.coyoneda_exact₃ hT a ha₃
    obtain ⟨c, hc⟩ := (F.mapTriangle.obj T).coyoneda_exact₂ (F.map_distinguished _ hT)
      (φ - F.map b) (by
        change (φ - F.map b) ≫ F.map T.mor₂ = 0
        rw [Preadditive.sub_comp, ← ha, F.map_comp, sub_self])
    obtain ⟨c, rfl⟩ := h₁.2 c
    refine ⟨b + c ≫ T.mor₁, ?_⟩
    change φ - F.map b = F.map c ≫ F.map T.mor₁ at hc
    rw [F.map_add, F.map_comp, ← hc, add_sub_cancel]

/-- The five lemma for morphisms out of a distinguished triangle. -/
theorem map_bijective_obj₂_left {Y : C} {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : Function.Bijective (F.map : (T.obj₁ ⟶ Y) → _))
    (h₁' : Function.Surjective (F.map : (T.obj₁⟦(1 : ℤ)⟧ ⟶ Y) → _))
    (h₃ : Function.Bijective (F.map : (T.obj₃ ⟶ Y) → _))
    (h₃' : Function.Injective (F.map : (T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y) → _)) :
    Function.Bijective (F.map : (T.obj₂ ⟶ Y) → _) := by
  have hT' := inv_rot_of_distTriang _ hT
  constructor
  · refine fun f g hfg => sub_eq_zero.1 ?_
    have hd : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
    generalize f - g = d at hd ⊢
    have hd₁ : T.mor₁ ≫ d = 0 := h₁.1 (by rw [F.map_comp, hd, comp_zero, F.map_zero])
    obtain ⟨a, ha⟩ := T.yoneda_exact₂ hT d hd₁
    obtain ⟨b, hb⟩ := (F.mapTriangle.obj T).rotate.yoneda_exact₂
      (rot_of_distTriang _ (F.map_distinguished _ hT)) (F.map a) (by
        change F.map T.mor₂ ≫ F.map a = 0
        rw [← F.map_comp, ← ha, hd])
    obtain ⟨c, hc⟩ := h₁' ((F.commShiftIso (1 : ℤ)).hom.app _ ≫ b)
    have hac : a = T.mor₃ ≫ c := h₃.1 (hb.trans (by
      change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ b = F.map (T.mor₃ ≫ c)
      rw [F.map_comp, hc]
      exact Category.assoc _ _ _))
    have hw : T.mor₂ ≫ T.mor₃ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [ha, hac, reassoc_of% hw, zero_comp]
  · intro φ
    obtain ⟨a, ha⟩ := h₁.2 (F.map T.mor₁ ≫ φ)
    let δ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have ha₁ : δ ≫ a = 0 := h₃' (by
      have hw : δ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      rw [F.map_comp, ha, ← F.map_comp_assoc, hw, F.map_zero, zero_comp, F.map_zero])
    obtain ⟨b, hb⟩ : ∃ b : T.obj₂ ⟶ Y, a = T.mor₁ ≫ b := T.invRotate.yoneda_exact₂ hT' a ha₁
    obtain ⟨c, hc⟩ := (F.mapTriangle.obj T).yoneda_exact₂ (F.map_distinguished _ hT)
      (φ - F.map b) (by
        change F.map T.mor₁ ≫ (φ - F.map b) = 0
        rw [Preadditive.comp_sub, ← ha, ← F.map_comp, hb]
        exact sub_self _)
    obtain ⟨c, rfl⟩ := h₃.2 c
    refine ⟨b + T.mor₂ ≫ c, ?_⟩
    change φ - F.map b = F.map T.mor₂ ≫ F.map c at hc
    rw [F.map_add, F.map_comp, ← hc, add_sub_cancel]

instance isTriangulated_homBijectiveFrom (X : C) : (F.homBijectiveFrom X).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    have hz : IsZero ((0 : C)⟦n⟧) := (shiftFunctor C n).map_isZero (isZero_zero C)
    ⟨fun _ _ _ => hz.eq_of_tgt _ _, fun _ => ⟨0, (F.map_isZero hz).eq_of_tgt _ _⟩⟩⟩
  isStableUnderShiftBy m := ⟨fun Y h n =>
    F.map_bijective_of_iso (Iso.refl X) ((shiftFunctorAdd C m n).app Y) (h (m + n))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
    refine F.map_bijective_obj₂_right (Triangle.shift_distinguished T hT n) (h₁ n) ?_ (h₃ n) ?_
    · exact (F.map_bijective_of_iso (Iso.refl X) ((shiftFunctorAdd C n 1).app T.obj₁)
        (h₁ (n + 1))).1
    · exact (F.map_bijective_of_iso (Iso.refl X) ((shiftFunctorAdd C n (-1)).app T.obj₃)
        (h₃ (n + -1))).2

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [F.IsTriangulated] in
/-- Bijectivity of `F` on morphisms out of an object passes to its shifts. -/
theorem homBijective_shift {X : C} (h : F.homBijective X) (m : ℤ) :
    F.homBijective (X⟦m⟧) := fun Y =>
  F.map_bijective_of_iso (Iso.refl _) ((shiftFunctorCompIsoId C (-m) m (neg_add_cancel m)).app Y)
    (F.map_bijective_shift (h (Y⟦-m⟧)) m)

instance isTriangulated_homBijective : F.homBijective.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ =>
    ⟨fun _ _ _ => (isZero_zero C).eq_of_src _ _,
      fun _ => ⟨0, (F.map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy m := ⟨fun _ h => F.homBijective_shift h m⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ Y =>
    F.map_bijective_obj₂_left hT (h₁ Y) (F.homBijective_shift h₁ 1 Y).2 (h₃ Y)
      (F.homBijective_shift h₃ (-1) Y).1

variable {P : ObjectProperty C} (hP : P.TriangulatedGenerates)
  (h : ∀ X Y, P X → P Y → ∀ n : ℤ, Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → _))
include hP h

/-- A triangulated functor bijective on morphisms between generators and their shifts is fully
faithful. -/
theorem full_and_faithful_of_triangulatedGenerates : F.Full ∧ F.Faithful := by
  have hbij : ∀ X, F.homBijective X := hP F.homBijective fun X hX Y =>
    F.map_bijective_of_iso (Iso.refl X) ((shiftFunctorZero C ℤ).app Y)
      (hP (F.homBijectiveFrom X) (fun Z hZ => h X Z hX hZ) Y 0)
  exact ⟨⟨fun {X Y} => (hbij X Y).2⟩, ⟨fun {X Y} => @(hbij X Y).1⟩⟩

/-- A triangulated functor bijective on morphisms between generators and their shifts, whose
essential image contains generators, is an equivalence. -/
theorem isEquivalence_of_triangulatedGenerates [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D]
    {Q : ObjectProperty D} (hQ : Q.TriangulatedGenerates) (hFQ : Q ≤ F.essImage) :
    F.IsEquivalence := by
  obtain ⟨_, _⟩ := F.full_and_faithful_of_triangulatedGenerates hP h
  exact { essSurj := ⟨fun Y => hQ F.essImage hFQ Y⟩ }

end Functor

end CategoryTheory
