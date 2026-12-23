/-
Tests for graded additive bicategories, translation and graded additive 2-functors, among them
the comparison with `CategoryTheory.Bicategory.IsGradedAdditive`.
-/
import Canon.Bicategory.GradedAdditive
import Canon.Bicategory.Graded.Sanity
import Canon.CategoryTheory.Bicategory.Linear.Graded
import Canon.CategoryTheory.Preadditive.GradedAdditive
import Canon.CategoryTheory.Preadditive.GradedAdditiveFunctor
import Canon.Lemmas.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

namespace CategoryTheory.Bicategory

universe w v u w' v' u' w'' v'' u''

open Bicategory Limits

section Additive

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- In a graded additive bicategory every category of 1-morphisms has a zero object and all
binary direct sums. -/
theorem isAdditive_hasZeroObject_hasBinaryBiproducts {G : Grading B} (h : G.IsAdditive)
    (a b : B) : Limits.HasZeroObject (a ⟶ b) ∧ HasBinaryBiproducts (a ⟶ b) :=
  ⟨h.hasZeroObject a b, h.hasBinaryBiproducts a b⟩

/-- Zero 1-morphisms and direct sums whose injections and projections have degree zero make a
graded bicategory graded additive. -/
theorem isAdditive_of_degree_zero_bicones (G : Grading B)
    (h₀ : ∀ a b : B, Limits.HasZeroObject (a ⟶ b))
    (h : ∀ {a b : B} (f g : a ⟶ b), ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧
      c.inl ∈ G.deg f c.pt 0 ∧ c.inr ∈ G.deg g c.pt 0 ∧ c.fst ∈ G.deg c.pt f 0 ∧
        c.snd ∈ G.deg c.pt g 0) : G.IsAdditive where
  hasZeroObject := h₀
  exists_bicone f g := by
    obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h f g
    exact ⟨c, hc, ⟨0, h₁⟩, ⟨0, h₂⟩, ⟨0, h₃⟩, ⟨0, h₄⟩⟩

/-- In a direct sum of 1-morphisms with homogeneous injections and projections, the degree of
the projection to a summand is minus the degree of the injection of that summand, unless the
summand is zero. -/
theorem fst_degree_eq_neg_inl_degree (G : Grading B) {a b : B} {f g : a ⟶ b}
    (c : BinaryBicone f g) {s t : ℤ} (hs : c.inl ∈ G.deg f c.pt s)
    (ht : c.fst ∈ G.deg c.pt f t) (hf : 𝟙 f ≠ 0) : t = -s := by
  have h := G.add_eq_zero_of_inl_mem_of_fst_mem c hs ht hf
  omega

/-- The 2-morphisms of degree `n` out of a direct sum: they are the 2-morphisms whose
components on the two summands are homogeneous, of the degree `n` raised by the degrees of
the injections.  So the degrees of the injections do shift degrees when they are not zero. -/
theorem mem_deg_bicone_pt_iff (G : Grading B) {a b : B} {f g h : a ⟶ b} (c : BinaryBicone f g)
    (hc : c.IsBilimit) {s t : ℤ} (hl : c.inl ∈ G.deg f c.pt s) (hr : c.inr ∈ G.deg g c.pt t)
    (hf : c.fst ∈ G.deg c.pt f (-s)) (hg : c.snd ∈ G.deg c.pt g (-t)) (η : c.pt ⟶ h) (n : ℤ) :
    η ∈ G.deg c.pt h n ↔
      c.inl ≫ η ∈ G.deg f h (s + n) ∧ c.inr ≫ η ∈ G.deg g h (t + n) :=
  G.mem_deg_iff_of_bicone c hc hl hr hf hg η n

/-- Composition with a 1-morphism preserves direct sums and the degrees of their injections
and projections: if `k` is a direct sum of `g` and `h`, then `f ≫ k` is a direct sum of
`f ≫ g` and `f ≫ h`. -/
theorem exists_bicone_whiskerLeft (G : Grading B) {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (k : BinaryBicone g h) (hk : k.IsBilimit) {s₁ s₂ s₃ s₄ : ℤ} (h₁ : k.inl ∈ G.deg g k.pt s₁)
    (h₂ : k.inr ∈ G.deg h k.pt s₂) (h₃ : k.fst ∈ G.deg k.pt g s₃)
    (h₄ : k.snd ∈ G.deg k.pt h s₄) :
    ∃ k' : BinaryBicone (f ≫ g) (f ≫ h), Nonempty k'.IsBilimit ∧ k'.pt = f ≫ k.pt ∧
      k'.inl ∈ G.deg (f ≫ g) k'.pt s₁ ∧ k'.inr ∈ G.deg (f ≫ h) k'.pt s₂ ∧
      k'.fst ∈ G.deg k'.pt (f ≫ g) s₃ ∧ k'.snd ∈ G.deg k'.pt (f ≫ h) s₄ := by
  have hadd : (precomp c f).Additive :=
    (locallyPreadditive_iff_additive.1 G.toLocallyPreadditive).1 f c
  have ht : ((precomp c f).mapBinaryBicone k).fst ≫ ((precomp c f).mapBinaryBicone k).inl +
      ((precomp c f).mapBinaryBicone k).snd ≫ ((precomp c f).mapBinaryBicone k).inr = 𝟙 _ := by
    have h0 := congrArg (precomp c f).map (IsBilimit.binary_total hk)
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_id] at h0
    exact h0
  exact ⟨(precomp c f).mapBinaryBicone k, ⟨isBinaryBilimitOfTotal _ ht⟩, rfl,
    G.whiskerLeft_mem f h₁, G.whiskerLeft_mem f h₂, G.whiskerLeft_mem f h₃,
    G.whiskerLeft_mem f h₄⟩

/-- The notion for strict 2-categories.  In a strict locally preadditive bicategory, take
groups of homogeneous 2-morphisms that decompose the groups of 2-morphisms, contain the
identities in degree zero, add degrees under vertical composition and are preserved by
whiskering; if there are zero 1-morphisms and direct sums with homogeneous injections and
projections, these groups are the homogeneous parts of a graded additive grading. -/
theorem exists_isAdditive_grading_of_strict [Bicategory.Strict B] [LocallyPreadditive B]
    (deg : ∀ {a b : B} (f g : a ⟶ b), ℤ → AddSubgroup (f ⟶ g))
    (isInternal : ∀ {a b : B} (f g : a ⟶ b), DirectSum.IsInternal (deg f g))
    (id_mem : ∀ {a b : B} (f : a ⟶ b), 𝟙 f ∈ deg f f 0)
    (comp_mem : ∀ {a b : B} {f g h : a ⟶ b} {m n : ℤ} {η : f ⟶ g} {θ : g ⟶ h},
      η ∈ deg f g m → θ ∈ deg g h n → η ≫ θ ∈ deg f h (m + n))
    (whiskerLeft_mem : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {n : ℤ} {η : g ⟶ h},
      η ∈ deg g h n → f ◁ η ∈ deg (f ≫ g) (f ≫ h) n)
    (whiskerRight_mem : ∀ {a b c : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (h : b ⟶ c),
      η ∈ deg f g n → η ▷ h ∈ deg (f ≫ h) (g ≫ h) n)
    (h₀ : ∀ a b : B, Limits.HasZeroObject (a ⟶ b))
    (hsum : ∀ {a b : B} (f g : a ⟶ b), ∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧
      (∃ s, c.inl ∈ deg f c.pt s) ∧ (∃ s, c.inr ∈ deg g c.pt s) ∧
        (∃ s, c.fst ∈ deg c.pt f s) ∧ ∃ s, c.snd ∈ deg c.pt g s) :
    ∃ G : Grading B, (∀ {a b : B} (f g : a ⟶ b) (n : ℤ), G.deg f g n = deg f g n) ∧
      G.IsAdditive := by
  obtain ⟨G, hG⟩ := exists_grading_of_strict deg isInternal id_mem comp_mem whiskerLeft_mem
    whiskerRight_mem
  refine ⟨G, hG, h₀, fun f g => ?_⟩
  obtain ⟨c, hc, ⟨s₁, h₁⟩, ⟨s₂, h₂⟩, ⟨s₃, h₃⟩, ⟨s₄, h₄⟩⟩ := hsum f g
  exact ⟨c, hc, ⟨s₁, by rw [hG]; exact h₁⟩, ⟨s₂, by rw [hG]; exact h₂⟩,
    ⟨s₃, by rw [hG]; exact h₃⟩, ⟨s₄, by rw [hG]; exact h₄⟩⟩

/-- The translation closure of a graded additive bicategory is graded additive. -/
theorem translated_isAdditive {G : Grading B} (h : G.IsAdditive) :
    (Translated.grading (G := G)).IsAdditive :=
  Translated.isAdditive h

end Additive

section Translation

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The translate of a 1-morphism by `m` is unique up to an isomorphism of degree zero. -/
theorem translate_unique (G : Grading B) {a b : B} {f g g' : a ⟶ b} {m : ℤ} (e : f ≅ g)
    (e' : f ≅ g') (h : e.hom ∈ G.deg f g m) (h' : e'.hom ∈ G.deg f g' m) :
    ∃ i : g ≅ g', i.hom ∈ G.deg g g' 0 :=
  G.exists_iso_mem_deg_zero e e' h h'

/-- The inverse of a translation by `m` is a translation by `-m`. -/
theorem translation_inv_mem (G : Grading B) {a b : B} {f g : a ⟶ b} {m : ℤ} (e : f ≅ g)
    (h : e.hom ∈ G.deg f g m) : e.inv ∈ G.deg g f (-m) :=
  G.inv_mem_neg e h

/-- Translations compose: a translate by `n` of a translate of `f` by `m` is a translate of
`f` by `m + n`. -/
theorem translation_trans_mem (G : Grading B) {a b : B} {f g h : a ⟶ b} {m n : ℤ} (e : f ≅ g)
    (e' : g ≅ h) (he : e.hom ∈ G.deg f g m) (he' : e'.hom ∈ G.deg g h n) :
    (e ≪≫ e').hom ∈ G.deg f h (m + n) :=
  G.comp_mem he he'

/-- Translation is compatible with the composition of 1-morphisms: the composite of a
translate of `f` by `m` and a translate of `g` by `n` is a translate of `f ≫ g` by `m + n`. -/
theorem translation_hcomp_mem (G : Grading B) {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {m n : ℤ} (e : f ≅ f') (e' : g ≅ g') (he : e.hom ∈ G.deg f f' m)
    (he' : e'.hom ∈ G.deg g g' n) :
    (whiskerRightIso e g ≪≫ whiskerLeftIso f' e').hom ∈ G.deg (f ≫ g) (f' ≫ g') (m + n) :=
  G.comp_mem (G.whiskerRight_mem g he) (G.whiskerLeft_mem f' he')

/-- Translation shifts degrees: the 2-morphisms of degree `n` out of `f` correspond to the
2-morphisms of degree `n - m` out of a translate of `f` by `m`. -/
theorem mem_deg_iff_translation_inv_comp_mem (G : Grading B) {a b : B} {f g h : a ⟶ b} {m : ℤ}
    (e : f ≅ g) (he : e.hom ∈ G.deg f g m) (η : f ⟶ h) (n : ℤ) :
    η ∈ G.deg f h n ↔ e.inv ≫ η ∈ G.deg g h (n - m) :=
  G.mem_deg_iff_inv_comp_mem e he η n

/-- In a graded additive bicategory with translation every homogeneous 2-morphism of degree
`n` is a translation by `n` followed by a 2-morphism of degree zero. -/
theorem exists_translation_comp_eq {G : Grading B} (h : G.IsAdditiveWithTranslation) {a b : B}
    {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (hη : η ∈ G.deg f g n) :
    ∃ (f' : a ⟶ b) (e : f ≅ f') (θ : f' ⟶ g),
      e.hom ∈ G.deg f f' n ∧ θ ∈ G.deg f' g 0 ∧ η = e.hom ≫ θ := by
  obtain ⟨f', e, he⟩ := h.exists_translation f n
  exact ⟨f', e, e.inv ≫ η, he,
    Grading.mem_of_eq (sub_self n) ((G.mem_deg_iff_inv_comp_mem e he η n).1 hη),
    (e.hom_inv_id_assoc η).symm⟩

/-- The translation closure of a graded additive bicategory is graded additive and admits
translation. -/
theorem translated_isAdditiveWithTranslation {G : Grading B} (h : G.IsAdditive) :
    (Translated.grading (G := G)).IsAdditiveWithTranslation :=
  Translated.isAdditiveWithTranslation h

/-- In the translation closure the translate of `f{t}` by `m` is `f{t + m}`: the identity
2-morphism of `f` is an isomorphism of degree `m` between them. -/
theorem translated_shiftIso_hom_mem (G : Grading B) {a b : B} (f : a ⟶ b) (t m : ℤ) :
    (Translated.shiftIso f t (t + m)).hom ∈
      (Translated.grading (G := G)).deg (Translated.shift f t) (Translated.shift f (t + m)) m :=
  Grading.mem_of_eq (show (0 : ℤ) = m + t - (t + m) by ring) (G.id_mem f)

end Translation

section Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)]
  {D : Type u''} [Bicategory.{w'', v''} D] [∀ a b : D, Preadditive (a ⟶ b)]

/-- The identity pseudofunctor of a graded bicategory is a graded additive 2-functor. -/
theorem id_isAdditivePseudofunctor (G : Grading B) :
    G.IsAdditivePseudofunctor G (Pseudofunctor.id B) :=
  .id G

/-- Graded additive 2-functors compose. -/
theorem comp_isAdditivePseudofunctor {G : Grading B} {G' : Grading C} {G'' : Grading D}
    {F : Pseudofunctor B C} {F' : Pseudofunctor C D} (h : G.IsAdditivePseudofunctor G' F)
    (h' : G'.IsAdditivePseudofunctor G'' F') : G.IsAdditivePseudofunctor G'' (F.comp F') :=
  h.comp h'

/-- The inverses of the comparison isomorphisms of a graded additive 2-functor have degree
zero. -/
theorem isAdditivePseudofunctor_inv_mem {G : Grading B} {G' : Grading C}
    {F : Pseudofunctor B C} (h : G.IsAdditivePseudofunctor G' F) :
    (∀ a : B, (F.mapId a).inv ∈ G'.deg (𝟙 (F.obj a)) (F.map (𝟙 a)) 0) ∧
      ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
        (F.mapComp f g).inv ∈ G'.deg (F.map f ≫ F.map g) (F.map (f ≫ g)) 0 :=
  ⟨fun a => @Grading.inv_mem _ _ _ G' _ _ _ _ (F.mapId a) (h.mapId_hom_mem a),
    fun f g => @Grading.inv_mem _ _ _ G' _ _ _ _ (F.mapComp f g) (h.mapComp_hom_mem f g)⟩

/-- A graded additive 2-functor preserves direct sums of 1-morphisms, with the degrees of
their injections and projections. -/
theorem isAdditivePseudofunctor_exists_bicone_map {G : Grading B} {G' : Grading C}
    {F : Pseudofunctor B C} (h : G.IsAdditivePseudofunctor G' F) {a b : B} {f g : a ⟶ b}
    (c : BinaryBicone f g) (hc : c.IsBilimit) {s₁ s₂ s₃ s₄ : ℤ} (h₁ : c.inl ∈ G.deg f c.pt s₁)
    (h₂ : c.inr ∈ G.deg g c.pt s₂) (h₃ : c.fst ∈ G.deg c.pt f s₃)
    (h₄ : c.snd ∈ G.deg c.pt g s₄) :
    ∃ c' : BinaryBicone (F.map f) (F.map g), Nonempty c'.IsBilimit ∧ c'.pt = F.map c.pt ∧
      c'.inl ∈ G'.deg (F.map f) c'.pt s₁ ∧ c'.inr ∈ G'.deg (F.map g) c'.pt s₂ ∧
      c'.fst ∈ G'.deg c'.pt (F.map f) s₃ ∧ c'.snd ∈ G'.deg c'.pt (F.map g) s₄ :=
  h.exists_bicone_map c hc h₁ h₂ h₃ h₄

/-- A graded additive 2-functor preserves translations: the image of a translate of `f` by
`m` is isomorphic, by an isomorphism of degree zero, to any translate of the image of `f` by
`m`. -/
theorem isAdditivePseudofunctor_map_translate {G : Grading B} {G' : Grading C}
    {F : Pseudofunctor B C} (h : G.IsAdditivePseudofunctor G' F) {a b : B} {f g : a ⟶ b}
    {m : ℤ} (e : f ≅ g) (he : e.hom ∈ G.deg f g m) {g' : F.obj a ⟶ F.obj b}
    (e' : F.map f ≅ g') (he' : e'.hom ∈ G'.deg (F.map f) g' m) :
    ∃ i : F.map g ≅ g', i.hom ∈ G'.deg (F.map g) g' 0 :=
  G'.exists_iso_mem_deg_zero (F.map₂Iso e) e' (h.map₂Iso_hom_mem e he) he'

end Pseudofunctor

section Links

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- The graded preadditive category of the 1-morphisms from `a` to `b` of a graded
bicategory: the morphisms of degree `s` are the 2-morphisms of degree `s`. -/
@[instance_reducible]
def Grading.homGradedPreadditive [G : Grading B] (a b : B) : GradedPreadditive (a ⟶ b) where
  homDeg f g s := G.deg f g s
  isInternal f g := G.isInternal f g
  id_mem f := G.id_mem f
  comp_mem hη hθ := G.comp_mem hη hθ

attribute [local instance] Grading.homGradedPreadditive

/-- A graded bicategory is graded additive exactly when each of its categories of 1-morphisms
is a graded additive category. -/
theorem isAdditive_iff_forall_isGradedAdditive [G : Grading B] :
    G.IsAdditive ↔ ∀ a b : B, CategoryTheory.IsGradedAdditive (a ⟶ b) := by
  constructor
  · intro h a b
    refine ⟨h.hasZeroObject a b, fun f g => ?_⟩
    obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h.exists_bicone f g
    exact ⟨c, hc, h₃, h₄, h₁, h₂⟩
  · intro h
    refine ⟨fun a b => (h a b).hasZeroObject, fun {a b} f g => ?_⟩
    obtain ⟨c, hc, h₃, h₄, h₁, h₂⟩ := (h a b).exists_bicone f g
    exact ⟨c, hc, h₁, h₂, h₃, h₄⟩

/-- A graded bicategory is graded additive with translation exactly when each of its
categories of 1-morphisms is a graded additive category that has translation. -/
theorem isAdditiveWithTranslation_iff [G : Grading B] :
    G.IsAdditiveWithTranslation ↔
      ∀ a b : B, CategoryTheory.IsGradedAdditive (a ⟶ b) ∧ GradedPreadditive.HasTranslation (a ⟶ b) := by
  constructor
  · intro h a b
    exact ⟨isAdditive_iff_forall_isGradedAdditive.1 h.toIsAdditive a b,
      fun f m => h.exists_translation f m⟩
  · intro h
    exact ⟨isAdditive_iff_forall_isGradedAdditive.2 fun a b => (h a b).1,
      fun {a b} f m => (h a b).2 f m⟩

/-- A pseudofunctor is a graded additive 2-functor exactly when its functors between the
categories of 1-morphisms are graded additive functors and its two comparison isomorphisms
have degree zero. -/
theorem isAdditivePseudofunctor_iff [G : Grading B] [G' : Grading C] (F : Pseudofunctor B C) :
    G.IsAdditivePseudofunctor G' F ↔
      (∀ a b : B, ∃ F' : GradedAdditiveFunctor (a ⟶ b) (F.obj a ⟶ F.obj b),
        F'.toFunctor = F.mapFunctor a b) ∧
      (∀ a : B, (F.mapId a).hom ∈ G'.deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0) ∧
      ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
        (F.mapComp f g).hom ∈ G'.deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0 := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, h.mapId_hom_mem, h.mapComp_hom_mem⟩
    have := h.additive a b
    exact ⟨{ toFunctor := F.mapFunctor a b
             map_add := fun η θ => (F.mapFunctor a b).map_add
             map_mem := fun hη => h.map₂_mem hη }, rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun a b => ?_, fun {a b f g s η} hη => ?_, h₂, h₃⟩
    · obtain ⟨⟨F₀, hadd, -⟩, rfl⟩ := h₁ a b
      exact ⟨fun {f g η θ} => hadd η θ⟩
    · obtain ⟨⟨F₀, -, hmem⟩, rfl⟩ := h₁ a b
      exact hmem hη

/-- A graded additive 2-category given by a graded additive structure on each category of
1-morphisms (`Bicategory.IsGradedAdditive`) has a grading with the same homogeneous 2-morphisms,
and is graded additive for it. -/
theorem exists_isAdditive_of_isGradedAdditive [∀ a b : B, GradedAdditive (a ⟶ b)]
    [Bicategory.IsGradedAdditive B] :
    ∃ G : Grading B, G.IsAdditive ∧ ∀ {a b : B} (f g : a ⟶ b) (s : ℤ),
      G.deg f g s = GradedPreadditive.homDeg f g s := by
  let G : Grading B :=
    { whiskerLeft_add := IsLocallyAdditive.whiskerLeft_add
      add_whiskerRight := IsLocallyAdditive.add_whiskerRight
      deg := fun f g s => GradedPreadditive.homDeg f g s
      isInternal := fun f g => GradedPreadditive.isInternal f g
      id_mem := fun f => GradedPreadditive.id_mem f
      comp_mem := fun hη hθ => GradedPreadditive.comp_mem hη hθ
      whiskerLeft_mem := fun f => fun hη => Bicategory.IsGradedAdditive.whiskerLeft_mem f hη
      whiskerRight_mem := fun h hη => Bicategory.IsGradedAdditive.whiskerRight_mem h hη
      associator_hom_mem := Bicategory.IsGradedAdditive.associator_mem
      leftUnitor_hom_mem := Bicategory.IsGradedAdditive.leftUnitor_mem
      rightUnitor_hom_mem := Bicategory.IsGradedAdditive.rightUnitor_mem }
  refine ⟨G, ⟨fun a b => GradedAdditive.hasZeroObject, fun {a b} f g => ?_⟩, fun _ _ _ => rfl⟩
  obtain ⟨c, hc, h₃, h₄, h₁, h₂⟩ := GradedAdditive.exists_bicone f g
  exact ⟨c, hc, h₁, h₂, h₃, h₄⟩

/-- Conversely a grading that is graded additive makes the categories of 1-morphisms graded
additive with the same homogeneous 2-morphisms, and the bicategory a graded additive
2-category in the sense of `Bicategory.IsGradedAdditive`. -/
theorem isGradedAdditive_of_isAdditive [G : Grading B] (h : G.IsAdditive) :
    letI inst : ∀ a b : B, GradedAdditive (a ⟶ b) := fun a b =>
      { toGradedPreadditive := Grading.homGradedPreadditive a b
        hasZeroObject := h.hasZeroObject a b
        exists_bicone := fun f g => by
          obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h.exists_bicone f g
          exact ⟨c, hc, h₃, h₄, h₁, h₂⟩ }
    Bicategory.IsGradedAdditive B := by
  let inst : ∀ a b : B, GradedAdditive (a ⟶ b) := fun a b =>
    { toGradedPreadditive := Grading.homGradedPreadditive a b
      hasZeroObject := h.hasZeroObject a b
      exists_bicone := fun f g => by
        obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := h.exists_bicone f g
        exact ⟨c, hc, h₃, h₄, h₁, h₂⟩ }
  refine
    { homBiproducts := fun a b => ?_
      whiskerLeft_add := G.whiskerLeft_add
      add_whiskerRight := G.add_whiskerRight
      whiskerLeft_mem := fun f => fun hη => G.whiskerLeft_mem f hη
      whiskerRight_mem := fun k _ hη => G.whiskerRight_mem k hη
      associator_mem := G.associator_hom_mem
      leftUnitor_mem := G.leftUnitor_hom_mem
      rightUnitor_mem := G.rightUnitor_hom_mem }
  have := h.hasZeroObject a b
  have := h.hasBinaryBiproducts a b
  have : HasFiniteProducts (a ⟶ b) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end Links

section IntMod

attribute [local instance] singleObjHomPreadditive

/-- The bicategory `B(ℤ-Mod)`: one object, the abelian groups as 1-morphisms, composed by the
tensor product over `ℤ`, and the homomorphisms of groups as 2-morphisms. -/
abbrev IntMod : Type :=
  MonoidalSingleObj (ModuleCat.{0} ℤ)

/-- The grading of `B(ℤ-Mod)` in which every 2-morphism has degree zero. -/
@[instance_reducible]
def intModGrading : Grading IntMod :=
  @trivialGrading _ _ _ (locallyPreadditive_singleObj _)

/-- In `B(ℤ-Mod)` a 2-morphism of a nonzero degree is zero. -/
theorem intModGrading_deg {a b : IntMod} (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g) :
    η ∈ intModGrading.deg f g n ↔ n = 0 ∨ η = 0 :=
  @trivialGrading_deg _ _ _ (locallyPreadditive_singleObj _) _ _ f g n η

/-- The abelian group `ℤ`, as a 1-morphism of `B(ℤ-Mod)`. -/
abbrev intModZ : MonoidalSingleObj.star (ModuleCat.{0} ℤ) ⟶ MonoidalSingleObj.star _ :=
  ModuleCat.of ℤ ℤ

/-- The identity of the abelian group `ℤ` is not zero. -/
theorem id_intModZ_ne_zero : 𝟙 intModZ ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) h
  exact one_ne_zero h1

/-- The bicategory `B(ℤ-Mod)`, with all 2-morphisms of degree zero, is a graded additive
2-category. -/
theorem intModGrading_isAdditive : intModGrading.IsAdditive where
  hasZeroObject _ _ := (inferInstance : Limits.HasZeroObject (ModuleCat.{0} ℤ))
  exists_bicone f g := by
    have hb : HasBinaryBiproducts (ModuleCat.{0} ℤ) := inferInstance
    let c : BinaryBicone f g := @BinaryBiproduct.bicone (ModuleCat.{0} ℤ) _ _ f g
      (hb.has_binary_biproduct f g)
    have hc : c.IsBilimit := @BinaryBiproduct.isBilimit (ModuleCat.{0} ℤ) _ _ f g
      (hb.has_binary_biproduct f g)
    exact ⟨c, ⟨hc⟩, ⟨0, (intModGrading_deg _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (intModGrading_deg _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (intModGrading_deg _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (intModGrading_deg _ _ _ _).2 (Or.inl rfl)⟩⟩

/-- A graded additive 2-category need not have direct sums with injections and projections of
degree zero: in the translation closure of `B(ℤ-Mod)` the 1-morphisms `ℤ{0}` and `ℤ{1}` have a
direct sum, and no direct sum of them has both injections of degree zero. -/
theorem exists_isAdditive_no_degree_zero_bicone :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B), G.IsAdditive ∧ ∃ (a b : B) (f g : a ⟶ b),
        ¬∃ c : BinaryBicone f g, Nonempty c.IsBilimit ∧ c.inl ∈ G.deg f c.pt 0 ∧
          c.inr ∈ G.deg g c.pt 0 ∧ c.fst ∈ G.deg c.pt f 0 ∧ c.snd ∈ G.deg c.pt g 0 := by
  refine ⟨Translated IntMod, inferInstance, inferInstance,
    Translated.grading (G := intModGrading),
    Translated.isAdditive (G := intModGrading) intModGrading_isAdditive,
    ⟨MonoidalSingleObj.star _⟩, ⟨MonoidalSingleObj.star _⟩, Translated.shift intModZ 0,
    Translated.shift intModZ 1, ?_⟩
  rintro ⟨c, -, hl, hr, -, -⟩
  have hl0 : (c.inl : intModZ ⟶ c.pt.1) ≠ 0 := by
    intro h
    apply id_intModZ_ne_zero
    have h1 : (c.inl : intModZ ⟶ c.pt.1) ≫ (c.fst : c.pt.1 ⟶ intModZ) = 𝟙 intModZ := c.inl_fst
    rw [← h1, h, zero_comp]
  have hr0 : (c.inr : intModZ ⟶ c.pt.1) ≠ 0 := by
    intro h
    apply id_intModZ_ne_zero
    have h1 : (c.inr : intModZ ⟶ c.pt.1) ≫ (c.snd : c.pt.1 ⟶ intModZ) = 𝟙 intModZ := c.inr_snd
    rw [← h1, h, zero_comp]
  have h1 : (0 : ℤ) + 0 - c.pt.2 = 0 :=
    ((intModGrading_deg intModZ c.pt.1 _ c.inl).1 hl).resolve_right hl0
  have h2 : (0 : ℤ) + 1 - c.pt.2 = 0 :=
    ((intModGrading_deg intModZ c.pt.1 _ c.inr).1 hr).resolve_right hr0
  omega

/-- The bicategory `B(ℤ-Mod)` with all 2-morphisms of degree zero does not admit translation:
the abelian group `ℤ` has no translate by `1`. -/
theorem intModGrading_not_isAdditiveWithTranslation :
    ¬intModGrading.IsAdditiveWithTranslation := by
  intro h
  obtain ⟨g, e, he⟩ := h.exists_translation intModZ 1
  rcases (intModGrading_deg _ _ _ _).1 he with h1 | h1
  · exact one_ne_zero h1
  · apply id_intModZ_ne_zero
    rw [← e.hom_inv_id, h1, zero_comp]

/-- A graded additive 2-category need not admit translation. -/
theorem exists_isAdditive_not_isAdditiveWithTranslation :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B), G.IsAdditive ∧ ¬G.IsAdditiveWithTranslation :=
  ⟨IntMod, inferInstance, inferInstance, intModGrading, intModGrading_isAdditive,
    intModGrading_not_isAdditiveWithTranslation⟩

/-- The translation closure of `B(ℤ-Mod)`, whose 1-morphisms are the abelian groups placed in
a degree, is a graded additive 2-category with translation. -/
theorem translated_intMod_isAdditiveWithTranslation :
    (Translated.grading (G := intModGrading)).IsAdditiveWithTranslation :=
  Translated.isAdditiveWithTranslation (G := intModGrading) intModGrading_isAdditive

/-- In the translation closure of `B(ℤ-Mod)` a nonzero 2-morphism from `M{t}` to `N{t'}`,
which is any nonzero homomorphism from `M` to `N`, has the degree `t' - t` only. -/
theorem translated_intMod_deg {M N : MonoidalSingleObj.star (ModuleCat.{0} ℤ) ⟶
    MonoidalSingleObj.star (ModuleCat.{0} ℤ)} (t t' n : ℤ)
    (η : Translated.shift M t ⟶ Translated.shift N t') :
    η ∈ (Translated.grading (G := intModGrading)).deg (Translated.shift M t)
        (Translated.shift N t') n ↔ n = t' - t ∨ η = 0 := by
  have h : η ∈ (Translated.grading (G := intModGrading)).deg (Translated.shift M t)
      (Translated.shift N t') n ↔ n + t - t' = 0 ∨ η = 0 :=
    intModGrading_deg M N (n + t - t') η
  rw [h]
  constructor <;> rintro (h' | h') <;> first | exact Or.inr h' | (left; omega)

/-- In the translation closure of `B(ℤ-Mod)` the translates `ℤ{0}` and `ℤ{1}` of `ℤ` are not
isomorphic by an isomorphism of degree zero. -/
theorem translated_intMod_not_iso_deg_zero :
    ¬∃ e : Translated.shift intModZ 0 ≅ Translated.shift intModZ 1,
      e.hom ∈ (Translated.grading (G := intModGrading)).deg _ _ 0 := by
  rintro ⟨e, he⟩
  rcases (translated_intMod_deg 0 1 0 e.hom).1 he with h | h
  · omega
  · apply id_intModZ_ne_zero
    have h1 := e.hom_inv_id
    rw [h, zero_comp] at h1
    exact h1.symm

/-- The identity 2-functor of `B(ℤ-Mod)` is a graded additive 2-functor. -/
theorem id_intMod_isAdditivePseudofunctor :
    intModGrading.IsAdditivePseudofunctor intModGrading (Pseudofunctor.id IntMod) :=
  .id intModGrading

attribute [local instance] prodHomPreadditive

/-- Zero 1-morphisms and direct sums of 1-morphisms do not make a graded bicategory graded
additive: the injections and projections have to be homogeneous.  In the product of `B(ℤ-Mod)`
and its translation closure every category of 1-morphisms has a zero object and binary
biproducts, and the pairs `(ℤ, ℤ{0})` and `(ℤ, ℤ{1})` have no direct sum with homogeneous
injections. -/
theorem exists_biproducts_not_isAdditive :
    ∃ (B : Type) (_ : Bicategory.{0, 1} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B), (∀ a b : B, Limits.HasZeroObject (a ⟶ b)) ∧
        (∀ a b : B, HasBinaryBiproducts (a ⟶ b)) ∧ ¬G.IsAdditive := by
  have hT := Translated.isAdditive (G := intModGrading) intModGrading_isAdditive
  refine ⟨IntMod × Translated IntMod, inferInstance, prodHomPreadditive,
    prodGrading intModGrading (Translated.grading (G := intModGrading)), fun x y => ?_,
    fun x y => ?_, fun h => ?_⟩
  · exact prod_hasZeroObject x y (intModGrading_isAdditive.hasZeroObject _ _)
      (hT.hasZeroObject _ _)
  · exact prod_hasBinaryBiproducts x y (intModGrading_isAdditive.hasBinaryBiproducts _ _)
      (hT.hasBinaryBiproducts _ _)
  · obtain ⟨c, -, ⟨s, hl⟩, ⟨t, hr⟩, -, -⟩ := h.exists_bicone
      (a := (MonoidalSingleObj.star _, ⟨MonoidalSingleObj.star _⟩))
      (b := (MonoidalSingleObj.star _, ⟨MonoidalSingleObj.star _⟩))
      (intModZ, Translated.shift intModZ 0) (intModZ, Translated.shift intModZ 1)
    rw [mem_prodGrading_deg] at hl hr
    have hl1 : (c.inl.1 : intModZ ⟶ c.pt.1) ≠ 0 := by
      intro h0
      apply id_intModZ_ne_zero
      have h1 : (c.inl.1 : intModZ ⟶ c.pt.1) ≫ (c.fst.1 : c.pt.1 ⟶ intModZ) = 𝟙 intModZ :=
        (Prod.ext_iff.1 c.inl_fst).1
      rw [← h1, h0, zero_comp]
    have hl2 : (c.inl.2 : intModZ ⟶ c.pt.2.1) ≠ 0 := by
      intro h0
      apply id_intModZ_ne_zero
      have h1 : (c.inl.2 : intModZ ⟶ c.pt.2.1) ≫ (c.fst.2 : c.pt.2.1 ⟶ intModZ) = 𝟙 intModZ :=
        (Prod.ext_iff.1 c.inl_fst).2
      rw [← h1, h0, zero_comp]
    have hr1 : (c.inr.1 : intModZ ⟶ c.pt.1) ≠ 0 := by
      intro h0
      apply id_intModZ_ne_zero
      have h1 : (c.inr.1 : intModZ ⟶ c.pt.1) ≫ (c.snd.1 : c.pt.1 ⟶ intModZ) = 𝟙 intModZ :=
        (Prod.ext_iff.1 c.inr_snd).1
      rw [← h1, h0, zero_comp]
    have hr2 : (c.inr.2 : intModZ ⟶ c.pt.2.1) ≠ 0 := by
      intro h0
      apply id_intModZ_ne_zero
      have h1 : (c.inr.2 : intModZ ⟶ c.pt.2.1) ≫ (c.snd.2 : c.pt.2.1 ⟶ intModZ) = 𝟙 intModZ :=
        (Prod.ext_iff.1 c.inr_snd).2
      rw [← h1, h0, zero_comp]
    have hs : s = 0 := ((intModGrading_deg intModZ c.pt.1 s c.inl.1).1 hl.1).resolve_right hl1
    have ht : t = 0 := ((intModGrading_deg intModZ c.pt.1 t c.inr.1).1 hr.1).resolve_right hr1
    have h1 : s + 0 - c.pt.2.2 = 0 :=
      ((intModGrading_deg intModZ c.pt.2.1 _ c.inl.2).1 hl.2).resolve_right hl2
    have h2 : t + 1 - c.pt.2.2 = 0 :=
      ((intModGrading_deg intModZ c.pt.2.1 _ c.inr.2).1 hr.2).resolve_right hr2
    omega

end IntMod

section Ring

/-- Translation alone does not make a graded bicategory graded additive with translation:
the bicategory of the shifted copies of `ℤ[T, T⁻¹]` has all translates and no zero
1-morphism. -/
theorem exists_translation_not_isAdditiveWithTranslation :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B),
      (∀ {a b : B} (f : a ⟶ b) (m : ℤ), ∃ (g : a ⟶ b) (e : f ≅ g), e.hom ∈ G.deg f g m) ∧
        ¬G.IsAdditiveWithTranslation := by
  refine ⟨ShiftBicat (LaurentPolynomial ℤ) 0, inferInstance, inferInstance,
    laurentShiftGrading, fun {a b} f m => ?_, fun h => ?_⟩
  · refine ⟨⟨f.n + m⟩, ShiftBicat.oneIso _ _, ?_⟩
    show (1 : LaurentPolynomial ℤ) ∈ AddMonoidAlgebra.grade ℤ (m + f.n - (f.n + m))
    have e : (0 : ℤ) = m + f.n - (f.n + m) := by ring
    exact e ▸ (SetLike.GradedOne.one_mem :
      (1 : LaurentPolynomial ℤ) ∈ (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ _) 0)
  · obtain ⟨⟨Z, hZ⟩⟩ := h.hasZeroObject (ShiftBicat.star _ 0) (ShiftBicat.star _ 0)
    have h1 : (1 : LaurentPolynomial ℤ) = 0 := (IsZero.iff_id_eq_zero Z).1 hZ
    exact one_ne_zero h1

/-- The one-object bicategory of the Laurent polynomials, graded by the exponent, is not
graded additive: its only 1-morphism is not zero. -/
theorem laurentGrading_not_isAdditive : ¬laurentGrading.IsAdditive := by
  intro h
  obtain ⟨⟨Z, hZ⟩⟩ := h.hasZeroObject (RingBicat.star _) (RingBicat.star _)
  have h1 : (1 : LaurentPolynomial ℤ) = 0 := (IsZero.iff_id_eq_zero Z).1 hZ
  exact one_ne_zero h1

/-- The identity of the one-object bicategory of `ℤ[T, T⁻¹]` with its comparison isomorphisms
changed by a unit `t` is a graded additive 2-functor exactly when `t` has degree zero. -/
theorem twist_isAdditivePseudofunctor_iff (t : (LaurentPolynomial ℤ)ˣ) :
    laurentGrading.IsAdditivePseudofunctor laurentGrading (RingBicat.twist t) ↔
      (t : LaurentPolynomial ℤ) ∈ AddMonoidAlgebra.grade ℤ 0 := by
  constructor
  · intro h
    exact h.mapComp_hom_mem (RingBicat.one _) (RingBicat.one _)
  · intro ht
    have ht' : ((RingBicat.twist t).mapComp (RingBicat.one _) (RingBicat.one _)).hom ∈
        laurentGrading.deg _ _ 0 := ht
    exact ⟨fun _ _ => ⟨rfl⟩, fun h => h,
      fun _ => @Grading.inv_mem _ _ _ laurentGrading _ _ _ _
        ((RingBicat.twist t).mapComp (RingBicat.one _) (RingBicat.one _)) ht',
      fun _ _ => ht⟩

/-- The Laurent monomial `T`, as a unit of `ℤ[T, T⁻¹]`. -/
noncomputable def laurentUnitT : (LaurentPolynomial ℤ)ˣ :=
  Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
    (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])

/-- The identity of the one-object bicategory of `ℤ[T, T⁻¹]` with its comparison isomorphisms
changed by the sign `-1` is a graded additive 2-functor whose comparison isomorphisms are not
identities. -/
theorem twist_neg_one_isAdditivePseudofunctor :
    laurentGrading.IsAdditivePseudofunctor laurentGrading (RingBicat.twist (-1)) :=
  (twist_isAdditivePseudofunctor_iff (-1)).2
    (neg_mem (SetLike.GradedOne.one_mem :
      (1 : LaurentPolynomial ℤ) ∈ (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ _) 0))

/-- The identity of the one-object bicategory of `ℤ[T, T⁻¹]` with its comparison isomorphisms
changed by `T` is additive and preserves the degrees of 2-morphisms, and is not a graded
additive 2-functor: its comparison isomorphisms have degree `1`. -/
theorem twist_T_not_isAdditivePseudofunctor :
    ¬laurentGrading.IsAdditivePseudofunctor laurentGrading (RingBicat.twist laurentUnitT) := by
  rw [twist_isAdditivePseudofunctor_iff]
  intro h
  exact one_ne_zero ((LaurentPolynomial.T_mem_grade_iff 1 0).1 h)

/-- A pseudofunctor that is additive and preserves the degrees of 2-morphisms need not be a
graded additive 2-functor: the comparison isomorphisms must have degree zero. -/
theorem exists_map₂_mem_not_isAdditivePseudofunctor :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (F : Pseudofunctor B B), (∀ a b : B, (F.mapFunctor a b).Additive) ∧
        (∀ {a b : B} {f g : a ⟶ b} {s : ℤ} {η : f ⟶ g},
          η ∈ G.deg f g s → F.map₂ η ∈ G.deg (F.map f) (F.map g) s) ∧
        ¬G.IsAdditivePseudofunctor G F :=
  ⟨RingBicat (LaurentPolynomial ℤ), inferInstance, inferInstance, laurentGrading,
    RingBicat.twist laurentUnitT, fun _ _ => ⟨rfl⟩, fun h => h,
    twist_T_not_isAdditivePseudofunctor⟩

/-- The identity 2-functor does not respect degrees when the degrees of the target are
negated: it is not a graded additive 2-functor from a graded bicategory to the same
bicategory with the negated grading, in general. -/
theorem exists_id_not_isAdditivePseudofunctor_neg :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B), ¬G.IsAdditivePseudofunctor G.neg (Pseudofunctor.id B) := by
  refine ⟨RingBicat (LaurentPolynomial ℤ), inferInstance, inferInstance, laurentGrading,
    fun h => ?_⟩
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ∈ AddMonoidAlgebra.grade ℤ (-1) :=
    h.map₂_mem (laurentGrading_T_mem 1)
  have h2 := (LaurentPolynomial.T_mem_grade_iff 1 (-1)).1 h1
  omega

/-- A pseudofunctor that preserves the degrees of 2-morphisms and has comparison isomorphisms
of degree zero need not be a graded additive 2-functor: it must be additive on 2-morphisms.
The squaring of 2-morphisms of the one-object bicategory of `ℤ` is not. -/
theorem exists_map₂_mem_not_additive :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (F : Pseudofunctor B B),
        (∀ {a b : B} {f g : a ⟶ b} {s : ℤ} {η : f ⟶ g},
          η ∈ G.deg f g s → F.map₂ η ∈ G.deg (F.map f) (F.map g) s) ∧
        (∀ a : B, (F.mapId a).hom ∈ G.deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0) ∧
        (∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
          (F.mapComp f g).hom ∈ G.deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0) ∧
        ¬G.IsAdditivePseudofunctor G F := by
  refine ⟨RingBicat ℤ, inferInstance, inferInstance, trivialGrading (RingBicat ℤ),
    RingBicat.square, fun {a b f g s η} hη => ?_, fun a => ?_, fun f g => ?_, fun h => ?_⟩
  · rw [trivialGrading_deg] at hη ⊢
    rcases hη with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [h]
      exact mul_zero (0 : ℤ)
  · exact (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)
  · exact (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)
  · have h1 := (h.additive (RingBicat.star ℤ) (RingBicat.star ℤ)).map_add
      (f := RingBicat.cell (1 : ℤ)) (g := RingBicat.cell (1 : ℤ))
    have h2 : ((1 + 1) * (1 + 1) : ℤ) = 1 * 1 + 1 * 1 := h1
    omega

/-- A pseudofunctor of a graded bicategory to itself preserves degrees: it preserves the
degrees of 2-morphisms, and its comparison isomorphisms with the identities and with the
composites have degree zero. -/
def PreservesDegrees {B : Type} [Bicategory.{0, 0} B] [∀ a b : B, Preadditive (a ⟶ b)]
    (G : Grading B) (F : Pseudofunctor B B) : Prop :=
  (∀ {a b : B} {f g : a ⟶ b} {s : ℤ} {η : f ⟶ g},
    η ∈ G.deg f g s → F.map₂ η ∈ G.deg (F.map f) (F.map g) s) ∧
  (∀ a : B, (F.mapId a).hom ∈ G.deg (F.map (𝟙 a)) (𝟙 (F.obj a)) 0) ∧
  ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    (F.mapComp f g).hom ∈ G.deg (F.map (f ≫ g)) (F.map f ≫ F.map g) 0

/-- The same in short: a pseudofunctor that preserves degrees need not be a graded additive
2-functor, since it need not be additive on 2-morphisms. -/
theorem exists_preservesDegrees_not_isAdditivePseudofunctor :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (F : Pseudofunctor B B),
        PreservesDegrees G F ∧ ¬G.IsAdditivePseudofunctor G F := by
  obtain ⟨B, i₁, i₂, G, F, h₁, h₂, h₃, hn⟩ := exists_map₂_mem_not_additive
  exact ⟨B, i₁, i₂, G, F, ⟨fun hη => h₁ hη, h₂, fun f g => h₃ f g⟩, hn⟩

end Ring

end CategoryTheory.Bicategory
