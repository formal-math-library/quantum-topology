/-
Adjunctions give binary adjunction data in every bicategory with the same composition functors.
-/
import Canon.Lemmas.BraidedDualizability.ThreeCells.Propagation
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarForcing
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Binary data of adjunctions

A binary comparison of bicategories carries objects and has equivalences of hom categories that
are compatible with identities and, naturally, with composites; associators and unitors are not
compared. An adjunction in the source gives a unit and a counit in the target with the
properties `IsBinaryAdjunction`.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u w' v' u'

/-- Equivalences of hom categories that respect identities and, naturally, binary composites. -/
structure BinaryComparison (B₀ : Type u) [Bicategory.{w, v} B₀] (B : Type u')
    [Bicategory.{w', v'} B] where
  /-- The map of objects. -/
  obj : B₀ → B
  /-- The functors on hom categories. -/
  hom : ∀ a b : B₀, (a ⟶ b) ⥤ (obj a ⟶ obj b)
  /-- They are equivalences. -/
  isEquivalence : ∀ a b, (hom a b).IsEquivalence
  /-- Identities go to identities. -/
  idIso : ∀ a, (hom a a).obj (𝟙 a) ≅ 𝟙 (obj a)
  /-- Composites go to composites. -/
  compIso : ∀ {a b c : B₀} (f : a ⟶ b) (g : b ⟶ c),
    (hom a c).obj (f ≫ g) ≅ (hom a b).obj f ≫ (hom b c).obj g
  /-- Composites are compared naturally in the first factor. -/
  map_whiskerRight : ∀ {a b c : B₀} {f f' : a ⟶ b} (θ : f ⟶ f') (g : b ⟶ c),
    (hom a c).map (θ ▷ g) ≫ (compIso f' g).hom =
      (compIso f g).hom ≫ (hom a b).map θ ▷ (hom b c).obj g
  /-- Composites are compared naturally in the second factor. -/
  map_whiskerLeft : ∀ {a b c : B₀} (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g'),
    (hom a c).map (f ◁ θ) ≫ (compIso f g').hom =
      (compIso f g).hom ≫ (hom a b).obj f ◁ (hom b c).map θ

section Source

variable {B₀ : Type u} [Bicategory.{w, v} B₀] {a b : B₀} {f : a ⟶ b} {g : b ⟶ a}
  (adj : Bicategory.Adjunction f g)

include adj

/-- A whiskered 2-morphism followed by the counit: the adjunct on the left. -/
theorem bijective_whiskerLeft_counit (f' : a ⟶ b) :
    Function.Bijective fun j : f' ⟶ f => g ◁ j ≫ adj.counit := by
  have e : (fun j : f' ⟶ f => g ◁ j ≫ adj.counit) =
      fun j => adj.homEquiv₁ (j ≫ (ρ_ f).inv) := by
    funext j
    rw [Adjunction.homEquiv₁_apply]
    bicategory
  rw [e]
  refine adj.homEquiv₁.bijective.comp ⟨fun _ _ h => (cancel_mono _).1 h, fun j => ?_⟩
  exact ⟨j ≫ (ρ_ f).hom, by simp⟩

variable [∀ a b : B₀, Preadditive (a ⟶ b)]

/-- The counit detects zero. -/
theorem eq_zero_of_whiskerLeft_counit (e : f ⟶ f)
    (h : f ◁ (g ◁ e ≫ adj.counit) = 0) : e = 0 := by
  have : e = 𝟙 f ⊗≫ (adj.unit ▷ f ⊗≫ f ◁ (g ◁ e ≫ adj.counit)) ⊗≫ 𝟙 f := by
    calc e = e ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 f := by
          rw [adj.left_triangle]; bicategory
      _ = 𝟙 f ⊗≫ ((𝟙 a) ◁ e ≫ adj.unit ▷ f) ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 f := by
          simp only [leftZigzag]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [this, h]
  simp [bicategoricalComp]

/-- The unit detects zero. -/
theorem eq_zero_of_whiskerRight_unit (e : f ⟶ f)
    (h : (adj.unit ≫ e ▷ g) ▷ f = 0) : e = 0 := by
  have : e = 𝟙 f ⊗≫ ((adj.unit ≫ e ▷ g) ▷ f ⊗≫ f ◁ adj.counit) ⊗≫ 𝟙 f := by
    calc e = 𝟙 f ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e := by
          rw [adj.left_triangle]; bicategory
      _ = 𝟙 f ⊗≫ adj.unit ▷ f ⊗≫ (f ◁ adj.counit ≫ e ▷ 𝟙 b) ⊗≫ 𝟙 f := by
          simp only [leftZigzag]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [this, h]
  simp [bicategoricalComp]

end Source

variable {B₀ : Type u} [Bicategory.{w, v} B₀] {B : Type u'} [Bicategory.{w', v'} B]
  (Φ : BinaryComparison B₀ B) {a b : B₀} {f : a ⟶ b} {g : b ⟶ a}

/-- The unit that a binary comparison gives. -/
def BinaryComparison.unit (η : 𝟙 a ⟶ f ≫ g) :
    𝟙 (Φ.obj a) ⟶ (Φ.hom a b).obj f ≫ (Φ.hom b a).obj g :=
  (Φ.idIso a).inv ≫ (Φ.hom a a).map η ≫ (Φ.compIso f g).hom

/-- The counit that a binary comparison gives. -/
def BinaryComparison.counit (ε : g ≫ f ⟶ 𝟙 b) :
    (Φ.hom b a).obj g ≫ (Φ.hom a b).obj f ⟶ 𝟙 (Φ.obj b) :=
  (Φ.compIso g f).inv ≫ (Φ.hom b b).map ε ≫ (Φ.idIso b).hom

variable [∀ a b : B₀, Preadditive (a ⟶ b)] [∀ x y : B, Preadditive (x ⟶ y)]
  [∀ a b : B₀, (Φ.hom a b).Additive]

/-- An adjunction gives binary data in the target of a comparison. -/
theorem BinaryComparison.isBinaryAdjunction (adj : Bicategory.Adjunction f g) :
    IsBinaryAdjunction (Φ.unit adj.unit) (Φ.counit adj.counit) := by
  have := Φ.isEquivalence
  refine ⟨fun F => ?_, fun G => ?_, fun F => ?_, fun e he => ?_, fun e he => ?_⟩
  · let f₁ := (Φ.hom a b).objPreimage F
    let i : (Φ.hom a b).obj f₁ ≅ F := (Φ.hom a b).objObjPreimageIso F
    have key : ∀ j : f ⟶ f₁, Φ.unit adj.unit ≫ ((Φ.hom a b).map j ≫ i.hom) ▷ _ =
        (Φ.idIso a).inv ≫ (Φ.hom a a).map (adj.unit ≫ j ▷ g) ≫ (Φ.compIso f₁ g).hom ≫
          i.hom ▷ _ := by
      intro j
      simp only [BinaryComparison.unit, comp_whiskerRight, assoc, Functor.map_comp,
        reassoc_of% Φ.map_whiskerRight]
    constructor
    · intro p q hpq
      obtain ⟨p', hp⟩ := (Φ.hom a b).map_surjective (p ≫ i.inv)
      obtain ⟨q', hq⟩ := (Φ.hom a b).map_surjective (q ≫ i.inv)
      obtain rfl : p = (Φ.hom a b).map p' ≫ i.hom := by simp [hp]
      obtain rfl : q = (Φ.hom a b).map q' ≫ i.hom := by simp [hq]
      simp only [key, cancel_epi, ← assoc, cancel_mono] at hpq
      rw [(adj.unit_comp_whiskerRight_bijective (h := f₁)).1 ((Φ.hom a a).map_injective hpq)]
    · intro ψ
      obtain ⟨ψ', hψ⟩ := (Φ.hom a a).map_surjective
        ((Φ.idIso a).hom ≫ ψ ≫ i.inv ▷ _ ≫ (Φ.compIso f₁ g).inv)
      obtain ⟨j, hj⟩ := (adj.unit_comp_whiskerRight_bijective (h := f₁)).2 ψ'
      refine ⟨(Φ.hom a b).map j ≫ i.hom, ?_⟩
      dsimp only at hj ⊢
      rw [key, hj, hψ]
      simp
  · let g₁ := (Φ.hom b a).objPreimage G
    let i : (Φ.hom b a).obj g₁ ≅ G := (Φ.hom b a).objObjPreimageIso G
    have key : ∀ j : g ⟶ g₁, Φ.unit adj.unit ≫ _ ◁ ((Φ.hom b a).map j ≫ i.hom) =
        (Φ.idIso a).inv ≫ (Φ.hom a a).map (adj.unit ≫ f ◁ j) ≫ (Φ.compIso f g₁).hom ≫
          _ ◁ i.hom := by
      intro j
      simp only [BinaryComparison.unit, Bicategory.whiskerLeft_comp, assoc, Functor.map_comp,
        reassoc_of% Φ.map_whiskerLeft]
    constructor
    · intro p q hpq
      obtain ⟨p', hp⟩ := (Φ.hom b a).map_surjective (p ≫ i.inv)
      obtain ⟨q', hq⟩ := (Φ.hom b a).map_surjective (q ≫ i.inv)
      obtain rfl : p = (Φ.hom b a).map p' ≫ i.hom := by simp [hp]
      obtain rfl : q = (Φ.hom b a).map q' ≫ i.hom := by simp [hq]
      simp only [key, cancel_epi, ← assoc, cancel_mono] at hpq
      rw [(adj.unit_comp_whiskerLeft_bijective g₁).1 ((Φ.hom a a).map_injective hpq)]
    · intro ψ
      obtain ⟨ψ', hψ⟩ := (Φ.hom a a).map_surjective
        ((Φ.idIso a).hom ≫ ψ ≫ _ ◁ i.inv ≫ (Φ.compIso f g₁).inv)
      obtain ⟨j, hj⟩ := (adj.unit_comp_whiskerLeft_bijective g₁).2 ψ'
      refine ⟨(Φ.hom b a).map j ≫ i.hom, ?_⟩
      dsimp only at hj ⊢
      rw [key, hj, hψ]
      simp
  · let f₁ := (Φ.hom a b).objPreimage F
    let i : (Φ.hom a b).obj f₁ ≅ F := (Φ.hom a b).objObjPreimageIso F
    intro ψ
    obtain ⟨ψ', hψ⟩ := (Φ.hom b b).map_surjective
      ((Φ.compIso g f₁).hom ≫ _ ◁ i.hom ≫ ψ ≫ (Φ.idIso b).inv)
    obtain ⟨j, hj⟩ := (bijective_whiskerLeft_counit adj f₁).2 ψ'
    refine ⟨i.inv ≫ (Φ.hom a b).map j, ?_⟩
    dsimp only at hj ⊢
    have hnat : (Φ.hom b a).obj g ◁ (Φ.hom a b).map j ≫ (Φ.compIso g f).inv =
        (Φ.compIso g f₁).inv ≫ (Φ.hom b b).map (g ◁ j) := by
      rw [Iso.eq_inv_comp, ← assoc, ← Φ.map_whiskerLeft, assoc, Iso.hom_inv_id, comp_id]
    simp only [BinaryComparison.counit, Bicategory.whiskerLeft_comp, assoc,
      reassoc_of% hnat, ← Functor.map_comp_assoc, hj, hψ]
    simp
  · obtain ⟨e', rfl⟩ := (Φ.hom a b).map_surjective e
    suffices e' = 0 by rw [this, Functor.map_zero]
    refine eq_zero_of_whiskerLeft_counit adj e' ((Φ.hom a b).map_injective ?_)
    have h1 : (Φ.hom b a).obj g ◁ (Φ.hom a b).map e' ≫ Φ.counit adj.counit =
        (Φ.compIso g f).inv ≫ (Φ.hom b b).map (g ◁ e' ≫ adj.counit) ≫ (Φ.idIso b).hom := by
      rw [Functor.map_comp, assoc, Iso.eq_inv_comp, ← assoc, ← Φ.map_whiskerLeft]
      simp [BinaryComparison.counit]
    have h2 : (Φ.hom a b).obj f ◁ (Φ.hom b b).map (g ◁ e' ≫ adj.counit) = 0 := by
      rw [h1, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp] at he
      rw [← cancel_epi ((Φ.hom a b).obj f ◁ (Φ.compIso g f).inv),
        ← cancel_mono ((Φ.hom a b).obj f ◁ (Φ.idIso b).hom)]
      simpa using he
    rw [Functor.map_zero, ← cancel_mono (Φ.compIso f (𝟙 b)).hom, Φ.map_whiskerLeft, h2,
      Limits.comp_zero, Limits.zero_comp]
  · obtain ⟨e', rfl⟩ := (Φ.hom a b).map_surjective e
    suffices e' = 0 by rw [this, Functor.map_zero]
    refine eq_zero_of_whiskerRight_unit adj e' ((Φ.hom a b).map_injective ?_)
    have h1 : Φ.unit adj.unit ≫ (Φ.hom a b).map e' ▷ (Φ.hom b a).obj g =
        (Φ.idIso a).inv ≫ (Φ.hom a a).map (adj.unit ≫ e' ▷ g) ≫ (Φ.compIso f g).hom := by
      simp only [BinaryComparison.unit, assoc, Functor.map_comp, Φ.map_whiskerRight]
    have h2 : (Φ.hom a a).map (adj.unit ≫ e' ▷ g) ▷ (Φ.hom a b).obj f = 0 := by
      rw [h1, comp_whiskerRight, comp_whiskerRight] at he
      rw [← cancel_epi ((Φ.idIso a).inv ▷ (Φ.hom a b).obj f),
        ← cancel_mono ((Φ.compIso f g).hom ▷ (Φ.hom a b).obj f)]
      simpa using he
    rw [Functor.map_zero, ← cancel_mono (Φ.compIso (f ≫ g) f).hom, Φ.map_whiskerRight, h2,
      Limits.comp_zero, Limits.zero_comp]

end BraidedDualizability.ThreeCells
