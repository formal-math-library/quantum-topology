/-
Adjoints of the 1-morphisms out of and into an object with braided endomorphisms.
-/
import Canon.Lemmas.BraidedDualizability.ThreeCells.Propagation

/-!
# Adjoints at an object with braided endomorphisms

In a linear bicategory with binary adjunction data on both sides for every 1-morphism, let the
endomorphisms of an object form a braided category of bounded growth. Then they all have
adjoints, and so have all 1-morphisms out of the object and into it.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- Additive whiskerings make endomorphism categories monoidal preadditive. -/
theorem monoidalPreadditive_end_of_additive
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h), f ◁ (η + θ) = f ◁ η + f ◁ θ)
    (hr : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c), (η + θ) ▷ h = η ▷ h + θ ▷ h)
    (a : B) : MonoidalPreadditive (a ⟶ a) where
  whiskerLeft_zero {X Y Z} := by
    refine add_right_cancel (b := X ◁ (0 : Y ⟶ Z)) ?_
    exact ((zero_add _).trans ((congrArg (X ◁ ·) (add_zero (0 : Y ⟶ Z)).symm).trans
      (hl X 0 0))).symm
  zero_whiskerRight {X Y Z} := by
    refine add_right_cancel (b := (0 : Y ⟶ Z) ▷ X) ?_
    exact ((zero_add _).trans ((congrArg (· ▷ X) (add_zero (0 : Y ⟶ Z)).symm).trans
      (hr 0 0 X))).symm
  whiskerLeft_add f g := hl _ f g
  add_whiskerRight f g := hr f g _

/-- **Adjoints out of and into an object with braided endomorphisms of bounded growth.** -/
theorem exists_adjoints_of_braided
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h), f ◁ (η + θ) = f ◁ η + f ◁ θ)
    (hr : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c), (η + θ) ▷ h = η ▷ h + θ ▷ h)
    (hfin : ∀ {a b : B} (f : a ⟶ b), FiniteDimensional k (f ⟶ f))
    (hbin : ∀ {a b : B} (f : a ⟶ b),
      ∃ (g : b ⟶ a) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b), IsBinaryAdjunction η ε)
    (hbin' : ∀ {a b : B} (g : b ⟶ a),
      ∃ (f : a ⟶ b) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b), IsBinaryAdjunction η ε)
    {a : B} [BraidedCategory (a ⟶ a)]
    (hreg : ∀ {F G : a ⟶ a} (t : F ⟶ G), ∃ s, t ≫ s ≫ t = t)
    (F : (a ⟶ a) ⥤ ModuleCat k) [F.Additive] [F.Faithful]
    [∀ Z, FiniteDimensional k (F.obj Z)]
    (hgrowth : ∀ G x : a ⟶ a, ∃ c : ℕ, ∀ (Z : a ⟶ a) (e : Z ⟶ Z),
      Module.finrank k (LinearMap.range (F.map (G ◁ x ◁ e)).hom) ≤
        c * Module.finrank k (LinearMap.range (F.map e).hom))
    (c : B) : (∀ f : a ⟶ c, IsLeftAdjoint f ∧ IsRightAdjoint f) ∧
      ∀ f : c ⟶ a, IsLeftAdjoint f ∧ IsRightAdjoint f := by
  have := monoidalPreadditive_end_of_additive hl hr a
  have hl₀ : ∀ {a b c : B} (f : a ⟶ b) (g h : b ⟶ c), f ◁ (0 : g ⟶ h) = 0 := fun f g h => by
    refine add_right_cancel (b := f ◁ (0 : g ⟶ h)) ?_
    rw [← hl, add_zero, zero_add]
  have hr₀ : ∀ {a b c : B} (f g : a ⟶ b) (h : b ⟶ c), (0 : f ⟶ g) ▷ h = 0 := fun f g h => by
    refine add_right_cancel (b := (0 : f ⟶ g) ▷ h) ?_
    rw [← hr, add_zero, zero_add]
  -- endomorphisms of `a`
  have hleft : ∀ x : a ⟶ a, IsLeftAdjoint x := fun x => by
    obtain ⟨G, η, ε, h⟩ := hbin x
    obtain ⟨n, hn⟩ := hgrowth G x
    have := hfin x
    exact isLeftAdjoint_of_braided h (fun φ => hreg φ) F n fun Z e _ => hn Z e
  have hright : ∀ A : a ⟶ a, IsRightAdjoint A := fun A => by
    obtain ⟨L, η, ε, h⟩ := hbin' A
    have := hleft L
    exact isRightAdjoint_of_unit η h.unit_left
  -- morphisms out of and into `a`
  have hout : ∀ {c : B} (f : a ⟶ c), IsLeftAdjoint f := fun f => by
    obtain ⟨g, η, ε, h⟩ := hbin f
    have := hfin f
    exact isLeftAdjoint_of_source (k := k) hl₀ hright h
  have hin : ∀ {c : B} (f : c ⟶ a), IsLeftAdjoint f := fun f => by
    obtain ⟨g, η, ε, h⟩ := hbin f
    have := hfin f
    exact isLeftAdjoint_of_target (k := k) hr₀ hright h
  refine ⟨fun f => ⟨hout f, ?_⟩, fun f => ⟨hin f, ?_⟩⟩
  · obtain ⟨L, η, ε, h⟩ := hbin' f
    have := hin L
    exact isRightAdjoint_of_unit η h.unit_left
  · obtain ⟨L, η, ε, h⟩ := hbin' f
    have := hout L
    exact isRightAdjoint_of_unit η h.unit_left

end BraidedDualizability.ThreeCells
