/-
Squares of lax triangles between composable pairs, read as conjugations.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.ReflectConjugate
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Conjugations from squares of lax triangles

Let two composable lax triangles under an object `o`, between 1-morphisms out of `o` whose first
and last is one invertible `F`, be carried by strong arrows to two others. Then the ends of these
arrows are equivalences by which the 1-morphisms of the first pair are conjugates of those of the
second, and the cell with the pasting of the first pair is carried by these conjugations to the
conjugate of that of the second. Where the two triangles of either pair factor through one
1-morphism between the ends, these 1-morphisms are conjugates too, and so are the two halves.
A pseudofunctor moves the first pair to its image.

* `FusionFieldTheory.BicatCoslice.exists_conjugate_of_squares`: in one bicategory.
* `FusionFieldTheory.BicatCoslice.exists_conjugateMap_of_squares`: for images.
* `FusionFieldTheory.BicatCoslice.HasConjugateHalves`: halves carried to conjugates.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart (IsInvertible)

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {o a b p q : B}

/-- Two cells with one whiskering by an invertible 1-morphism agree. -/
theorem cell_eq_of_whiskerLeft_eq {F : o ⟶ a} (hF : IsInvertible F) {x : B} {f g : a ⟶ x}
    {η θ : f ⟶ g} (h : F ◁ η = F ◁ θ) : η = θ := by
  obtain ⟨F', ⟨i⟩, ⟨j⟩⟩ := hF
  have := (precompEquivalenceOfIso i j x).isEquivalence_functor
  let W := (Bicategory.precomposing o a x).obj F
  have : W.IsEquivalence := this
  exact W.map_injective h

/-- Conjugations by equivalences in squares with the whole cell over that of the conjugate. -/
theorem conjugation_of_whiskerRight (e₀ : Bicategory.Equivalence a p)
    (e₁ : Bicategory.Equivalence b q) {g₁ : a ⟶ b} {g₂ : b ⟶ a} {c : p ⟶ q} {d : q ⟶ p}
    (θ₁ : g₁ ≫ e₁.hom ≅ e₀.hom ≫ c) (θ₂ : g₂ ≫ e₀.hom ≅ e₁.hom ≫ d) (ψ : g₁ ≫ g₂ ⟶ 𝟙 a)
    (K : c ≫ d ⟶ 𝟙 p)
    (h : ψ ▷ e₀.hom ≫ (λ_ e₀.hom).hom = (α_ _ _ _).hom ≫ g₁ ◁ θ₂.hom ≫ (α_ _ _ _).inv ≫
      θ₁.hom ▷ d ≫ (α_ _ _ _).hom ≫ e₀.hom ◁ K ≫ (ρ_ e₀.hom).hom) :
    ψ ≫ (e₀.unit ≪≫ whiskerLeftIso e₀.hom (λ_ e₀.inv).symm).hom =
      (whiskerRightIso ((ρ_ g₁).symm ≪≫ whiskerLeftIso g₁ e₁.unit ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso θ₁ e₁.inv) g₂ ≪≫
        whiskerLeftIso _ ((ρ_ g₂).symm ≪≫ whiskerLeftIso g₂ e₀.unit ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso θ₂ e₀.inv ≪≫ α_ _ _ _) ≪≫
        conjugateCompIso e₀ e₁ c d).hom ≫ e₀.hom ◁ (K ▷ e₀.inv) := by
  have hz : e₁.unit.hom ▷ e₁.hom ⊗≫ e₁.hom ◁ e₁.counit.hom =
      (λ_ e₁.hom).hom ≫ (ρ_ e₁.hom).inv := e₁.left_triangle_hom
  simp only [conjugateCompIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (g₁ ◁ e₁.unit.hom ⊗≫ θ₁.hom ▷ e₁.inv) ▷ g₂ ⊗≫
        ((e₀.hom ≫ c) ≫ e₁.inv) ◁ (g₂ ◁ e₀.unit.hom ⊗≫ θ₂.hom ▷ e₀.inv) ⊗≫
        (e₀.hom ≫ c) ◁ e₁.counit.hom ▷ (d ≫ e₀.inv) ⊗≫
        e₀.hom ◁ (K ▷ e₀.inv) := by bicategory
    _ = 𝟙 _ ⊗≫ g₁ ◁ e₁.unit.hom ▷ g₂ ⊗≫
        (θ₁.hom ▷ (e₁.inv ≫ g₂ ≫ 𝟙 a) ≫
          (e₀.hom ≫ c) ◁ (e₁.inv ◁ (g₂ ◁ e₀.unit.hom ⊗≫ θ₂.hom ▷ e₀.inv) ⊗≫
            e₁.counit.hom ▷ (d ≫ e₀.inv))) ⊗≫ e₀.hom ◁ (K ▷ e₀.inv) := by bicategory
    _ = 𝟙 _ ⊗≫ g₁ ◁ (e₁.unit.hom ▷ (g₂ ≫ 𝟙 a) ≫
          (e₁.hom ≫ e₁.inv) ◁ (g₂ ◁ e₀.unit.hom ⊗≫ θ₂.hom ▷ e₀.inv)) ⊗≫
        g₁ ◁ e₁.hom ◁ e₁.counit.hom ▷ (d ≫ e₀.inv) ⊗≫ θ₁.hom ▷ (d ≫ e₀.inv) ⊗≫
        e₀.hom ◁ (K ▷ e₀.inv) := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ g₁ ◁ (g₂ ◁ e₀.unit.hom ⊗≫ θ₂.hom ▷ e₀.inv) ⊗≫
        g₁ ◁ (e₁.unit.hom ▷ e₁.hom ⊗≫ e₁.hom ◁ e₁.counit.hom) ▷ (d ≫ e₀.inv) ⊗≫
        θ₁.hom ▷ (d ≫ e₀.inv) ⊗≫ e₀.hom ◁ (K ▷ e₀.inv) := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (g₁ ≫ g₂) ◁ e₀.unit.hom ⊗≫
        ((α_ _ _ _).hom ≫ g₁ ◁ θ₂.hom ≫ (α_ _ _ _).inv ≫ θ₁.hom ▷ d ≫ (α_ _ _ _).hom ≫
          e₀.hom ◁ K ≫ (ρ_ e₀.hom).hom) ▷ e₀.inv ⊗≫ 𝟙 _ := by
      rw [hz]
      bicategory
    _ = 𝟙 _ ⊗≫ ((g₁ ≫ g₂) ◁ e₀.unit.hom ≫ ψ ▷ (e₀.hom ≫ e₀.inv)) ⊗≫ 𝟙 _ := by
      rw [← h]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Where two composable triangles at `F` and two at `G` have squares with the cells `θ₁`, `θ₂`,
the cell with the pasting of the first pair is, after whiskering with the first end, that of the
second moved along these cells. -/
theorem whiskerRight_eq_of_squares {F : o ⟶ a} (hF : IsInvertible F) {G : o ⟶ p} {F₁ : o ⟶ b}
    {G₁ : o ⟶ q} {g₁ : a ⟶ b} {g₂ : b ⟶ a} {c : p ⟶ q} {d : q ⟶ p} {k : a ⟶ p} {l : b ⟶ q}
    {A₁ : F ≫ g₁ ⟶ F₁} {A₂ : F₁ ≫ g₂ ⟶ F} {β : G ≫ c ⟶ G₁} {ε : G₁ ≫ d ⟶ G}
    (κ₀ : F ≫ k ⟶ G) [IsIso κ₀] (κ₁ : F₁ ≫ l ⟶ G₁) {θ₁ : g₁ ≫ l ≅ k ≫ c} {θ₂ : g₂ ≫ k ≅ l ≫ d}
    (hθ₁ : F ◁ θ₁.hom ≫ (α_ _ _ _).inv ≫ κ₀ ▷ c ≫ β = (α_ _ _ _).inv ≫ A₁ ▷ l ≫ κ₁)
    (hθ₂ : F₁ ◁ θ₂.hom ≫ (α_ _ _ _).inv ≫ κ₁ ▷ d ≫ ε = (α_ _ _ _).inv ≫ A₂ ▷ k ≫ κ₀)
    (ψ : g₁ ≫ g₂ ⟶ 𝟙 a) (hψ : F ◁ ψ ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ A₁ ▷ g₂ ≫ A₂)
    (K : c ≫ d ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ d ≫ ε) :
    ψ ▷ k ≫ (λ_ k).hom = (α_ _ _ _).hom ≫ g₁ ◁ θ₂.hom ≫ (α_ _ _ _).inv ≫
      θ₁.hom ▷ d ≫ (α_ _ _ _).hom ≫ k ◁ K ≫ (ρ_ k).hom := by
  refine cell_eq_of_whiskerLeft_eq hF ((cancel_mono κ₀).1 ?_)
  calc
    _ = 𝟙 _ ⊗≫ (F ◁ ψ ≫ (ρ_ F).hom) ▷ k ⊗≫ κ₀ := by bicategory
    _ = 𝟙 _ ⊗≫ A₁ ▷ (g₂ ≫ k) ⊗≫ ((α_ _ _ _).inv ≫ A₂ ▷ k ≫ κ₀) := by
      rw [hψ]
      bicategory
    _ = 𝟙 _ ⊗≫ (A₁ ▷ (g₂ ≫ k) ≫ F₁ ◁ θ₂.hom) ⊗≫ κ₁ ▷ d ⊗≫ ε := by
      rw [← hθ₂]
      bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ g₁) ◁ θ₂.hom ⊗≫ ((α_ _ _ _).inv ≫ A₁ ▷ l ≫ κ₁) ▷ d ⊗≫ ε := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ g₁) ◁ θ₂.hom ⊗≫ (F ◁ θ₁.hom) ▷ d ⊗≫ κ₀ ▷ (c ≫ d) ⊗≫
        ((α_ _ _ _).inv ≫ β ▷ d ≫ ε) := by
      rw [← hθ₁]
      bicategory
    _ = 𝟙 _ ⊗≫ (F ≫ g₁) ◁ θ₂.hom ⊗≫ (F ◁ θ₁.hom) ▷ d ⊗≫
        (κ₀ ▷ (c ≫ d) ≫ G ◁ K) ⊗≫ 𝟙 _ := by
      rw [← hK]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- The conjugate of a 1-morphism given by a cell beside the end of an equivalence. -/
def conjugationIso (e₀ : Bicategory.Equivalence a p) (e₁ : Bicategory.Equivalence b q)
    {g : a ⟶ b} {c : p ⟶ q} (θ : g ≫ e₁.hom ≅ e₀.hom ≫ c) : g ≅ (e₀.hom ≫ c) ≫ e₁.inv :=
  (ρ_ g).symm ≪≫ whiskerLeftIso g e₁.unit ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso θ e₁.inv

/-- **The conjugations carry the halves.** If the triangles of the second pair factor through
`X : p ⟶ q` beside `G` and those of the first through `R : a ⟶ b` beside `F`, then `R` is the
conjugate of `X` and the two halves are carried to the conjugates of those of the second pair. -/
theorem exists_conjugate_halves {F : o ⟶ a} (hF : IsInvertible F) {G : o ⟶ p} {F₁ : o ⟶ b}
    {G₁ : o ⟶ q} {g₁ : a ⟶ b} {g₂ : b ⟶ a} {c : p ⟶ q} {d : q ⟶ p}
    {A₁ : F ≫ g₁ ⟶ F₁} {A₂ : F₁ ≫ g₂ ⟶ F} {β : G ≫ c ⟶ G₁} {ε : G₁ ≫ d ⟶ G}
    (e₀ : Bicategory.Equivalence a p) (e₁ : Bicategory.Equivalence b q)
    (κ₀ : F ≫ e₀.hom ⟶ G) [IsIso κ₀] (κ₁ : F₁ ≫ e₁.hom ⟶ G₁) [IsIso κ₁]
    {θ₁ : g₁ ≫ e₁.hom ≅ e₀.hom ≫ c} {θ₂ : g₂ ≫ e₀.hom ≅ e₁.hom ≫ d}
    (hθ₁ : F ◁ θ₁.hom ≫ (α_ _ _ _).inv ≫ κ₀ ▷ c ≫ β = (α_ _ _ _).inv ≫ A₁ ▷ e₁.hom ≫ κ₁)
    (hθ₂ : F₁ ◁ θ₂.hom ≫ (α_ _ _ _).inv ≫ κ₁ ▷ d ≫ ε = (α_ _ _ _).inv ≫ A₂ ▷ e₀.hom ≫ κ₀)
    {X : p ⟶ q} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ d ⟶ 𝟙 p} (hβ : G ◁ β₀ ≫ γ.hom = β)
    (hδ : G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ d ≫ ε)
    {R : a ⟶ b} (w : F ≫ R ≅ F₁) {u : g₁ ⟶ R} {η : R ≫ g₂ ⟶ 𝟙 a}
    (hu : F ◁ u ≫ w.hom = A₁)
    (hη : F ◁ η ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ w.hom ▷ g₂ ≫ A₂) :
    ∃ m : R ≅ (e₀.hom ≫ X) ≫ e₁.inv,
      u ≫ m.hom = (conjugationIso e₀ e₁ θ₁).hom ≫ (e₀.hom ◁ β₀) ▷ e₁.inv ∧
      η ≫ (e₀.unit ≪≫ whiskerLeftIso e₀.hom (λ_ e₀.inv).symm).hom =
        (whiskerRightIso m g₂ ≪≫ whiskerLeftIso _ ((ρ_ g₂).symm ≪≫ whiskerLeftIso g₂ e₀.unit ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso θ₂ e₀.inv ≪≫ α_ _ _ _) ≪≫
          conjugateCompIso e₀ e₁ X d).hom ≫ e₀.hom ◁ (δ₀ ▷ e₀.inv) := by
  obtain ⟨F', ⟨i⟩, ⟨j⟩⟩ := id hF
  let W := (Bicategory.precomposing o a q).obj F
  have : W.IsEquivalence := (precompEquivalenceOfIso i j q).isEquivalence_functor
  let I : F ≫ R ≫ e₁.hom ≅ F ≫ e₀.hom ≫ X := (α_ _ _ _).symm ≪≫ whiskerRightIso w _ ≪≫
    asIso κ₁ ≪≫ γ.symm ≪≫ whiskerRightIso (asIso κ₀).symm X ≪≫ α_ _ _ _
  let θ : R ≫ e₁.hom ≅ e₀.hom ≫ X := W.preimageIso I
  have hθ : F ◁ θ.hom = I.hom := W.map_preimage I.hom
  have hθR : F ◁ θ.hom ≫ (α_ _ _ _).inv ≫ κ₀ ▷ X ≫ γ.hom =
      (α_ _ _ _).inv ≫ w.hom ▷ e₁.hom ≫ κ₁ := by
    simp [hθ, I, ← comp_whiskerRight_assoc]
  refine ⟨conjugationIso e₀ e₁ θ, ?_, conjugation_of_whiskerRight e₀ e₁ θ θ₂ η δ₀
    (whiskerRight_eq_of_squares hF κ₀ κ₁ hθR hθ₂ η hη δ₀ hδ)⟩
  have key : u ▷ e₁.hom ≫ θ.hom = θ₁.hom ≫ e₀.hom ◁ β₀ := by
    refine cell_eq_of_whiskerLeft_eq hF ?_
    rw [← cancel_mono ((α_ _ _ _).inv ≫ κ₀ ▷ X ≫ γ.hom)]
    simp only [whiskerLeft_comp, Category.assoc, hθR]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hu, ← hθ₁,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, hβ]
  calc
    _ = (ρ_ g₁).inv ≫ (u ▷ 𝟙 b ≫ R ◁ e₁.unit.hom) ≫ (α_ _ _ _).inv ≫ θ.hom ▷ e₁.inv := by
      simp [conjugationIso]
    _ = (ρ_ g₁).inv ≫ g₁ ◁ e₁.unit.hom ≫ (α_ _ _ _).inv ≫
        (u ▷ e₁.hom ≫ θ.hom) ▷ e₁.inv := by
      rw [← whisker_exchange]
      simp
    _ = _ := by
      rw [key]
      simp [conjugationIso]

/-- **Conjugations from squares.** Strong arrows carrying two composable triangles at `F` to two
at `G` give equivalences of the ends by which the first pair is a conjugate of the second, with
the cell of its pasting over the conjugate of that of the second. -/
theorem exists_conjugate_of_squares {F : o ⟶ a} (hF : IsInvertible F) {G : o ⟶ p} {F₁ : o ⟶ b}
    {G₁ : o ⟶ q} {g₁ : a ⟶ b} {g₂ : b ⟶ a} {c : p ⟶ q} {d : q ⟶ p}
    (A₁ : F ≫ g₁ ⟶ F₁) (A₂ : F₁ ≫ g₂ ⟶ F) (β : G ≫ c ⟶ G₁) (ε : G₁ ≫ d ⟶ G)
    {k₀ k₂ : (⟨a, F⟩ : BicatCoslice o) ⟶ ⟨p, G⟩} (hk₀ : IsStrong k₀) (hk₂ : IsStrong k₂)
    {k₁ : (⟨b, F₁⟩ : BicatCoslice o) ⟶ ⟨q, G₁⟩} (hk₁ : IsStrong k₁)
    (h₁ : homMk (X := ⟨a, F⟩) (Y := ⟨b, F₁⟩) g₁ A₁ ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨q, G₁⟩) c β)
    (h₂ : homMk (X := ⟨b, F₁⟩) (Y := ⟨a, F⟩) g₂ A₂ ≫ k₂ =
      k₁ ≫ homMk (X := ⟨q, G₁⟩) (Y := ⟨p, G⟩) d ε)
    (ψ : g₁ ≫ g₂ ⟶ 𝟙 a) (hψ : F ◁ ψ ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ A₁ ▷ g₂ ≫ A₂)
    (K : c ≫ d ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ d ≫ ε) :
    ∃ (e₀ : Bicategory.Equivalence a p) (e₁ : Bicategory.Equivalence b q)
      (j₁ : g₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : g₂ ≅ e₁.hom ≫ d ≫ e₀.inv)
      (t : 𝟙 a ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
      ψ ≫ t.hom = (whiskerRightIso j₁ g₂ ≪≫ whiskerLeftIso _ j₂ ≪≫
        conjugateCompIso e₀ e₁ c d).hom ≫ e₀.hom ◁ (K ▷ e₀.inv) ∧
      ∀ {X : p ⟶ q} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ d ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ d ≫ ε →
        ∀ {R : a ⟶ b} (w : F ≫ R ≅ F₁) {u : g₁ ⟶ R} {η : R ≫ g₂ ⟶ 𝟙 a},
          F ◁ u ≫ w.hom = A₁ →
          F ◁ η ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ w.hom ▷ g₂ ≫ A₂ →
          ∃ m : R ≅ (e₀.hom ≫ X) ≫ e₁.inv,
            u ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ β₀) ▷ e₁.inv ∧
            η ≫ (e₀.unit ≪≫ whiskerLeftIso e₀.hom (λ_ e₀.inv).symm).hom =
              (whiskerRightIso m g₂ ≪≫ whiskerLeftIso _ j₂ ≪≫
                conjugateCompIso e₀ e₁ X d).hom ≫ e₀.hom ◁ (δ₀ ▷ e₀.inv) := by
  obtain rfl := tight_eq_of_isInvertible (X := ⟨a, F⟩) hF hk₀.isTight hk₂.isTight
  obtain ⟨k, κ₀, rfl, ⟨k', ⟨i₀⟩, ⟨i₀'⟩⟩, hκ₀⟩ := hk₀
  obtain ⟨l, κ₁, rfl, ⟨l', ⟨i₁⟩, ⟨i₁'⟩⟩, hκ₁⟩ := hk₁
  let e₀ := Bicategory.Equivalence.mkOfAdjointifyCounit i₀ i₀'
  let e₁ := Bicategory.Equivalence.mkOfAdjointifyCounit i₁ i₁'
  rw [homMk_comp, homMk_comp] at h₁ h₂
  obtain ⟨θ₁, hθ₁⟩ := homMk_eq_iff.1 h₁
  obtain ⟨θ₂, hθ₂⟩ := homMk_eq_iff.1 h₂
  change F ≫ e₀.hom ⟶ G at κ₀
  change F₁ ≫ e₁.hom ⟶ G₁ at κ₁
  have : IsIso κ₀ := hκ₀
  have : IsIso κ₁ := hκ₁
  refine ⟨e₀, e₁, conjugationIso e₀ e₁ θ₁, _, _, conjugation_of_whiskerRight e₀ e₁ θ₁ θ₂ ψ K ?_,
    fun {X} γ {β₀ δ₀} hβ hδ {R} w {u η} hu hη ↦ exists_conjugate_halves (G := G) (G₁ := G₁) hF
      e₀ e₁ κ₀ κ₁ hθ₁ hθ₂ γ hβ hδ w hu hη⟩
  exact whiskerRight_eq_of_squares hF κ₀ κ₁ hθ₁ hθ₂ ψ hψ K hK

section Map

variable {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀] (Φ : B₀ ⥤ᵖ B) {o' a' b' : B₀}

/-- The cell with the pasting of two triangles is carried by a pseudofunctor to the cell with the
pasting of their images. -/
theorem map_paste {F : o' ⟶ a'} {F₁ : o' ⟶ b'} {g₁ : a' ⟶ b'} {g₂ : b' ⟶ a'}
    (A₁ : F ≫ g₁ ⟶ F₁) (A₂ : F₁ ≫ g₂ ⟶ F) (ψ : g₁ ≫ g₂ ⟶ 𝟙 a')
    (hψ : F ◁ ψ ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ A₁ ▷ g₂ ≫ A₂) :
    Φ.map F ◁ ((Φ.mapComp g₁ g₂).inv ≫ Φ.map₂ ψ ≫ (Φ.mapId a').hom) ≫ (ρ_ (Φ.map F)).hom =
      (α_ _ _ _).inv ≫ ((Φ.mapComp F g₁).inv ≫ Φ.map₂ A₁) ▷ Φ.map g₂ ≫
        (Φ.mapComp F₁ g₂).inv ≫ Φ.map₂ A₂ := by
  have h := congrArg Φ.map₂ hψ
  have hα : Φ.map₂ (α_ F g₁ g₂).inv = inv (Φ.map₂ (α_ F g₁ g₂).hom) :=
    IsIso.eq_inv_of_hom_inv_id (by rw [← PrelaxFunctor.map₂_comp]; simp)
  simp only [PrelaxFunctor.map₂_comp, Φ.map₂_whisker_left, Φ.map₂_whisker_right,
    Φ.map₂_right_unitor, hα, Φ.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [← cancel_epi (Φ.map F ◁ (Φ.mapComp g₁ g₂).hom), ← cancel_epi (Φ.mapComp F (g₁ ≫ g₂)).hom]
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc,
    whiskerLeft_hom_inv_assoc]
  rw [h]
  simp

/-- **Halves carried to conjugates.** Any factorisation of two triangles at `F` through
`R : a ⟶ b` is carried by `Φ` and the conjugations to that of `β₀` and `δ₀` through `X`. -/
def HasConjugateHalves (e₀ : Bicategory.Equivalence (Φ.obj a') p)
    (e₁ : Bicategory.Equivalence (Φ.obj b') q) {c : p ⟶ q} {d : q ⟶ p} {g₁ : a' ⟶ b'}
    {g₂ : b' ⟶ a'} (j₁ : Φ.map g₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j₂ : Φ.map g₂ ≅ e₁.hom ≫ d ≫ e₀.inv) {F : o' ⟶ a'} {F₁ : o' ⟶ b'} (A₁ : F ≫ g₁ ⟶ F₁)
    (A₂ : F₁ ≫ g₂ ⟶ F) {X : p ⟶ q} (β₀ : c ⟶ X) (δ₀ : X ≫ d ⟶ 𝟙 p) : Prop :=
  ∀ {R : a' ⟶ b'} (w : F ≫ R ≅ F₁) {u : g₁ ⟶ R} {η : R ≫ g₂ ⟶ 𝟙 a'},
    F ◁ u ≫ w.hom = A₁ → F ◁ η ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ w.hom ▷ g₂ ≫ A₂ →
    ∃ m : Φ.map R ≅ (e₀.hom ≫ X) ≫ e₁.inv,
      Φ.map₂ u ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ β₀) ▷ e₁.inv ∧
      Φ.map₂ η ≫ (Φ.mapId a').hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
        (conjugateMapCompIso Φ e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (δ₀ ▷ e₀.inv)

/-- The halves at cells beside `F` closed to values through `w`. -/
theorem HasConjugateHalves.of_values {e₀ : Bicategory.Equivalence (Φ.obj a') p}
    {e₁ : Bicategory.Equivalence (Φ.obj b') q} {c : p ⟶ q} {d : q ⟶ p} {g₁ : a' ⟶ b'}
    {g₂ : b' ⟶ a'} {j₁ : Φ.map g₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv}
    {j₂ : Φ.map g₂ ≅ e₁.hom ≫ d ≫ e₀.inv} {F : o' ⟶ a'} {F₁ : o' ⟶ b'} {X : p ⟶ q}
    {β₀ : c ⟶ X} {δ₀ : X ≫ d ⟶ 𝟙 p} {R : a' ⟶ b'} (w : F ≫ R ≅ F₁) {u : g₁ ⟶ R}
    {η : R ≫ g₂ ⟶ 𝟙 a'}
    (h : HasConjugateHalves Φ e₀ e₁ j₁ j₂ (F ◁ u ≫ w.hom)
      (w.inv ▷ g₂ ≫ (α_ _ _ _).hom ≫ F ◁ η ≫ (ρ_ F).hom) β₀ δ₀) :
    ∃ m : Φ.map R ≅ (e₀.hom ≫ X) ≫ e₁.inv,
      Φ.map₂ u ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ β₀) ▷ e₁.inv ∧
      Φ.map₂ η ≫ (Φ.mapId a').hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
        (conjugateMapCompIso Φ e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (δ₀ ▷ e₀.inv) :=
  h w rfl (by simp)

/-- **Conjugations from squares of images.** The same for the images of two composable triangles
by a pseudofunctor. -/
theorem exists_conjugateMap_of_squares {F : o' ⟶ a'} (hF : IsInvertible F) {F₁ : o' ⟶ b'}
    {g₁ : a' ⟶ b'} {g₂ : b' ⟶ a'} (A₁ : F ≫ g₁ ⟶ F₁) (A₂ : F₁ ≫ g₂ ⟶ F)
    {G : Φ.obj o' ⟶ p} {G₁ : Φ.obj o' ⟶ q} {c : p ⟶ q} {d : q ⟶ p} (β : G ≫ c ⟶ G₁)
    (ε : G₁ ≫ d ⟶ G)
    {k₀ k₂ : (map Φ rfl).obj ⟨a', F⟩ ⟶ ⟨p, G⟩} (hk₀ : IsStrong k₀) (hk₂ : IsStrong k₂)
    {k₁ : (map Φ rfl).obj ⟨b', F₁⟩ ⟶ ⟨q, G₁⟩} (hk₁ : IsStrong k₁)
    (h₁ : (map Φ rfl).map (homMk (X := ⟨a', F⟩) (Y := ⟨b', F₁⟩) g₁ A₁) ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨q, G₁⟩) c β)
    (h₂ : (map Φ rfl).map (homMk (X := ⟨b', F₁⟩) (Y := ⟨a', F⟩) g₂ A₂) ≫ k₂ =
      k₁ ≫ homMk (X := ⟨q, G₁⟩) (Y := ⟨p, G⟩) d ε)
    (ψ : g₁ ≫ g₂ ⟶ 𝟙 a') (hψ : F ◁ ψ ≫ (ρ_ F).hom = (α_ _ _ _).inv ≫ A₁ ▷ g₂ ≫ A₂)
    (K : c ≫ d ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ d ≫ ε) :
    ∃ (e₀ : Bicategory.Equivalence (Φ.obj a') p) (e₁ : Bicategory.Equivalence (Φ.obj b') q)
      (j₁ : Φ.map g₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : Φ.map g₂ ≅ e₁.hom ≫ d ≫ e₀.inv)
      (t : Φ.map (𝟙 a') ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
      Φ.map₂ ψ ≫ t.hom =
        (conjugateMapCompIso Φ e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (K ▷ e₀.inv) ∧
      ∀ {X : p ⟶ q} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ d ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ d ≫ ε →
        HasConjugateHalves Φ e₀ e₁ j₁ j₂ A₁ A₂ β₀ δ₀ := by
  obtain ⟨e₀, e₁, j₁, j₂, t, h, hhalf⟩ := exists_conjugate_of_squares (F := Φ.map F)
    (isInvertible_map Φ hF) _ _ β ε hk₀ hk₂ hk₁ h₁ h₂ _ (map_paste Φ A₁ A₂ ψ hψ) K hK
  refine ⟨e₀, e₁, j₁, j₂, Φ.mapId a' ≪≫ t, ?_, ?_⟩
  · rw [← cancel_epi (Φ.mapComp g₁ g₂).inv]
    simpa [conjugateMapCompIso] using h
  intro X γ β₀ δ₀ hβ hδ R w u η hu hη
  obtain ⟨m, hm, hm'⟩ := hhalf γ hβ hδ ((Φ.mapComp F R).symm ≪≫ Φ.map₂Iso w)
    (u := Φ.map₂ u) (η := (Φ.mapComp R g₂).inv ≫ Φ.map₂ η ≫ (Φ.mapId a').hom)
    (by simp [← hu, Φ.map₂_whisker_left]) (map_paste Φ w.hom A₂ η hη)
  refine ⟨m, hm, ?_⟩
  rw [← cancel_epi (Φ.mapComp R g₂).inv]
  simpa [conjugateMapCompIso] using hm'

end Map

end FusionFieldTheory.BicatCoslice
