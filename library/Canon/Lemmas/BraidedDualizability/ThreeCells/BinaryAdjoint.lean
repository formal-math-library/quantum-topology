/-
Adjoints in a bicategory from universality of a unit or a counit among binary composites.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjoints from universal units and counits

Let `f : a ⟶ b` and `g : b ⟶ a` be 1-morphisms of a bicategory with 2-morphisms
`η : 𝟙 a ⟶ f ≫ g` and `ε : g ≫ f ⟶ 𝟙 b`. Some properties of them involve only the composites
of two 1-morphisms and not the associator, such as the bijectivity of `j ↦ η ≫ j ▷ g`. This file
says what they give for the zigzag `zigzag η ε : f ⟶ f`, which involves the associator.

* `isLeftAdjoint_of_isIso_zigzag`: if the zigzag is invertible and `j ↦ η ≫ f ◁ j` is injective,
  then `f` has a right adjoint.
* `exists_whiskerLeft_counit_factor`: if `j ↦ η ≫ j ▷ g` is surjective and `f ≫ g` has a left
  adjoint, the counit whiskered by `f` factors through the zigzag.
* `exists_whiskerRight_unit_factor`: the same for the unit, with the composite `g ≫ f`.
* `nonempty_iso_of_unit`: a universal unit determines the other 1-morphism up to isomorphism.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The zigzag of a candidate unit and counit, as an endomorphism of the left 1-morphism. -/
def zigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : f ⟶ f :=
  (λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom

/-- A candidate unit and counit with invertible zigzag make `f` a left adjoint, if endomorphisms
of the right 1-morphism are detected on the unit. -/
theorem isLeftAdjoint_of_isIso_zigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    [IsIso (zigzag η ε)] (hη : Function.Injective fun j : g ⟶ g => η ≫ f ◁ j) :
    IsLeftAdjoint f := by
  let η' : 𝟙 a ⟶ f ≫ g := η ≫ inv (zigzag η ε) ▷ g
  have hz : zigzag η' ε = 𝟙 f := by
    calc zigzag η' ε
        = (λ_ f).inv ≫ η ▷ f ⊗≫
            ((inv (zigzag η ε) ▷ (g ≫ f)) ≫ f ◁ ε) ⊗≫ 𝟙 f := by
          simp only [zigzag, η', comp_whiskerRight]; bicategory
      _ = zigzag η ε ≫ inv (zigzag η ε) := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = 𝟙 f := IsIso.hom_inv_id _
  have hinj : Function.Injective fun j : g ⟶ g => η' ≫ f ◁ j := by
    intro j j' h
    refine hη ((cancel_mono (inv (zigzag η ε) ▷ g)).1 ?_)
    simpa only [η', assoc, ← whisker_exchange] using h
  let s : g ⟶ g := (ρ_ g).inv ≫ g ◁ η' ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom
  have hs : s = 𝟙 g := by
    apply hinj
    calc η' ≫ f ◁ s
        = 𝟙 _ ⊗≫ (η' ▷ 𝟙 a ≫ (f ≫ g) ◁ η') ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by
          simp only [s]; bicategory
      _ = η' ≫ zigzag η' ε ▷ g := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = η' ≫ f ◁ 𝟙 g := by simp [hz]
  refine IsLeftAdjoint.mk (g := g) { unit := η', counit := ε, left_triangle := ?_,
                                     right_triangle := ?_ }
  · calc leftZigzag η' ε
        = (λ_ f).hom ≫ zigzag η' ε ≫ (ρ_ f).inv := by simp only [zigzag]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := by rw [hz, id_comp]
  · calc rightZigzag η' ε
        = (ρ_ g).hom ≫ s ≫ (λ_ g).inv := by simp only [s]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := by rw [hs, id_comp]

/-- A 1-morphism that is a right adjoint only receives 2-morphisms that come from the universal
unit: every `φ : A ⟶ f ≫ g` is `η` whiskered by `A` followed by some `k ▷ g`. -/
theorem exists_factor_unit (η : 𝟙 a ⟶ f ≫ g)
    (hη : ∀ f' : a ⟶ b, Function.Surjective fun j : f ⟶ f' => η ≫ j ▷ g)
    (A : a ⟶ a) [IsRightAdjoint A] (φ : A ⟶ f ≫ g) :
    ∃ k : A ≫ f ⟶ f, φ = (ρ_ A).inv ≫ A ◁ η ≫ (α_ A f g).inv ≫ k ▷ g := by
  let adj := Adjunction.ofIsRightAdjoint A
  obtain ⟨j, hj⟩ := hη (leftAdjoint A ≫ f)
    (adj.homEquiv₁.symm ((ρ_ A).hom ≫ φ) ≫ (α_ _ f g).inv)
  refine ⟨A ◁ j ≫ (α_ _ _ _).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom, ?_⟩
  have h : (ρ_ A).hom ≫ φ = adj.homEquiv₁ (η ≫ j ▷ g ≫ (α_ _ f g).hom) := by
    have hj' : η ≫ j ▷ g =
        adj.homEquiv₁.symm ((ρ_ A).hom ≫ φ) ≫ (α_ _ f g).inv := hj
    rw [reassoc_of% hj', Iso.inv_hom_id, comp_id, Equiv.apply_symm_apply]
  rw [← cancel_epi (ρ_ A).hom, h, Adjunction.homEquiv₁_apply]
  simp only [Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight, assoc]
  bicategory

/-- If the unit is universal and `f ≫ g` has a left adjoint, the counit whiskered by `f` factors
through the zigzag. -/
theorem exists_whiskerLeft_counit_factor (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (hη : ∀ f' : a ⟶ b, Function.Surjective fun j : f ⟶ f' => η ≫ j ▷ g)
    [IsRightAdjoint (f ≫ g)] :
    ∃ k : (f ≫ g) ≫ f ⟶ f,
      (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = (f ≫ g) ◁ zigzag η ε ≫ k := by
  obtain ⟨k, hk⟩ := exists_factor_unit η hη (f ≫ g) (𝟙 _)
  refine ⟨k, ?_⟩
  calc (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom
      = (𝟙 (f ≫ g)) ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom := by simp
    _ = 𝟙 _ ⊗≫ (f ≫ g) ◁ η ▷ f ⊗≫ (k ▷ (g ≫ f) ≫ f ◁ ε) ⊗≫ 𝟙 f := by
        rw [hk]; simp only [comp_whiskerRight]; bicategory
    _ = (f ≫ g) ◁ zigzag η ε ≫ k := by
        rw [← whisker_exchange]; simp only [zigzag]; bicategory

/-- A 1-morphism that is a right adjoint receives from `g ≫ f` only 2-morphisms that come from
the universal counit. -/
theorem exists_factor_counit (ε : g ≫ f ⟶ 𝟙 b)
    (hε : ∀ f' : a ⟶ b, Function.Surjective fun j : f' ⟶ f => g ◁ j ≫ ε)
    (A : b ⟶ b) [IsRightAdjoint A] (φ : g ≫ f ⟶ A) :
    ∃ k : f ⟶ f ≫ A, φ = g ◁ k ≫ (α_ g f A).inv ≫ ε ▷ A ≫ (λ_ A).hom := by
  let adj := Adjunction.ofIsRightAdjoint A
  obtain ⟨j, hj⟩ := hε (f ≫ leftAdjoint A)
    ((α_ g f _).inv ≫ adj.homEquiv₂.symm (φ ≫ (λ_ A).inv))
  refine ⟨(ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ _ _ _).inv ≫ j ▷ A, ?_⟩
  have h : φ ≫ (λ_ A).inv = adj.homEquiv₂ ((α_ g f _).hom ≫ g ◁ j ≫ ε) := by
    have hj' : g ◁ j ≫ ε =
        (α_ g f _).inv ≫ adj.homEquiv₂.symm (φ ≫ (λ_ A).inv) := hj
    rw [hj', Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  rw [← cancel_mono (λ_ A).inv, h, Adjunction.homEquiv₂_apply]
  simp only [assoc, Iso.hom_inv_id, comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- If the counit is universal and `g ≫ f` has a left adjoint, the unit whiskered by `f` factors
through the zigzag. -/
theorem exists_whiskerRight_unit_factor (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (hε : ∀ f' : a ⟶ b, Function.Surjective fun j : f' ⟶ f => g ◁ j ≫ ε)
    [IsRightAdjoint (g ≫ f)] :
    ∃ k : f ⟶ f ≫ g ≫ f,
      (λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom = k ≫ zigzag η ε ▷ (g ≫ f) := by
  obtain ⟨k, hk⟩ := exists_factor_counit ε hε (g ≫ f) (𝟙 _)
  refine ⟨k, ?_⟩
  calc (λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom
      = (λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ 𝟙 (g ≫ f) := by simp
    _ = 𝟙 f ⊗≫ (η ▷ f ≫ (f ≫ g) ◁ k) ⊗≫ f ◁ ε ▷ (g ≫ f) ⊗≫ 𝟙 _ := by
        rw [hk]; simp only [whiskerLeft_comp]; bicategory
    _ = k ≫ zigzag η ε ▷ (g ≫ f) := by
        rw [← whisker_exchange]; simp only [zigzag, comp_whiskerRight]; bicategory

/-- A universal unit determines the right 1-morphism up to isomorphism: if `f` has a right
adjoint and `j ↦ η ≫ f ◁ j` is bijective for `η : 𝟙 a ⟶ f ≫ g`, that adjoint is `g`. -/
theorem nonempty_iso_of_unit (η : 𝟙 a ⟶ f ≫ g)
    (hη : ∀ g' : b ⟶ a, Function.Bijective fun j : g ⟶ g' => η ≫ f ◁ j)
    {g₀ : b ⟶ a} (adj : f ⊣ g₀) : Nonempty (g₀ ≅ g) := by
  have hinj : ∀ (g' : b ⟶ a) (j j' : g₀ ⟶ g'),
      adj.unit ≫ f ◁ j = adj.unit ≫ f ◁ j' → j = j' := by
    intro g' j j' h
    have e : ∀ t : g₀ ⟶ g', adj.homEquiv₁.symm ((ρ_ g₀).hom ≫ t) = adj.unit ≫ f ◁ t := by
      intro t
      rw [Adjunction.homEquiv₁_symm_apply]
      bicategory
    simpa using adj.homEquiv₁.symm.injective ((e j).trans (h.trans (e j').symm))
  let u : g₀ ⟶ g := (ρ_ g₀).inv ≫ adj.homEquiv₁ η
  have hu : adj.unit ≫ f ◁ u = η := by
    conv_rhs => rw [← adj.homEquiv₁.symm_apply_apply η]
    rw [Adjunction.homEquiv₁_symm_apply]
    simp only [u]
    bicategory
  obtain ⟨v, hv⟩ := (hη g₀).2 adj.unit
  have hv' : η ≫ f ◁ v = adj.unit := hv
  refine ⟨u, v, hinj _ _ _ ?_, (hη g).1 ?_⟩
  · rw [whiskerLeft_comp, reassoc_of% hu, hv', whiskerLeft_id, comp_id]
  · simp only [whiskerLeft_comp, reassoc_of% hv', hu, whiskerLeft_id, comp_id]

end BraidedDualizability.ThreeCells
