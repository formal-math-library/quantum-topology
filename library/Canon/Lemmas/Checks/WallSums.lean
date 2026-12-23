import Canon.DefectTQFT.Walls.IndecomposableWall

/-!
# Direct sums of domain walls

The direct sum of two domain walls does not depend on their order, is determined up to an
isomorphism of algebras that respects both actions, and is acted on by the two phases as its
summands are.

## Main results

* `Checks.WallSums.symm`: the two summands may be exchanged.
* `Checks.WallSums.exists_iso`: two sums of the same walls are isomorphic over the two phases.
* `Checks.WallSums.actLeft_eq`, `Checks.WallSums.actRight_eq`: if a phase acts on both summands
  through one character, it acts on the sum through that character.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonObj DefectTQFT

namespace Checks.WallSums

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B]
  {F G F₁ F₂ : WallLabel A B}

/-- The direct sum of two walls does not depend on their order. -/
theorem symm (h : F.IsDirectSum F₁ F₂) : F.IsDirectSum F₂ F₁ := by
  obtain ⟨p₁, p₂, h₁, h₂, l₁, l₂, r₁, r₂, ⟨hl⟩⟩ := h
  exact ⟨p₂, p₁, h₂, h₁, l₂, l₁, r₂, r₁, ⟨BinaryFan.isLimitFlip hl⟩⟩

/-- If the left phase acts on both summands through one character, it acts on the direct sum
through that character. -/
theorem actLeft_eq (h : F.IsDirectSum F₁ F₂) (c : A ⟶ 𝟙_ E)
    (h₁ : F₁.algebra.bimodule.actLeft = c ▷ F₁.algebra.obj ≫ (λ_ F₁.algebra.obj).hom)
    (h₂ : F₂.algebra.bimodule.actLeft = c ▷ F₂.algebra.obj ≫ (λ_ F₂.algebra.obj).hom) :
    F.algebra.bimodule.actLeft = c ▷ F.algebra.obj ≫ (λ_ F.algebra.obj).hom := by
  obtain ⟨p₁, p₂, -, -, l₁, l₂, -, -, ⟨hl⟩⟩ := h
  refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
  · change F.algebra.bimodule.actLeft ≫ p₁ = (c ▷ F.algebra.obj ≫ (λ_ F.algebra.obj).hom) ≫ p₁
    rw [l₁, h₁, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  · change F.algebra.bimodule.actLeft ≫ p₂ = (c ▷ F.algebra.obj ≫ (λ_ F.algebra.obj).hom) ≫ p₂
    rw [l₂, h₂, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- If the right phase acts on both summands through one character, it acts on the direct sum
through that character. -/
theorem actRight_eq (h : F.IsDirectSum F₁ F₂) (c : B ⟶ 𝟙_ E)
    (h₁ : F₁.algebra.bimodule.actRight = F₁.algebra.obj ◁ c ≫ (ρ_ F₁.algebra.obj).hom)
    (h₂ : F₂.algebra.bimodule.actRight = F₂.algebra.obj ◁ c ≫ (ρ_ F₂.algebra.obj).hom) :
    F.algebra.bimodule.actRight = F.algebra.obj ◁ c ≫ (ρ_ F.algebra.obj).hom := by
  obtain ⟨p₁, p₂, -, -, -, -, r₁, r₂, ⟨hl⟩⟩ := h
  refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
  · change F.algebra.bimodule.actRight ≫ p₁ = (F.algebra.obj ◁ c ≫ (ρ_ F.algebra.obj).hom) ≫ p₁
    rw [r₁, h₁, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  · change F.algebra.bimodule.actRight ≫ p₂ = (F.algebra.obj ◁ c ≫ (ρ_ F.algebra.obj).hom) ≫ p₂
    rw [r₂, h₂, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

/-- Two direct sums of the same walls are isomorphic, by an isomorphism of algebras that respects
the actions of both phases. -/
theorem exists_iso (h : F.IsDirectSum F₁ F₂) (h' : G.IsDirectSum F₁ F₂) :
    ∃ e : F.algebra.obj ≅ G.algebra.obj, IsMonHom e.hom ∧
      F.algebra.bimodule.actLeft ≫ e.hom = A ◁ e.hom ≫ G.algebra.bimodule.actLeft ∧
      F.algebra.bimodule.actRight ≫ e.hom = e.hom ▷ B ≫ G.algebra.bimodule.actRight := by
  obtain ⟨p₁, p₂, _, _, l₁, l₂, r₁, r₂, ⟨hl⟩⟩ := h
  obtain ⟨q₁, q₂, _, _, m₁, m₂, s₁, s₂, ⟨hl'⟩⟩ := h'
  let e : F.algebra.obj ≅ G.algebra.obj := hl.conePointUniqueUpToIso hl'
  have e₁ : e.hom ≫ q₁ = p₁ := hl.conePointUniqueUpToIso_hom_comp hl' ⟨WalkingPair.left⟩
  have e₂ : e.hom ≫ q₂ = p₂ := hl.conePointUniqueUpToIso_hom_comp hl' ⟨WalkingPair.right⟩
  have ext {X : E} {f g : X ⟶ G.algebra.obj} (h₁ : f ≫ q₁ = g ≫ q₁) (h₂ : f ≫ q₂ = g ≫ q₂) :
      f = g := BinaryFan.IsLimit.hom_ext hl' h₁ h₂
  refine ⟨e, ⟨ext ?_ ?_, ext ?_ ?_⟩, ext ?_ ?_, ext ?_ ?_⟩
  · rw [Category.assoc, e₁, IsMonHom.one_hom, IsMonHom.one_hom]
  · rw [Category.assoc, e₂, IsMonHom.one_hom, IsMonHom.one_hom]
  · rw [Category.assoc, e₁, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, e₁]
  · rw [Category.assoc, e₂, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, e₂]
  · rw [Category.assoc, e₁, l₁, Category.assoc, m₁, ← MonoidalCategory.whiskerLeft_comp_assoc, e₁]
  · rw [Category.assoc, e₂, l₂, Category.assoc, m₂, ← MonoidalCategory.whiskerLeft_comp_assoc, e₂]
  · rw [Category.assoc, e₁, r₁, Category.assoc, s₁, ← comp_whiskerRight_assoc, e₁]
  · rw [Category.assoc, e₂, r₂, Category.assoc, s₂, ← comp_whiskerRight_assoc, e₂]

end Checks.WallSums
