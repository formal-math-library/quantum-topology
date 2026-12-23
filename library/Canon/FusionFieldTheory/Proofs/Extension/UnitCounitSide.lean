/-
A relation of parallel cells carried from the unit side to the counit side of an adjunction.
-/
import Canon.FusionFieldTheory.Proofs.Extension.MatesArrows

/-!
# Unit and counit sides

Let a relation be given on pairs of parallel 2-morphisms of a bicategory which is kept by
simultaneous conjugation with invertible cells and by transposing along adjunctions, as the
relation of having two different arrows between them is. Let `φ : f ≫ l ⟶ h` and `ψ : h ≫ r ⟶ f`
be cells at the two halves of an adjunction `l ⊣ r`. The cells `f ≫ 𝟙 ⟶ f` through the unit and
through the right unitor are related exactly when the cells `h ≫ r ≫ l ⟶ h` through the pasting
and through the counit are, provided the relation to the identity is kept by one cyclic
permutation of the composite of `ψ` and the transpose of `φ`.

* `FusionFieldTheory.Extension.relation_unit_iff_counit`: the two sides.
* `FusionFieldTheory.Extension.relation_unitBox_iff`, `relation_counitBox_iff`: the two boxes.
-/

open CategoryTheory Bicategory

namespace FusionFieldTheory.Extension

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  (R : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop)
  (hiso : ∀ {a b : B} {f g f' g' : a ⟶ b} (i : f ≅ f') (j : g ≅ g') (p q : f ⟶ g),
    R (i.inv ≫ p ≫ j.hom) (i.inv ≫ q ≫ j.hom) ↔ R p q)
  (hmate : ∀ {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b} {h : a ⟶ c}
    (p q : g ≫ l ⟶ h), R (adj.homEquiv₂ p) (adj.homEquiv₂ q) ↔ R p q)
  {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {f : a ⟶ b} {h : a ⟶ c}

include hiso in
/-- The unit side is the composite of the transpose with the second cell against the identity. -/
theorem relation_unit_pasting_iff (φ : f ≫ l ⟶ h) (ψ : h ≫ r ⟶ f) :
    R (f ◁ adj.unit ≫ (α_ f l r).inv ≫ φ ▷ r ≫ ψ) (ρ_ f).hom ↔
      R (adj.homEquiv₂ φ ≫ ψ) (𝟙 f) := by
  rw [unit_pasting_eq]
  refine Iff.trans (Iff.of_eq ?_)
    (hiso (ρ_ f).symm (Iso.refl f) (adj.homEquiv₂ φ ≫ ψ) (𝟙 f))
  simp

include hiso hmate in
/-- The counit side is the composite of the second cell with the transpose against the
identity. -/
theorem relation_counit_pasting_iff (φ : f ≫ l ⟶ h) (ψ : h ≫ r ⟶ f) :
    R ((α_ h r l).inv ≫ ψ ▷ l ≫ φ) (h ◁ adj.counit ≫ (ρ_ h).hom) ↔
      R (ψ ≫ adj.homEquiv₂ φ) (𝟙 (h ≫ r)) := by
  refine (hiso (α_ h r l).symm (Iso.refl h) _ _).symm.trans ?_
  refine Iff.trans ?_ ((hmate adj (ψ ▷ l ≫ φ)
    ((α_ h r l).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom)).symm.trans (Iff.of_eq ?_))
  · simp
  · congr 1
    · simp only [Adjunction.homEquiv₂_apply, comp_whiskerRight]
      rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc]
    · exact homEquiv₂_counit adj

include hiso hmate in
/-- **Unit and counit sides.** The pair at the unit is related exactly when the pair at the
counit is. -/
theorem relation_unit_iff_counit (φ : f ≫ l ⟶ h) (ψ : h ≫ r ⟶ f)
    (hcyc : R (adj.homEquiv₂ φ ≫ ψ) (𝟙 f) ↔ R (ψ ≫ adj.homEquiv₂ φ) (𝟙 (h ≫ r))) :
    R (f ◁ adj.unit ≫ (α_ f l r).inv ≫ φ ▷ r ≫ ψ) (ρ_ f).hom ↔
      R ((α_ h r l).inv ≫ ψ ▷ l ≫ φ) (h ◁ adj.counit ≫ (ρ_ h).hom) :=
  (relation_unit_pasting_iff R hiso adj φ ψ).trans
    (hcyc.trans (relation_counit_pasting_iff R hiso hmate adj φ ψ).symm)

include hiso in
/-- The unit box: for a cell `u` which is the unit after invertible cells at its two ends, the
values of its rows, the second after `u`, are related exactly when the unit side is, in the
opposite order. -/
theorem relation_unitBox_iff (φ : f ≫ l ⟶ h) (ψ : h ≫ r ⟶ f) {gS gT : b ⟶ b} (u : gS ⟶ gT)
    (i₀ : gS ≅ 𝟙 b) (c₁ : gT ≅ l ≫ r) (hu : u ≫ c₁.hom = i₀.hom ≫ adj.unit) :
    R (f ◁ i₀.hom ≫ (ρ_ f).hom)
        (f ◁ u ≫ f ◁ c₁.hom ≫ (α_ f l r).inv ≫ φ ▷ r ≫ ψ) ↔
      R (ρ_ f).hom (f ◁ adj.unit ≫ (α_ f l r).inv ≫ φ ▷ r ≫ ψ) := by
  refine Iff.trans (Iff.of_eq ?_) (hiso (whiskerLeftIso f i₀.symm) (Iso.refl f) _ _)
  rw [← whiskerLeft_comp_assoc f u, hu, whiskerLeft_comp_assoc]
  simp

include hiso in
/-- The counit box: for a cell `ε` which is the counit after invertible cells at its two ends, the
values of its rows, the second after `ε`, are related exactly when the counit side is. -/
theorem relation_counitBox_iff (φ : f ≫ l ⟶ h) (ψ : h ≫ r ⟶ f) {gS gT : c ⟶ c} (ε : gS ⟶ gT)
    (d : gS ≅ r ≫ l) (j : gT ≅ 𝟙 c) (hε : d.hom ≫ adj.counit = ε ≫ j.hom) :
    R (h ◁ d.hom ≫ (α_ h r l).inv ≫ ψ ▷ l ≫ φ) (h ◁ ε ≫ h ◁ j.hom ≫ (ρ_ h).hom) ↔
      R ((α_ h r l).inv ≫ ψ ▷ l ≫ φ) (h ◁ adj.counit ≫ (ρ_ h).hom) := by
  refine Iff.trans (Iff.of_eq ?_) (hiso (whiskerLeftIso h d.symm) (Iso.refl h) _ _)
  rw [← whiskerLeft_comp_assoc h ε, ← hε, whiskerLeft_comp_assoc]
  simp

end FusionFieldTheory.Extension
