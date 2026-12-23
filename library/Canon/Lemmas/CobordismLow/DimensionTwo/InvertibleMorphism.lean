import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Invertible 1-morphisms of a bicategory

A 1-morphism is invertible when it has an inverse up to isomorphism; it is then the 1-morphism of
an adjoint equivalence. Invertible 1-morphisms are closed under isomorphism and composition.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.IsInvertible`
* `CobordismLow.DimensionTwo.DualPart.isInvertible_iff_exists_equivalence`: the link to
  `CategoryTheory.Bicategory.Equivalence`.
* `CobordismLow.DimensionTwo.DualPart.IsInvertible.of_iso`, `IsInvertible.comp`
-/

open CategoryTheory

namespace CobordismLow.DimensionTwo.DualPart

/-- A 1-morphism with an inverse up to isomorphism. -/
def IsInvertible {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

/-- Identities are invertible. -/
theorem isInvertible_id {B : Type*} [Bicategory B] (a : B) : IsInvertible (𝟙 a) :=
  ⟨𝟙 a, ⟨(Bicategory.leftUnitor _).symm⟩, ⟨Bicategory.leftUnitor _⟩⟩

/-- The invertible 1-morphisms are those of the adjoint equivalences of Mathlib. -/
theorem isInvertible_iff_exists_equivalence {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} :
    IsInvertible f ↔ ∃ e : Bicategory.Equivalence a b, e.hom = f := by
  constructor
  · rintro ⟨g, ⟨i⟩, ⟨j⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- Isomorphic 1-morphisms are invertible together. -/
theorem IsInvertible.of_iso {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b}
    (hf : IsInvertible f) (i : f ≅ g) : IsInvertible g := by
  obtain ⟨f', ⟨k⟩, ⟨l⟩⟩ := hf
  exact ⟨f', ⟨k ≪≫ Bicategory.whiskerRightIso i f'⟩,
    ⟨Bicategory.whiskerLeftIso f' i.symm ≪≫ l⟩⟩

/-- Composites of invertible 1-morphisms are invertible. -/
theorem IsInvertible.comp {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsInvertible f) (hg : IsInvertible g) : IsInvertible (f ≫ g) := by
  obtain ⟨f', ⟨k⟩, ⟨l⟩⟩ := hf
  obtain ⟨g', ⟨m⟩, ⟨n⟩⟩ := hg
  exact ⟨g' ≫ f',
    ⟨k ≪≫ Bicategory.whiskerLeftIso f ((Bicategory.leftUnitor f').symm ≪≫
        Bicategory.whiskerRightIso m f' ≪≫ Bicategory.associator _ _ _) ≪≫
      (Bicategory.associator _ _ _).symm⟩,
    ⟨Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso g'
        ((Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso l g ≪≫
          Bicategory.leftUnitor g) ≪≫ n⟩⟩

end CobordismLow.DimensionTwo.DualPart
