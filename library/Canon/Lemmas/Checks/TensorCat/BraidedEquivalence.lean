/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.TensorCat.CentreLinear
import Canon.Lemmas.Checks.TensorCat.TensorFunctor

/-!
# Braided equivalences given by their tensorators

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Definition 8.1.7) call an equivalence of
categories `F` with isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` braided when these isomorphisms commute
with the braidings.  No isomorphism of the units is chosen and no linear structure is mentioned.
This file states that form and compares it with `TensorCat.IsBraidedEquivalent`: between linear
monoidal categories with direct sums the two differ only in that the latter asks scalars to act
alike on the two unit objects.

## Main definitions

* `Checks.TensorStructure.IsBraided J`: the isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` commute with the
  braidings.

## Main results

* `Checks.isBraidedEquivalent_iff`: braided equivalences in the form of the source.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂

namespace Checks

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` commute with the braidings of the two categories. -/
def TensorStructure.IsBraided [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D}
    (J : TensorStructure F) : Prop :=
  ∀ X Y : C, (β_ (F.obj X) (F.obj Y)).hom ≫ (J.iso Y X).hom =
    (J.iso X Y).hom ≫ F.map (β_ X Y).hom

/-- A monoidal functor between linear monoidal categories is linear as soon as it is compatible with
the scalars on the unit object. -/
theorem map_smul_of_map_smul_id_unit {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D] [MonoidalLinear k D] (F : C ⥤ D) [F.Monoidal]
    (h : ∀ a : k, F.map (a • 𝟙 (𝟙_ C)) = a • 𝟙 (F.obj (𝟙_ C))) {X Y : C} (a : k) (f : X ⟶ Y) :
    F.map (a • f) = a • F.map f := by
  rw [smul_eq_leftUnitor a f, F.map_comp, F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight,
    h, MonoidalLinear.smul_whiskerRight]
  simp only [id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.δ_μ]
  rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

variable (k : Type w) [Field k] [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Two braided linear monoidal categories with direct sums are braided equivalent exactly when
there is a braided monoidal equivalence between them in the sense of the source under which the
scalars act alike on the unit objects. -/
theorem isBraidedEquivalent_iff :
    IsBraidedEquivalent k C D ↔
      ∃ F : C ⥤ D, F.IsEquivalence ∧ (∃ J : TensorStructure F, J.IsBraided) ∧
        ∀ a : k, F.map (a • 𝟙 (𝟙_ C)) = a • 𝟙 (F.obj (𝟙_ C)) := by
  constructor
  · rintro ⟨F, hb, ⟨ha, hl, -⟩, he⟩
    exact ⟨F, he, ⟨TensorStructure.ofMonoidal hb.toMonoidal,
      fun X Y => (Functor.LaxBraided.braided X Y).symm⟩, fun a => by rw [F.map_smul, F.map_id]⟩
  · rintro ⟨F, he, ⟨J, hJ⟩, h⟩
    obtain ⟨m, rfl⟩ := (TensorStructure.bijective_ofMonoidal F).2 J
    have := hasBinaryBiproducts_of_finite_biproducts C
    exact ⟨F, { m with braided := fun X Y => (hJ X Y).symm },
      ⟨F.additive_of_preserves_binary_products,
        ⟨fun f a => map_smul_of_map_smul_id_unit F h a f⟩, inferInstance, inferInstance,
        inferInstance⟩, he⟩

end Checks
