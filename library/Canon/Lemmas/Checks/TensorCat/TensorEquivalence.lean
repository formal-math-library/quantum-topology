/-
Tensor equivalences in the form of a monoidal functor that is an equivalence of ordinary categories.
-/
import Canon.Lemmas.Checks.TensorCat.BraidedEquivalence

/-!
# Tensor equivalences given by their tensorators

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Definition 2.4.1) call a monoidal functor
an equivalence of monoidal categories when it is an equivalence of ordinary categories. No linear
structure is mentioned. Between linear monoidal categories with direct sums these equivalences
differ from those of `TensorCat.IsTensorEquivalent` only in that the latter ask the scalars to act
alike on the two unit objects.

* `Checks.isTensorEquivalent_iff`: tensor equivalences in the form of the source.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v₁ v₂ u₁ u₂

namespace Checks

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Two linear monoidal categories with direct sums are tensor equivalent exactly when some monoidal
functor in the sense of the source is an equivalence of categories under which the scalars act alike
on the unit objects. -/
theorem isTensorEquivalent_iff :
    IsTensorEquivalent k C D ↔ ∃ F : C ⥤ D, F.IsEquivalence ∧ Nonempty (TensorStructure F) ∧
      ∀ a : k, F.map (a • 𝟙 (𝟙_ C)) = a • 𝟙 (F.obj (𝟙_ C)) := by
  refine ⟨fun ⟨F, m, ⟨_, _, _⟩, he⟩ => ⟨F, he, ⟨.ofMonoidal m⟩, fun a => ?_⟩, ?_⟩
  · rw [F.map_smul, F.map_id]
  · rintro ⟨F, _, ⟨J⟩, h⟩
    obtain ⟨m, -⟩ := (TensorStructure.bijective_ofMonoidal F).2 J
    have := hasBinaryBiproducts_of_finite_biproducts C
    exact ⟨F, m, ⟨F.additive_of_preserves_binary_products,
      ⟨fun f a => map_smul_of_map_smul_id_unit F h a f⟩, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩

end Checks
