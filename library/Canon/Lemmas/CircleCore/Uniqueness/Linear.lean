/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Linear equivalences from scalar multiples
-/

open CategoryTheory Limits MonoidalCategory

namespace AdditionalLemmas.CircleCore

variable {k : Type*} [Field k] {B B' : Type*} [Category* B] [Preadditive B] [Linear k B]
  [Category* B'] [Preadditive B'] [Linear k B'] {H : B ⥤ B'}

/-- Let equivalences from `S` to `B` and `B'` have multiples of morphisms in common. Then a functor
that respects these equivalences is compatible with scalars. -/
theorem map_smul_of_iso {S : Type*} [Category* S] {V : S ⥤ B} [V.IsEquivalence] {V' : S ⥤ B'}
    (e : V ⋙ H ≅ V') (h : ∀ (z : k) {s t : S} (η : s ⟶ t), ∃ θ : s ⟶ t,
      V.map θ = z • V.map η ∧ V'.map θ = z • V'.map η) (z : k) {b b' : B} (g : b ⟶ b') :
    H.map (z • g) = z • H.map g := by
  have key {s t : S} (η : s ⟶ t) : H.map (z • V.map η) = z • H.map (V.map η) := by
    obtain ⟨θ, h₁, h₂⟩ := h z η
    have e' {s t : S} (η : s ⟶ t) : H.map (V.map η) = e.hom.app s ≫ V'.map η ≫ e.inv.app t := by
      simp
    rw [← h₁, e', e', h₂, Linear.smul_comp, Linear.comp_smul]
  let i := V.objObjPreimageIso b
  let j := V.objObjPreimageIso b'
  have hg : z • g = i.inv ≫ (z • V.map (V.preimage (i.hom ≫ g ≫ j.inv))) ≫ j.hom := by
    simp
  rw [hg, H.map_comp, H.map_comp, key, Linear.smul_comp, Linear.comp_smul, ← H.map_comp,
    ← H.map_comp]
  simp

/-- An equivalence that is compatible with scalars is linear. -/
theorem isBraidedEquivalent_of_map_smul [HasBinaryProducts B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalCategory B'] [BraidedCategory B'] [H.Braided] [H.IsEquivalence]
    (h : ∀ (z : k) {b b' : B} (g : b ⟶ b'), H.map (z • g) = z • H.map g) :
    TensorCat.IsBraidedEquivalent k B B' := by
  have : H.PreservesZeroMorphisms := ⟨fun X Y => by simp⟩
  have : H.Additive := H.additive_of_preserves_binary_products
  have : H.Linear k := ⟨fun g z => h z g⟩
  exact ⟨H, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence H, inferInstance⟩

end AdditionalLemmas.CircleCore
