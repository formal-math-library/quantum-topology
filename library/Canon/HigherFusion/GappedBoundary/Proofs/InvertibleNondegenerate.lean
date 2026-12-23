import Canon.BraidedDualizability.Invertible.Proofs
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.HigherFusion.GappedBoundary.Proofs.InvertibleUnit
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Invertible braided multifusion categories are non-degenerate fusion categories

The hypothesis of Freed and Teleman on the value at the bounding circle, used on the braided
category that carries it: an invertible braided multifusion category is fusion and has trivial
Müger centre.

## Main results

* `HigherFusion.IsInvertibleBraidedCategory.unit_eq_smul_id`
* `HigherFusion.IsInvertibleBraidedCategory.isFusion`
* `HigherFusion.IsInvertibleBraidedCategory.hasTrivialMugerCenter`
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

namespace HigherFusion.IsInvertibleBraidedCategory

variable {k : Type u} [Field k] {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B]

/-- The unit of an invertible braided category is nonzero and has only scalar endomorphisms. -/
theorem unit_eq_smul_id (h : IsInvertibleBraidedCategory k B) :
    ¬ IsZero (𝟙_ B) ∧ ∀ t : 𝟙_ B ⟶ 𝟙_ B, ∃ z : k, t = z • 𝟙 (𝟙_ B) := by
  obtain ⟨-, -, X, I, _, _, _, hI, hX⟩ := h
  obtain ⟨h0, hs⟩ := unit_eq_smul_id_of_isInvertibleObject hX
  have := hI.faithful
  refine ⟨fun hz => h0 ((I.map_isZero hz).of_iso (Functor.Monoidal.εIso I)), fun t => ?_⟩
  obtain ⟨z, hz⟩ := hs (TensorCat.unitEndMap I t)
  refine ⟨z, I.map_injective ?_⟩
  simp only [TensorCat.unitEndMap] at hz
  rw [← cancel_epi (Functor.LaxMonoidal.ε I), ← cancel_mono (Functor.OplaxMonoidal.η I),
    Category.assoc, hz, I.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id]
  simp

/-- An invertible braided multifusion category is fusion. -/
theorem isFusion [TensorCat.IsMultifusion k B] (h : IsInvertibleBraidedCategory k B) :
    TensorCat.IsFusion k B := by
  obtain ⟨h0, hs⟩ := h.unit_eq_smul_id
  refine { ‹TensorCat.IsMultifusion k B› with unit_end := ⟨fun a b hab => ?_, fun t => ?_⟩ }
  · refine sub_eq_zero.1 (Classical.byContradiction fun hne => h0 ((IsZero.iff_id_eq_zero _).2 ?_))
    have he : (a - b) • 𝟙 (𝟙_ B) = 0 := by
      have : algebraMap k (End (𝟙_ B)) a - algebraMap k (End (𝟙_ B)) b = 0 := sub_eq_zero.2 hab
      rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul] at this
    exact (smul_eq_zero_iff_right hne).1 he
  · obtain ⟨z, hz⟩ := hs t
    exact ⟨z, (Algebra.algebraMap_eq_smul_one z).trans hz.symm⟩

/-- An invertible braided multifusion category over an algebraically closed field of
characteristic zero has trivial Müger centre. -/
theorem hasTrivialMugerCenter [IsAlgClosed k] [CharZero k] [TensorCat.IsMultifusion k B]
    (h : IsInvertibleBraidedCategory k B) : TensorCat.HasTrivialMugerCenter B := by
  have := h.isFusion
  obtain ⟨-, -, X, I, _, _, _, hI, hX⟩ := h
  exact ((isInvertibleObject_iff_hasTrivialMugerCenter_proved k B).2 X I hI).1 hX

end HigherFusion.IsInvertibleBraidedCategory
