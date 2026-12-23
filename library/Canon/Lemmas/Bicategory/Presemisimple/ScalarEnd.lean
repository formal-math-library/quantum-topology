import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor

/-!
# Objects with scalar endomorphisms

## Main result

* `CategoryTheory.IsPresemisimple.simple_of_end_scalar`: such an object of a presemisimple category
  is simple if it is not zero.
-/

namespace CategoryTheory.IsPresemisimple

open Limits

/-- In a presemisimple category a non-zero object with only scalar endomorphisms is simple. -/
theorem simple_of_end_scalar {C : Type*} [Category C] [Preadditive C] [IsPresemisimple C]
    (k : Type*) [Field k] [Linear k C] {X : C} (hX : ¬IsZero X)
    (h : ∀ φ : X ⟶ X, ∃ c : k, φ = c • 𝟙 X) : Simple X := by
  have h0 : (𝟙 X : X ⟶ X) ≠ 0 := fun e => hX ((IsZero.iff_id_eq_zero X).2 e)
  obtain ⟨S, hS, ι, hι⟩ := exists_simple_comp_ne_zero h0
  obtain ⟨T, hT, p, hp⟩ := exists_comp_simple_ne_zero hι
  rw [Category.comp_id] at hp
  have := isIso_of_simple hp
  let q : X ⟶ S := p ≫ inv (ι ≫ p)
  have hq : ι ≫ q = 𝟙 S := (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id (ι ≫ p))
  obtain ⟨c, hc⟩ := h (q ≫ ι)
  have hc1 : c • ι = ι := by
    have := congrArg (ι ≫ ·) hc
    simp only [reassoc_of% hq, Linear.comp_smul, Category.comp_id] at this
    exact this.symm
  have hι0 : ι ≠ 0 := fun e => hι (by rw [e, zero_comp])
  have hc' : c = 1 := smul_left_injective k hι0 (hc1.trans (one_smul k ι).symm)
  exact Simple.of_iso ⟨q, ι, by rw [hc, hc', one_smul], hq⟩

end CategoryTheory.IsPresemisimple
