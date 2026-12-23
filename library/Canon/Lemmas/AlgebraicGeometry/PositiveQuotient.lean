import Canon.Lemmas.AlgebraicGeometry.PositiveNonzero

/-!
# Positive rational functions are quotients of sums of characters

## Main statements

* `AlgebraicGeometry.torusOfLattice.isPositive_iff_exists_eq_div`
-/

namespace AlgebraicGeometry.torusOfLattice

open AddMonoidAlgebra

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  {f : (torusOfLattice Λ).X.left.functionField}

/-- A sum of characters is positive, unless it is empty. -/
theorem isPositive_sum {s : Multiset Λ} (hs : s ≠ 0) :
    IsPositive (s.map fun v => toFunctionField Λ (single v 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons v s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    rcases eq_or_ne s 0 with rfl | h
    · rw [Multiset.map_zero, Multiset.sum_zero, add_zero]
      exact .character v
    · exact (IsPositive.character v).add (ih h)

/-- **Positive rational functions are quotients of linear combinations of characters with positive
integral coefficients.**  So `AlgebraicGeometry.torusOfLattice.IsPositive f` says that `f = f₁ / f₂`
for two sums `f₁`, `f₂` of characters, not empty, in which a character may occur several times. -/
theorem isPositive_iff_exists_eq_div :
    IsPositive f ↔ ∃ s t : Multiset Λ, s ≠ 0 ∧ t ≠ 0 ∧
      f = (s.map fun v => toFunctionField Λ (single v 1)).sum /
        (t.map fun v => toFunctionField Λ (single v 1)).sum := by
  have hmul : ∀ s t : Multiset Λ, s ≠ 0 → t ≠ 0 → ∃ r : Multiset Λ, r ≠ 0 ∧
      (r.map fun v => toFunctionField Λ (single v 1)).sum =
        (s.map fun v => toFunctionField Λ (single v 1)).sum *
          (t.map fun v => toFunctionField Λ (single v 1)).sum := fun s t hs ht => by
    refine ⟨s.bind fun v => t.map (v + ·), ?_, ?_⟩
    · obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hs
      obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero ht
      exact fun h => Multiset.notMem_zero (v + w)
        (h ▸ Multiset.mem_bind.2 ⟨v, hv, Multiset.mem_map_of_mem _ hw⟩)
    · have h : ∀ v w : Λ, toFunctionField Λ (single (v + w) 1) =
          toFunctionField Λ (single v 1) * toFunctionField Λ (single w 1) := fun v w => by
        rw [← map_mul, single_mul_single, one_mul]
      rw [Multiset.map_bind, Multiset.sum_bind]
      simp only [Multiset.map_map, Function.comp_def, h, Multiset.sum_map_mul_left,
        Multiset.sum_map_mul_right]
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | character v =>
      refine ⟨{v}, {0}, Multiset.singleton_ne_zero _, Multiset.singleton_ne_zero _, ?_⟩
      rw [Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.sum_singleton, ← AddMonoidAlgebra.one_def, map_one, div_one]
    | add _ _ ihf ihg =>
      obtain ⟨s, t, hs, ht, rfl⟩ := ihf
      obtain ⟨s', t', hs', ht', rfl⟩ := ihg
      obtain ⟨a, ha, h1⟩ := hmul s t' hs ht'
      obtain ⟨b, -, h2⟩ := hmul t s' ht hs'
      obtain ⟨c, hc, h3⟩ := hmul t t' ht ht'
      refine ⟨a + b, c, fun h => ha (add_eq_zero.1 h).1, hc, ?_⟩
      rw [Multiset.map_add, Multiset.sum_add, h1, h2, h3,
        div_add_div _ _ (isPositive_sum ht).ne_zero (isPositive_sum ht').ne_zero]
    | mul _ _ ihf ihg =>
      obtain ⟨s, t, hs, ht, rfl⟩ := ihf
      obtain ⟨s', t', hs', ht', rfl⟩ := ihg
      obtain ⟨a, ha, h1⟩ := hmul s s' hs hs'
      obtain ⟨c, hc, h3⟩ := hmul t t' ht ht'
      exact ⟨a, c, ha, hc, by rw [h1, h3, div_mul_div_comm]⟩
    | inv _ ih =>
      obtain ⟨s, t, hs, ht, rfl⟩ := ih
      exact ⟨t, s, ht, hs, inv_div _ _⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    rw [div_eq_mul_inv]
    exact (isPositive_sum hs).mul (isPositive_sum ht).inv

end AlgebraicGeometry.torusOfLattice
