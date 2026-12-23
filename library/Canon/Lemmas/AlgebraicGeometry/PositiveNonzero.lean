/-
Positive rational functions on a torus do not vanish.
-/
import Canon.AlgebraicGeometry.Group.PositiveFunction
import Canon.Lemmas.AlgebraicGeometry.TorusPositive

/-!
# Positive rational functions are not zero

A positive rational function is a ratio of two non-empty sums of characters, so it is not zero
and its opposite is not positive.

## Main statements

* `AlgebraicGeometry.torusOfLattice.IsPositive.ne_zero`: positive functions are not zero.
* `AlgebraicGeometry.torusOfLattice.IsPositive.not_neg`: their opposites are not positive.
-/

namespace AlgebraicGeometry.torusOfLattice

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  {f : (torusOfLattice Λ).X.left.functionField}

/-- A positive rational function is not zero. -/
theorem IsPositive.ne_zero (h : IsPositive f) : f ≠ 0 := by
  suffices ∃ a b : AddMonoidAlgebra ℕ Λ, a ≠ 0 ∧ b ≠ 0 ∧ f * natSum Λ b = natSum Λ a by
    obtain ⟨a, b, ha, -, h1⟩ := this
    rintro rfl
    rw [zero_mul] at h1
    exact natSum_ne_zero ha h1.symm
  induction h with
  | character v =>
    exact ⟨AddMonoidAlgebra.single v 1, 1, AddMonoidAlgebra.single_ne_zero.2 one_ne_zero,
      one_ne_zero, by rw [map_one, mul_one, natSum_single_one]⟩
  | add _ _ ihf ihg =>
    obtain ⟨a, b, ha, hb, h1⟩ := ihf
    obtain ⟨c, d, hc, hd, h2⟩ := ihg
    exact ⟨a * d + c * b, b * d,
      fun h => mul_ne_zero_nat ha hd (eq_zero_of_add_eq_zero h), mul_ne_zero_nat hb hd, by
        rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h2]
        ring⟩
  | mul _ _ ihf ihg =>
    obtain ⟨a, b, ha, hb, h1⟩ := ihf
    obtain ⟨c, d, hc, hd, h2⟩ := ihg
    exact ⟨a * c, b * d, mul_ne_zero_nat ha hc, mul_ne_zero_nat hb hd, by
      rw [map_mul, map_mul, ← h1, ← h2]
      ring⟩
  | @inv g _ ih =>
    obtain ⟨a, b, ha, hb, h1⟩ := ih
    have hg : g ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h1
      exact natSum_ne_zero ha h1.symm
    exact ⟨b, a, hb, ha, by rw [← h1, ← mul_assoc, inv_mul_cancel₀ hg, one_mul]⟩

/-- The opposite of a positive rational function is not positive. -/
theorem IsPositive.not_neg (h : IsPositive f) : ¬ IsPositive (-f) :=
  fun h' => (h.add h').ne_zero (add_neg_cancel f)

end AlgebraicGeometry.torusOfLattice
