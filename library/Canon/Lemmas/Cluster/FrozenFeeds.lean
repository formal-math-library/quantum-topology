/-
Feeds with frozen indices and feeds with integer multipliers.
-/
import Canon.Cluster.FrozenFeed
import Canon.Cluster.Feed
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Feeds with frozen indices

Multipliers that are positive rational numbers have a common denominator, and a common factor of the
multipliers changes nothing in the condition on a feed.

## Main results

* `Cluster.exists_frozenFeed_eq_iff`: feeds with frozen indices are feeds with positive integer
  multipliers, up to a common factor, and a set of indices.
-/

namespace Cluster

variable {I : Type*} [Finite I]

/-- **Feeds with frozen indices are the source's.**  A matrix `ε`, multipliers `d` and a set `F` of
indices form a feed with frozen indices exactly when `ε` is the matrix of a feed with positive
integer multipliers, of which those in `d` are a common multiple by a positive rational number; the
set `F` is arbitrary. -/
theorem exists_frozenFeed_eq_iff {ε : Matrix I I ℤ} {d : I → ℚ} {F : Set I} :
    (∃ f : FrozenFeed I, f.ε = ε ∧ f.d = d ∧ f.frozen = F) ↔
      ∃ (g : Feed I) (c : ℚ), 0 < c ∧ g.ε = ε ∧ ∀ i, d i = c * g.d i := by
  constructor
  · rintro ⟨f, rfl, rfl, -⟩
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) f.d
    have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    have hc : (0 : ℚ) < |((b : ℤ) : ℚ)| := abs_pos.2 (Int.cast_ne_zero.2 hb0)
    choose n hn using hb
    have hd : ∀ i, ((n i).natAbs : ℚ) = |((b : ℤ) : ℚ)| * f.d i := fun i ↦ by
      rw [Nat.cast_natAbs, Int.cast_abs, ← eq_intCast (algebraMap ℤ ℚ), hn, zsmul_eq_mul, abs_mul,
        abs_of_pos (f.d_pos i)]
    refine ⟨⟨f.ε, fun i ↦ (n i).natAbs, fun i ↦ ?_, fun i j ↦ ?_⟩, |((b : ℤ) : ℚ)|⁻¹,
      inv_pos.2 hc, rfl, fun i ↦ ?_⟩
    · exact Nat.cast_pos.1 ((hd i).symm ▸ mul_pos hc (f.d_pos i) : (0 : ℚ) < _)
    · rw [hd, hd, mul_comm, ← div_div, f.skew i j, neg_div, div_div, mul_comm (f.d i)]
    · rw [hd, inv_mul_cancel_left₀ hc.ne']
  · rintro ⟨g, c, hc, rfl, hd⟩
    refine ⟨⟨⟨g.ε, d, fun i ↦ hd i ▸ mul_pos hc (Nat.cast_pos.2 (g.d_pos i)), fun i j ↦ ?_⟩, F⟩,
      rfl, rfl, rfl⟩
    rw [hd, hd, mul_comm, ← div_div, g.skew i j, neg_div, div_div, mul_comm (g.d i : ℚ)]

end Cluster
