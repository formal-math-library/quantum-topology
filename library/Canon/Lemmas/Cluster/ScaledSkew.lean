import Canon.Cluster.FeedQuantumTorus
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Field

/-!
# The integers `N * ε̂ k l` of a feed

For a feed `(I, ε, d)` the rational matrix `ε̂ k l = ε k l / d l` is skew-symmetric, and the
least common multiple `N` of the `d k` clears its denominators. The integers
`N * ε̂ k l = ε k l * (N / d l)` are the exponents of `q ^ (1 / N)` in the relations of the
quantum torus algebra of the feed; here it is proved that they form a skew-symmetric matrix and
that they are the entries of `ε` when every `d k` is `1`.
-/

namespace Cluster.Feed.QuantumTorus

variable {I : Type*} [Finite I]

/-- Every `d k` divides the least common multiple of the family `d`. -/
theorem d_dvd_lcmD (i : Feed I) (k : I) : i.d k ∣ lcmD i :=
  Finset.dvd_lcm (f := id) ((Set.finite_range i.d).mem_toFinset.2 ⟨k, rfl⟩)

/-- The least common multiple of a family `d` with constant value `1` is `1`. -/
theorem lcmD_eq_one (i : Feed I) (h : ∀ k, i.d k = 1) : lcmD i = 1 := by
  refine Nat.dvd_one.1 (Finset.lcm_dvd fun n hn => ?_)
  obtain ⟨k, rfl⟩ := (Set.finite_range i.d).mem_toFinset.1 hn
  exact (h k).dvd

/-- The integer `scaledSkew i k l` is the rational number `N * (ε k l / d l)`. -/
theorem cast_scaledSkew (i : Feed I) (k l : I) :
    (scaledSkew i k l : ℚ) = lcmD i * ((i.ε k l : ℚ) / i.d l) := by
  have hd : ((i.d l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (i.d_pos l).ne'
  rw [scaledSkew, Int.cast_mul, Int.cast_natCast, Nat.cast_div (d_dvd_lcmD i l) hd]
  ring

/-- The integers `N * ε̂ k l` form a skew-symmetric matrix. -/
theorem scaledSkew_antisymm (i : Feed I) (k l : I) : scaledSkew i k l = -scaledSkew i l k := by
  have h : (scaledSkew i k l : ℚ) = -(scaledSkew i l k : ℚ) := by
    rw [cast_scaledSkew, cast_scaledSkew, i.skew k l]
    ring
  exact_mod_cast h

/-- If every `d k` is `1`, the integers `N * ε̂ k l` are the entries `ε k l`. -/
theorem scaledSkew_eq_of_d_eq_one (i : Feed I) (h : ∀ k, i.d k = 1) (k l : I) :
    scaledSkew i k l = i.ε k l := by
  rw [scaledSkew, lcmD_eq_one i h, h l, Nat.div_one, Nat.cast_one, mul_one]

end Cluster.Feed.QuantumTorus
