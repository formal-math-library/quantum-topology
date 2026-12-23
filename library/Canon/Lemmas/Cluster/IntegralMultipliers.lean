/-
The multipliers of feeds with frozen indices are positive integers up to a common factor.
-/
import Canon.Cluster.Feed
import Canon.Cluster.FrozenFeed
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring

/-!
# Integral multipliers

The quadruples `(I, I₀, ε, d)` of Fock and Goncharov have positive integers as multipliers.  Those
of `Cluster.FrozenFeed` are positive rational numbers, but up to one common factor this is the same:
each of them belongs to exactly one quadruple with integral multipliers without a common divisor.

## Main result

* `Cluster.FrozenFeed.existsUnique_integral`
-/

namespace Cluster.FrozenFeed

variable {I : Type*} [Finite I]

/-- Every feed with frozen indices comes, up to a common factor of its multipliers, from exactly one
feed whose multipliers are positive integers without a common divisor, and a subset of the
indices. -/
theorem existsUnique_integral [Nonempty I] (f : FrozenFeed I) : ∃! p : Feed I × Set I,
    p.1.ε = f.ε ∧ p.2 = f.frozen ∧ (∃ r : ℚ, ∀ i, (p.1.d i : ℚ) = r * f.d i) ∧
      ∀ n : ℕ, (∀ i, n ∣ p.1.d i) → n = 1 := by
  have := Fintype.ofFinite I
  have hgcd {d : I → ℕ} (h : ∀ n : ℕ, (∀ i, n ∣ d i) → n = 1) : Finset.univ.gcd d = 1 :=
    h _ fun i => Finset.gcd_dvd (Finset.mem_univ i)
  -- positive integers that are proportional to the multipliers
  obtain ⟨n, r, hr, hn⟩ : ∃ (n : I → ℕ) (r : ℚ), r ≠ 0 ∧ ∀ i, (n i : ℚ) = r * f.d i := by
    have h (i : I) : ∃ n : ℕ, (n : ℚ) = (∏ j, (f.d j).den : ℕ) * f.d i := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (f.d j).den) (Finset.mem_univ i)
      refine ⟨c * (f.d i).num.toNat, ?_⟩
      have h₁ : (((f.d i).num.toNat : ℤ) : ℚ) = (f.d i).num := by
        rw [Int.toNat_of_nonneg (Rat.num_pos.2 (f.d_pos i)).le]
      rw [hc, Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast (f.d i).num.toNat, h₁,
        ← Rat.mul_den_eq_num]
      ring
    choose n hn using h
    exact ⟨n, _, Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (f.d j).den_nz), hn⟩
  have hn₀ (i : I) : n i ≠ 0 := fun h => by
    have := hn i
    rw [h, Nat.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.elim hr (f.d_pos i).ne'
  obtain ⟨i₀⟩ := ‹Nonempty I›
  set g := Finset.univ.gcd n
  have hg₀ : g ≠ 0 := fun h => hn₀ i₀ (Finset.gcd_eq_zero_iff.1 h i₀ (Finset.mem_univ i₀))
  have hdvd (i : I) : g ∣ n i := Finset.gcd_dvd (Finset.mem_univ i)
  have hd (i : I) : ((n i / g : ℕ) : ℚ) = r / g * f.d i := by
    rw [Nat.cast_div (hdvd i) (Nat.cast_ne_zero.2 hg₀), hn]
    ring
  refine ⟨(⟨f.ε, fun i => n i / g, fun i => Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (hn₀ i))
    (hdvd i)) (Nat.pos_of_ne_zero hg₀), fun i j => ?_⟩, f.frozen), ⟨rfl, rfl, ⟨r / g, hd⟩, ?_⟩, ?_⟩
  · rw [hd, hd, mul_comm, mul_comm _ (f.d i), ← div_div, ← div_div, f.skew, neg_div]
  · intro m hm
    have := Finset.gcd_div_eq_one (Finset.mem_univ i₀) (hn₀ i₀)
    exact Nat.dvd_one.1 (this ▸ Finset.dvd_gcd fun i _ => hm i)
  · rintro ⟨⟨ε, d, h₁, h₂⟩, F⟩ ⟨rfl, rfl, ⟨r', h₃⟩, h₄⟩
    have h₅ (i : I) : n i / g = d i := by
      have h₆ (j : I) : d i * (n j / g) = n i / g * d j := by
        have : (d i : ℚ) * ((n j / g : ℕ) : ℚ) = ((n i / g : ℕ) : ℚ) * d j := by
          rw [hd, hd, h₃, h₃]
          ring
        exact_mod_cast this
      have h₇ := Finset.gcd_div_eq_one (Finset.mem_univ i₀) (hn₀ i₀)
      calc n i / g = n i / g * Finset.univ.gcd d := by rw [hgcd h₄, mul_one]
        _ = Finset.univ.gcd fun j => n i / g * d j := by rw [Finset.gcd_mul_left, normalize_eq]
        _ = Finset.univ.gcd fun j => d i * (n j / g) := by simp only [h₆]
        _ = d i * Finset.univ.gcd fun j => n j / g := by rw [Finset.gcd_mul_left, normalize_eq]
        _ = d i := by rw [h₇, mul_one]
    simp only [Prod.mk.injEq, Feed.mk.injEq, and_true, true_and]
    exact funext fun i => (h₅ i).symm

end Cluster.FrozenFeed
