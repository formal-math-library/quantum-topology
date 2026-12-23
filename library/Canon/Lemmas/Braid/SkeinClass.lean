import Canon.Lemmas.Braid.SkeinUniqueness

/-!
# Class functions on a braid group with a skein relation

A class function on the braids on `n + 1` strands with the skein relation
`f(x σᵢ y) - f(x σᵢ⁻¹ y) = z f(x y)`, where `z` is not a zero divisor, is determined by its values
at the braids that are Markov equivalent to the braid on one strand.  The number of strands is
fixed, and nothing is asked of the second Markov move.

## Main statements

* `Braid.eq_zero_of_skein_of_unknot`: such a function that vanishes at these braids is zero.
-/

namespace Braid

open BraidGroup

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {z : R}

/-- A function with the skein relation that takes the same value at `x a` and at `a x`, for the
braids `a` on the first `n` strands, and vanishes at the braids that are Markov equivalent to the
braid on one strand, is zero. -/
theorem eq_zero_of_skein_of_inclSucc_comm (hz : z ≠ 0) (n : ℕ) (f : BraidGroup (n + 1) → R)
    (hS : ∀ (x y : BraidGroup (n + 1)) (i : Fin n),
      f (x * σ (n := n + 1) i * y) - f (x * (σ (n := n + 1) i)⁻¹ * y) = z * f (x * y))
    (hc : ∀ (x : BraidGroup (n + 1)) (a : BraidGroup n),
      f (x * inclSucc n a) = f (inclSucc n a * x))
    (h1 : ∀ b : BraidGroup (n + 1), MarkovEquiv ⟨1, 1⟩ ⟨n + 1, b⟩ → f b = 0)
    (b : BraidGroup (n + 1)) : f b = 0 := by
  induction n with
  | zero =>
    have := subsingleton_of_le_one (n := 1) le_rfl
    rw [Subsingleton.elim b 1]
    exact h1 1 (.refl _)
  | succ n ih =>
    refine eq_zero_of_skein_of_inclSucc (n + 1) f hS (fun a => ?_) (fun j hj a a' => ?_) b
    · refine ih (fun a => f (inclSucc (n + 1) a)) (fun x y i => ?_) (fun x a => ?_)
        (fun a ha => ?_) a
      · have h := hS (inclSucc (n + 1) x) (inclSucc (n + 1) y) i.castSucc
        simpa only [map_mul, map_inv, inclSucc_σ_castSucc] using h
      · rw [map_mul, map_mul, hc]
      · have h := hS (inclSucc (n + 1) a) 1 (Fin.last n)
        rw [mul_one, mul_one, mul_one, h1 _ (ha.trans (.stab a)), h1 _ (ha.trans (.stab_inv a)),
          sub_self] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hz
    · obtain rfl : j = Fin.last n := Fin.ext (by simpa using hj)
      rw [hc, ← mul_assoc, ← map_mul]
      refine ih (fun a => f (inclSucc (n + 1) a * σ (n := n + 2) (Fin.last n))) (fun x y i => ?_)
        (fun x a => ?_) (fun a ha => h1 _ (ha.trans (.stab a))) (a' * a)
      · have h := hS (inclSucc (n + 1) x) (inclSucc (n + 1) y * σ (n := n + 2) (Fin.last n))
          i.castSucc
        simpa only [map_mul, map_inv, inclSucc_σ_castSucc, mul_assoc] using h
      · rw [map_mul, mul_assoc, ← (commute_σ_last_inclSucc_inclSucc n a).eq, ← mul_assoc, hc,
          map_mul, mul_assoc]

/-- **Class functions with a skein relation.**  A class function on the braids on `n + 1` strands
with the skein relation that vanishes at the braids that are Markov equivalent to the braid on one
strand is zero. -/
theorem eq_zero_of_skein_of_unknot (hz : z ≠ 0) {n : ℕ} {f : BraidGroup (n + 1) → R}
    (hc : ∀ x y, f (x * y) = f (y * x))
    (hS : ∀ (x y : BraidGroup (n + 1)) (i : Fin n),
      f (x * σ (n := n + 1) i * y) - f (x * (σ (n := n + 1) i)⁻¹ * y) = z * f (x * y))
    (h1 : ∀ b : BraidGroup (n + 1), MarkovEquiv ⟨1, 1⟩ ⟨n + 1, b⟩ → f b = 0)
    (b : BraidGroup (n + 1)) : f b = 0 :=
  eq_zero_of_skein_of_inclSucc_comm hz n f hS (fun x _ => hc x _) h1 b

end Braid
