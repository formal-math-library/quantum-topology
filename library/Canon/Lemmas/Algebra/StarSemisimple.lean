/-
Artinian star rings with a proper involution are semisimple.
-/
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Algebra.Star.Basic

/-!
# Artinian star rings with a proper involution are semisimple

In a star ring in which `star a * a = 0` only for `a = 0`, a self-adjoint nilpotent element is
zero (`Canon.eq_zero_of_star_eq_self_of_pow_eq_zero`).  If the ring is Artinian its Jacobson
radical is nilpotent, so it is zero and the ring is semisimple
(`Canon.isSemisimpleRing_of_star_mul_self_eq_zero`).
-/

namespace Canon

variable {R : Type*} [Ring R] [StarRing R]

/-- In a star ring where `star a * a = 0` only for `a = 0`, a self-adjoint nilpotent element is
zero. -/
theorem eq_zero_of_star_eq_self_of_pow_eq_zero (h : ∀ a : R, star a * a = 0 → a = 0) :
    ∀ (n : ℕ) (x : R), star x = x → x ^ (n + 1) = 0 → x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using hn
    · have hm : (n + 2) / 2 - 1 < n := by omega
      refine ih _ hm x hx (h _ ?_)
      have e : (n + 2) / 2 - 1 + 1 + ((n + 2) / 2 - 1 + 1) =
          n + 1 + ((n + 2) / 2 * 2 - (n + 1)) := by
        omega
      rw [star_pow, hx, ← pow_add, e, pow_add, hn, zero_mul]

/-- An Artinian star ring in which `star a * a = 0` only for `a = 0` is semisimple: its Jacobson
radical is nilpotent, and a self-adjoint nilpotent element is zero. -/
theorem isSemisimpleRing_of_star_mul_self_eq_zero [IsArtinianRing R]
    (h : ∀ a : R, star a * a = 0 → a = 0) : IsSemisimpleRing R := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, ← Ideal.jacobson_bot, eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have hy : star x * x ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.mul_mem_left _ _ hx
  have hyn : (star x * x) ^ n = 0 := by
    have := Ideal.pow_mem_pow hy n
    rwa [hn] at this
  have hy0 : star x * x = 0 :=
    eq_zero_of_star_eq_self_of_pow_eq_zero h n _ (by rw [star_mul, star_star])
      (by rw [pow_succ, hyn, zero_mul])
  exact h x hy0

end Canon
