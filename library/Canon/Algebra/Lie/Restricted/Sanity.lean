import Canon.Algebra.Lie.Restricted
import Mathlib.FieldTheory.Finite.GaloisField

open Multiplicative

namespace RestrictedLieAlgebra.Sanity

/-- An element `z ≠ 0` with `ξ(z) = 0` has height `1`. -/
theorem height_eq_one_of_ne_zero {L : Type*} [Zero L] (ξ : L → L) (z : L) (hz : z ≠ 0)
    (hξz : ξ z = 0) : height ξ z = 1 := by
  have key : ∀ n : ℕ, ξ^[n] z = 0 → (∀ m < n, ξ^[m] z ≠ 0) → height ξ z = n :=
    fun n hn hlt => le_antisymm (iInf₂_le n hn) (le_iInf₂ fun m hm =>
      ENat.natCast_le_natCast.mpr (not_lt.mp fun h => hlt m h hm))
  exact (key 1 hξz fun m hm => by
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    exact hz).trans Nat.cast_one

/-- Degenerate case: `0` has height `0`, whatever the restriction. -/
theorem height_zero {L : Type*} [Zero L] (ξ : L → L) : height ξ (0 : L) = 0 := by
  have key : ∀ n : ℕ, ξ^[n] (0 : L) = 0 → (∀ m < n, ξ^[m] (0 : L) ≠ 0) → height ξ (0 : L) = n :=
    fun n hn hlt => le_antisymm (iInf₂_le n hn) (le_iInf₂ fun m hm =>
      ENat.natCast_le_natCast.mpr (not_lt.mp fun h => hlt m h hm))
  exact (key 0 rfl fun m hm => absurd hm (Nat.not_lt_zero m)).trans Nat.cast_zero

/-- In `𝔽₂` with restriction `x ↦ x ^ 2` (an associative algebra's `p`-th power), the element `1`
is never killed, so it has infinite height. -/
theorem height_sq_zmod_two_one : height (fun x : ZMod 2 => x ^ 2) 1 = ⊤ := by
  refine iInf₂_eq_top.mpr fun s hs => ?_
  rw [Function.iterate_fixed (by norm_num : (fun x : ZMod 2 => x ^ 2) 1 = 1)] at hs
  exact absurd hs (by decide)

/-- The shift `(a, b, c) ↦ (0, a, b)` on `𝔽₂³`: additive, hence a restriction making `𝔽₂³` an
abelian restricted Lie algebra over `𝔽₂`. -/
def shift (v : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![0, v 0, v 1]

/-- In `𝔽₂³` with the shift restriction, `e₀` has height `3` (`ξ²(e₀) = e₂ ≠ 0`, `ξ³(e₀) = 0`). -/
theorem height_shift_e₀ : height shift ![1, 0, 0] = 3 := by
  have key : ∀ n : ℕ, shift^[n] ![1, 0, 0] = 0 → (∀ m < n, shift^[m] ![1, 0, 0] ≠ 0) →
      height shift ![1, 0, 0] = n :=
    fun n hn hlt => le_antisymm (iInf₂_le n hn) (le_iInf₂ fun m hm =>
      ENat.natCast_le_natCast.mpr (not_lt.mp fun h => hlt m h hm))
  exact (key 3 (by decide) (by decide)).trans Nat.cast_ofNat

end RestrictedLieAlgebra.Sanity

namespace FrobeniusTwistedPolynomial.Sanity

/-- The twisted commutation relation of `P[t]`: `t · r = r ^ p · t`. -/
theorem t_mul_C {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (r : R) :
    t R p * C R p r = C R p (r ^ p) * t R p := by
  let _ := frobeniusAction R p
  have h : (SkewPolynomial.X : SkewPolynomial R) * SkewPolynomial.C r =
      SkewPolynomial.C (r ^ p) * SkewPolynomial.X := by
    rw [← SkewPolynomial.monomial_zero_left, SkewPolynomial.X_mul_monomial,
      SkewPolynomial.C_mul_X_eq_monomial, zero_add]
    congr 1
  exact h

/-- Over `𝔽_p` the twist is trivial, so `t` commutes with the constants. -/
theorem t_mul_C_zmod (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    t (ZMod p) p * C (ZMod p) p r = C (ZMod p) p r * t (ZMod p) p := by
  rw [t_mul_C, ZMod.pow_card]

/-- Non-instance: over `𝔽₄` the ring `P[t]` is not commutative; `t` fails to commute with some
constant. -/
theorem exists_t_mul_C_ne :
    ∃ r : GaloisField 2 2, t (GaloisField 2 2) 2 * C _ 2 r ≠ C _ 2 r * t (GaloisField 2 2) 2 := by
  obtain ⟨r, hr⟩ : ∃ r : GaloisField 2 2, r ^ 2 ≠ r := by
    by_contra! h
    have h01 : ∀ r : GaloisField 2 2, r = 0 ∨ r = 1 := fun r => by
      have hr : r * (r - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, h r, sub_self]
      rcases mul_eq_zero.mp hr with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    classical
    have hinj : Function.Injective (fun r : GaloisField 2 2 => decide (r = 1)) := by
      intro a b hab
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp_all
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [GaloisField.card 2 2 (by norm_num), Nat.card_eq_fintype_card, Fintype.card_bool] at hle
    norm_num at hle
  refine ⟨r, fun h => hr ?_⟩
  let _ := frobeniusAction (GaloisField 2 2) 2
  have h' : (SkewPolynomial.X * SkewPolynomial.C r : SkewPolynomial (GaloisField 2 2)) =
      SkewPolynomial.C r * SkewPolynomial.X := h
  rw [← SkewPolynomial.monomial_zero_left, SkewPolynomial.X_mul_monomial,
    SkewPolynomial.monomial_zero_left, SkewPolynomial.C_mul_X_eq_monomial, zero_add] at h'
  exact SkewPolynomial.monomial_injective 1 h'

variable {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p] {L : Type*} [AddCommGroup L] [Module R L]

/-- On an abelian restricted Lie algebra viewed as a `P[t]`-module, `t` acts by the restriction. -/
theorem t_smul (ξ : L →+ L) (hξ : ∀ (r : R) (x : L), ξ (r • x) = twist R p r • ξ x) (x : L) :
    letI := moduleOfRestriction ξ hξ
    t R p • x = ξ x := by
  let _ := frobeniusAction R p
  change SkewMonoidAlgebra.liftNC (Module.toAddMonoidEnd R L : R →+ AddMonoid.End L)
    (powersHom (AddMonoid.End L) ξ) (SkewMonoidAlgebra.single (ofAdd 1) 1) x = ξ x
  rw [SkewMonoidAlgebra.liftNC_single]
  exact one_smul R (ξ x)

/-- On an abelian restricted Lie algebra viewed as a `P[t]`-module, the constants act through the
`R`-module structure. -/
theorem C_smul (ξ : L →+ L) (hξ : ∀ (r : R) (x : L), ξ (r • x) = twist R p r • ξ x) (r : R)
    (x : L) :
    letI := moduleOfRestriction ξ hξ
    C R p r • x = r • x := by
  let _ := frobeniusAction R p
  change SkewMonoidAlgebra.liftNC (Module.toAddMonoidEnd R L : R →+ AddMonoid.End L)
    (powersHom (AddMonoid.End L) ξ) (SkewMonoidAlgebra.single 1 r) x = r • x
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

end FrobeniusTwistedPolynomial.Sanity

