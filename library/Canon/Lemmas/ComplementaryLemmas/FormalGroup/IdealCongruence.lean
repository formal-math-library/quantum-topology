import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Congruences of power series modulo powers of an ideal

For an ideal `I` of `A`, `coeffIdeal τ I` is the ideal of the power series over `A` all of whose
coefficients lie in `I`. If `p ∈ 𝔞` and `x ≡ y` modulo `𝔞`, then the `p ^ r`-th powers are congruent
modulo `𝔞 ^ (r + 1)`; a lift `σ` of the `q`-th power map modulo `𝔞` turns `G(X)` into a series
`σ_* G(X ^ q)` congruent to `G(X) ^ q`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {A τ : Type*} [CommRing A]

/-- The ideal of the power series all of whose coefficients lie in the ideal `I`. -/
def coeffIdeal (τ : Type*) (I : Ideal A) : Ideal (MvPowerSeries τ A) :=
  RingHom.ker (MvPowerSeries.map (σ := τ) (Ideal.Quotient.mk I))

/-- A series lies in `coeffIdeal τ I` exactly when its coefficients lie in `I`. -/
theorem mem_coeffIdeal {I : Ideal A} {f : MvPowerSeries τ A} :
    f ∈ coeffIdeal τ I ↔ ∀ n, coeff n f ∈ I := by
  simp only [coeffIdeal, RingHom.mem_ker, MvPowerSeries.ext_iff, coeff_map, map_zero,
    Ideal.Quotient.eq_zero_iff_mem]

/-- `coeffIdeal τ I` grows with `I`. -/
theorem coeffIdeal_mono {I J : Ideal A} (h : I ≤ J) : coeffIdeal τ I ≤ coeffIdeal τ J :=
  fun _ hf ↦ mem_coeffIdeal.2 fun n ↦ h (mem_coeffIdeal.1 hf n)

/-- The product of series with coefficients in `I` and in `J` has coefficients in `I J`. -/
theorem mul_mem_coeffIdeal {I J : Ideal A} {f g : MvPowerSeries τ A} (hf : f ∈ coeffIdeal τ I)
    (hg : g ∈ coeffIdeal τ J) : f * g ∈ coeffIdeal τ (I * J) := by
  classical
  refine mem_coeffIdeal.2 fun n ↦ ?_
  rw [coeff_mul]
  exact sum_mem fun x _ ↦ Ideal.mul_mem_mul (mem_coeffIdeal.1 hf _) (mem_coeffIdeal.1 hg _)

/-- If `p ∈ 𝔞` and `x ≡ y` modulo `𝔞 ^ (r + 1)`, then `x ^ p ≡ y ^ p` modulo `𝔞 ^ (r + 2)`. -/
theorem pow_sub_pow_mem_coeffIdeal {𝔞 : Ideal A} {p : ℕ} (hp : (p : A) ∈ 𝔞) {r : ℕ}
    {x y : MvPowerSeries τ A} (h : x - y ∈ coeffIdeal τ (𝔞 ^ (r + 1))) :
    x ^ p - y ^ p ∈ coeffIdeal τ (𝔞 ^ (r + 2)) := by
  have h1 : x - y ∈ coeffIdeal τ 𝔞 :=
    coeffIdeal_mono (Ideal.pow_le_self r.succ_ne_zero) h
  have hpC : (p : MvPowerSeries τ A) ∈ coeffIdeal τ 𝔞 := by
    rw [coeffIdeal, RingHom.mem_ker, map_natCast]
    have : ((p : A ⧸ 𝔞)) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk 𝔞)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
    rw [← map_natCast (C (σ := τ) (R := A ⧸ 𝔞)), this, map_zero]
  have hs : (∑ i ∈ range p, x ^ i * y ^ (p - 1 - i)) ∈ coeffIdeal τ 𝔞 := by
    have e : Ideal.Quotient.mk (coeffIdeal τ 𝔞) x = Ideal.Quotient.mk (coeffIdeal τ 𝔞) y :=
      Ideal.Quotient.eq.2 h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    have : ∀ i ∈ range p, Ideal.Quotient.mk (coeffIdeal τ 𝔞) (x ^ i * y ^ (p - 1 - i)) =
        Ideal.Quotient.mk (coeffIdeal τ 𝔞) y ^ (p - 1) := fun i hi ↦ by
      rw [map_mul, map_pow, map_pow, e, ← pow_add]
      congr 1
      have := mem_range.1 hi
      omega
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, ← map_natCast
      (Ideal.Quotient.mk (coeffIdeal τ 𝔞)), Ideal.Quotient.eq_zero_iff_mem.2 hpC, zero_mul]
  rw [← geom_sum₂_mul, pow_succ' 𝔞 (r + 1)]
  exact mul_mem_coeffIdeal hs h

/-- If `p ∈ 𝔞` and `x ≡ y` modulo `𝔞`, then `x ^ (p ^ r) ≡ y ^ (p ^ r)` modulo `𝔞 ^ (r + 1)`. -/
theorem pow_pow_sub_pow_pow_mem_coeffIdeal {𝔞 : Ideal A} {p : ℕ} (hp : (p : A) ∈ 𝔞)
    {x y : MvPowerSeries τ A} (h : x - y ∈ coeffIdeal τ 𝔞) (r : ℕ) :
    x ^ p ^ r - y ^ p ^ r ∈ coeffIdeal τ (𝔞 ^ (r + 1)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ p r, pow_mul, pow_mul]
    exact pow_sub_pow_mem_coeffIdeal hp ih

/-- The same for a power `q = p ^ s`, `s ≥ 1`: `x ^ (q ^ r) ≡ y ^ (q ^ r)` modulo `𝔞 ^ (r + 1)`. -/
theorem pow_pow_sub_pow_pow_mem_coeffIdeal' {𝔞 : Ideal A} {p q s : ℕ} (hp : (p : A) ∈ 𝔞)
    (hs : 0 < s) (hq : q = p ^ s) {x y : MvPowerSeries τ A} (h : x - y ∈ coeffIdeal τ 𝔞) (r : ℕ) :
    x ^ q ^ r - y ^ q ^ r ∈ coeffIdeal τ (𝔞 ^ (r + 1)) := by
  rw [hq, ← pow_mul]
  exact coeffIdeal_mono (Ideal.pow_le_pow_right (by nlinarith))
    (pow_pow_sub_pow_pow_mem_coeffIdeal hp h (s * r))

/-- Let `p ∈ 𝔞` be a prime, `N` a power of `p` and `φ` an endomorphism of `A` with `φ(a) ≡ a ^ N`
modulo `𝔞`. Then `φ_* G(X ^ N) ≡ G(X) ^ N` modulo `𝔞` for every power series `G` over `A`. -/
theorem map_expand_sub_pow_mem_coeffIdeal {𝔞 : Ideal A} {p : ℕ} (hp : p.Prime) (hp𝔞 : (p : A) ∈ 𝔞)
    {N s : ℕ} (hN : N = p ^ s) {φ : A →+* A} (hφ : ∀ a, φ a - a ^ N ∈ 𝔞) (hN0 : N ≠ 0)
    (G : MvPowerSeries τ A) :
    MvPowerSeries.map φ (expand N hN0 G) - G ^ N ∈ coeffIdeal τ 𝔞 := by
  subst hN
  rw [coeffIdeal, RingHom.mem_ker, map_sub, sub_eq_zero]
  rcases subsingleton_or_nontrivial (A ⧸ 𝔞) with h | h
  · exact MvPowerSeries.ext fun n ↦ Subsingleton.elim _ _
  have : CharP (A ⧸ 𝔞) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔞)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp𝔞
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar (A ⧸ 𝔞) p := ExpChar.prime hp
  have hcomp : (Ideal.Quotient.mk 𝔞).comp φ =
      (iterateFrobenius (A ⧸ 𝔞) p s).comp (Ideal.Quotient.mk 𝔞) := by
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, ← map_pow]
    exact Ideal.Quotient.eq.2 (hφ a)
  rw [map_pow, ← map_iterateFrobenius_expand p hp.ne_zero, ← map_expand, MvPowerSeries.map_map,
    MvPowerSeries.map_map, hcomp]

end ComplementaryLemmas.FunctionalEquation
