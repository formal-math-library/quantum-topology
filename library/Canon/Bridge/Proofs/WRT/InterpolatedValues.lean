/-
Families of values at roots of unity, indexed by the two fourth roots `A` and `-A`.
-/
import Canon.Bridge.Proofs.HabiroRing.Basic
import Canon.Lemmas.WRT.FourthRoot
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Canon.WRT.OhtsukiSeries
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Interpolated values at roots of unity

The invariants of Witten, Reshetikhin and Turaev are indexed here by the variable `A` of the
Kauffman bracket and in the other development by the fourth root `-A` of `ζ`.  For two families
`V`, `W` of values with `V r A = W r (-A)`, the ways of saying that an element of the Habiro ring,
a power series or a cyclotomic expansion interpolates them agree.

## Main results

* `WRT.forall_iff_eq_eval_of_interpolatesAtRootsOfUnity`: interpolation by the Habiro ring.
* `WRT.interpolates_iff_convergesAtOddPrimePowers`: interpolation by a series in `q - 1`.
* `WRT.exists_expansion_of_values`: cyclotomic expansions.
-/

open scoped LaurentPolynomial

noncomputable section

namespace WRT

variable {V W : ℕ → ℂˣ → ℂ → Prop}

/-- The fourth power of a primitive `4r`-th root of unity has order `r`. -/
theorem orderOf_pow_four {a : ℂ} {r : ℕ} (hr : 0 < r) (ha : IsPrimitiveRoot a (4 * r)) :
    orderOf (a ^ 4) = r :=
  (ha.pow (by omega) rfl).eq_orderOf.symm

/-- The negative of a unit has the same fourth power. -/
theorem val_neg_pow_four (A : ℂˣ) : ((-A : ℂˣ) : ℂ) ^ 4 = (A : ℂ) ^ 4 := by
  rw [Units.val_neg]; ring

/-- The negative of a primitive `4r`-th root of unity, as a unit. -/
theorem isPrimitiveRoot_val_neg {A : ℂˣ} {r : ℕ} (hr : 0 < r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (4 * r) := by
  rw [Units.val_neg]
  exact isPrimitiveRoot_neg_of_four_mul hr.ne' hA

variable (hVW : ∀ (r : ℕ) (A : ℂˣ), 0 < r → IsPrimitiveRoot (A : ℂ) (4 * r) →
  ∀ t : ℂ, V r A t ↔ W r (-A) t)
include hVW

/-- An element of the Habiro ring whose evaluations are the only values of `W` gives those of
`V`, at every fourth root of `ζ` that is a primitive root of unity of order `4r`. -/
theorem forall_iff_eq_eval_of_interpolatesAtRootsOfUnity {J : Canon.HabiroRing ℤ}
    (hJ : Canon.ClosedOrientedManifold.InterpolatesAtRootsOfUnity J W)
    (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ)) (t : ℂ) :
    V (orderOf ζ) A t ↔ t = HabiroRingB.eval ζ hζ (HabiroRingB.toOther.symm J) := by
  have hr : 0 < orderOf ζ := orderOf_pos_iff.2 hζ
  rw [hVW _ A hr hprim, hJ _ hr (-A) (isPrimitiveRoot_val_neg hr hprim),
    HabiroRingB.eval_toOther_symm]
  simp only [val_neg_pow_four, hA]

/-- A series interpolates `V` at the roots of odd prime power order exactly when it converges
`p`-adically there to values of `W`. -/
theorem interpolates_iff_convergesAtOddPrimePowers (x : PowerSeries ℤ) :
    IsOhtsukiSeries.Interpolates V x ↔ Canon.ConvergesAtOddPrimePowers x W := by
  constructor
  · intro h p hp h2 e he z hz
    have hr : 0 < p ^ e := pow_pos hp.pos e
    obtain ⟨t, ht, hval⟩ := h p e (-z) hp (hp.odd_of_ne_two h2) he.ne'
      (isPrimitiveRoot_val_neg hr hz)
    rw [hVW _ _ hr (isPrimitiveRoot_val_neg hr hz), neg_neg] at ht
    rw [val_neg_pow_four] at hval
    exact ⟨t, ht, (CyclotomicAdic.hasPAdicValueAt_iff hp he.ne'
      (hz.pow (by omega) rfl) x t).1 hval⟩
  · intro h p e A hp hodd he hA
    have hr : 0 < p ^ e := pow_pos hp.pos e
    obtain ⟨t, ht, hval⟩ := h p hp (by rintro rfl; simp [Nat.odd_iff] at hodd) e
      (Nat.pos_of_ne_zero he) (-A) (isPrimitiveRoot_val_neg hr hA)
    rw [val_neg_pow_four] at hval
    exact ⟨t, (hVW _ A hr hA t).2 ht, (CyclotomicAdic.hasPAdicValueAt_iff hp he
      (hA.pow (by omega) rfl) x t).2 hval⟩

/-- Two cyclotomic expansions of a rational series that give the values of `W`, written with
`(1 - q) ⋯ (1 - qⁿ)`, give two that express the values of `V` with `(q - 1) ⋯ (qⁿ - 1)`. -/
theorem exists_expansion_of_values {s : PowerSeries ℚ}
    (h : ∃ c c' : ℕ → LaurentPolynomial ℤ, c ≠ c' ∧
      ∀ d ∈ ({c, c'} : Set (ℕ → LaurentPolynomial ℤ)),
        (∀ N k : ℕ, k < N → PowerSeries.coeff k s =
          PowerSeries.coeff k (PowerSeries.map (Int.castRingHom ℚ)
            (∑ n ∈ Finset.range N, LaurentPolynomial.eval₂ (PowerSeries.C (R := ℤ))
              (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
                IsUnit (1 + PowerSeries.X : PowerSeries ℤ)).unit (d n) *
              ((-1) ^ n * Canon.qPochhammer (1 + PowerSeries.X) n)))) ∧
        ∀ (r : ℕ), 0 < r → ∀ (z : ℂˣ), IsPrimitiveRoot (z : ℂ) (4 * r) →
          ∀ x : ℂ, W r z x ↔ x = ∑ n ∈ Finset.range r,
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (z ^ 4) (d n) *
                ((-1) ^ n * Canon.qPochhammer ((z : ℂ) ^ 4) n)) :
    ∃ (q : (PowerSeries ℚ)ˣ) (l l' : ℕ → ℤ[T;T⁻¹]),
      (q : PowerSeries ℚ) = 1 + PowerSeries.X ∧ l ≠ l' ∧
      ∀ c : ℕ → ℤ[T;T⁻¹], c = l ∨ c = l' →
        (∀ N : ℕ, PowerSeries.X ^ N ∣ s -
          ∑ n ∈ Finset.range N,
            LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q (c n) *
              ∏ i ∈ Finset.range n, ((q : PowerSeries ℚ) ^ (i + 1) - 1)) ∧
        ∀ ζ A : ℂˣ, IsOfFinOrder ζ → (A : ℂ) ^ 4 = (ζ : ℂ) →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∀ t : ℂ, V (orderOf ζ) A t ↔
              t = ∑ n ∈ Finset.range (orderOf ζ),
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (c n) *
                  ∏ i ∈ Finset.range n, ((ζ : ℂ) ^ (i + 1) - 1) := by
  have hprod : ∀ {R : Type} [CommRing R] (x : R) (n : ℕ),
      ∏ i ∈ Finset.range n, (x ^ (i + 1) - 1) = (-1) ^ n * Canon.qPochhammer x n := by
    intro R _ x n
    have hc : ((-1 : R) ^ n) = ∏ _i ∈ Finset.range n, (-1 : R) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [Canon.qPochhammer, hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  obtain ⟨c, c', hne, hd⟩ := h
  set q₀ : (PowerSeries ℤ)ˣ := (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + PowerSeries.X : PowerSeries ℤ)).unit with hq₀
  refine ⟨Units.map (PowerSeries.map (Int.castRingHom ℚ)).toMonoidHom q₀, c, c', ?_, hne,
    fun d hdc => ?_⟩
  · simp [hq₀]
  obtain ⟨hs, hv⟩ := hd d (by simpa using hdc)
  constructor
  · intro N
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, sub_eq_zero, hs N k hk]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, hprod, map_mul, map_pow, map_neg, map_one, Canon.map_qPochhammer]
    have he : PowerSeries.map (Int.castRingHom ℚ)
        (LaurentPolynomial.eval₂ (PowerSeries.C (R := ℤ)) q₀ (d n)) =
        LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ))
          (Units.map (PowerSeries.map (Int.castRingHom ℚ)).toMonoidHom q₀) (d n) := by
      induction d n using LaurentPolynomial.induction_on' with
      | add p p' hp hp' => simp only [map_add, hp, hp']
      | C_mul_T m a => simp [← map_zpow]
    rw [← he]
    simp [hq₀]
  · intro ζ A hζ hA hprim t
    have hr : 0 < orderOf ζ := orderOf_pos_iff.2 hζ
    rw [hVW _ A hr hprim, hv _ hr (-A) (isPrimitiveRoot_val_neg hr hprim)]
    have h4 : (-A) ^ 4 = ζ := Units.ext (by rw [Units.val_pow_eq_pow_val, val_neg_pow_four, hA])
    simp only [h4, val_neg_pow_four, hA, hprod]

end WRT

end
