/-
The evaluations and the Taylor expansions of the Habiro ring, characterised.
-/
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.ShiftedPochhammer

/-!
# The homomorphisms that the Habiro ring inherits from the polynomials

The kernel of the projection of the Habiro ring onto `ℤ[q]/((q)_n)` consists of the multiples of
`(q)_n`. So a ring homomorphism that sends `(q)_n` to `0` for some `n`, or into arbitrarily high
powers of an ideal, is determined by its value at `q`, without any continuity being assumed. In
particular the evaluation at a root of unity `ζ` and the Taylor expansion there are the only ring
homomorphisms that extend `f(q) ↦ f(ζ)` and `f(q) ↦ f(X + ζ)`.

## Main results

* `Checks.HabiroRing.proj_eq_zero_iff`: the kernel of the projections.
* `Checks.HabiroRing.eq_eval_iff`: the evaluation is the only homomorphism with `q ↦ ζ`.
* `Checks.HabiroRing.eq_taylor_iff`: the expansion is the only homomorphism with `q ↦ ζ + X`.
-/

open Polynomial HabiroRingB

namespace Checks.HabiroRing

/-- `(q)_(n + k)` is a multiple of `(q)_n (q)_k`. -/
theorem qPochhammer_mul_dvd (n k : ℕ) :
    qPochhammer n * qPochhammer k ∣ qPochhammer (n + k) := by
  have h : qPochhammer (n + k) =
      qPochhammer n * ∏ j ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (n + 1 + j)) := by
    rw [qPochhammer, Finset.prod_range_add, qPochhammer]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [add_right_comm])
  rw [h]
  exact mul_dvd_mul_left _ (qPochhammer_dvd_prod_one_sub_X_pow n k)

/-- **The kernel of the projection onto `ℤ[q]/((q)_n)`** consists of the multiples of `(q)_n` in
the Habiro ring. -/
theorem proj_eq_zero_iff (n : ℕ) (x : HabiroRingB) :
    proj n x = 0 ↔ ofPolynomial (qPochhammer n) ∣ x := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => by
    rw [hy, map_mul, proj_ofPolynomial_qPochhammer le_rfl, zero_mul]⟩
  obtain ⟨P, hP, hd⟩ := exists_coherent x
  have h0 : qPochhammer n ∣ P n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hP n, hx]
  have h1 : ∀ N, qPochhammer n ∣ P (n + N) := fun N => by
    simpa using dvd_add (hd n (n + N) (Nat.le_add_right n N)) h0
  choose Q hQ using h1
  have hn : qPochhammer n ≠ 0 := fun h => by simpa [h] using coeff_zero_qPochhammer' n
  refine ⟨⟨fun N => Ideal.Quotient.mk _ (Q N), fun M N h => ?_⟩, HabiroRingB.ext fun N => ?_⟩
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← mul_dvd_mul_iff_left hn, mul_sub, ← hQ, ← hQ]
    exact (qPochhammer_mul_dvd n M).trans (hd _ _ (Nat.add_le_add_left h n))
  · rw [map_mul, proj_ofPolynomial]
    refine (proj_eq_mk_of_le (Nat.le_add_left N n) (hP (n + N))).trans ?_
    rw [hQ, map_mul]
    rfl

/-- Every element is, for every `n`, a polynomial plus a multiple of `(q)_n`. -/
theorem exists_eq_add_mul (n : ℕ) (x : HabiroRingB) :
    ∃ p y, x = ofPolynomial p + ofPolynomial (qPochhammer n) * y := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x n
  obtain ⟨y, hy⟩ := (proj_eq_zero_iff n (x - ofPolynomial p)).1 (by
    rw [map_sub, hp, proj_ofPolynomial, sub_self])
  exact ⟨p, y, by rw [← hy, add_sub_cancel]⟩

variable {A : Type*} [CommRing A] {ζ : A}

/-- Two ring homomorphisms on the Habiro ring with the same value at `q` agree on polynomials. -/
theorem apply_ofPolynomial_eq {B : Type*} [CommRing B] {φ ψ : HabiroRingB →+* B}
    (h : φ (ofPolynomial X) = ψ (ofPolynomial X)) (p : ℤ[X]) :
    φ (ofPolynomial p) = ψ (ofPolynomial p) := by
  have key : φ.comp ofPolynomial = ψ.comp ofPolynomial :=
    Polynomial.ringHom_ext (fun n => by simp) h
  exact congrArg (fun f : ℤ[X] →+* B => f p) key

/-- **The evaluation at a root of unity `ζ`** is the only ring homomorphism on the Habiro ring
that sends `q` to `ζ`. -/
theorem eq_eval_iff (hζ : IsOfFinOrder ζ) (φ : HabiroRingB →+* A) :
    φ = eval ζ hζ ↔ φ (ofPolynomial X) = ζ := by
  have hX : eval ζ hζ (ofPolynomial X) = ζ := by rw [eval_ofPolynomial, aeval_X]
  refine ⟨fun h => h ▸ hX, fun h => RingHom.ext fun x => ?_⟩
  obtain ⟨p, y, rfl⟩ := exists_eq_add_mul (orderOf ζ) x
  have hp := apply_ofPolynomial_eq (h.trans hX.symm)
  have h0 : eval ζ hζ (ofPolynomial (qPochhammer (orderOf ζ))) = 0 := by
    rw [eval_ofPolynomial, aeval_eq_zero_of_mem_span_qPochhammer hζ le_rfl (Ideal.subset_span rfl)]
  rw [map_add, map_add, map_mul, map_mul, hp, hp, h0, zero_mul, zero_mul]

/-- **The Taylor expansion at a root of unity `ζ`** is the only ring homomorphism from the Habiro
ring to the power series that sends `q` to `ζ + X`, that is, which extends the expansion of
polynomials in powers of `q - ζ`. -/
theorem eq_taylor_iff (hζ : IsOfFinOrder ζ) (φ : HabiroRingB →+* PowerSeries A) :
    φ = taylor ζ hζ ↔ φ (ofPolynomial X) = PowerSeries.C ζ + PowerSeries.X := by
  have hX : taylor ζ hζ (ofPolynomial X) = PowerSeries.C ζ + PowerSeries.X := by
    rw [taylor_ofPolynomial]
    simp [add_comm]
  refine ⟨fun h => h ▸ hX, fun h => RingHom.ext fun x => PowerSeries.ext fun k => ?_⟩
  obtain ⟨p, y, rfl⟩ := exists_eq_add_mul ((k + 1) * orderOf ζ) x
  have hp := apply_ofPolynomial_eq (h.trans hX.symm)
  have hd : (PowerSeries.X : PowerSeries A) ^ (k + 1) ∣
      taylor ζ hζ (ofPolynomial (qPochhammer ((k + 1) * orderOf ζ))) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [taylor_ofPolynomial, Polynomial.coeff_coe]
    exact coeff_taylor_eq_zero_of_mem_span_qPochhammer hζ le_rfl (Ideal.subset_span rfl) hj
  have h0 : ∀ z, PowerSeries.coeff k
      (taylor ζ hζ (ofPolynomial (qPochhammer ((k + 1) * orderOf ζ))) * z) = 0 := fun z =>
    PowerSeries.X_pow_dvd_iff.1 (hd.mul_right z) k (Nat.lt_succ_self k)
  rw [map_add φ, map_mul φ, hp, hp, map_add (taylor ζ hζ), map_mul (taylor ζ hζ), map_add, map_add,
    h0, h0]

end Checks.HabiroRing
