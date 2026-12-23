/-
Lowest normalisations from normalisations at the top, and polynomial tails.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.QDegree
import Canon.Lemmas.ColoredJones.Tail.Integrality
import Canon.Lemmas.ColoredJones.Tail.TailBracket
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.QDegree

/-!
# Lowest normalisations

A Laurent polynomial in `A` whose normalisation at the top is a polynomial `J` in `A ^ (-4)` with
constant coefficient `1` has `J` as its lowest normalisation in `q`
(`LinkPoly.isLowestNormalisation_of_topNormalised`).  The tail series of the vertex sum of an
oriented code is a polynomial (`Diagram.PD.exists_coe_eq_vertexTail`).
-/

open Finset LaurentPolynomial

namespace LinkPoly

/-- The coefficients of `J(A ^ (-4))`. -/
theorem coeff_eval₂_T_neg_four (J : Polynomial ℤ) (i : ℤ) :
    (J.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (T (-4))).coeff (-i) =
      if i < 0 then 0 else
        PowerSeries.coeff i.natAbs (PowerSeries.expand 4 (by norm_num) (J : PowerSeries ℤ)) := by
  rw [PowerSeries.coeff_expand, Polynomial.coeff_coe]
  induction J using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, T_pow,
      show Int.castRingHom ℤ[T;T⁻¹] a = LaurentPolynomial.C a by simp, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    split_ifs <;> omega

/-- Above the top exponent all coefficients vanish. -/
theorem coeff_eq_zero_of_topExponent_lt {f : ℤ[T;T⁻¹]} {i : ℤ} (h : topExponent f < i) :
    f.coeff i = 0 := by
  by_contra hne
  have hmem := Finsupp.mem_support_iff.2 hne
  obtain ⟨M, hM⟩ := Finset.max_of_mem hmem
  have hle : (i : WithBot ℤ) ≤ (M : WithBot ℤ) := hM ▸ Finset.le_max hmem
  rw [topExponent, hM, WithBot.unbotD_coe] at h
  exact absurd (WithBot.coe_le_coe.1 hle) (not_le.2 h)

/-- **A normalisation at the top in `A ^ (-4)` is the lowest normalisation in `q`.** -/
theorem isLowestNormalisation_of_topNormalised {f : ℤ[T;T⁻¹]} {J : Polynomial ℤ}
    (h : topNormalised f = PowerSeries.expand 4 (by norm_num) (J : PowerSeries ℤ))
    (h0 : J.coeff 0 = 1) : IsLowestNormalisation (toRatFunc f) J := by
  set M := topExponent f
  have hcoeff : ∀ j : ℕ, Int.sign (f.coeff M) * f.coeff (M - j) =
      PowerSeries.coeff j (PowerSeries.expand 4 (by norm_num) (J : PowerSeries ℤ)) := fun j => by
    rw [← h, topNormalised, PowerSeries.coeff_mk]
  have hM : f.coeff M = 1 ∨ f.coeff M = -1 := by
    have := hcoeff 0
    rw [Nat.cast_zero, sub_zero, Int.sign_mul_self_eq_natAbs, PowerSeries.coeff_expand,
      if_pos (dvd_zero 4), Nat.zero_div, Polynomial.coeff_coe, h0] at this
    omega
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = f.coeff M := by
    rcases hM with hM | hM
    exacts [⟨1, by simp [hM]⟩, ⟨-1, by simp [hM]⟩]
  refine ⟨h0, ε, M, ?_⟩
  have hf : f = LaurentPolynomial.C (ε : ℤ) * T M *
      J.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (T (-4)) := by
    refine LaurentPolynomial.ext fun k => ?_
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply,
      show -M + k = -(M - k) by ring, coeff_eval₂_T_neg_four]
    split_ifs with hk
    · rw [mul_zero, coeff_eq_zero_of_topExponent_lt (f := f) (show M < k by omega)]
    · rw [← hcoeff, ← mul_assoc, hε, show M - ((M - k).natAbs : ℤ) = k by omega]
      rcases hM with hM | hM <;> simp [hM]
  rw [hf, map_mul, map_mul, toRatFunc_C, toRatFunc_T, Polynomial.hom_eval₂, toRatFunc_T,
    RingHom.ext_int (toRatFunc.comp (Int.castRingHom ℤ[T;T⁻¹])) (Int.castRingHom (RatFunc ℚ))]

/-- The coloured Jones polynomial of colour `n + 1` has the normalisation of the decorated
bracket of colour `n`. -/
theorem topNormalised_coloredJones (D : Diagram.PD) (o : D.Orientation) (n : ℕ) :
    topNormalised (coloredJones D o (n + 1)) = topNormalised (decoratedBracket D n) := by
  have hS : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  obtain ⟨u, hu, he⟩ : ∃ u : ℤ[T;T⁻¹], IsUnit u ∧
      coloredJones D o (n + 1) = u * decoratedBracket D n := by
    refine ⟨_, ?_, by rw [coloredJones_eq_multiBracket, hS]; rfl⟩
    exact (Units.isUnit _).mul ((IsUnit.neg isUnit_one).pow _)
  obtain ⟨m, rfl | rfl⟩ := LaurentPolynomial.int_isUnit_iff.1 hu
  · rw [he]
    simpa using topNormalised_C_mul_T_mul 1 m (decoratedBracket D n)
  · rw [he]
    simpa using topNormalised_C_mul_T_mul (-1) m (decoratedBracket D n)

/-- A product with `1 + q + ... + q ^ n` as unnormalised lowest normalisation gives the other
factor as the reduced one. -/
theorem isLowestNormalisation_coloredJonesRatio {D : Diagram.PD} {o : D.Orientation} {n : ℕ}
    {P : Polynomial ℤ} (h0 : P.coeff 0 = 1)
    (h : IsLowestNormalisation (toRatFunc (coloredJones D o (n + 1)))
      ((∑ i ∈ range (n + 1), Polynomial.X ^ i) * P)) :
    IsLowestNormalisation (coloredJonesRatio D o (n + 1)) P := by
  obtain ⟨-, ε, m, hm⟩ := h
  refine ⟨h0, ε, m - 2 * n, ?_⟩
  have hround : toRatFunc (∑ k ∈ range (n + 1), T (2 * (((n + 1 : ℕ) : ℤ) - 1) - 4 * (k : ℤ))) =
      RatFunc.X ^ (2 * (n : ℤ)) * (∑ i ∈ range (n + 1), Polynomial.X ^ i).eval₂
        (Int.castRingHom (RatFunc ℚ)) (RatFunc.X ^ (-4 : ℤ)) := by
    rw [map_sum, Polynomial.eval₂_finsetSum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [toRatFunc_T, Polynomial.eval₂_X_pow, ← zpow_natCast (RatFunc.X ^ (-4 : ℤ)), ← zpow_mul,
      ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    push_cast
    ring
  have hne := (qDegree_toRatFunc_sum_range_T (n + 1) (Nat.le_add_left 1 n)).1
  have hsplit : (RatFunc.X : RatFunc ℚ) ^ m =
      RatFunc.X ^ (m - 2 * (n : ℤ)) * RatFunc.X ^ (2 * (n : ℤ)) := by
    rw [← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel]
  rw [coloredJonesRatio_eq_div, div_eq_iff hne, hm, hround, Polynomial.eval₂_mul, hsplit]
  ring

end LinkPoly

namespace Diagram

namespace PD

/-- **The tail series of an oriented code is a polynomial.** -/
theorem exists_coe_eq_vertexTail {D : PD} (o : D.Orientation) (τ : D.Dart → ℤ) (N : ℕ) :
    ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) = vertexTail τ N := by
  suffices h : vertexTail τ N ∈ (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range from h
  have hX : (PowerSeries.X : PowerSeries ℤ) ∈
      (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range := ⟨Polynomial.X, by simp⟩
  refine mul_mem (sum_mem fun m hm => ?_) (pow_mem (sum_mem fun i _ => pow_mem hX i) _)
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem hX _))
    (D.exists_coe_eq_vertexSeries o hm)

end PD

end Diagram
