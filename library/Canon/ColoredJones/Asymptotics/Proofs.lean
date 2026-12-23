/-
Asymptotics and growth of the coloured Jones polynomials of a knot: proofs.
-/
import Canon.ColoredJones.Asymptotics.Statements
import Canon.Lemmas.ColoredJones.GrowthBound
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.MelvinMorton.RationalAllOrderExpansion

/-!
# Asymptotics and growth of the coloured Jones polynomials of a knot: proofs

The four statements of `Canon.ColoredJones.Asymptotics.Statements` are reduced to one braid word
that presents the knot (`ColoredJones.exists_isClosure_invert_ofLink`) and follow from the lemmas
on the state sum of that word.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

-- The imported lemmas bring a second path to the normed ring structure of `ℂ`; the statements
-- take the one through the normed field, and `Real.normedCommRing` for `ℝ`.
attribute [local instance high] NormedField.toNormedCommRing Real.normedCommRing

/-- The coloured Jones polynomials of a knot have only powers `T^{4k}`. -/
theorem four_dvd_of_coeff_invert_ofLink_ne_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) {j : ℤ}
    (hj : (invert (ofLink K n)).coeff j ≠ 0) : 4 ∣ j := by
  by_contra h
  rw [invert_apply] at hj
  exact hj (coeff_ofLink_eq_zero K n (by rwa [Int.dvd_neg]))

/-- The strong all-order expansion of `J_{K,n}(e^{α/n})`, proved.

Route: not the proof of Garoufalidis and Lê, who combine Habiro's cyclotomic expansion and its
bounds with Rozansky's weak expansion, but a direct one on the state sum.  The knot is presented
by one braid word (`ColoredJones.exists_isClosure_invert_ofLink`).  The value at `q = e^{α/n}` of
its polynomial is the normalised state sum at `t = e^α`, `Q = e^{α/n}`
(`MelvinMorton.eval₂_normalized_of_isClosure`).  A term of the state sum with label sum `S` is
entire in `x = 1/n` and bounded by `C (3/4)^S` on the disc `|x| (S + 1) ≤ 1`
(`MelvinMorton.norm_stateTerm_le_of_mem_disc`, with the contraction
`MelvinMorton.exists_cutLinMatrix_contraction`), so Cauchy's estimate gives an expansion with
constants independent of `α` (`exists_asymptoticExpansion_tsum_of_dominated`,
`MelvinMorton.exists_asymptoticExpansion_normalized_of_isClosure`).  Rozansky's rationality in
each colour gives the Taylor expansions at `α = 0`
(`MelvinMorton.exists_numerators_sub_one_pow_dvd`), and Schwarz's lemma identifies the
coefficients (`eq_pow_mul_of_uniform_expansion`,
`MelvinMorton.exists_rationalExpansion_normalized_of_isClosure`).  The Burau polynomial is the
normalised Alexander polynomial of the complement
(`Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure`). -/
theorem exists_forall_norm_eval_exp_sub_sum_le_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
    ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      (∀ α ∈ U, ∃ a : ℕ → ℂ, ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n →
          ‖eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (α / (4 * n))) (Complex.exp_ne_zero _))
                (invert (ofLink K n)) -
              ∑ k ∈ Finset.range (N + 1), a k / (n : ℂ) ^ k‖ ≤
            C / (n : ℝ) ^ (N + 1)) ∧
      ∃ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
        Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧ P 0 = 1 ∧
        (∀ α ∈ U,
          eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ ≠ 0) ∧
        ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ α ∈ U, ∀ n : ℕ, 1 ≤ n →
          ‖eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (α / (4 * n))) (Complex.exp_ne_zero _))
                (invert (ofLink K n)) -
              ∑ k ∈ Finset.range (N + 1),
                eval₂ (Rat.castHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) (P k) /
                  eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ ^
                    (2 * k + 1) * (α / n) ^ k‖ ≤
            C * (‖α‖ / n) ^ (N + 1) := by
  refine ⟨fun n _ j => four_dvd_of_coeff_invert_ofLink_ne_zero K n, ?_⟩
  obtain ⟨m, w, K₀, hw, hK, hJ⟩ := exists_isClosure_invert_ofLink K
  obtain ⟨P, hP, ε, hε, hΔ, h⟩ :=
    MelvinMorton.exists_rationalExpansion_normalized_of_isClosure w K₀ hw
  refine ⟨Metric.ball 0 ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun α hα => ?_,
    _, P, (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hw _).mpr rfl, hP,
    fun α hα => hΔ α (mem_ball_zero_iff.mp hα), fun N => ?_⟩
  · refine ⟨fun k => eval₂ (Rat.castHom ℂ) (MelvinMorton.expU α) (P k) /
      eval₂ (Int.castRingHom ℂ) (MelvinMorton.expU α)
        (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) ^ (2 * k + 1) * α ^ k,
      fun N => ?_⟩
    obtain ⟨C, hC, hCb⟩ := h N
    refine ⟨C * ‖α‖ ^ (N + 1) + 1, by positivity, fun n hn => ?_⟩
    rw [hJ n]
    have hb := hCb α (mem_ball_zero_iff.mp hα) n hn
    simp only [div_pow, ← mul_div_assoc] at hb
    exact hb.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg n.cast_nonneg _))
  · obtain ⟨C, hC, hCb⟩ := h N
    refine ⟨C, hC, fun α hα n hn => ?_⟩
    rw [hJ n]
    exact hCb α (mem_ball_zero_iff.mp hα) n hn

/-- The limit `1 / Δ_K(e^α)` of `J_{K,n}(e^{α/n})`, proved.

Route: the knot is presented by one braid word (`ColoredJones.exists_isClosure_invert_ofLink`).
Dominated convergence of its state sum and the analytic form of MacMahon's master theorem
(`Matrix.tsum_symCoeff_eq_inv_det`) give the limit as the inverse of the Burau polynomial
(`MelvinMorton.exists_tendstoUniformlyOn_normalized_of_isClosure`), which is the normalised
Alexander polynomial of the complement
(`Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure`). Departure: Garoufalidis and Lê
sharpen the weak convergence of the Melvin–Morton–Rozansky theorem by a lemma on normal families,
with uniform bounds from Habiro's cyclotomic expansion; none of the three is used. -/
theorem exists_tendsto_eval_exp_inv_alexander_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∀ α ∈ U,
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ ≠ 0 ∧
        Filter.Tendsto
          (fun n : ℕ =>
            eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (α / (4 * n))) (Complex.exp_ne_zero _))
              (invert (ofLink K n)))
          Filter.atTop
          (nhds
            (1 / eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ)) := by
  obtain ⟨m, w, K₀, hw, hK, hJ⟩ := exists_isClosure_invert_ofLink K
  have hiff := Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hw
  refine ⟨fun n _ j => four_dvd_of_coeff_invert_ofLink_ne_zero K n,
    ⟨_, (hiff _).mpr rfl, fun Δ hΔ => (hiff Δ).mp hΔ⟩, fun Δ hΔ => ?_⟩
  obtain ⟨ε, hε, hne, hlim, -⟩ :=
    MelvinMorton.exists_tendstoUniformlyOn_normalized_of_isClosure w K₀ hw
  refine ⟨Metric.ball 0 ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun α hα => ?_⟩
  rw [(hiff Δ).mp hΔ]
  refine ⟨hne α (mem_ball_zero_iff.mp hα), ?_⟩
  simp only [hJ, one_div]
  exact hlim α (mem_ball_zero_iff.mp hα)

/-- A Laurent polynomial with all exponents between `-B` and `B` has breadth at most `2 * B`,
the zero polynomial counted with breadth `0`. -/
theorem breadth_unbotD_le_of_forall_abs_le {P : ℤ[T;T⁻¹]} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : ℤ, P.coeff j ≠ 0 → |(j : ℝ)| ≤ B) : ((P.breadth.unbotD 0 : ℕ) : ℝ) ≤ 2 * B := by
  unfold LaurentPolynomial.breadth
  split_ifs with hs
  · have h1 := h _ (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hs))
    have h2 := h _ (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hs))
    have hle := Finset.min'_le_max' _ hs
    generalize P.coeff.support.max' hs = a at h1 hle ⊢
    generalize P.coeff.support.min' hs = b at h2 hle ⊢
    have hcast : ((a - b).toNat : ℝ) = (a : ℝ) - b := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    change (((a - b).toNat : ℕ) : ℝ) ≤ _
    rw [hcast]
    linarith [le_abs_self (a : ℝ), neg_le_abs (b : ℝ)]
  · rw [WithBot.unbotD_bot, Nat.cast_zero]
    linarith

/-- The quadratic and exponential bounds on the exponents of `J_{K,n}`, proved.

Route: Lê's Proposition 2.1 (a) bounds the exponents in the brackets of the cables of a diagram by
its crossings and the circles of two of its states (Lemma 5.4 of Lickorish), and passes from there
to `J_{K,n}` by the Chebyshev polynomials.  None of this is used here: the state sum of a braid
word that presents the knot (`ColoredJones.exists_isClosure_invert_ofLink`) is bounded directly,
with exponents quadratic in `n` (`ColoredJones.exists_isMonomialSum_normalized`,
`ColoredJones.exists_bound_normalized`), and only powers of `T⁴` occur
(`ColoredJones.coeff_ofLink_eq_zero`). -/
theorem exists_forall_abs_exponent_le_pow_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 →
        ∃ k : ℤ, j = 4 * k ∧ |(k : ℝ)| ≤ C ^ n ∧ |(k : ℝ)| ≤ C * (n : ℝ) ^ 2) ∧
      (((invert (ofLink K n)).breadth.unbotD 0 : ℕ) : ℝ) / 4 ≤ 2 * C ^ n ∧
      (((invert (ofLink K n)).breadth.unbotD 0 : ℕ) : ℝ) / 4 ≤ 2 * C * (n : ℝ) ^ 2 := by
  obtain ⟨m, w, K₀, hw, -, hJ⟩ := exists_isClosure_invert_ofLink K
  obtain ⟨C, hC, hb⟩ := exists_bound_normalized w K₀ hw
  obtain ⟨a, b, -, hab⟩ := exists_isMonomialSum_normalized w K₀ hw
  refine ⟨max C a, lt_max_of_lt_left hC, fun n hn => ?_⟩
  have hbound : ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 →
      |(j : ℝ)| ≤ max C a ^ n ∧ |(j : ℝ)| ≤ max C a * (n : ℝ) ^ 2 := by
    intro j hj
    rw [hJ n] at hj
    refine ⟨((hb n hn j).2 hj).trans (pow_le_pow_left₀ (by linarith) (le_max_left C a) n), ?_⟩
    have h : |(j : ℝ)| ≤ ((a * n ^ 2 : ℕ) : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact Nat.cast_le.mpr (((hab n hn).natAbs_coeff_le j).2 hj)
    refine h.trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right C a) (sq_nonneg _)
  have hC0 : 0 ≤ max C (a : ℝ) := (Nat.cast_nonneg a).trans (le_max_right C a)
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := four_dvd_of_coeff_invert_ofLink_ne_zero K n hj
    have h := hbound _ hj
    rw [Int.cast_mul, abs_mul, Int.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    exact ⟨k, rfl, by linarith [h.1, abs_nonneg (k : ℝ)], by linarith [h.2, abs_nonneg (k : ℝ)]⟩
  · linarith [breadth_unbotD_le_of_forall_abs_le (pow_nonneg hC0 n) fun j hj => (hbound j hj).1,
      pow_nonneg hC0 n]
  · linarith [breadth_unbotD_le_of_forall_abs_le (mul_nonneg hC0 (sq_nonneg (n : ℝ)))
      fun j hj => (hbound j hj).2, mul_nonneg hC0 (sq_nonneg (n : ℝ))]

/-- The exponential bound on the coefficients of `J_{K,n}`, proved.

Route: as in the source the state sum is bounded term by term: for a braid word that presents
the knot (`ColoredJones.exists_isClosure_invert_ofLink`) there are at most exponentially many
monomials (`ColoredJones.exists_bound_normalized`).  For the estimates of the quantum binomials and
of the weights of the crossings stand `MelvinMorton.isMonomialSum_gaussBinom` and
`MelvinMorton.Crossing.isMonomialSum_weight`.  The departures are that a braid's closure takes the
place of a diagram and that the bound on the sum of the absolute values is read off from the bounds
on each coefficient and on the exponents. -/
theorem exists_forall_abs_coeff_le_pow_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
      (∀ k : ℤ, |((invert (ofLink K n)).coeff (4 * k) : ℝ)| ≤ C ^ n) ∧
      ∑ j ∈ (invert (ofLink K n)).coeff.support, |((invert (ofLink K n)).coeff j : ℝ)| ≤ C ^ n := by
  obtain ⟨m, w, K₀, hw, -, hJ⟩ := exists_isClosure_invert_ofLink K
  obtain ⟨C, hC, hb⟩ := exists_bound_normalized w K₀ hw
  refine ⟨3 * C ^ 2, by positivity, fun n hn =>
    ⟨fun j => four_dvd_of_coeff_invert_ofLink_ne_zero K n, ?_⟩⟩
  have hone : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hC.le
  have hthree : (3 : ℝ) ≤ 3 ^ n := le_self_pow₀ (by norm_num) (by omega)
  have hle : 3 * (C ^ n * C ^ n) ≤ (3 * C ^ 2) ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, sq]
    gcongr
  rw [hJ n]
  refine ⟨fun k => le_trans (hb n hn (4 * k)).1 (le_trans ?_ hle), le_trans ?_ hle⟩
  · nlinarith
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => (hb n hn j).1) ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have hsub : (normalized n m w).coeff.support ⊆
      Finset.Icc (-⌊C ^ n⌋) ⌊C ^ n⌋ := fun j hj => by
    have h := abs_le.mp ((hb n hn j).2 (Finsupp.mem_support_iff.mp hj))
    exact Finset.mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by push_cast; linarith)),
      Int.le_floor.mpr h.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hfl : (0 : ℤ) ≤ ⌊C ^ n⌋ := Int.floor_nonneg.mpr (by linarith)
  have hint : ((normalized n m w).coeff.support.card : ℤ) ≤ 2 * ⌊C ^ n⌋ + 1 := by
    omega
  have hreal : ((normalized n m w).coeff.support.card : ℝ) ≤
      2 * (⌊C ^ n⌋ : ℝ) + 1 := by exact_mod_cast hint
  linarith [Int.floor_le (C ^ n)]

end ColoredJones
