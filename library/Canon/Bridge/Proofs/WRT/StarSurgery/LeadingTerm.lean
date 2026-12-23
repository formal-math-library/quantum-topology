import Canon.Bridge.Proofs.WRT.StarSurgery.Formula
import Canon.Lemmas.Analysis.QuadraticPhaseSum.DivSin

/-!
# The leading term of Witten's invariant of a star of chains

The surgery formula for three chains and the asymptotics of quadratic phase sums with poles give
the values of Witten's invariant at `r` up to a term that tends to zero: a sum over the box of the
multiplicities and over the residues `m` modulo twice their product, the poles.

## Main results

* `WRT.IsWittenValue.tendsto_sub_starLeadingTerm`
-/

noncomputable section

open Finset Filter Canon Canon.CartanDatum
open scoped FourierTransform Manifold ContDiff Real Topology

namespace WRT

/-- The summand of the leading term at a point of the box and a pole. -/
def starPole {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (x : Fin s → ℕ) (m r : ℕ) : ℂ :=
  let c : ℝ := -(∑ i, (q i : ℝ) / p i) / 4
  let b : ℝ := -(∑ i, (q i : ℝ) * x i / p i)
  (-1) ^ m * (∏ i, Complex.sin ((π : ℂ) * (((m : ℂ) + 2 * x i) / p i))) / (π : ℂ) *
    (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) *
    (Complex.log (1 - (𝐞 (-(2 * c * m + b)) : ℂ)) - Complex.log (1 - (𝐞 (2 * c * m + b) : ℂ)))

/-- The leading term, without the constant of the surgery formula. -/
def starLeadingSum {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) (r : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset fun i => range (p i),
    (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
      ∑ m ∈ range (2 * ∏ i, p i), starPole p q x m r

/-- The leading sum is bounded in the level. -/
theorem exists_norm_starLeadingSum_le {s : ℕ} (p : Fin s → ℕ) (q : Fin s → ℤ) :
    ∃ C : ℝ, ∀ r, ‖starLeadingSum p q r‖ ≤ C := by
  refine ⟨∑ x ∈ Fintype.piFinset fun i => range (p i), ∑ m ∈ range (2 * ∏ i, p i),
    ‖starPole p q x m 0‖, fun r => (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)⟩
  rw [norm_mul, Circle.norm_coe, one_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => le_of_eq ?_)
  simp only [starPole, norm_mul, norm_div, Circle.norm_coe]

/-- The sum over the colour of the centre over its level, up to a term that tends to zero. -/
theorem tendsto_inv_mul_starSum_sub (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (q : Fin 3 → ℤ)
    (hH : ∑ i, (q i : ℝ) / p i ≠ 0) :
    Tendsto (fun r : ℕ => (r : ℂ)⁻¹ * ∑ x ∈ Fintype.piFinset fun i => range (p i),
        (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
          ∑ n ∈ range (2 * (∏ i, p i) * r) with ¬ r ∣ n,
            (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
                -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
              ((∏ i, Complex.sin ((π : ℂ) * ((((n / r : ℝ) : ℂ) + 2 * x i) / p i))) /
                (Real.sin (π * (n / r)) : ℂ)) - starLeadingSum p q r) atTop (𝓝 0) := by
  set D := ∏ i, p i with hD
  have hterm : ∀ x ∈ Fintype.piFinset fun i => range (p i), Tendsto (fun r : ℕ =>
      (𝐞 (-(∑ i, (q i : ℝ) * (x i : ℝ) ^ 2 / p i) * r) : ℂ) *
        ((r : ℂ)⁻¹ * ∑ n ∈ range (2 * D * r) with ¬ r ∣ n,
            (𝐞 (-(∑ i, (q i : ℝ) / p i) / 4 * (n : ℝ) ^ 2 / r +
                -(∑ i, (q i : ℝ) * x i / p i) * n) : ℂ) *
              ((∏ i, Complex.sin ((π : ℂ) * ((((n / r : ℝ) : ℂ) + 2 * x i) / p i))) /
                (Real.sin (π * (n / r)) : ℂ)) -
          ∑ m ∈ range (2 * D), starPole p q x m r)) atTop (𝓝 0) := fun x _ => by
    have hdvd : ∀ i, ∃ d : ℕ, D = p i * d := fun i => dvd_prod_of_mem p (mem_univ i)
    choose d hd using hdvd
    have hdiv : ∀ i, ((D : ℝ)) / p i = d i := fun i => by
      rw [hd i, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hp i).ne')]
    have h := QuadraticPhaseSum.tendsto_inv_mul_sum_div_sin_sub
      (h := fun z => ∏ i, Complex.sin ((π : ℂ) * ((z + 2 * x i) / p i))) (N := 2 * D)
      (c := -(∑ i, (q i : ℝ) / p i) / 4) (b := -(∑ i, (q i : ℝ) * x i / p i))
      (by fun_prop) (even_two_mul D) (fun t => prod_congr rfl fun i _ => ?_)
      (div_ne_zero (neg_ne_zero.2 hH) four_ne_zero) ⟨-∑ i, q i * d i, ?_⟩
      ⟨-(D * ∑ i, q i * d i), ?_⟩ ⟨-(2 * ∑ i, q i * x i * d i), ?_⟩
    · refine squeeze_zero_norm (fun r => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h)
      rw [norm_mul, Circle.norm_coe, one_mul]
      rfl
    · rw [show (π : ℂ) * ((((t + (2 * D : ℕ) : ℝ) : ℂ) + 2 * x i) / p i) =
          (π : ℂ) * (((t : ℂ) + 2 * x i) / p i) + (d i : ℤ) * (2 * π) by
        have : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp i).ne'
        rw [hd i]
        push_cast
        field_simp
        ring]
      exact Complex.sin_add_int_mul_two_pi _ _
    · push_cast
      simp only [← hdiv]
      rw [sum_congr rfl fun i _ => show (q i : ℝ) * ((D : ℝ) / p i) = (q i : ℝ) / p i * D by ring,
        ← sum_mul]
      ring
    · push_cast
      simp only [← hdiv]
      rw [sum_congr rfl fun i _ => show (q i : ℝ) * ((D : ℝ) / p i) = (q i : ℝ) / p i * D by ring,
        ← sum_mul]
      ring
    · push_cast
      simp only [← hdiv]
      rw [sum_congr rfl fun i _ =>
        show (q i : ℝ) * x i * ((D : ℝ) / p i) = (q i : ℝ) * x i / p i * D by ring, ← sum_mul]
      ring
  have h := tendsto_finsetSum _ hterm
  rw [sum_const_zero] at h
  refine h.congr fun r => ?_
  rw [starLeadingSum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ T.carrier}
  {L : SpatialFramedLink} {cs : Fin 3 → List ℤ}
  {e : Fin (seifertStrands (List.ofFn cs) 0) ≃ Fin L.numComponents}

/-- **The leading term of Witten's invariant.** -/
theorem IsWittenValue.tendsto_sub_starLeadingTerm {Z : ℕ → ℂ}
    (hZ : ∀ᶠ r in atTop, IsWittenValue r M o (Z r))
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) (hL : T.IsPresentedBy L)
    (he : L.IsSeifertModel (List.ofFn cs) 0 e)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) (hH : starEuler (List.ofFn cs) ≠ 0)
    (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (hp : p = fun i => (chainMatrix (cs i) 0 0).natAbs)
    (hq : q = fun i => (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0) :
    Tendsto (fun r : ℕ => Z r - Complex.I *
        ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ) *
          Complex.exp (π * Complex.I / 4 *
            ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ)) /
          ((∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ)) * starLeadingSum p q r)
      atTop (𝓝 0) := by
  set C : ℂ := Complex.I * ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ) *
    Complex.exp (π * Complex.I / 4 *
      ((SignType.sign (starEuler (List.ofFn cs)) : SignType) : ℤ)) /
    ((∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ)) with hC
  have hp0 : ∀ i, 0 < p i := fun i => by
    rw [hp]
    exact Int.natAbs_pos.2 (ht i _ List.suffix_rfl)
  have hH' : ∑ i, (q i : ℝ) / p i ≠ 0 := by
    have e : ∀ i, (q i : ℝ) / p i =
        (((chainMatrix (cs i) 1 0 : ℚ) / chainMatrix (cs i) 0 0 : ℚ) : ℝ) := fun i => by
      have hP := ht i _ List.suffix_rfl
      rw [hp, hq]
      push_cast
      obtain h | h := lt_or_gt_of_ne hP
      · rw [Int.sign_eq_neg_one_of_neg h, Nat.cast_natAbs, abs_of_neg h]
        push_cast
        field_simp
      · rw [Int.sign_eq_one_of_pos h, Nat.cast_natAbs, abs_of_pos h]
        push_cast
        ring
    rw [sum_congr rfl fun i _ => e i, ← Rat.cast_sum, Rat.cast_ne_zero]
    simpa [starEuler, Fin.sum_univ_three, add_assoc] using hH
  have hphase : Tendsto (fun r : ℕ => expPiI (starPhase cs / (2 * r)) - 1) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℕ => Complex.exp
        ((π : ℂ) * Complex.I * ((starPhase cs : ℂ) / 2) / r) - 1) atTop (𝓝 0) := by
      simpa using (Complex.continuous_exp.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat ((π : ℂ) * Complex.I * ((starPhase cs : ℂ) / 2)))
        |>.sub_const 1
    refine h.congr fun r => ?_
    rw [expPiI_apply]
    congr 2
    push_cast
    ring
  obtain ⟨B, hB⟩ := exists_norm_starLeadingSum_le p q
  have hrest : Tendsto (fun r : ℕ => C * (expPiI (starPhase cs / (2 * r)) - 1) *
      starLeadingSum p q r) atTop (𝓝 0) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.1
      ((hphase.const_mul C).trans (by rw [mul_zero]))).mul_const B
    rw [zero_mul] at h
    refine squeeze_zero_norm (fun r => ?_) h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB r) (norm_nonneg _)
  have hmain := ((hphase.add_const 1).mul (tendsto_inv_mul_starSum_sub p hp0 q hH')).const_mul C
  rw [zero_add, one_mul, mul_zero] at hmain
  have hall := hmain.add hrest
  rw [add_zero] at hall
  refine hall.congr' ?_
  filter_upwards [hZ, eventually_ge_atTop 2] with r hr hr2
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [hr.eq_starSum hΦ hL he ht hH p q hp hq, sub_add_cancel, hC]
  ring

end WRT

end
