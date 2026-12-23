/-
The velocity of a solution in the lowest order and the first bounded slice.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.UniformGauge
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.VelocitySlices
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivBound
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth

/-!
# The velocity in the lowest order

A bound of the velocity of a solution in the supremum bounds the connection in square mean up to
one slice, hence one derivative of the velocity in square mean over a shorter interval.  So some
slice in the interior has, in the gauge of the bounded curvature, two derivatives bounded.

* `FarTopology.InstantonClosed.exists_formJet_sq_le_integral`: a slice by the integral.
* `FarTopology.InstantonClosed.exists_formJet_zero_gradientDeriv_path_le`: the derivative in time
  of the derivative of the gradient on the velocity.
* `FarTopology.InstantonClosed.exists_integral_velocity_le`: one derivative of the velocity.
* `FarTopology.InstantonClosed.exists_gauge_formJet_two_le`: the bounded slice.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- A bound in the supremum is one in square mean. -/
theorem exists_formJet_zero_le_of_norm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Form M) (S : ℝ), 0 ≤ S →
    (∀ i x, ‖b i x‖ ≤ S) → formJet e 0 b ≤ C * S := by
  refine ⟨3 * meanNorm e.toFun (fun _ : M => (1 : ℝ)),
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg, fun b S hS hb => ?_⟩
  have h : ∀ i, meanNorm e.toFun (b i) ≤ S * meanNorm e.toFun (fun _ : M => (1 : ℝ)) := fun i =>
    meanNorm_le_mul e.isFrame continuous_const hS fun x => by simpa using hb i x
  simp only [formJet, jetNorm, Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-- A slice is bounded in each order by the integrals of the path and of its velocity. -/
theorem exists_formJet_sq_le_integral (k : ℕ) {ℓ L : ℝ} (hℓ : 0 < ℓ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : ℝ → Form M, IsSmoothPath w → ∀ p q : ℝ, p + ℓ ≤ q → q ≤ p + L → ∀ t ∈ Icc p q,
      formJet e k (w t) ^ 2 ≤ C *
        ∫ r in p..q, (formJet e k (w r) ^ 2 + formJet e k (formVelocity w r) ^ 2) := by
  obtain ⟨G, hG0, hG⟩ := exists_formJet_growth (e := e) k L
  refine ⟨G * (ℓ⁻¹ + 1), by positivity, fun w hw p q hpq hqL t ht => ?_⟩
  have hf : Continuous fun r => formJet e k (w r) ^ 2 := (continuous_formJet hw k).pow 2
  have hg : Continuous fun r => formJet e k (formVelocity w r) ^ 2 :=
    (continuous_formJet (isSmoothPath_formVelocity hw) k).pow 2
  set I := ∫ r in p..q, (formJet e k (w r) ^ 2 + formJet e k (formVelocity w r) ^ 2)
  have hsum : I = (∫ r in p..q, formJet e k (w r) ^ 2) +
      ∫ r in p..q, formJet e k (formVelocity w r) ^ 2 :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hpq' : p ≤ q := by linarith
  have h0 : 0 ≤ ∫ r in p..q, formJet e k (w r) ^ 2 :=
    intervalIntegral.integral_nonneg hpq' fun r _ => sq_nonneg _
  have h1 : 0 ≤ ∫ r in p..q, formJet e k (formVelocity w r) ^ 2 :=
    intervalIntegral.integral_nonneg hpq' fun r _ => sq_nonneg _
  obtain ⟨s, hs, hsI⟩ := exists_mem_mul_le_integral hf hpq'
  have hsI' : formJet e k (w s) ^ 2 ≤ ℓ⁻¹ * I := by
    rw [inv_mul_eq_div, le_div_iff₀ hℓ]
    exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans (hsI.trans (by linarith))
  refine (hG w hw s t (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hG0
  rw [add_mul, one_mul]
  refine add_le_add hsI' ?_
  exact (abs_integral_le_of_mem_Icc hg (fun r => sq_nonneg _) hs ht).trans (by linarith)

variable (P : PerturbationFamily e)

/-- The derivative of the gradient is bounded in square mean, linearly in the perturbation. -/
theorem exists_formJet_zero_gradientDeriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : P.Element) A b,
    IsConnection A → IsConnection b →
      formJet e 0 (P.gradientDeriv π A b) ≤ C * P.norm π * formJet e 0 b := by
  obtain ⟨K, hK0, hK⟩ := exists_sqMean_gradientDeriv_le P
  refine ⟨√3 * K, by positivity, fun π A b hA hb => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hd := isConnection_gradientDeriv P π hA hb
  have hsum : ∀ {c : Form M}, IsConnection c →
      ∫ x, ∑ a, ‖c a x‖ ^ 2 ∂Manifold.frameVolume e.toFun = ∑ a, meanNorm e.toFun (c a) ^ 2 :=
    fun {c} hc => by
      rw [integral_finsetSum _ fun a _ =>
        integrable_of_continuous e.isFrame ((hc a).1.continuous.norm.fun_pow 2)]
      exact Finset.sum_congr rfl fun a _ => (meanNorm_sq e.isFrame (hc a).1.continuous).symm
  have h := hK π A b hA hb
  simp only [l2Inner, real_inner_self_eq_norm_sq] at h
  rw [hsum hd, hsum hb] at h
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (by positivity) (formJet_nonneg _ _)) ?_
  set L := K * P.norm π with hL
  rw [mul_assoc (√3) K, ← hL, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hK0 : 0 ≤ L ^ 2 := sq_nonneg L
  simp only [formJet, jetNorm, Fin.sum_univ_three] at h ⊢
  set m := fun c : M → ℍ[ℝ] => meanNorm e.toFun c
  have hm : ∀ c, 0 ≤ m c := fun c => ENNReal.toReal_nonneg
  nlinarith [sq_nonneg (m (P.gradientDeriv π A b 0) - m (P.gradientDeriv π A b 1)),
    sq_nonneg (m (P.gradientDeriv π A b 1) - m (P.gradientDeriv π A b 2)),
    sq_nonneg (m (P.gradientDeriv π A b 0) - m (P.gradientDeriv π A b 2)),
    mul_nonneg hK0 (mul_nonneg (hm (b 0)) (hm (b 1))),
    mul_nonneg hK0 (mul_nonneg (hm (b 1)) (hm (b 2))),
    mul_nonneg hK0 (mul_nonneg (hm (b 0)) (hm (b 2)))]

/-- **The derivative in time of the derivative of the gradient on the velocity**: that on the
acceleration and the square of the velocity. -/
theorem exists_formJet_zero_gradientDeriv_path_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (π : P.Element) (B h : ℝ → Form M), IsSmoothPath B → (∀ t, IsConnection (B t)) →
      IsSmoothPath h →
      ∀ t V : ℝ, 0 < V → (∀ᶠ s in 𝓝 t, h s = P.gradientDeriv π (B s) (formVelocity B s) ∧
        ∀ i x, ‖formVelocity B s i x‖ ≤ V) →
      formJet e 0 (formVelocity h t) ≤
        C * P.norm π * (V ^ 2 + formJet e 0 (formVelocity (formVelocity B) t)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDeriv_sub_le P
  obtain ⟨D, hD0, hD⟩ := exists_formJet_zero_gradientDeriv_le P
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  refine ⟨c * K + D, by positivity, fun π B h hB hB' hh t V hV hev => ?_⟩
  obtain ⟨K', hK'0, hK'⟩ := norm_gradientDeriv_le P π
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hv := isSmoothPath_formVelocity hB
  have hv' := isConnection_formVelocity hB hB'
  set z := formVelocity (formVelocity B)
  have hz := isSmoothPath_formVelocity hv
  have hz' : ∀ s, IsConnection (z s) := isConnection_formVelocity hv hv'
  set w₀ := P.gradientDeriv π (B t) (z t)
  have hw₀ : IsConnection w₀ := isConnection_gradientDeriv P π (hB' t) (hz' t)
  have key : ∀ i x, ‖formVelocity h t i x - w₀ i x‖ ≤ K * P.norm π * V ^ 2 := fun i x => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := ε / (K' + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (hev.and (eventually_forall_norm_sub_le (fun a => (hz a).continuous) t hη))
    have hφ : HasDerivAt (fun s => h s i x - (s - t) • w₀ i x)
        (formVelocity h t i x - w₀ i x) t :=
      ((hasDerivAt_formVelocity hh t i x).fun_sub
        (((hasDerivAt_id' t).sub_const t).smul_const (w₀ i x))).congr_deriv (by simp)
    refine hφ.le_of_lip' (by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds t hρ] with s hs
    rcases eq_or_ne s t with rfl | hne
    · simp
    have hρt : t ∈ Metric.ball t ρ := Metric.mem_ball_self hρ
    set r := |s - t|
    have hr : 0 < r := abs_pos.2 (sub_ne_zero.2 hne)
    have hBd : ∀ j y, ‖(B s - B t) j y‖ ≤ V * r := fun j y =>
      (convex_ball t ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hasDerivAt_formVelocity hB u j y).hasDerivWithinAt)
        (fun u hu => (hball hu).1.2 j y) hρt hs
    set d : Form M := (formVelocity B s - formVelocity B t) - (s - t) • z t
    have hvd : ∀ j y, ‖d j y‖ ≤ η * r := fun j y => by
      have h1 := (convex_ball t ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => formVelocity B u j y - (u - t) • z t j y)
        (fun u _ => ((hasDerivAt_formVelocity hv u j y).fun_sub
          (((hasDerivAt_id' u).sub_const t).smul_const (z t j y))).hasDerivWithinAt)
        (fun u hu => by simpa using (hball hu).2 j y) hρt hs
      refine le_of_eq_of_le ?_ h1
      simp only [d, Pi.sub_apply, Pi.smul_apply, sub_self, zero_smul, sub_zero]
      congr 1
      abel
    have hd : IsConnection d := by
      have h1 := (hv' s).add ((hv' t).smul (-1 : ℝ)) |>.add ((hz' t).smul (-(s - t)))
      convert h1 using 1
      simp only [d, neg_smul, one_smul]
      abel
    have hsmul : IsConnection ((s - t) • z t) := (hz' t).smul _
    have hsub : IsConnection (B s - B t) := by
      simpa [sub_eq_add_neg] using (hB' s).add ((hB' t).smul (-1 : ℝ))
    have h1 := hK π (B t) (B s - B t) (formVelocity B s) (V * r) V (hB' t) hsub (hv' s)
      (by positivity) hV hBd (hball hs).1.2 i x
    rw [add_sub_cancel] at h1
    have h2 := hK' (B t) d (η * r) (hB' t) hd (by positivity) hvd i x
    have hsplit : P.gradientDeriv π (B t) (formVelocity B s) i x =
        P.gradientDeriv π (B t) (formVelocity B t) i x + (s - t) • w₀ i x +
          P.gradientDeriv π (B t) d i x := by
      conv_lhs => rw [show formVelocity B s = formVelocity B t + (s - t) • z t + d by
        simp only [d]; abel]
      rw [gradientDeriv_add P π (hB' t) ((hv' t).add hsmul) hd,
        gradientDeriv_add P π (hB' t) (hv' t) hsmul, gradientDeriv_smul P π (hB' t) (hz' t)]
      rfl
    show ‖(h s i x - (s - t) • w₀ i x) - (h t i x - (t - t) • w₀ i x)‖ ≤ _
    rw [(hball hs).1.1, (hball hρt).1.1, sub_self, zero_smul, sub_zero, Real.norm_eq_abs]
    calc ‖P.gradientDeriv π (B s) (formVelocity B s) i x - (s - t) • w₀ i x -
          P.gradientDeriv π (B t) (formVelocity B t) i x‖
        = ‖(P.gradientDeriv π (B s) (formVelocity B s) i x -
            P.gradientDeriv π (B t) (formVelocity B s) i x) +
              P.gradientDeriv π (B t) d i x‖ := by
          congr 1
          rw [hsplit]
          abel
      _ ≤ K * P.norm π * (V * r) * V + K' * (η * r) := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (K * P.norm π * V ^ 2 + ε) * r := by
          have h3 : K' * η ≤ ε := by
            rw [mul_div, div_le_iff₀ (by linarith)]
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h3 hr.le]
  have h1 := hc (formVelocity h t - w₀) (K * P.norm π * V ^ 2) (by positivity) key
  have hsm : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (formVelocity h t a) := fun a =>
    contMDiff_slice (isSmoothPath_formVelocity hh a) t
  have h2 : formJet e 0 (formVelocity h t) ≤
      formJet e 0 (formVelocity h t - w₀) + formJet e 0 w₀ := by
    conv_lhs => rw [← sub_add_cancel (formVelocity h t) w₀]
    exact formJet_add_le 0 (fun a => (hsm a).sub (hw₀ a).1) fun a => (hw₀ a).1
  refine h2.trans ((add_le_add h1 (hD π _ _ (hB' t) (hz' t))).trans ?_)
  nlinarith [mul_nonneg (mul_nonneg hD0 hn) (sq_nonneg V), mul_nonneg (mul_nonneg hc0
    (mul_nonneg hK0 hn)) (formJet_nonneg (e := e) 0 (z t))]

omit [T2Space M] in
/-- A bracket is square integrable by the supremum of either factor. -/
theorem meanNorm_lie_le {f g : M → ℍ[ℝ]} (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ x, ‖f x‖ ≤ T) :
    meanNorm e.toFun (fun x => ⁅f x, g x⁆) ≤ 2 * T * meanNorm e.toFun g ∧
      meanNorm e.toFun (fun x => ⁅g x, f x⁆) ≤ 2 * T * meanNorm e.toFun g := by
  have key : ∀ x, ∀ p q : ℍ[ℝ], ‖p‖ * ‖q‖ ≤ T * ‖g x‖ → ‖p * q - q * p‖ ≤ 2 * T * ‖g x‖ :=
    fun x p q h => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_comm ‖q‖]
      linarith
  exact ⟨meanNorm_le_mul e.isFrame hg (by positivity) fun x => key x _ _
      (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)),
    meanNorm_le_mul e.isFrame hg (by positivity) fun x => key x _ _
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)))⟩

omit [T2Space M] in
/-- The brackets with the velocity in square mean. -/
theorem meanNorm_bracket_velocity_le {b c : Form M} (hb : IsConnection b) {V : ℝ} (hV : 0 ≤ V)
    (hcV : ∀ i x, ‖c i x‖ ≤ V) (i j : Fin 3) :
    meanNorm e.toFun (fun x => ⁅b i x, c j x⁆) ≤ 2 * V * formJet e 0 b :=
  (meanNorm_lie_le (e := e) (hb i).1.continuous hV (hcV j)).2.trans
    (mul_le_mul_of_nonneg_left (jetNorm_le_formJet 0 b i) (by positivity))

/-- **One derivative of the velocity and the acceleration in square mean** from a bound of the
velocity and one slice of the connection. -/
theorem exists_integral_velocity_le (N V S : ℝ) (hV : 0 ≤ V) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ a b : ℝ,
      a + 2 * δ ≤ b → b ≤ a + L → (∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t) ∧
        ∀ i x, ‖formVelocity B t i x‖ ≤ V) → ∀ s ∈ Icc a b, formJet e 0 (B s) ≤ S →
      ∫ t in (a + δ)..(b - δ), (formJet e 1 (formVelocity B t) ^ 2 +
        formJet e 0 (formVelocity (formVelocity B) t) ^ 2) ≤ C := by
  obtain ⟨G, hG0, hG⟩ := exists_integral_formJet_le (e := e) 0 (L := L) hδ
  obtain ⟨D₀, hD₀, hD₀'⟩ := exists_formJet_zero_gradientDeriv_le P
  set D := D₀ * |N|
  have hD0 : 0 ≤ D := mul_nonneg hD₀ (abs_nonneg N)
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  obtain ⟨W, hW0, hW⟩ := exists_formJet_growth (e := e) 0 L
  set T := √(W * (S ^ 2 + |L| * (c * V) ^ 2))
  set Q := 2 * V * T
  refine ⟨G * (|L| * ((3 * Q) ^ 2 + (6 * Q + D * (c * V)) ^ 2 + (c * V) ^ 2)), by positivity,
    fun π hπ B hB hB' a b hab hbL hsol s hs hS => ?_⟩
  have hD : ∀ A b, IsConnection A → IsConnection b →
      formJet e 0 (P.gradientDeriv π A b) ≤ D * formJet e 0 b := fun A b hA hb =>
    (hD₀' π A b hA hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hπ.trans (le_abs_self N)) hD₀) (formJet_nonneg _ _))
  have hv := isSmoothPath_formVelocity hB
  have hflow : ∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t) := fun t ht => (hsol t ht).1
  have hv0 : ∀ t ∈ Icc a b, formJet e 0 (formVelocity B t) ≤ c * V := fun t ht =>
    hc _ V hV (hsol t ht).2
  have hT : ∀ t ∈ Icc a b, formJet e 0 (B t) ≤ T := fun t ht => by
    refine Real.le_sqrt_of_sq_le ((hW B hB s t (abs_le.2
      ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)).trans ?_)
    refine mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) hS 2) ?_) hW0
    refine (abs_integral_le_of_mem_Icc ((continuous_formJet hv 0).pow 2) (fun r => sq_nonneg _)
      hs ht).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith)
      (((continuous_formJet hv 0).pow 2).intervalIntegrable _ _)
      ((continuous_const (y := (c * V) ^ 2)).intervalIntegrable _ _)
      fun r hr => pow_le_pow_left₀ (formJet_nonneg _ _) (hv0 r hr) 2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((by linarith : b - a ≤ L).trans (le_abs_self L)) (sq_nonneg _)
  refine (hG _ hv a b hab hbL).trans (mul_le_mul_of_nonneg_left ?_ hG0)
  have hfs : IsSmoothPath fun t => formVelocity (formVelocity B) t -
      starCovCurl e 0 (formVelocity B t) := fun i =>
    (isSmoothPath_formVelocity hv i).sub ((isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).2 i)
  refine (intervalIntegral.integral_mono_on (g := fun _ =>
      (3 * Q) ^ 2 + (6 * Q + D * (c * V)) ^ 2 + (c * V) ^ 2) (by linarith) ?_
    (continuous_const.intervalIntegrable _ _) fun t ht => ?_).trans ?_
  · exact ((((continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hv).1 0).pow
      2).add ((continuous_formJet hfs 0).pow 2)).add
        ((continuous_formJet hv 0).pow 2)).intervalIntegrable _ _
  · have hQ : ∀ i j, jetNorm e.toFun 0 (fun x => ⁅B t i x, formVelocity B t j x⁆) ≤ Q :=
      fun i j => (meanNorm_bracket_velocity_le (hB' t) hV (hsol t ht).2 i j).trans
        (mul_le_mul_of_nonneg_left (hT t ht) (by positivity))
    refine add_le_add (add_le_add
      (pow_le_pow_left₀ (jetNorm_nonneg _ _)
        (jetNorm_covAdjoint_velocity_le P π hB hB' hflow ht hQ) 2)
      (pow_le_pow_left₀ (formJet_nonneg _ _) ?_ 2))
      (pow_le_pow_left₀ (formJet_nonneg _ _) (hv0 t ht) 2)
    refine (formJet_velocityDefect_le P π hB hB' hflow (by linarith) ht hQ).trans
      (add_le_add le_rfl ?_)
    exact (hD _ _ (hB' t) (isConnection_formVelocity hB hB' t)).trans
      (mul_le_mul_of_nonneg_left (hv0 t ht) hD0)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((by linarith : b - a ≤ L).trans (le_abs_self L))
      (by positivity)

variable [ConnectedSpace M]

/-- **A bounded slice.**  In one gauge a slice in the middle has two derivatives bounded, and in
this gauge the slice gains each order linearly in the curvature. -/
theorem exists_gauge_formJet_two_le (N V : ℝ) (hV : 0 ≤ V) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (Φ : ℕ → ℝ → ℝ), ∀ π : P.Element, P.norm π ≤ N → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) →
      ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L → (∀ t ∈ Icc a b,
        formVelocity B t = vectorField P π (B t) ∧ ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∃ g ∈ gaugeGroup M, ∃ s ∈ Icc (a + δ / 2) (b - δ / 2),
        formJet e 2 (gaugeTransform e g (B s)) ≤ C ∧
        ∀ k, 1 ≤ k → ∀ R, (∀ i, jetNorm e.toFun k (gaugeTransform e g (B s) i) ≤ R) →
          ∀ i, jetNorm e.toFun (k + 1) (gaugeTransform e g (B s) i) ≤ Φ k R *
            (1 + ∑ j, jetNorm e.toFun k (starCurvature e (gaugeTransform e g (B s)) j)) := by
  obtain ⟨G₀, hG₀⟩ := P.exists_norm_gradient_le
  obtain ⟨K, Φ, hKΦ⟩ := exists_gauge_jetNorm_bounds e (V + |G₀ * max N 0|)
  obtain ⟨W, hW0, hW⟩ := exists_integral_velocity_le P N V (3 * |K|) hV (L := L)
    (half_pos hδ)
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_formJet_growth (e := e) 0 L
  obtain ⟨G₁, hG₁0, hG₁⟩ := exists_formJet_one_gradient_le P
  obtain ⟨c, hc0, hc⟩ := exists_formJet_zero_le_of_norm_le (e := e)
  set K' := 3 * |K|
  set T := √(C₀ * (K' ^ 2 + |L| * (c * V) ^ 2))
  set v₁ := √(W / δ) + 6 * V * (T + K')
  set Φ₁ := 3 * |Φ 1 K|
  set α := Φ₁ * (1 + v₁ + G₁ * max N 0)
  set β := Φ₁ * (G₁ * max N 0 * √K')
  refine ⟨2 * α + β ^ 2, Φ, fun π hπ B hB hB' a b hab hbL hsol => ?_⟩
  have hπ' : P.norm π ≤ max N 0 := hπ.trans (le_max_left N 0)
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hgrad : ∀ A : Form M, IsConnection A → ∀ i x, ‖P.gradient π A i x‖ ≤ |G₀ * max N 0| :=
    fun A hA i x => (hG₀ π A hA i x).trans ((le_abs_self _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (le_max_right N 0)]
      exact mul_le_mul_of_nonneg_left hπ' (abs_nonneg _)))
  have hab' : a ≤ b := by linarith
  have hsmall : ∀ {A : Form M}, IsConnection A → ∀ {t}, t ∈ Icc a b →
      vectorField P π A = formVelocity B t → ∀ i x, ‖starCurvature e A i x‖ ≤
        V + |G₀ * max N 0| := fun {A} hA {t} ht heq i x => by
    have h := congrFun (congrFun heq i) x
    simp only [vectorField, Pi.add_apply] at h
    rw [eq_sub_of_add_eq h]
    exact (norm_sub_le _ _).trans (add_le_add ((hsol t ht).2 i x)
      (hgrad A hA i x))
  obtain ⟨g₀, hg₀, hg₀1, -⟩ := hKΦ (hB' a) (hsmall (hB' a) (left_mem_Icc.2 hab')
    (hsol a (left_mem_Icc.2 hab')).1.symm)
  -- the path in the first gauge
  set B₀ := fun t => gaugeTransform e g₀ (B t)
  obtain ⟨hB₀, hv₀⟩ := isSmoothPath_gaugeTransform (e := e) hB hg₀
  have hB₀' : ∀ t, IsConnection (B₀ t) := fun t => isConnection_gaugeTransform e hg₀ (hB' t)
  have hsol₀ : ∀ t ∈ Icc a b, formVelocity B₀ t = vectorField P π (B₀ t) ∧
      ∀ i x, ‖formVelocity B₀ t i x‖ ≤ V := fun t ht =>
    ⟨formVelocity_gaugeTransform_of_mem P π hB hB' hg₀ (hsol t ht).1, fun i x => by
      rw [hv₀, norm_star_mul_mul hg₀]; exact (hsol t ht).2 i x⟩
  have hK₁ : ∀ {A : Form M}, (∀ i, jetNorm e.toFun 1 (A i) ≤ K) → formJet e 1 A ≤ K' :=
    fun {A} h => (Finset.sum_le_sum fun i _ => (h i).trans (le_abs_self K)).trans_eq
      (by simp [K'])
  have ha0 : formJet e 0 (B₀ a) ≤ K' := (formJet_mono zero_le_one _).trans (hK₁ hg₀1)
  have hv₀' := isSmoothPath_formVelocity hB₀
  have hT : ∀ t ∈ Icc a b, formJet e 0 (B₀ t) ≤ T := fun t ht => by
    refine Real.le_sqrt_of_sq_le ((hC₀' B₀ hB₀ a t (abs_le.2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans ?_)
    refine mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) ha0 2) ?_) hC₀
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun r _ => sq_nonneg _)]
    refine (intervalIntegral.integral_mono_on ht.1
      (((continuous_formJet hv₀' 0).pow 2).intervalIntegrable _ _)
      ((continuous_const (y := (c * V) ^ 2)).intervalIntegrable _ _) fun r hr =>
        pow_le_pow_left₀ (formJet_nonneg _ _)
          (hc _ V hV (hsol₀ r ⟨hr.1, hr.2.trans ht.2⟩).2) 2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((by linarith [ht.2] : t - a ≤ L).trans (le_abs_self L)) (sq_nonneg _)
  have hint := hW π hπ B₀ hB₀ hB₀' a b (by linarith) hbL hsol₀ a (left_mem_Icc.2 hab') ha0
  -- a time with one derivative of the velocity bounded
  have hq : Continuous fun t => formJet e 1 (formVelocity B₀ t) ^ 2 :=
    (continuous_formJet hv₀' 1).pow 2
  have hhalf : a + δ / 2 ≤ b - δ / 2 := by linarith
  obtain ⟨s, hs, hsI⟩ := exists_mem_mul_le_integral hq hhalf
  have hs' : s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hv1 : formJet e 1 (formVelocity B₀ s) ≤ √(W / δ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hδ]
    refine (mul_le_mul_of_nonneg_left (by linarith : δ ≤ b - δ / 2 - (a + δ / 2))
      (sq_nonneg _)).trans (hsI.trans (le_trans ?_ hint))
    exact intervalIntegral.integral_mono_on hhalf (hq.intervalIntegrable _ _)
      ((hq.add ((continuous_formJet (isSmoothPath_formVelocity hv₀') 0).pow 2)).intervalIntegrable
        _ _) fun t _ => le_add_of_nonneg_right (sq_nonneg _)
  -- the second gauge
  obtain ⟨g, hg, hg1, hgk⟩ := hKΦ (hB₀' s) (fun i x => by
    have h := congrFun (congrFun (hsol₀ s hs').1 i) x
    simp only [vectorField, Pi.add_apply] at h
    rw [eq_sub_of_add_eq h.symm]
    exact (norm_sub_le _ _).trans (add_le_add ((hsol₀ s hs').2 i x) (hgrad _ (hB₀' s) i x)))
  set A := gaugeTransform e g (B₀ s) with hAdef
  have hA : IsConnection A := isConnection_gaugeTransform e hg (hB₀' s)
  refine ⟨fun x => g₀ x * g x, mul_mem hg₀ hg, s, hs, ?_⟩
  rw [gaugeTransform_mul e hg₀ hg]
  refine ⟨?_, hgk⟩
  obtain ⟨hB₁, hv₁'⟩ := isSmoothPath_gaugeTransform (e := e) hB₀ hg
  have hflow := formVelocity_gaugeTransform_of_mem P π hB₀ hB₀' hg (hsol₀ s hs').1
  have hvA : formJet e 1 (vectorField P π A) ≤ v₁ := by
    rw [hAdef, ← hflow, show formVelocity (fun t => gaugeTransform e g (B₀ t)) s =
      fun i x => star (g x) * formVelocity B₀ s i x * g x from funext fun i =>
        funext fun x => hv₁' s i x]
    refine (formJet_one_conj_le hg (hB₀' s) (isConnection_formVelocity hB₀ hB₀' s) hV
      (hsol₀ s hs').2).trans ?_
    exact add_le_add hv1 (mul_le_mul_of_nonneg_left
      (add_le_add (hT s hs') ((formJet_mono zero_le_one _).trans (hK₁ hg1))) (by positivity))
  set X := formJet e 2 A
  have hX : 0 ≤ X := formJet_nonneg _ _
  have hF : formJet e 1 (starCurvature e A) ≤ v₁ + G₁ * max N 0 * (1 + √K' * √X) := by
    rw [show starCurvature e A = vectorField P π A - P.gradient π A from
      (add_sub_cancel_right _ _).symm]
    refine (formJet_sub_le 1 (fun i => (isConnection_vectorField P π hA i).1)
      fun i => (P.isConnection_gradient π hA i).1).trans (add_le_add hvA ?_)
    refine (hG₁ π A hA).trans (mul_le_mul (mul_le_mul_of_nonneg_left hπ' hG₁0)
      (add_le_add le_rfl ?_) (by positivity) (by positivity))
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hK₁ hg1) hX)
  have hmain : X ≤ α + β * √X := by
    have h : ∀ i, jetNorm e.toFun 2 (A i) ≤ |Φ 1 K| * (1 + formJet e 1 (starCurvature e A)) :=
      fun i => (hgk 1 le_rfl K hg1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (add_nonneg zero_le_one (formJet_nonneg _ _)))
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hF) (by positivity)).trans_eq ?_
    simp only [α, β, Φ₁]
    ring
  nlinarith [Real.sq_sqrt hX, sq_nonneg (√X - β)]

end FarTopology.InstantonClosed
