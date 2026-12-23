import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A point of differentiability of a quasisymmetric map

A weakly quasisymmetric bijection of a real normed space of finite dimension `n ≥ 2` is
differentiable at some point with injective derivative.

The pull-back of Lebesgue measure has a finite density almost everywhere, so the map is pointwise
Lipschitz almost everywhere, hence differentiable there by Stepanov's theorem. A derivative is
zero or injective. If all were zero, the difference quotients in a fixed direction would tend to
zero almost everywhere, with integrals of their `n`-th powers bounded by the measure of an image
of a ball; so their integrals would tend to zero and the map would be constant in that direction.

## Main results

* `MeasureTheory.ae_differentiableAt_of_ae_pointwise_lipschitz`: Stepanov's theorem.
* `Quasisymmetric.exists_hasFDerivAt_injective`: the point with injective derivative.
* `Quasisymmetric.exists_hasFDerivAt_injective_notMem`: such a point outside a countable set.
-/

open Set Metric Filter MeasureTheory Module
open scoped Topology ENNReal

noncomputable section

section Stepanov

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

namespace MeasureTheory

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- At a density point of a set every nearby point is relatively close to the set. -/
theorem eventually_exists_mem_dist_le_of_tendsto_density {T : Set E} {a : E}
    (hT : Tendsto (fun r => μ (T ∩ closedBall a r) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 1))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝[≠] a, ∃ s ∈ T, dist y s ≤ η * dist y a := by
  set q : ℝ≥0∞ := ENNReal.ofReal ((η / (1 + η)) ^ finrank ℝ E) with hq
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hlt : 1 - q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq0
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhdsWithin_iff.1 (hT.eventually_const_lt hlt)
  have h1η : 0 < 1 + η := by positivity
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff]
  refine ⟨ε / (1 + η), by positivity, fun y hy => ?_⟩
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hcon
  have hya : y ≠ a := hy.2
  have : Nontrivial E := ⟨⟨y, a, hya⟩⟩
  set d := dist y a
  have hd : 0 < d := dist_pos.2 hya
  set R := (1 + η) * d
  have hR : 0 < R := by positivity
  have hRε : R ∈ ball (0 : ℝ) ε ∩ Ioi 0 := by
    refine ⟨?_, hR⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR]
    calc R < (1 + η) * (ε / (1 + η)) := mul_lt_mul_of_pos_left hy.1 h1η
      _ = ε := by field_simp
  have hRT : 1 - q < μ (T ∩ closedBall a R) / μ (closedBall a R) := hεT hRε
  have hsub : closedBall y (η * d) ⊆ closedBall a R := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    calc dist z a ≤ dist z y + dist y a := dist_triangle _ _ _
      _ ≤ η * d + d := by gcongr
      _ = R := by ring
  have hsmall : μ (closedBall y (η * d)) = q * μ (closedBall a R) := by
    rw [Measure.addHaar_closedBall μ y (by positivity), Measure.addHaar_closedBall μ a hR.le, hq,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      show η / (1 + η) * R = η * d by simp only [R]; field_simp]
  have hle : μ (T ∩ closedBall a R) ≤ μ (closedBall a R) - μ (closedBall y (η * d)) := by
    rw [← measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
      measure_closedBall_lt_top.ne]
    refine measure_mono fun z hz => ⟨hz.2, fun hzy => ?_⟩
    exact (hcon z hz.1).not_ge (by rwa [dist_comm, ← mem_closedBall])
  refine hRT.not_ge (ENNReal.div_le_of_le_mul (hle.trans_eq ?_))
  rw [hsmall, ENNReal.sub_mul (fun _ _ => measure_closedBall_lt_top.ne), one_mul]

/-- Stepanov's theorem: a continuous map that is pointwise Lipschitz almost everywhere is
differentiable almost everywhere. -/
theorem ae_differentiableAt_of_ae_pointwise_lipschitz {f : E → F} (hf : Continuous f)
    (h : ∀ᵐ a ∂μ, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, dist (f b) (f a) ≤ C * dist b a) :
    ∀ᵐ a ∂μ, DifferentiableAt ℝ f a := by
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  set S : ℕ → Set E :=
    fun k => {a | ∀ v : E, ‖v‖ ≤ δ k → dist (f (a + v)) (f a) ≤ ((k : ℝ) + 1) * ‖v‖}
  have hS : ∀ k, MeasurableSet (S k) := fun k => by
    refine IsClosed.measurableSet ?_
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq E
  set T : ℕ → ℕ → Set E := fun k i => S k ∩ closedBall (c i) (δ k / 2)
  have hT : ∀ k i, MeasurableSet (T k i) := fun k i => (hS k).inter measurableSet_closedBall
  have hlip : ∀ k i : ℕ, LipschitzOnWith ((k : NNReal) + 1) f (T k i) := fun k i => by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hxy : ‖x - y‖ ≤ δ k := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right x y (c i), mem_closedBall.1 hx.2, mem_closedBall.1 hy.2]
    simpa [dist_eq_norm] using hy.1 (x - y) hxy
  have key : ∀ᵐ a ∂μ, ∀ k i, a ∈ T k i → DifferentiableWithinAt ℝ f (T k i) a ∧
      Tendsto (fun r => μ (T k i ∩ closedBall a r) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 1) := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro i
    filter_upwards [(hlip k i).ae_differentiableWithinAt_of_mem (μ := μ),
      Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ (hT k i)] with a ha hb hmem
    exact ⟨ha hmem, by simpa [indicator_of_mem hmem] using hb⟩
  filter_upwards [key, h] with a ha hpl
  obtain ⟨C, hC⟩ := hpl
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨k, hkC, hkε⟩ : ∃ k : ℕ, C ≤ (k : ℝ) + 1 ∧ δ k < ε := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max C (1 / ε))
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hk
    exact ⟨k, by linarith, (one_div_lt (by positivity) hε).2 (by linarith)⟩
  have haS : a ∈ S k := fun v hv => by
    have hv' : dist (a + v) a = ‖v‖ := by simp [dist_eq_norm]
    calc dist (f (a + v)) (f a) ≤ C * dist (a + v) a := hεC (hv' ▸ hv.trans_lt hkε)
      _ ≤ ((k : ℝ) + 1) * ‖v‖ := by rw [hv']; gcongr
  obtain ⟨i, hz⟩ :=
    hc.exists_mem_open isOpen_ball ⟨a, mem_ball_self (half_pos (hδ k))⟩
  have haT : a ∈ T k i := ⟨haS, mem_closedBall.2 (by
    rw [dist_comm]; exact (mem_ball.1 hz).le)⟩
  obtain ⟨hd, hdens⟩ := ha k i haT
  obtain ⟨A, hA⟩ := hd
  refine ⟨A, hasFDerivAt_iff_isLittleO.2 (Asymptotics.IsLittleO.of_bound fun {e} he => ?_)⟩
  set K : ℝ := (k : ℝ) + 1 + ‖A‖ + 1
  set η : ℝ := min 1 (e / (2 * K))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hA' := (hasFDerivWithinAt_iff_isLittleO.1 hA).bound (c := e / 4) (by positivity)
  rw [eventually_nhdsWithin_iff] at hA'
  obtain ⟨r, hr, hrA⟩ := Metric.eventually_nhds_iff.1 hA'
  have hden := eventually_exists_mem_dist_le_of_tendsto_density μ hdens hη
  rw [eventually_nhdsWithin_iff] at hden
  filter_upwards [hden, Metric.ball_mem_nhds a (lt_min (half_pos hr) (hδ k))] with y hy hyball
  rcases eq_or_ne y a with rfl | hya
  · simp
  obtain ⟨s, hs, hys⟩ := hy hya
  rw [mem_ball, lt_min_iff] at hyball
  have hη1 : η ≤ 1 := min_le_left _ _
  have hys' : ‖y - s‖ ≤ η * ‖y - a‖ := by simpa [dist_eq_norm] using hys
  have hyk : ‖y - s‖ ≤ δ k :=
    hys'.trans ((mul_le_of_le_one_left (norm_nonneg _) hη1).trans
      (by rw [← dist_eq_norm]; exact hyball.2.le))
  have hsa : ‖s - a‖ ≤ 2 * ‖y - a‖ := by
    calc ‖s - a‖ = ‖(y - a) - (y - s)‖ := by congr 1; abel
      _ ≤ ‖y - a‖ + ‖y - s‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y - a‖ := by nlinarith [norm_nonneg (y - a)]
  have h1 : ‖f y - f s‖ ≤ ((k : ℝ) + 1) * ‖y - s‖ := by
    simpa [dist_eq_norm] using hs.1 (y - s) hyk
  have h2 : ‖f s - f a - A (s - a)‖ ≤ e / 4 * ‖s - a‖ :=
    hrA (by rw [dist_eq_norm]; linarith [dist_eq_norm y a, hyball.1]) hs
  have h3 : ‖A (y - s)‖ ≤ ‖A‖ * ‖y - s‖ := A.le_opNorm _
  have hK : K * η ≤ e / 2 := by
    calc K * η ≤ K * (e / (2 * K)) := by gcongr; exact min_le_right _ _
      _ = e / 2 := by
        have hK0 : 0 < K := by positivity
        rw [mul_div_assoc', mul_comm 2 K, mul_div_mul_left _ _ hK0.ne']
  calc ‖f y - f a - A (y - a)‖ = ‖(f y - f s) + (f s - f a - A (s - a)) - A (y - s)‖ := by
        simp only [map_sub]; congr 1; abel
    _ ≤ ‖f y - f s‖ + ‖f s - f a - A (s - a)‖ + ‖A (y - s)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ K * ‖y - s‖ + e / 4 * ‖s - a‖ := by nlinarith [norm_nonneg (y - s)]
    _ ≤ K * (η * ‖y - a‖) + e / 4 * (2 * ‖y - a‖) := by gcongr
    _ ≤ e * ‖y - a‖ := by nlinarith [mul_le_mul_of_nonneg_right hK (norm_nonneg (y - a))]

end MeasureTheory

end Stepanov

namespace Quasisymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A ball about the image of the centre lies in the image of a closed ball. -/
theorem ball_subset_image_closedBall {f : E → E} (hf : Function.Surjective f) {H : ℝ}
    (hH : 0 < H) (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c))
    {a b : E} {r : ℝ} (hr : dist a b ≤ r) :
    ball (f a) (dist (f a) (f b) / H) ⊆ f '' closedBall a r := by
  intro w hw
  obtain ⟨x, rfl⟩ := hf w
  refine ⟨x, mem_closedBall'.2 (le_trans ?_ hr), rfl⟩
  by_contra! hlt
  have := hq a b x hlt.le
  rw [mem_ball', lt_div_iff₀ hH] at hw
  linarith

/-- A quasisymmetric bijection has a continuous inverse. -/
theorem continuous_symm [Nontrivial E] (e : E ≃ E) {H : ℝ} (hH : 0 < H)
    (hq : ∀ a b c, dist a b ≤ dist a c → dist (e a) (e b) ≤ H * dist (e a) (e c)) :
    Continuous e.symm := by
  refine continuous_iff_continuousAt.2 fun w => Metric.continuousAt_iff.2 fun δ hδ => ?_
  obtain ⟨a, rfl⟩ := e.surjective w
  obtain ⟨u, hu⟩ := exists_norm_eq E (half_pos hδ).le
  have hc : dist a (a + u) = δ / 2 := by simp [dist_eq_norm, hu]
  have hne : e a ≠ e (a + u) := e.injective.ne fun h => by
    rw [← h, dist_self] at hc
    linarith
  refine ⟨dist (e a) (e (a + u)) / H, div_pos (dist_pos.2 hne) hH, fun {y} hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := ball_subset_image_closedBall e.surjective hH hq (a := a) (b := a + u)
    hc.le (mem_ball.2 hy)
  simp only [e.symm_apply_apply]
  exact (mem_closedBall.1 hx).trans_lt (half_lt_self hδ)

/-- A derivative of a quasisymmetric map vanishes as soon as it kills a nonzero vector. -/
theorem eq_zero_of_apply_eq_zero {f : E → E} {H : ℝ}
    (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c))
    {a : E} {A : E →L[ℝ] E} (hA : HasFDerivAt f A a) {u : E} (hu : u ≠ 0) (hAu : A u = 0) :
    A = 0 := by
  have key : ∀ v : E, ‖v‖ = ‖u‖ → A v = 0 := fun v hv => by
    have hl : ∀ w, Tendsto (fun t : ℝ => ‖t⁻¹ • (f (a + t • w) - f a)‖) (𝓝[≠] 0)
        (𝓝 ‖A w‖) := fun w => by
      have h := (hA.hasLineDerivAt w).tendsto_slope_zero
      exact h.norm
    have hle : ‖A v‖ ≤ H * ‖A u‖ := by
      refine le_of_tendsto_of_tendsto (hl v) ((hl u).const_mul H) (.of_forall fun t => ?_)
      have := hq a (a + t • v) (a + t • u) (by simp [dist_eq_norm, norm_smul, hv])
      rw [dist_comm (f a), dist_comm (f a), dist_eq_norm, dist_eq_norm] at this
      simp only [norm_smul]
      calc ‖t⁻¹‖ * ‖f (a + t • v) - f a‖ ≤ ‖t⁻¹‖ * (H * ‖f (a + t • u) - f a‖) := by gcongr
        _ = H * (‖t⁻¹‖ * ‖f (a + t • u) - f a‖) := by ring
    simpa [hAu] using hle
  refine ContinuousLinearMap.ext fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have := key ((‖u‖ / ‖v‖) • v) (by simp [norm_smul, hv0])
  rw [map_smul] at this
  simpa [hu, hv0] using this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The measure of the image of a closed ball controls the distance of two image points. -/
theorem ofReal_dist_pow_le [Nontrivial E] {f : E → E} (hf : Function.Surjective f) {H : ℝ}
    (hH : 0 < H) (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c))
    {a b : E} {r : ℝ} (hr : dist a b ≤ r) :
    ENNReal.ofReal (dist (f a) (f b) ^ finrank ℝ E) * μ (closedBall 0 1) ≤
      ENNReal.ofReal (H ^ finrank ℝ E) * μ (f '' closedBall a r) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (measure_mono
    (ball_subset_image_closedBall hf hH hq hr)) _)
  rw [Measure.addHaar_ball μ _ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow, mul_div_cancel₀ _ hH.ne', Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]

/-- The measure of closed balls of radius `r` integrates to at most the volume of a ball times
the measure of a slightly bigger ball. -/
theorem setLIntegral_measure_closedBall_le (ρ : Measure E) [IsLocallyFiniteMeasure ρ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (R : ℝ) :
    ∫⁻ z in closedBall 0 R, ρ (closedBall z r) ∂μ ≤
      ENNReal.ofReal (r ^ finrank ℝ E) * μ (closedBall 0 1) * ρ (closedBall 0 (R + 1)) := by
  set ρ' := ρ.restrict (closedBall 0 (R + 1))
  have : IsFiniteMeasure ρ' :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
  set s : Set (E × E) := {p | dist p.2 p.1 ≤ r}
  have hs : MeasurableSet s := (isClosed_le (by fun_prop) continuous_const).measurableSet
  calc ∫⁻ z in closedBall 0 R, ρ (closedBall z r) ∂μ
      = ∫⁻ z in closedBall 0 R, ρ' (Prod.mk z ⁻¹' s) ∂μ := by
        refine setLIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
        change ρ (closedBall z r) = ρ' (closedBall z r)
        rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2]
        refine closedBall_subset_closedBall' ?_
        linarith [mem_closedBall.1 hz]
    _ ≤ ∫⁻ z, ρ' (Prod.mk z ⁻¹' s) ∂μ := setLIntegral_le_lintegral _ _
    _ = (μ.prod ρ') s := (Measure.prod_apply hs).symm
    _ = ∫⁻ w, μ ((fun z => (z, w)) ⁻¹' s) ∂ρ' := Measure.prod_apply_symm hs
    _ = _ := by
        have : ∀ w, μ ((fun z => (z, w)) ⁻¹' s) =
            ENNReal.ofReal (r ^ finrank ℝ E) * μ (closedBall 0 1) := fun w => by
          rw [← Measure.addHaar_closedBall' μ w hr0]
          congr 1
          ext z
          simp [s, dist_comm]
        simp only [this, lintegral_const, ρ', Measure.restrict_apply_univ]

include μ in
/-- A quasisymmetric bijection of a space of dimension at least two is differentiable with
injective derivative at some point outside a given null set. -/
theorem exists_hasFDerivAt_injective_aux (hn : 2 ≤ finrank ℝ E) {f : E → E} (hf : Continuous f)
    (hbij : Function.Bijective f) {H : ℝ} (hH : 0 < H)
    (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c))
    {S : Set E} (hS : ∀ᵐ a ∂μ, a ∉ S) :
    ∃ (a : E) (A : E →L[ℝ] E), a ∉ S ∧ Function.Injective A ∧ HasFDerivAt f A a := by
  by_contra hcon
  set n := finrank ℝ E with hn'
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hω0 : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ _ one_pos).ne'
  have hωt : μ (closedBall (0 : E) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  set e : E ≃ₜ E :=
    { toEquiv := Equiv.ofBijective f hbij
      continuous_toFun := hf
      continuous_invFun := continuous_symm (Equiv.ofBijective f hbij) hH hq }
  set ρ : Measure E := μ.map e.symm
  have hρ : ∀ s, ρ s = μ (f '' s) := fun s => by
    change μ.map e.symm.toMeasurableEquiv s = _
    rw [MeasurableEquiv.map_apply]
    exact congrArg μ (e.image_eq_preimage_symm s).symm
  have : IsFiniteMeasureOnCompacts ρ :=
    ⟨fun K hK => by rw [hρ]; exact (hK.image hf).measure_lt_top⟩
  -- pointwise Lipschitz almost everywhere
  have hlip : ∀ᵐ a ∂μ, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, dist (f b) (f a) ≤ C * dist b a := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ μ, ρ.rnDeriv_lt_top μ] with a ha hfin
    obtain ⟨L, hL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hfin
    obtain ⟨ε, hε, hεr⟩ := Metric.mem_nhdsWithin_iff.1 (ha.eventually_le_const hL.1)
    set c : ℝ := (L : ℝ) + 1
    have hc : (L : ℝ≥0∞) ≤ ENNReal.ofReal (c ^ n) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have := le_self_pow₀ (show 1 ≤ c from le_add_of_nonneg_left L.2) (show n ≠ 0 by omega)
      linarith [show (L : ℝ) ≤ c from le_add_of_nonneg_right zero_le_one]
    refine ⟨H * c, Metric.eventually_nhds_iff.2 ⟨ε, hε, fun {b} hb => ?_⟩⟩
    rcases eq_or_ne b a with rfl | hba
    · simp
    set r := dist b a
    have hr : 0 < r := dist_pos.2 hba
    have hball : ρ (closedBall a r) / μ (closedBall a r) ≤ L :=
      hεr ⟨by simpa [abs_of_pos hr] using hb, hr⟩
    have h1 : ρ (closedBall a r) ≤ ENNReal.ofReal (c ^ n) * μ (closedBall a r) := by
      refine le_trans ?_ (mul_le_mul_left hc _)
      rwa [← ENNReal.div_le_iff (measure_closedBall_pos μ a hr).ne'
        measure_closedBall_lt_top.ne]
    have h2 := ofReal_dist_pow_le μ hbij.2 hH hq (le_of_eq (dist_comm a b))
    rw [← hρ] at h2
    have h3 := h2.trans (mul_le_mul_right h1 _)
    rw [Measure.addHaar_closedBall' μ a hr.le, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      ← mul_pow, ENNReal.mul_le_mul_iff_left hω0 hωt,
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      pow_le_pow_iff_left₀ dist_nonneg (by positivity) (show n ≠ 0 by omega)] at h3
    rw [dist_comm (f b)]
    exact h3
  -- all derivatives vanish
  have hzero : ∀ᵐ a ∂μ, HasFDerivAt f (0 : E →L[ℝ] E) a := by
    filter_upwards [ae_differentiableAt_of_ae_pointwise_lipschitz μ hf hlip,
      hS] with a ha haS
    obtain ⟨A, hA⟩ := ha
    suffices A = 0 by rwa [← this]
    have hinj : ¬ Function.Injective A := fun h => hcon ⟨a, A, haS, h, hA⟩
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨u, hu, hu0⟩ := hinj
    exact eq_zero_of_apply_eq_zero hq hA hu0 hu
  -- difference quotients in one direction
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  set F : ℕ → E → ℝ≥0∞ :=
    fun N z => ENNReal.ofReal ((N : ℝ) * dist (f (z + (N : ℝ)⁻¹ • v)) (f z))
  have hFm : ∀ N, Measurable (F N) := fun N =>
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have hF0 : ∀ᵐ z ∂μ, Tendsto (fun N => F N z) atTop (𝓝 0) := by
    filter_upwards [hzero] with z hz
    have h := (hz.hasLineDerivAt v).tendsto_slope_zero
    have hN : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        (eventually_ge_atTop 1).mono fun N hN => by
          simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]; omega⟩
    simpa [F, Function.comp_def, norm_smul, dist_eq_norm] using
      ENNReal.tendsto_ofReal (h.comp hN).norm
  -- their `n`-th powers have bounded integrals
  set V : ℝ≥0∞ := ENNReal.ofReal (H ^ n) * ρ (closedBall 0 3)
  have hV : V ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hFn : ∀ N : ℕ, 1 ≤ N → ∫⁻ z in closedBall 0 2, F N z ^ n ∂μ ≤ V := fun N hN => by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set c := ENNReal.ofReal ((N : ℝ) ^ n) * ENNReal.ofReal (H ^ n) * (μ (closedBall 0 1))⁻¹
    have hpt : ∀ z, F N z ^ n ≤ c * ρ (closedBall z (N : ℝ)⁻¹) := fun z => by
      have h2 := ofReal_dist_pow_le μ hbij.2 hH hq (a := z) (b := z + (N : ℝ)⁻¹ • v)
        (r := (N : ℝ)⁻¹) (by simp [dist_eq_norm, norm_smul, hv])
      rw [← hρ, ← ENNReal.le_div_iff_mul_le (.inl hω0) (.inl hωt), dist_comm,
        div_eq_mul_inv, ← hn'] at h2
      have e1 : F N z ^ n = ENNReal.ofReal ((N : ℝ) ^ n) *
          ENNReal.ofReal (dist (f (z + (N : ℝ)⁻¹ • v)) (f z) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ENNReal.ofReal_pow (by positivity)]
      rw [e1]
      calc _ ≤ ENNReal.ofReal ((N : ℝ) ^ n) * _ := mul_le_mul_right h2 _
        _ = _ := by simp only [c]; ring
    have hct : c ≠ ∞ := ENNReal.mul_ne_top (by finiteness) (ENNReal.inv_ne_top.2 hω0)
    calc ∫⁻ z in closedBall 0 2, F N z ^ n ∂μ
        ≤ ∫⁻ z in closedBall 0 2, c * ρ (closedBall z (N : ℝ)⁻¹) ∂μ := lintegral_mono hpt
      _ = c * ∫⁻ z in closedBall 0 2, ρ (closedBall z (N : ℝ)⁻¹) ∂μ := lintegral_const_mul' _ _ hct
      _ ≤ c * (ENNReal.ofReal ((N : ℝ)⁻¹ ^ n) * μ (closedBall 0 1) * ρ (closedBall 0 (2 + 1))) :=
          mul_le_mul_right (setLIntegral_measure_closedBall_le μ ρ (by positivity)
            (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hN)) 2) _
      _ = ENNReal.ofReal ((N : ℝ) ^ n) * ENNReal.ofReal ((N : ℝ)⁻¹ ^ n) *
            ((μ (closedBall 0 1))⁻¹ * μ (closedBall 0 1)) * V := by
          norm_num [c, V]; ring
      _ = V := by
          rw [ENNReal.inv_mul_cancel hω0 hωt, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
            mul_inv_cancel₀ hN0.ne', one_pow, ENNReal.ofReal_one, one_mul, one_mul]
  -- the integrals of the quotients bound the translation, and tend to zero
  set G : E → ℝ≥0∞ := fun x => ENNReal.ofReal (dist (f (x + v)) (f x))
  have hGle : ∀ N : ℕ, 1 ≤ N →
      ∫⁻ x in closedBall 0 1, G x ∂μ ≤ ∫⁻ z in closedBall 0 2, F N z ∂μ := fun N hN => by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set D : E → ℝ≥0∞ := fun z => ENNReal.ofReal (dist (f (z + (N : ℝ)⁻¹ • v)) (f z))
    have hDm : Measurable D := ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
    set p : ℕ → E := fun j => ((j : ℝ) * (N : ℝ)⁻¹) • v
    have hGD : ∀ x, G x ≤ ∑ j ∈ Finset.range N, D (x + p j) := fun x => by
      have h := dist_le_range_sum_dist (fun j => f (x + p j)) N
      simp only [p, mul_inv_cancel₀ hN0.ne', one_smul, Nat.cast_zero, zero_mul, zero_smul,
        add_zero] at h
      simp only [D, ← ENNReal.ofReal_sum_of_nonneg fun j _ => dist_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_comm]
      refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [dist_comm]
      congr 2
      simp only [p, Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]
    calc ∫⁻ x in closedBall 0 1, G x ∂μ
        ≤ ∫⁻ x in closedBall 0 1, ∑ j ∈ Finset.range N, D (x + p j) ∂μ := lintegral_mono hGD
      _ = ∑ j ∈ Finset.range N, ∫⁻ x in closedBall 0 1, D (x + p j) ∂μ :=
          lintegral_finsetSum _ fun j _ => hDm.comp (measurable_add_const _)
      _ ≤ ∑ _j ∈ Finset.range N, ∫⁻ z in closedBall 0 2, D z ∂μ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← lintegral_indicator measurableSet_closedBall,
            ← lintegral_indicator measurableSet_closedBall,
            ← lintegral_add_right_eq_self ((closedBall 0 2).indicator D) (p j)]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ closedBall (0 : E) 1
          swap
          · simp [indicator_of_notMem hx]
          rw [indicator_of_mem hx, indicator_of_mem]
          have hj' : (j : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ hN0, one_mul, Nat.cast_le]
            exact (Finset.mem_range.1 hj).le
          have hp : ‖p j‖ ≤ 1 := by
            rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact hj'
          rw [mem_closedBall, dist_zero_right] at hx ⊢
          linarith [norm_add_le x (p j)]
      _ = ∫⁻ z in closedBall 0 2, F N z ∂μ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← lintegral_const_mul _ hDm]
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
  have hM : ∀ M : ℕ, 1 ≤ M → ∫⁻ x in closedBall 0 1, G x ∂μ ≤ V / M := fun M hM1 => by
    have hmin : Tendsto (fun N => ∫⁻ z in closedBall 0 2, min (F N z) M ∂μ) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (μ := μ.restrict (closedBall 0 2))
        (fun _ => (M : ℝ≥0∞)) (fun N => (hFm N).min measurable_const)
        (fun N => Eventually.of_forall fun z => min_le_right _ _)
        (by
          rw [setLIntegral_const]
          exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) measure_closedBall_lt_top.ne)
        ((ae_restrict_of_ae hF0).mono fun z hz => by simpa using hz.min tendsto_const_nhds)
      simpa using h
    have hbound : ∀ N : ℕ, 1 ≤ N → ∫⁻ x in closedBall 0 1, G x ∂μ ≤
        (∫⁻ z in closedBall 0 2, min (F N z) M ∂μ) + V / M := fun N hN => by
      refine (hGle N hN).trans ?_
      calc ∫⁻ z in closedBall 0 2, F N z ∂μ
          ≤ ∫⁻ z in closedBall 0 2, (min (F N z) M + F N z ^ n / M) ∂μ := by
            refine lintegral_mono fun z => ?_
            rcases le_total (F N z) M with h | h
            · rw [min_eq_left h]; exact le_self_add
            · refine le_add_left ?_
              rw [ENNReal.le_div_iff_mul_le (.inl (by simp; omega))
                (.inl (ENNReal.natCast_ne_top M))]
              have h1 : 1 ≤ F N z := le_trans (by exact_mod_cast hM1) h
              calc F N z * M ≤ F N z * F N z := mul_le_mul_right h _
                _ = F N z ^ 2 := (sq _).symm
                _ ≤ F N z ^ n := pow_le_pow_right₀ h1 hn
        _ = (∫⁻ z in closedBall 0 2, min (F N z) M ∂μ) +
              (∫⁻ z in closedBall 0 2, F N z ^ n ∂μ) / M := by
            rw [lintegral_add_left ((hFm N).min measurable_const)]
            simp only [div_eq_mul_inv]
            rw [lintegral_mul_const _ ((hFm N).pow_const n)]
        _ ≤ _ := by gcongr; exact hFn N hN
    refine ge_of_tendsto (x := atTop) ?_ ((eventually_ge_atTop 1).mono hbound)
    simpa using hmin.add_const (V / M)
  have hzeroG : ∫⁻ x in closedBall 0 1, G x ∂μ = 0 := by
    refine le_antisymm (ge_of_tendsto (f := fun M : ℕ => V / M) ?_
      ((eventually_ge_atTop 1).mono hM)) zero_le
    simpa [div_eq_mul_inv] using
      ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (.inr hV)
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  rw [lintegral_eq_zero_iff hGm] at hzeroG
  have hfalse : ∀ x, G x ≠ 0 := fun x => by
    have : v ≠ 0 := fun h => by simp [h] at hv
    simpa [G] using hbij.1.ne (show x + v ≠ x by simpa)
  have : NeBot (ae (μ.restrict (closedBall (0 : E) 1))) := by
    rw [ae_neBot]
    exact fun h => hω0 (Measure.restrict_eq_zero.1 h)
  obtain ⟨x, hx⟩ := hzeroG.exists
  exact hfalse x hx

end Quasisymmetric

/-- A quasisymmetric continuous bijection of Euclidean space of dimension at least two has,
outside any countable set, a point at which it is differentiable with injective derivative. -/
theorem Quasisymmetric.exists_hasFDerivAt_injective_notMem {m : ℕ} (hm : 2 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (hbij : Function.Bijective f) {H : ℝ} (hH : 1 ≤ H)
    (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c))
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S.Countable) :
    ∃ (a : EuclideanSpace ℝ (Fin m))
      (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      a ∉ S ∧ Function.Injective A ∧ HasFDerivAt f A a :=
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exists_hasFDerivAt_injective_aux volume (by simpa using hm) hf hbij (zero_lt_one.trans_le hH) hq
    (hS.ae_notMem volume)

/-- A quasisymmetric continuous bijection of Euclidean space of dimension at least two has, among
the points with a property that holds almost everywhere, a point at which it is differentiable
with injective derivative. -/
theorem Quasisymmetric.exists_hasFDerivAt_injective_ae {m : ℕ} (hm : 2 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (hbij : Function.Bijective f) {H : ℝ} (hH : 1 ≤ H)
    (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c))
    {P : EuclideanSpace ℝ (Fin m) → Prop} (hP : ∀ᵐ a, P a) :
    ∃ (a : EuclideanSpace ℝ (Fin m))
      (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      P a ∧ Function.Injective A ∧ HasFDerivAt f A a := by
  obtain ⟨a, A, ha, hA⟩ := exists_hasFDerivAt_injective_aux volume (by simpa using hm) hf hbij
    (zero_lt_one.trans_le hH) hq (S := {a | ¬ P a}) (by filter_upwards [hP] with a ha using not_not.2 ha)
  exact ⟨a, A, not_not.1 ha, hA⟩

/-- A quasisymmetric continuous bijection of Euclidean space of dimension at least two has a point
at which it is differentiable with injective derivative. -/
theorem Quasisymmetric.exists_hasFDerivAt_injective {m : ℕ} (hm : 2 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (hbij : Function.Bijective f) {H : ℝ} (hH : 1 ≤ H)
    (hq : ∀ a b c, dist a b ≤ dist a c → dist (f a) (f b) ≤ H * dist (f a) (f c)) :
    ∃ (a : EuclideanSpace ℝ (Fin m))
      (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
      Function.Injective A ∧ HasFDerivAt f A a :=
  let ⟨a, A, _, hA, hd⟩ := exists_hasFDerivAt_injective_notMem hm hf hbij hH hq Set.countable_empty
  ⟨a, A, hA, hd⟩
