/-
The flow lines near a regular one form a family.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyTerm
import Canon.Lemmas.Analysis.SemilinearFlow.SolutionFamily
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedConvergence
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedSurjective

/-!
# Families of flow lines

The circle acts on a semilinear equation.  Let the linearised equation along a flow line between
hyperbolic points be onto.  The flow lines near it, turned by the angles of `SemilinearFlow.brake`,
form a family with finitely many parameters, which is smooth in the parameters and the time.

## Main results

* `SemilinearFlow.IsFlowLine.exists_turnedFamily`: the family.
-/

open Asymptotics Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x x' : H}

/-- **Families of flow lines** near a regular one, turned. -/
theorem IsFlowLine.exists_turnedFamily (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) {U : Set H} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) {y : ℝ →ᵇ H}
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    (h : IsHyperbolicAt b lam J N x) (h' : IsHyperbolicAt b lam J N x')
    (hs : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J N y f v) :
    ∃ T > 0, ∃ δ > 0, ∃ (k : ℕ) (Z : EuclideanSpace ℝ (Fin k) → ℝ →ᵇ H),
      Tendsto (fun s => Z s 0) (𝓝 0) (𝓝 (y 0)) ∧
      (∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin k)), (0 : ℝ)),
        ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × ℝ => Z p.1 p.2) p) ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ Z s ∧ (∀ t, Z s t ∈ U) ∧
        IsSolution b lam (fun t => -turnTerm J N (brake J x x' T t) (Z s t)) (Z s) ∧
        ((fun t => Z s t - x') =O[atTop] fun t => Real.exp (-δ * t)) ∧
        ((fun t => Z s t - x) =O[atBot] fun t => Real.exp (δ * t)) ∧
        ∀ w, IsSolution b lam (fun t => -turnDeriv J N (brake J x x' T t) (Z s t)
          (fderiv ℝ Z s w t)) (fderiv ℝ Z s w)) ∧
      ∀ S ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin k)), ∀ᶠ y₁ : ℝ →ᵇ H in 𝓝 y,
        IsSolution b lam (fun t => -N (y₁ t)) y₁ → (∀ t, y₁ t ∈ U) → ∃ s ∈ S, ∃ φ : ℝ → ℝ,
          φ 0 = 0 ∧ (∀ t, Z s t = rotate J (φ t) (y₁ t)) ∧
            ∀ t, HasDerivAt φ (-⟪brake J x x' T t, Z s t⟫) t := by
  obtain ⟨r₁, hr₁, C, hC, hangle⟩ := hJ.exists_angle_brake h.2.1 h'.2.1
  have hNd : DifferentiableOn ℝ N U := hN.differentiableOn (by simp)
  have hxJ := hJ.fderiv_apply hU hNd hNJ hx
  obtain ⟨r₂, hr₂, δ, hδ, hconv⟩ := exists_isBigO_of_near_brake hfin hJ hU hN hx hx' hxJ h h'
  -- the brake is applied where the flow line is near its limits
  set M := ‖J x‖ + ‖J x'‖
  have hM : 0 ≤ M := by positivity
  set X := ‖J‖ * (‖x‖ + ‖x'‖)
  have hX : 0 ≤ X := by positivity
  set ρ := min r₁ r₂ / 2
  have hρ : 0 < ρ := by positivity
  obtain ⟨η, hη, hη1, hηρ⟩ : ∃ η > 0, C * (M * η) < 1 ∧ η + X * (C * (M * η)) < ρ := by
    have h1 : Tendsto (fun η => C * (M * η)) (𝓝[>] 0) (𝓝 0) :=
      (by fun_prop : Continuous fun η => C * (M * η)).tendsto' 0 0 (by simp) |>.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun η => η + X * (C * (M * η))) (𝓝[>] 0) (𝓝 0) :=
      (by fun_prop : Continuous fun η => η + X * (C * (M * η))).tendsto' 0 0 (by simp) |>.mono_left
        nhdsWithin_le_nhds
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := eventually_mem_nhdsWithin
    exact (h3.and ((h1.eventually_lt_const one_pos).and (h2.eventually_lt_const hρ))).exists
  obtain ⟨T, hT, hyT', hyT⟩ : ∃ T > 0, (∀ t, T ≤ t → ‖y t - x'‖ ≤ η) ∧ ∀ t ≤ -T, ‖y t - x‖ ≤ η := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hy.tendsto_atTop η hη)
    obtain ⟨a', ha'⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hy.tendsto_atBot η hη)
    simp only [dist_eq_norm] at ha ha'
    refine ⟨max 1 (max a (-a')), by positivity, fun t ht => (ha t ?_).le, fun t ht => (ha' t ?_).le⟩
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    · linarith [(le_max_right a (-a')).trans (le_max_right 1 _)]
  set e : ℝ →ᵇ H := brake J x x' T
  -- the flow line, turned
  have hρ₁ : 2 * ρ ≤ r₁ := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_left _ _)
  have hρ₂ : 2 * ρ ≤ r₂ := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_right _ _)
  have hXη : 0 ≤ X * (C * (M * η)) := by positivity
  obtain ⟨φ₀, hφ₀, hφ₀C, hφ₀d⟩ := hangle (T := T) (ε := M * η) (v := y) (q := 0) hT.le
    (by positivity) hη1 continuous_const (fun t ht => (hyT' t ht).trans (by linarith))
    (fun t ht => (hyT t ht).trans (by linarith))
    fun t => by simpa using hJ.abs_inner_brake_le hT.le hyT' hyT t
  have hφ₀c : Continuous φ₀ := continuous_iff_continuousAt.2 fun t => (hφ₀d t).continuousAt
  obtain ⟨z₀, hz₀⟩ := hJ.exists_rotatePath hφ₀c y
  have hz₀d (t : ℝ) : HasDerivAt φ₀ (-⟪e t, z₀ t⟫) t := (hφ₀d t).congr_deriv (by simp [hz₀, e])
  have hz₀s : IsSolution b lam (fun t => -turnTerm J N (e t) (z₀ t)) z₀ := by
    have h1 := hJ.isSolution_turn hfin hNJ (e := e) hy.isSolution hyU (θ := φ₀)
      (by simpa only [← hz₀] using hz₀d)
    simpa only [← hz₀] using h1
  have hz₀U (t : ℝ) : z₀ t ∈ U := by
    rw [hz₀]
    exact (hNJ _ _ (hyU t)).1
  have hrot (t : ℝ) (p : H) (hp : ‖p‖ ≤ ‖x‖ + ‖x'‖) (h : ‖y t - p‖ ≤ η) : ‖z₀ t - p‖ ≤ ρ := by
    have h1 := norm_add_le (rotate J (φ₀ t) (y t - p)) (rotate J (φ₀ t) p - p)
    rw [map_sub, sub_add_sub_cancel, ← map_sub, hJ.norm_rotate, ← hz₀] at h1
    have h2 : ‖J‖ * ‖p‖ * |φ₀ t| ≤ X * (C * (M * η)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg J)) (hφ₀C t) (abs_nonneg _) hX
    linarith [hJ.norm_rotate_sub_le (φ₀ t) p]
  have hz₀T' (t : ℝ) (ht : T ≤ t) : ‖z₀ t - x'‖ ≤ ρ := hrot t x' (by simp) (hyT' t ht)
  have hz₀T (t : ℝ) (ht : t ≤ -T) : ‖z₀ t - x‖ ≤ ρ := hrot t x (by simp) (hyT t ht)
  have hz₀c := hconv z₀.continuous hz₀U hz₀s
    ((eventually_ge_atTop T).mono fun t ht => (hz₀T' t ht).trans (by linarith))
    ((eventually_le_atBot (-T)).mono fun t ht => (hz₀T t ht).trans (by linarith))
  obtain ⟨hz₀x, hz₀x'⟩ := tendsto_of_isBigO_exp hδ hz₀c.1 hz₀c.2
  obtain ⟨K, hKU, hK, hz₀K⟩ := exists_isCompact_subset_of_tendsto z₀.continuous hz₀x hz₀x' hz₀U
    hx hx'
  -- solutions near it converge
  have hlim : ∀ᶠ z : ℝ →ᵇ H in 𝓝 z₀, IsSolution b lam (fun t => -turnTerm J N (e t) (z t)) z →
      (∀ t, z t ∈ U) ∧ ((fun t => z t - x') =O[atTop] fun t => Real.exp (-δ * t)) ∧
        (fun t => z t - x) =O[atBot] fun t => Real.exp (δ * t) := by
    filter_upwards [eventually_superpose_apply hU hN hK hKU hz₀K, Metric.ball_mem_nhds z₀ hρ]
      with z hzU hz hzs
    have h1 (t : ℝ) : ‖z t - z₀ t‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist t).trans hz.le
    have h2 (t : ℝ) (p : H) (hp : ‖z₀ t - p‖ ≤ ρ) : ‖z t - p‖ ≤ r₂ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (z t) (z₀ t) p, h1 t]
    exact ⟨fun t => (hzU t).1, hconv z.continuous (fun t => (hzU t).1) hzs
      ((eventually_ge_atTop T).mono fun t ht => h2 t x' (hz₀T' t ht))
      ((eventually_le_atBot (-T)).mono fun t ht => h2 t x (hz₀T t ht))⟩
  have heT' : Tendsto e atTop (𝓝 (J x')) := tendsto_brake_atTop
  have heT : Tendsto e atBot (𝓝 (-J x)) := tendsto_brake_atBot
  -- the linearised equation
  obtain ⟨hBc, hB₀, hB₁⟩ := tendsto_turnDeriv_brake (J := J) hU hN T z₀.continuous hz₀U hx hx' hz₀x
    hz₀x'
  obtain ⟨KB, -, hKB, hBK⟩ := exists_isCompact_subset_of_tendsto (U := univ) hBc hB₀ hB₁
    (fun _ => mem_univ _) (mem_univ _) (mem_univ _)
  obtain ⟨CB, hCB⟩ := hKB.isBounded.exists_norm_le
  obtain ⟨γ, hγ, T', h₁, h₀⟩ : ∃ γ > 0, ∃ T', (∀ t, T' ≤ t → γ ≤ ⟪e t, J (z₀ t)⟫) ∧
      ∀ t ≤ -T', ⟪e t, J (z₀ t)⟫ ≤ -γ := by
    have h1 := real_inner_self_pos.2 h.2.1
    have h2 := real_inner_self_pos.2 h'.2.1
    have h3 : Tendsto (fun t => ⟪e t, J (z₀ t)⟫) atTop (𝓝 ⟪J x', J x'⟫) :=
      heT'.inner ((J.continuous.tendsto x').comp hz₀x')
    have h4 : Tendsto (fun t => ⟪e t, J (z₀ t)⟫) atBot (𝓝 ⟪-J x, J x⟫) :=
      heT.inner ((J.continuous.tendsto x).comp hz₀x)
    rw [inner_neg_left] at h4
    obtain ⟨a, ha⟩ := eventually_atTop.1 (h3.eventually_const_le (half_lt_self h2))
    obtain ⟨a', ha'⟩ := eventually_atBot.1 (h4.eventually_le_const (neg_lt_neg (half_lt_self h1)))
    refine ⟨min (⟪J x, J x⟫ / 2) (⟪J x', J x'⟫ / 2), by positivity, max a (-a'),
      fun t ht => (min_le_right _ _).trans (ha t ((le_max_left _ _).trans ht)),
      fun t ht => (ha' t ?_).trans (neg_le_neg (min_le_left _ _))⟩
    linarith [le_max_right a (-a')]
  set f : H × H → H := fun p => turnTerm J N p.1 p.2
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ U) := by
    refine (hN.comp contDiffOn_snd fun p hp => hp.2).add (ContDiff.contDiffOn ?_)
    exact (contDiff_fst.inner ℝ contDiff_snd).smul (J.contDiff.comp contDiff_snd)
  have hfd {e₀ z : H} (u : H) (hz : z ∈ U) : turnDeriv J N e₀ z u = fderiv ℝ f (e₀, z) (0, u) := by
    rw [fderiv_pair (f := turnTerm J N) ((hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds
      ⟨mem_univ _, hz⟩)).differentiableAt (by simp)), map_zero, zero_add,
      (hasFDerivAt_turnTerm e₀ (hNd.differentiableAt (hU.mem_nhds hz))).fderiv]
  have hlimK : ∀ᶠ z : ℝ →ᵇ H in 𝓝 z₀, IsSolution b lam (fun t => -f (e t, z t)) z →
      ∃ K ⊆ univ ×ˢ U, IsCompact K ∧ ∀ t, (e t, z t) ∈ K := hlim.mono fun z hz hzs => by
    obtain ⟨hzU, h1, h2⟩ := hz hzs
    obtain ⟨h3, h4⟩ := tendsto_of_isBigO_exp hδ h1 h2
    exact exists_isCompact_subset_of_tendsto (by fun_prop) (heT.prodMk_nhds h3)
      (heT'.prodMk_nhds h4) (fun t => ⟨mem_univ _, hzU t⟩) ⟨mem_univ _, hx⟩ ⟨mem_univ _, hx'⟩
  obtain ⟨K₀, hK₀U, hK₀, hz₀K₀⟩ := hlimK.self_of_nhds hz₀s
  obtain ⟨k, Z, P, hZ₀, hP, hZP, hZs⟩ := exists_family hfin (isOpen_univ.prod hU) hf
    (isBddSmooth_brake J x x' T) (z₀ := z₀) hz₀s hz₀x hz₀x' hK₀ hK₀U hz₀K₀
    (B := .ofNormedAddCommGroup _ hBc CB fun t => hCB _ (hBK t)) (fun t u => hfd u (hz₀U t)) hB₀ hB₁
    (h.not_isEigenvalueAt_turnDeriv_neg hJ hxJ) (by
      rw [hJ.turnDeriv_self]
      exact h'.2.2)
    (exists_isSolution_turnDeriv hJ hfin hU hNd hNJ hy.isSolution hyU hz₀ hz₀d hγ h₁ h₀ hs)
  have hZ : Tendsto Z (𝓝 0) (𝓝 z₀) := hZ₀ ▸ hZs.self_of_nhds.2.1.continuousAt
  refine ⟨T, hT, δ, hδ, k, Z, ?_, (continuousAt_fst.eventually hZs).mono fun p hp => hp.2.2.1 p.2,
    ?_, fun S hS => ?_⟩
  · have h1 := ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).continuous.tendsto z₀).comp hZ
    rwa [BoundedContinuousFunction.evalCLM_apply, hz₀, hφ₀, rotate_zero] at h1
  · filter_upwards [hZs, hZ.eventually hlim] with s ⟨hs1, hs2, _, hs3, _⟩ hs4
    obtain ⟨hsU, hs5, hs6⟩ := hs4 hs1
    refine ⟨hs2, hsU, hs1, hs5, hs6, fun w => ?_⟩
    convert hs3 w using 2 with t
    rw [← hfd _ (hsU t)]
  -- every flow line near the given one is in the family, turned
  obtain ⟨η₁, hη₁, h1⟩ := Metric.eventually_nhds_iff.1 ((hP.eventually hS).and hZP)
  have h2 : ∀ᶠ d : ℝ in 𝓝 0, C * (M * d) < 1 ∧ d < min ρ 1 ∧
      ‖J‖ * (‖y‖ + 1) * (C * (M * d)) + d < η₁ := by
    have h2 := (by fun_prop : Continuous fun d => C * (M * d)).tendsto' 0 0 (by simp)
    have h3 := (by fun_prop : Continuous fun d =>
      ‖J‖ * (‖y‖ + 1) * (C * (M * d)) + d).tendsto' 0 0 (by simp)
    exact (h2.eventually_lt_const one_pos).and
      ((eventually_lt_nhds (by positivity)).and (h3.eventually_lt_const hη₁))
  have h3 : Tendsto (fun y₁ => dist y₁ y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  filter_upwards [h3.eventually h2] with y₁ ⟨hd1, hdρ, hdη⟩ hy₁ hy₁U
  set d := dist y₁ y
  have hd (t : ℝ) : ‖y₁ t - y t‖ ≤ d := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist t
  have hd0 : 0 ≤ d := dist_nonneg
  obtain ⟨hdρ, hd1'⟩ := lt_min_iff.1 hdρ
  obtain ⟨v, hv⟩ := hJ.exists_rotatePath hφ₀c y₁
  have hvz (t : ℝ) : ‖v t - z₀ t‖ ≤ d := by
    rw [hv, hz₀, ← map_sub, hJ.norm_rotate]
    exact hd t
  have hvp (t : ℝ) (p : H) (hp : ‖z₀ t - p‖ ≤ ρ) : ‖v t - p‖ ≤ r₁ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (v t) (z₀ t) p, hvz t]
  obtain ⟨φ, hφ, hφC, hφd⟩ := hangle (T := T) (ε := M * d) (v := v) (q := fun t => ⟪e t, z₀ t⟫)
    hT.le (by positivity) hd1 (by fun_prop) (fun t ht => hvp t x' (hz₀T' t ht))
    (fun t ht => hvp t x (hz₀T t ht)) fun t => by
      rw [← inner_sub_right, mul_right_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_brake_le hT.le t) (hvz t)
        (norm_nonneg _) (mul_nonneg hM (Real.smoothTransition.nonneg _)))
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt
  obtain ⟨z, hz⟩ : ∃ z : ℝ →ᵇ H, ∀ t, z t = rotate J ((φ + φ₀) t) (y₁ t) :=
    hJ.exists_rotatePath (hφc.add hφ₀c) y₁
  have hzv (t : ℝ) : z t = rotate J (φ t) (v t) := by
    rw [hz, hv, hJ.rotate_rotate]
    rfl
  have hθ (t : ℝ) : HasDerivAt (φ + φ₀) (-⟪e t, z t⟫) t :=
    ((hφd t).add (hz₀d t)).congr_deriv (by rw [hzv]; ring)
  have hzs : IsSolution b lam (fun t => -turnTerm J N (e t) (z t)) z := by
    have h4 := hJ.isSolution_turn hfin hNJ (e := e) hy₁ hy₁U (θ := φ + φ₀)
      (by simpa only [← hz] using hθ)
    simpa only [← hz] using h4
  have hzz : dist z z₀ < η₁ := by
    refine ((BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_).trans_lt hdη
    have h4 : ‖v t‖ ≤ ‖y‖ + 1 := by
      rw [hv, hJ.norm_rotate]
      linarith [norm_le_norm_add_norm_sub' (y₁ t) (y t), hd t, y.norm_coe_le_norm t]
    have h5 : ‖J‖ * ‖v t‖ * |φ t| ≤ ‖J‖ * (‖y‖ + 1) * (C * (M * d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h4 (norm_nonneg J)) (hφC t) (abs_nonneg _)
        (by positivity)
    rw [dist_eq_norm, hzv]
    linarith [norm_sub_le_norm_sub_add_norm_sub (rotate J (φ t) (v t)) (v t) (z₀ t), hvz t,
      hJ.norm_rotate_sub_le (φ t) (v t)]
  obtain ⟨hPS, hZz⟩ := h1 hzz
  rw [← hZz hzs] at hz hθ
  exact ⟨P z, hPS, φ + φ₀, by simp [hφ, hφ₀], hz, hθ⟩

end SemilinearFlow
