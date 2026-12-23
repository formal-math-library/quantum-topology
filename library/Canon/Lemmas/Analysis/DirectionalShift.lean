/-
Moving points along a fixed vector.
-/
import Canon.Lemmas.Analysis.MonotoneRoot
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving points along a fixed vector

A function `c` on a normed space and a vector `e` give the map `q ↦ q + c q • e`, which moves every
point along the vector.  With maps of this kind the zeros of a function are straightened near a
compact set.

## Main results

* `DirectionalShift.isLocalDiffeomorphAt_add_smul`: where the map is a local diffeomorphism.
* `DirectionalShift.eventually_le_add_smul`: a function does not decrease when points move along the
  vector for a short time, with the derivative of the function along the vector as velocity.
* `DirectionalShift.exists_root`: the zeros of a function of a parameter and a real number near a
  compact set of parameters are the graph of a smooth function.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace DirectionalShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Points are moved along a vector by a smooth function: the map is a local diffeomorphism where
the derivative of the function along the vector is not `-1`. -/
theorem isLocalDiffeomorphAt_add_smul [CompleteSpace E] {e : E} {c : E → ℝ} {p : E}
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q) (hd : 1 + fderiv ℝ c p e ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun q => q + c q • e) p := by
  have h1 : HasFDerivAt c (fderiv ℝ c p) p :=
    (hc.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (hc.mono fun q hq => contDiffAt_id.add (hq.smul contDiffAt_const))
    ((hasFDerivAt_id p).add (h1.smul_const e)) ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
      fun w => ⟨w - (fderiv ℝ c p w / (1 + fderiv ℝ c p e)) • e, ?_⟩⟩
  · change v + fderiv ℝ c p v • e = 0 at hv
    have h2 : fderiv ℝ c p v * (1 + fderiv ℝ c p e) = 0 := by
      have := congrArg (fderiv ℝ c p) hv
      rw [map_add, map_smul, smul_eq_mul, map_zero] at this
      linear_combination this
    rwa [(mul_eq_zero.1 h2).resolve_right hd, zero_smul, add_zero] at hv
  · change w - _ + fderiv ℝ c p (w - _) • e = w
    have h2 : fderiv ℝ c p w - fderiv ℝ c p w / (1 + fderiv ℝ c p e) * fderiv ℝ c p e =
        fderiv ℝ c p w / (1 + fderiv ℝ c p e) := by
      field_simp
      ring
    rw [map_sub, map_smul, smul_eq_mul, h2, sub_add_cancel]

/-- A function does not decrease when a point moves along a vector for a short time, with the
derivative of the function along the vector as velocity. -/
theorem eventually_le_add_smul {v : E → ℝ} {q₀ : E} (hv : ContDiffAt ℝ 2 v q₀) (e : E) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), q₀),
      0 ≤ p.1 → v p.2 ≤ v (p.2 + (p.1 * fderiv ℝ v p.2 e) • e) := by
  let D : E → ℝ := fun q => fderiv ℝ v q e
  have hD : ContDiffAt ℝ 1 D q₀ := (hv.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨K, U, hU, hK⟩ := hD.exists_lipschitzOnWith
  have h1 : ContinuousAt (fun p : ℝ × E => p.2 + (p.1 * D p.2) • e) (0, q₀) :=
    continuousAt_snd.add ((continuousAt_fst.mul
      (ContinuousAt.comp (g := D) (f := Prod.snd) hD.continuousAt continuousAt_snd)).smul
        continuousAt_const)
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), p.2 + (p.1 * D p.2) • e ∈ U ∧
      DifferentiableAt ℝ v (p.2 + (p.1 * D p.2) • e) ∧ p.1 * (K * ‖e‖) < 1 := by
    have h3 : ∀ᶠ q in 𝓝 q₀, q ∈ U ∧ DifferentiableAt ℝ v q :=
      (eventually_mem_set.2 hU).and
        ((hv.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp))
    have h4 := h1.eventually (p := fun q => q ∈ U ∧ DifferentiableAt ℝ v q) (by simpa using h3)
    have h5 : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), p.1 * (K * ‖e‖) < 1 :=
      (continuousAt_fst.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
    filter_upwards [h4, h5] with p hp hp'
    exact ⟨hp.1, hp.2, hp'⟩
  obtain ⟨ε, hε, hbox⟩ := Metric.eventually_nhds_iff_ball.1 h2
  filter_upwards [Metric.ball_mem_nhds _ hε] with ⟨s, q⟩ hsq hs
  have hmem : ∀ r ∈ Icc 0 s, (r, q) ∈ Metric.ball ((0 : ℝ), q₀) ε := fun r hr => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs] at hsq ⊢
    exact ⟨(abs_le_abs_of_nonneg hr.1 hr.2).trans_lt hsq.1, hsq.2⟩
  have hder : ∀ r ∈ Icc 0 s, HasDerivAt (fun r => v (q + (r * D q) • e))
      (D (q + (r * D q) • e) * D q) r := fun r hr => by
    have h3 : HasDerivAt (fun r : ℝ => q + (r * D q) • e) ((1 * D q) • e) r :=
      (((hasDerivAt_id r).mul_const (D q)).smul_const e).const_add q
    refine ((hbox _ (hmem r hr)).2.1.hasFDerivAt.comp_hasDerivAt r h3).congr_deriv ?_
    rw [one_mul, map_smul, smul_eq_mul, mul_comm]
  have hmono : MonotoneOn (fun r => v (q + (r * D q) • e)) (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr => ?_
    have hr' := interior_subset hr
    rw [(hder r hr').deriv]
    have h0 := (hbox _ (hmem 0 ⟨le_rfl, hs⟩)).1
    rw [zero_mul, zero_smul, add_zero] at h0
    have h3 := hK.dist_le_mul _ (hbox _ (hmem r hr')).1 _ h0
    rw [Real.dist_eq, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hr'.1] at h3
    have h4 := (hbox _ (hmem r hr')).2.2
    have h5 : |(D (q + (r * D q) • e) - D q) * D q| ≤ D q ^ 2 := by
      rw [abs_mul]
      calc _ ≤ K * (r * |D q| * ‖e‖) * |D q| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ = r * (K * ‖e‖) * D q ^ 2 := by rw [← sq_abs (D q)]; ring
        _ ≤ 1 * D q ^ 2 := mul_le_mul_of_nonneg_right h4.le (sq_nonneg _)
        _ = D q ^ 2 := one_mul _
    linarith [(abs_le.1 h5).1, sub_mul (D (q + (r * D q) • e)) (D q) (D q), sq (D q)]
  simpa using hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs

/-- **The zeros near a compact set.**  Let `G` be a smooth function of a parameter and a real number
that vanishes on `K × {0}`, for a compact set `K`, with a positive derivative in the real number.
Near `K × {0}` its zeros are the graph of a smooth function `h`, and the sign of `G` is that of the
height over the graph. -/
theorem exists_root [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) {G : E × ℝ → ℝ}
    {O : Set (E × ℝ)} (hO : IsOpen O) (hKO : ∀ k ∈ K, (k, 0) ∈ O) (hG : ContDiffOn ℝ ∞ G O)
    (h0 : ∀ k ∈ K, G (k, 0) = 0) (hd : ∀ k ∈ K, 0 < fderiv ℝ G (k, 0) (0, 1)) :
    ∃ h : E → ℝ, (∀ k ∈ K, h k = 0) ∧ (∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ h x) ∧
      ∀ k ∈ K, ∀ᶠ p in 𝓝 (k, (0 : ℝ)),
        SignType.sign (G (p.1, p.2 + h p.1)) = SignType.sign p.2 := by
  have hGat : ∀ p ∈ O, ContDiffAt ℝ ∞ G p := fun p hp => hG.contDiffAt (hO.mem_nhds hp)
  have hopen : IsOpen (O ∩ {p | 0 < fderiv ℝ G p (0, 1)}) :=
    ((hG.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨U, V, hU, hV, hKU, h0V, hUV⟩ := generalized_tube_lemma hK (isCompact_singleton (x := 0))
    hopen (by rintro ⟨k, y⟩ ⟨hk, rfl⟩; exact ⟨hKO k hk, hd k hk⟩)
  obtain ⟨η, hη, hηV⟩ : ∃ η > 0, Icc (-η) η ⊆ V := by
    obtain ⟨η, hη, h⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    refine ⟨η / 2, half_pos hη, fun y hy => h ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.2 hy).trans_lt (half_lt_self hη)
  have hmem : ∀ x ∈ U, ∀ y ∈ Icc (-η) η, (x, y) ∈ O ∧ 0 < fderiv ℝ G (x, y) (0, 1) :=
    fun x hx y hy => hUV ⟨hx, hηV hy⟩
  have hmono : ∀ x ∈ U, StrictMonoOn (fun y => G (x, y)) (Icc (-η) η) := fun x hx => by
    have h1 : ∀ y ∈ Icc (-η) η,
        HasDerivAt (fun y => G (x, y)) (fderiv ℝ G (x, y) (0, 1)) y := fun y hy =>
      ((hGat _ (hmem x hx y hy).1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy => (h1 y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    rw [(h1 y hy').deriv]
    exact (hmem x hx y hy').2
  have hηm : -η ∈ Icc (-η) η := ⟨le_rfl, by linarith⟩
  have hηp : η ∈ Icc (-η) η := ⟨by linarith, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  have hcont : ∀ y ∈ Icc (-η) η, ContinuousOn (fun x => G (x, y)) U := fun y hy x hx =>
    (ContinuousAt.comp (f := fun x => (x, y)) (hGat _ (hmem x hx y hy).1).continuousAt
      (by fun_prop)).continuousWithinAt
  let P : Set E := (U ∩ {x | G (x, -η) < 0}) ∩ (U ∩ {x | 0 < G (x, η)})
  have hP : IsOpen P := ((hcont _ hηm).isOpen_inter_preimage hU isOpen_Iio).inter
    ((hcont _ hηp).isOpen_inter_preimage hU isOpen_Ioi)
  have hKP : K ⊆ P := fun k hk => by
    have h1 := hmono k (hKU hk) hηm h0m (by linarith)
    have h2 := hmono k (hKU hk) h0m hηp hη
    simp only [h0 k hk] at h1 h2
    exact ⟨⟨hKU hk, h1⟩, hKU hk, h2⟩
  obtain ⟨h, hh, hroot⟩ := MonotoneRoot.exists_continuousOn_root (P := P) (a := -η) (b := η)
    (by linarith) (f := fun x y => G (x, y))
    (fun q hq => (hGat _ (hmem q.1 hq.1.1.1 q.2 hq.2).1).continuousAt.continuousWithinAt)
    (fun x hx => hmono x hx.1.1) (fun x hx => hx.1.2) fun x hx => hx.2.2
  have hh0 : ∀ k ∈ K, h k = 0 := fun k hk =>
    (((hroot k (hKP hk)).2 0 h0m).1 (h0 k hk)).symm
  refine ⟨h, hh0, mem_of_superset (hP.mem_nhdsSet.2 hKP) fun x hx => ?_, fun k hk => ?_⟩
  · have h1 := hmem x hx.1.1 _ (Ioo_subset_Icc_self (hroot x hx).1)
    refine MonotoneRoot.contDiffAt_of_root (hGat _ h1.1) h1.2.ne'
      (hh.continuousAt (hP.mem_nhds hx)) ?_
    filter_upwards [hP.mem_nhds hx] with y hy
    exact ((hroot y hy).2 _ (Ioo_subset_Icc_self (hroot y hy).1)).2 rfl
  · have hc : ContinuousAt (fun p : E × ℝ => p.2 + h p.1) (k, 0) :=
      continuousAt_snd.add (ContinuousAt.comp (g := h) (f := Prod.fst) (x := (k, (0 : ℝ)))
        (hh.continuousAt (hP.mem_nhds (hKP hk))) continuousAt_fst)
    have h1 : ∀ᶠ p in 𝓝 (k, (0 : ℝ)), p.2 + h p.1 ∈ Ioo (-η) η :=
      hc.preimage_mem_nhds (Ioo_mem_nhds (by simp [hh0 k hk, hη]) (by simp [hh0 k hk, hη]))
    filter_upwards [h1, continuousAt_fst.preimage_mem_nhds (hP.mem_nhds (hKP hk))] with p hp hpP
    have h2 := Ioo_subset_Icc_self (hroot p.1 hpP).1
    have h3 : G (p.1, h p.1) = 0 := ((hroot p.1 hpP).2 _ h2).2 rfl
    have h4 := hmono p.1 hpP.1.1
    rcases lt_trichotomy p.2 0 with hs | hs | hs
    · rw [sign_neg hs, sign_neg]
      exact (h4 (Ioo_subset_Icc_self hp) h2 (by linarith)).trans_eq h3
    · rw [hs, zero_add, h3]
    · rw [sign_pos hs, sign_pos]
      exact h3.symm.trans_lt (h4 h2 (Ioo_subset_Icc_self hp) (by linarith))

end DirectionalShift
