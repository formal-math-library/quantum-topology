/-
A family of embedded solid tori between the ends of a deformation of a conormal.
-/
import Canon.Lemmas.BareCurves.Path.BlendedTorus

/-!
# A family of embedded solid tori

The members of a deformation of the shifted conormal of a knot are joined to the last one by
embedded solid tori that move at bounded speed, at the scale of the distance.  The deformation may
move faster far out.

## Main result

* `BareCurves.exists_torusFamily`
-/

open ConifoldTransition Filter Function Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {β : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- A map of the solid torus is an immersion if it is one in polar coordinates at some scale. -/
theorem injective_fderiv_of_scaled
    {K : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {s : ℝ} {x : ℝ × ℝ × ℝ}
    (hK : DifferentiableAt ℝ K (polarPoint ((0, 0, s) + x)))
    (h : Injective (fderiv ℝ (fun x => liouvilleFlow (-s) (K (polarPoint ((0, 0, s) + x)))) x)) :
    Injective (fderiv ℝ K (polarPoint ((0, 0, s) + x))) := by
  set D := fderiv ℝ polarPoint ((0, 0, s) + x)
  have h1 : HasFDerivAt (fun x => K (polarPoint ((0, 0, s) + x)))
      ((fderiv ℝ K (polarPoint ((0, 0, s) + x))).comp D) x := by
    have h2 := hK.hasFDerivAt.comp ((0, 0, s) + x)
      (contDiff_polarPoint.differentiable (by simp) ((0, 0, s) + x)).hasFDerivAt
    exact (hasFDerivAt_comp_add_left _).2 h2
  have h2 : HasFDerivAt (fun x => liouvilleFlow (-s) (K (polarPoint ((0, 0, s) + x)))) _ x :=
    h1.fst.prodMk (h1.snd.const_smul (Real.exp (-s)))
  have h3 : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 (injective_fderiv_polarPoint _)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, rfl⟩ := h3 v
  rw [h2.fderiv] at h
  have h4 : u = 0 := h (by
    rw [map_zero]
    change ((fderiv ℝ K _ (D u)).1, Real.exp (-s) • (fderiv ℝ K _ (D u)).2) = 0
    rw [hv, Prod.snd_zero, smul_zero]
    rfl)
  rw [h4, map_zero]

/-- The derivative of a periodic map is periodic. -/
theorem fderiv_eq_of_periodic {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : V → W} {c : V} (hK : ∀ x, K (x + c) = K x)
    (x : V) : fderiv ℝ K (x + c) = fderiv ℝ K x := by
  rw [← fderiv_comp_add_right, show (fun x => K (x + c)) = K from funext hK]

/-- **The blended tori far out**: they are embedded, and the length of the covectors is comparable
to the distance from the core. -/
theorem exists_forall_far (h : IsTorusDeformation β γ δ C F) : ∃ s₁, 0 ≤ s₁ ∧
    ∀ r, 0 ≤ r → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      (∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ → (blendedTorus F r a b x).1 ≠ 0 ∧
        ‖x.2‖ ≤ 2 * ‖(cotangentRetraction (blendedTorus F r a b x)).2‖ ∧
        ‖(cotangentRetraction (blendedTorus F r a b x)).2‖ ≤ 2 * ‖x.2‖) ∧
      (∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ →
        Injective (fderiv ℝ (fun x => cotangentRetraction (blendedTorus F r a b x)) x)) ∧
      ∀ x y : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ → Real.exp s₁ ≤ ‖y.2‖ →
        cotangentRetraction (blendedTorus F r a b x) =
          cotangentRetraction (blendedTorus F r a b y) →
        x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * Real.pi) := by
  obtain ⟨s₁, hs₁, H⟩ := exists_forall_scaled h
  refine ⟨s₁, hs₁, fun r hr a ha b hb => ?_⟩
  have hpos : ∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ → x.2 ≠ 0 ∧ s₁ ≤ Real.log ‖x.2‖ :=
    fun x hx => ⟨norm_pos_iff.1 ((Real.exp_pos _).trans_le hx),
      (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx)).2 hx⟩
  have hper : ∀ (x : ℝ × ℂ) (s : ℝ) (k j : ℤ), x.2 ≠ 0 → blendedTorus F r a b (polarPoint
      ((0, 0, s) + (x.1 + k * (2 * Real.pi), x.2.arg + j * (2 * Real.pi), Real.log ‖x.2‖ - s))) =
      blendedTorus F r a b x := fun x s k j hx => by
    rw [polarPoint_add_eq x hx, blendedTorus_add_period h ha hb]
  have hball : ∀ θ φ σ : ℝ, |θ| ≤ 2 * Real.pi → |φ| ≤ 2 * Real.pi → |σ| ≤ 10 →
      (θ, φ, σ) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10 := fun θ φ σ h1 h2 h3 => by
    have h4 := Real.pi_le_four
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
    exact ⟨h1.trans (by linarith), h2.trans (by linarith), h3⟩
  have hbase : ∀ x : ℝ × ℂ, ∃ k : ℤ, (x.1 + k * (2 * Real.pi), x.2.arg + (0 : ℤ) * (2 * Real.pi),
      Real.log ‖x.2‖ - Real.log ‖x.2‖) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10 ∧
      |x.1 + k * (2 * Real.pi)| ≤ Real.pi := fun x => by
    obtain ⟨k, hk⟩ := exists_abs_add_sub_le x.1 0
    rw [sub_zero] at hk
    refine ⟨k, hball _ _ _ (by linarith [Real.pi_pos]) ?_ (by simp), hk⟩
    rw [Int.cast_zero, zero_mul, add_zero]
    linarith [Complex.abs_arg_le_pi x.2, Real.pi_pos]
  have hnorm : ∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ → (blendedTorus F r a b x).1 ≠ 0 ∧
      3 / 4 * ‖x.2‖ ≤ ‖(cotangentRetraction (blendedTorus F r a b x)).2‖ ∧
      ‖(cotangentRetraction (blendedTorus F r a b x)).2‖ ≤ 5 / 4 * ‖x.2‖ := fun x hx => by
    obtain ⟨hx0, hxs⟩ := hpos x hx
    obtain ⟨k, hk, -⟩ := hbase x
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := H r a ha b hb _ hxs _ hk
    rw [hper x _ k 0 hx0] at h1 h2 h3
    simp only [sub_self, Real.exp_zero, liouvilleFlow, norm_smul, Real.norm_eq_abs,
      Real.exp_neg, Real.exp_log (norm_pos_iff.2 hx0), abs_inv, abs_norm] at h2 h3
    have h4 := norm_pos_iff.2 hx0
    rw [inv_mul_eq_div, le_div_iff₀ h4] at h2
    rw [inv_mul_eq_div, div_le_iff₀ h4] at h3
    exact ⟨h1, by linarith, by linarith⟩
  refine ⟨fun x hx => ⟨(hnorm x hx).1, ?_, ?_⟩, fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · linarith [(hnorm x hx).2.1, norm_nonneg x.2]
  · linarith [(hnorm x hx).2.2, norm_nonneg x.2]
  · obtain ⟨hx0, hxs⟩ := hpos x hx
    obtain ⟨k, hk, -⟩ := hbase x
    obtain ⟨h1, -, h2, -⟩ := H r a ha b hb _ hxs _ hk
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℂ => ((a, b, x) : ℝ × ℝ × ℝ × ℂ) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    have h3' := (contDiff_blendedTorus h.contDiff hr).comp h3
    have h4 := injective_fderiv_of_scaled (K := fun x => cotangentRetraction
      (blendedTorus F r a b x)) (((contDiffAt_cotangentRetraction h1).differentiableAt
        (by simp)).comp _ (h3'.differentiable (by simp) _)) h2
    rw [polarPoint_add_eq x hx0] at h4
    have h5 := fderiv_eq_of_periodic (K := fun x => cotangentRetraction (blendedTorus F r a b x))
      (c := (k * (2 * Real.pi), 0)) (fun x => by
        rw [Prod.add_def, add_zero, blendedTorus_add_period h ha hb]) x
    rw [← h5, Prod.add_def, add_zero]
    exact h4
  · obtain ⟨hx0, hxs⟩ := hpos x hx
    obtain ⟨hy0, -⟩ := hpos y hy
    obtain ⟨k, hkB, hk⟩ := hbase x
    obtain ⟨k', hk'⟩ := exists_abs_add_sub_le y.1 (x.1 + k * (2 * Real.pi))
    obtain ⟨j, hj⟩ := exists_abs_add_sub_le y.2.arg x.2.arg
    have hxp := norm_pos_iff.2 hx0
    have hyp := norm_pos_iff.2 hy0
    have hlog : |Real.log ‖y.2‖ - Real.log ‖x.2‖| ≤ 10 := by
      obtain ⟨-, h1, h2⟩ := hnorm x hx
      obtain ⟨-, h3, h4⟩ := hnorm y hy
      rw [hxy] at h1 h2
      have h5 := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
      have h6 := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
      rw [Real.log_div hyp.ne' hxp.ne'] at h5
      rw [Real.log_div hxp.ne' hyp.ne'] at h6
      have h7 : ‖y.2‖ / ‖x.2‖ ≤ 2 := (div_le_iff₀ hxp).2 (by linarith)
      have h8 : ‖x.2‖ / ‖y.2‖ ≤ 2 := (div_le_iff₀ hyp).2 (by linarith)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h1 := (H r a ha b hb _ hxs _ hkB).2.2.2 (y.1 + k' * (2 * Real.pi),
      y.2.arg + j * (2 * Real.pi), Real.log ‖y.2‖ - Real.log ‖x.2‖) (hball _ _ _
      (by linarith [abs_sub_abs_le_abs_sub (y.1 + k' * (2 * Real.pi)) (x.1 + k * (2 * Real.pi))])
      (by linarith [abs_sub_abs_le_abs_sub (y.2.arg + j * (2 * Real.pi)) x.2.arg,
        Complex.abs_arg_le_pi x.2]) hlog) (by rwa [abs_sub_comm]) (by
          rw [abs_sub_comm]
          simpa using hj) (by rw [hper x _ k 0 hx0, hper y _ k' j hy0, hxy])
    have h4 := congrArg (fun z => polarPoint ((0, 0, Real.log ‖x.2‖) + z)) h1
    simp only [polarPoint_add_eq x hx0, polarPoint_add_eq y hy0, Prod.mk.injEq] at h4
    refine ⟨h4.2, k' - k, ?_⟩
    push_cast
    linarith [h4.1]

/-- Far out all tori are close to the same unit covector, at the scale of the distance. -/
theorem exists_forall_near_unit (h : IsTorusDeformation β γ δ C F) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁, 0 ≤ s₁ ∧ ∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ → ∃ a ∈ cotangentSphere, ‖a.2‖ = 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ‖liouvilleFlow (-Real.log ‖x.2‖) (F u x) - a‖ ≤ ε := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  obtain ⟨s₀, hs₀, hrem⟩ := exists_forall_blendedRemainder_le h hF.contDiff_tangent c hε
  refine ⟨s₀, hs₀, fun x hx => ?_⟩
  have hx0 : x.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hx)
  obtain ⟨k, hk⟩ := exists_abs_add_sub_le x.1 0
  rw [sub_zero] at hk
  obtain ⟨h1, h2⟩ := hF.unitConormalTorus_mem (x.1 + k * (2 * Real.pi), x.2.arg)
  refine ⟨_, h1, h2, fun u hu => ?_⟩
  have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h3 := liouvilleFlow_blendedTorus h0 0 1 (1 - u)
    (x.1 + k * (2 * Real.pi), x.2.arg, Real.log ‖x.2‖)
  have h4 : polarPoint (x.1 + k * (2 * Real.pi), x.2.arg, Real.log ‖x.2‖) =
      (x.1 + k * (2 * Real.pi), x.2) := by
    have h5 := polarPoint_add_eq x hx0 0 k 0
    simpa using h5
  have h5 : blendedTorus F 0 1 (1 - u) x = F u x := by
    simp only [blendedTorus, one_mul, sub_sub_cancel, sub_self, zero_smul, one_smul, zero_add]
    module
  rw [h4, blendedTorus_add_period h (by simp) hu', h5] at h3
  rw [h3, add_sub_cancel_left]
  exact (hrem 0 1 (by simp) (1 - u) hu' _ (hk.trans (by linarith [Real.pi_le_four]))
    ((Real.le_log_iff_exp_le (norm_pos_iff.2 hx0)).2 hx)).2.1

/-- **Far out the tori move at a speed comparable to the distance.** -/
theorem exists_forall_deriv_le_far (h : IsTorusDeformation β γ δ C F) : ∃ s₁, 0 ≤ s₁ ∧
    ∃ B, ∀ r, ∀ b ∈ Icc (0 : ℝ) 1, ∀ s, ∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ →
      Real.exp (r + 1) ≤ ‖x.2‖ → ‖deriv (fun s => (cotangentRetraction
        (blendedTorus F r (Real.smoothTransition s) b x)).2) s‖ ≤ B * ‖x.2‖ := by
  obtain ⟨ε, hε, M, hM0, hM⟩ := exists_bound_cotangentRetraction
  obtain ⟨s₁, hs₁, H⟩ := exists_forall_near_unit h hε
  obtain ⟨K, hK, hK'⟩ := Gauge.Uhlenbeck.exists_smoothTransition_deriv_le
  refine ⟨s₁, hs₁, M * (K * (2 * ε)), fun r b hb s x hx hxr => ?_⟩
  have hx0 : 0 < ‖x.2‖ := (Real.exp_pos _).trans_le hx
  obtain ⟨a, ha, ha', hu⟩ := H x hx
  set S := Real.log ‖x.2‖ with hS
  set z₁ := liouvilleFlow (-S) (F 1 x)
  set z₂ := liouvilleFlow (-S) (F (1 - b) x)
  have h1 := hu 1 (by simp)
  have h2 := hu (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hχ : Real.smoothTransition (S - r) = 1 := Real.smoothTransition.one_of_one_le
    (by linarith [(Real.le_log_iff_exp_le hx0).2 hxr])
  let z (s : ℝ) := z₁ + Real.smoothTransition s • (z₂ - z₁)
  have hz : ∀ s, cotangentRetraction (blendedTorus F r (Real.smoothTransition s) b x) =
      liouvilleFlow S (cotangentRetraction (z s)) := fun s => by
    rw [← cotangentRetraction_liouvilleFlow]
    congr 1
    simp only [blendedTorus, ← hS, hχ]
    refine Prod.ext ?_ ?_
    · simp only [liouvilleFlow, z, z₁, z₂, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module
    · simp only [liouvilleFlow, z, z₁, z₂, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Real.exp_neg]
      have h3 := Real.exp_ne_zero S
      match_scalars <;> field_simp <;> ring
  have hza : ‖z s - a‖ ≤ ε := mem_closedBall_iff_norm.1 ((convex_closedBall a ε).add_smul_sub_mem
    (mem_closedBall_iff_norm.2 h1) (mem_closedBall_iff_norm.2 h2)
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩)
  obtain ⟨h3, h4, -⟩ := hM a ha ha' (z s) hza
  have h5 : HasDerivAt z (deriv Real.smoothTransition s • (z₂ - z₁)) s :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      s).hasDerivAt.smul_const _).const_add _
  have h6 : HasDerivAt (fun s => (cotangentRetraction (blendedTorus F r
      (Real.smoothTransition s) b x)).2) (Real.exp S • (fderiv ℝ cotangentRetraction (z s)
        (deriv Real.smoothTransition s • (z₂ - z₁))).2) s := by
    have h7 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt s
        (((contDiffAt_cotangentRetraction h3).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt s h5)
    exact (h7.const_smul (Real.exp S)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => congrArg Prod.snd (hz s))
  have h7 : ‖z₂ - z₁‖ ≤ 2 * ε := by
    have h8 := norm_sub_le_norm_sub_add_norm_sub z₂ a z₁
    rw [norm_sub_rev a z₁] at h8
    linarith
  rw [h6.deriv, norm_smul, Real.norm_eq_abs, Real.abs_exp, hS, Real.exp_log hx0, mul_comm]
  gcongr
  refine (norm_snd_le _).trans (((fderiv ℝ cotangentRetraction (z s)).le_opNorm _).trans ?_)
  rw [norm_smul]
  gcongr
  exact (hK' s).1

/-- A smooth periodic family whose parameters pass through the smooth transition has bounded speed
near the core. -/
theorem exists_forall_deriv_le_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ → ℝ → ℝ × ℂ → W} (hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ =>
      G (Real.smoothTransition q.1) (Real.smoothTransition q.2.1) q.2.2)
    (hper : ∀ s t θ v (k : ℤ), G (Real.smoothTransition s) (Real.smoothTransition t)
      (θ + k * (2 * Real.pi), v) = G (Real.smoothTransition s) (Real.smoothTransition t) (θ, v))
    (R : ℝ) : ∃ B, ∀ s t (x : ℝ × ℂ), ‖x.2‖ ≤ R →
      ‖deriv (fun s => G (Real.smoothTransition s) (Real.smoothTransition t) x) s‖ ≤ B := by
  set f := fun q : ℝ × ℝ × ℝ × ℂ =>
    G (Real.smoothTransition q.1) (Real.smoothTransition q.2.1) q.2.2
  have hf : ∀ s t x, deriv (fun s => G (Real.smoothTransition s) (Real.smoothTransition t) x) s =
      fderiv ℝ f (s, t, x) (1, 0, 0) := fun s t x =>
    (HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => (s, t, x)) s
      (hG.differentiable (by simp) (s, t, x)).hasFDerivAt
      ((hasDerivAt_id s).prodMk ((hasDerivAt_const s t).prodMk (hasDerivAt_const s x)))).deriv
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_closedBall (0 : ℂ) R)))).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) R)
      ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  refine ⟨max B 0, fun s t x hx => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · obtain ⟨k, hk⟩ := exists_abs_add_sub_le x.1 0
    rw [sub_zero] at hk
    have h1 : (fun s => G (Real.smoothTransition s) (Real.smoothTransition t) x) = fun s =>
        G (Real.smoothTransition s) (Real.smoothTransition (projIcc 0 1 zero_le_one t))
          (x.1 + k * (2 * Real.pi), x.2) := funext fun s => by
      rw [Real.smoothTransition.projIcc, hper]
    rw [h1, hf]
    exact (hB (s, _, _, _) ⟨hs, (projIcc 0 1 zero_le_one t).2, abs_le.1 hk,
      mem_closedBall_zero_iff.2 hx⟩).trans (le_max_left _ _)
  · have h1 : ∀ᶠ s' in 𝓝 s, Real.smoothTransition s' = Real.smoothTransition s := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · filter_upwards [Iio_mem_nhds hs] with s' hs'
        rw [Real.smoothTransition.zero_of_nonpos hs.le,
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs')]
      · filter_upwards [Ioi_mem_nhds hs] with s' hs'
        rw [Real.smoothTransition.one_of_one_le hs.le,
          Real.smoothTransition.one_of_one_le (le_of_lt hs')]
    have h2 : (fun s => G (Real.smoothTransition s) (Real.smoothTransition t) x) =ᶠ[𝓝 s]
        fun _ => G (Real.smoothTransition s) (Real.smoothTransition t) x :=
      h1.mono fun s' h => by simp only [h]
    rw [h2.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _

/-- **The family of tori** between the last torus of a deformation and the others, with bounded
speed at the scale of the distance. -/
theorem exists_torusFamily (h : IsTorusDeformation β γ δ C F) :
    ∃ K : ℝ → ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℂ => K q.1 q.2.1 q.2.2) ∧
      (∀ s t x, K s t x ∈ cotangentSphere ∧ (K s t x).2 ≠ 0) ∧
      (∀ t x, K 0 t x = F 1 x) ∧ (∀ t x, K 1 t x = F (1 - Real.smoothTransition t) x) ∧
      (∀ t ≤ 0, ∀ s x, K s t x = F 1 x) ∧
      (∀ s t θ v (k : ℤ), K s t (θ + k * (2 * Real.pi), v) = K s t (θ, v)) ∧
      (∀ s t x, Injective (fderiv ℝ (K s t) x)) ∧
      (∀ s t x y, K s t x = K s t y → x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * Real.pi)) ∧
      (∃ A, ∀ s t x, ‖x.2‖ ≤ A * (1 + ‖(K s t x).2‖)) ∧
      ∃ B, ∀ s t x, ‖deriv (fun s => (K s t x).2) s‖ ≤ B * (1 + ‖(K s t x).2‖) := by
  obtain ⟨s₁, hs₁, H⟩ := exists_forall_far h
  obtain ⟨s₂, hs₂, B, hB⟩ := exists_forall_deriv_le_far h
  -- the size of the part near the core
  have hM : ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℂ, ‖x.2‖ ≤ Real.exp s₁ → ‖(F u x).2‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_closedBall (0 : ℂ) (Real.exp s₁)))).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) (Real.exp s₁))
      h.contDiff.snd.continuous.continuousOn
    refine ⟨M, fun u hu x hx => ?_⟩
    obtain ⟨k, hk⟩ := exists_abs_add_sub_le x.1 0
    rw [sub_zero] at hk
    rw [← apply_add_period h hu x.1 x.2 k]
    exact hM (u, x.1 + k * (2 * Real.pi), x.2) ⟨hu, abs_le.1 hk, mem_closedBall_zero_iff.2 hx⟩
  obtain ⟨M, hM⟩ := hM
  obtain ⟨r, hr0, hr₁, hr₂, hrM⟩ : ∃ r, 0 ≤ r ∧ s₁ ≤ r ∧ s₂ ≤ r ∧ 2 * M < Real.exp r := by
    refine ⟨s₁ + s₂ + 2 * |M|, by positivity, ?_, ?_, ?_⟩
    · linarith [abs_nonneg M]
    · linarith [abs_nonneg M]
    · linarith [le_abs_self M, Real.add_one_le_exp (s₁ + s₂ + 2 * |M|)]
  have hl : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hu : ∀ s t, 1 - Real.smoothTransition s * Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    fun s t => by
      obtain ⟨h1, h2⟩ := hl s
      obtain ⟨h3, h4⟩ := hl t
      exact ⟨by nlinarith, by nlinarith⟩
  -- near the core the blended tori are tori of the deformation
  have hnear : ∀ a b (x : ℝ × ℂ), ‖x.2‖ ≤ Real.exp r → blendedTorus F r a b x = F (1 - a * b) x :=
    fun a b x hx => by
      have h1 : Real.log ‖x.2‖ ≤ r := by
        rcases eq_or_ne x.2 0 with h2 | h2
        · rwa [h2, norm_zero, Real.log_zero]
        · exact (Real.log_le_iff_le_exp (norm_pos_iff.2 h2)).2 hx
      simp only [blendedTorus, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h1), sub_zero,
        one_smul, zero_smul, add_zero]
  let K (s t : ℝ) (x : ℝ × ℂ) := cotangentRetraction
    (blendedTorus F r (Real.smoothTransition s) (Real.smoothTransition t) x)
  have hKnear : ∀ s t (x : ℝ × ℂ), ‖x.2‖ ≤ Real.exp r →
      K s t x = F (1 - Real.smoothTransition s * Real.smoothTransition t) x := fun s t x hx => by
    simp only [K, hnear _ _ x hx]
    exact cotangentRetraction_eq (h.mem_cotangentSphere _ (hu s t) x).1
  have hfst : ∀ s t (x : ℝ × ℂ), (blendedTorus F r (Real.smoothTransition s)
      (Real.smoothTransition t) x).1 ≠ 0 := fun s t x => by
    rcases le_total ‖x.2‖ (Real.exp r) with hx | hx
    · rw [hnear _ _ x hx]
      exact fst_ne_zero (h.mem_cotangentSphere _ (hu s t) x).1
    · exact ((H r hr0 _ (hl s) _ (hl t)).1 x ((Real.exp_le_exp.2 hr₁).trans hx)).1
  have hK : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℂ => K q.1 q.2.1 q.2.2) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ =>
        (Real.smoothTransition q.1, Real.smoothTransition q.2.1, q.2.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((Real.smoothTransition.contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
    have h2 := (contDiff_blendedTorus h.contDiff hr0).comp h1
    exact contDiff_iff_contDiffAt.2 fun q => ContDiffAt.comp (g := cotangentRetraction) q
      (contDiffAt_cotangentRetraction (hfst q.1 q.2.1 q.2.2)) h2.contDiffAt
  refine ⟨K, hK, fun s t x => ⟨cotangentRetraction_mem (hfst s t x), ?_⟩, fun t x => ?_,
    fun t x => ?_, fun t ht s x => ?_, fun s t θ v k => ?_, fun s t x => ?_, fun s t x y hxy => ?_,
    ⟨max (Real.exp s₁) 2, fun s t x => ?_⟩, ?_⟩
  · rcases le_total ‖x.2‖ (Real.exp r) with hx | hx
    · rw [hKnear s t x hx]
      exact (h.mem_cotangentSphere _ (hu s t) x).2
    · intro h1
      have h2 := ((H r hr0 _ (hl s) _ (hl t)).1 x ((Real.exp_le_exp.2 hr₁).trans hx)).2.1
      rw [show (cotangentRetraction (blendedTorus F r _ _ x)).2 = 0 from h1, norm_zero] at h2
      linarith [Real.exp_pos r]
  · simp only [K, blendedTorus, Real.smoothTransition.zero, zero_mul, sub_zero, one_smul, zero_smul,
      add_zero, ← add_smul, sub_add_cancel]
    exact cotangentRetraction_eq (h.mem_cotangentSphere _ (by simp) x).1
  · simp only [K, blendedTorus, Real.smoothTransition.one, one_mul, sub_self, one_smul, zero_smul,
      zero_add, ← add_smul, sub_add_cancel]
    exact cotangentRetraction_eq (h.mem_cotangentSphere _
      ⟨by linarith [(hl t).2], by linarith [(hl t).1]⟩ x).1
  · simp only [K, blendedTorus, Real.smoothTransition.zero_of_nonpos ht, mul_zero, sub_zero,
      ← add_smul, sub_add_cancel, one_smul]
    exact cotangentRetraction_eq (h.mem_cotangentSphere _ (by simp) x).1
  · simp only [K, blendedTorus_add_period h (hl s) (hl t)]
  · rcases lt_or_ge ‖x.2‖ (Real.exp r) with hx | hx
    · have h1 : K s t =ᶠ[𝓝 x] F (1 - Real.smoothTransition s * Real.smoothTransition t) :=
        (continuous_snd.norm.continuousAt.eventually_lt_const hx).mono fun y hy =>
          hKnear s t y hy.le
      rw [h1.fderiv_eq]
      exact (h.isProperSolidTorus _ (hu s t)).2.2.1 x
    · exact (H r hr0 _ (hl s) _ (hl t)).2.1 x ((Real.exp_le_exp.2 hr₁).trans hx)
  · obtain ⟨h1, -, h2⟩ := H r hr0 _ (hl s) _ (hl t)
    have h3 : ∀ x y : ℝ × ℂ, K s t x = K s t y → ‖x.2‖ < Real.exp s₁ → ‖y.2‖ ≤ Real.exp r := by
      intro x y hxy hx
      by_contra hy
      have h4 := (h1 y ((Real.exp_le_exp.2 hr₁).trans (not_le.1 hy).le)).2.1
      rw [show cotangentRetraction (blendedTorus F r _ _ y) = _ from hxy.symm,
        hKnear s t x (hx.le.trans (Real.exp_le_exp.2 hr₁))] at h4
      linarith [hM _ (hu s t) x hx.le]
    have h4 : ‖x.2‖ ≤ Real.exp r → ‖y.2‖ ≤ Real.exp r →
        x.2 = y.2 ∧ ∃ k : ℤ, x.1 - y.1 = k * (2 * Real.pi) := fun hx hy => by
      rw [hKnear s t x hx, hKnear s t y hy] at hxy
      exact (h.isProperSolidTorus _ (hu s t)).2.2.2.1 x y hxy
    rcases lt_or_ge ‖x.2‖ (Real.exp s₁) with hx | hx
    · exact h4 (hx.le.trans (Real.exp_le_exp.2 hr₁)) (h3 x y hxy hx)
    · rcases lt_or_ge ‖y.2‖ (Real.exp s₁) with hy | hy
      · exact h4 (h3 y x hxy.symm hy) (hy.le.trans (Real.exp_le_exp.2 hr₁))
      · exact h2 x y hx hy hxy
  · rcases le_total ‖x.2‖ (Real.exp s₁) with hx | hx
    · nlinarith [le_max_left (Real.exp s₁) 2, norm_nonneg (K s t x).2, le_max_right (Real.exp s₁) 2]
    · have h1 := ((H r hr0 _ (hl s) _ (hl t)).1 x hx).2.1
      change ‖x.2‖ ≤ 2 * ‖(K s t x).2‖ at h1
      nlinarith [le_max_right (Real.exp s₁) 2, norm_nonneg (K s t x).2]
  · obtain ⟨B', hB'⟩ := exists_forall_deriv_le_near (G := fun a b x => (cotangentRetraction
      (blendedTorus F r a b x)).2) hK.snd (fun s t θ v k => by
        rw [blendedTorus_add_period h (hl s) (hl t)]) (Real.exp (r + 1))
    refine ⟨max B' (2 * |B|), fun s t x => ?_⟩
    have h1 := norm_nonneg (K s t x).2
    rcases le_total ‖x.2‖ (Real.exp (r + 1)) with hx | hx
    · have h2 := hB' s t x hx
      have h3 := (norm_nonneg _).trans h2
      refine h2.trans ((le_max_left _ (2 * |B|)).trans (le_mul_of_one_le_right ?_ (by linarith)))
      exact h3.trans (le_max_left _ _)
    · have h2 := hB r _ (hl t) s x ((Real.exp_le_exp.2 (by linarith)).trans hx) hx
      have h3 := ((H r hr0 _ (hl s) _ (hl t)).1 x ((Real.exp_le_exp.2 (by linarith)).trans hx)).2.1
      change ‖x.2‖ ≤ 2 * ‖(K s t x).2‖ at h3
      refine h2.trans ?_
      have h4 : B * ‖x.2‖ ≤ |B| * (2 * ‖(K s t x).2‖) :=
        (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg B))
      refine h4.trans ?_
      nlinarith [le_max_right B' (2 * |B|), abs_nonneg B, mul_le_mul_of_nonneg_right
        (le_max_right B' (2 * |B|)) h1]

end BareCurves
