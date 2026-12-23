/-
The variations of a model disc near the two ends of the strip.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelInterior

/-!
# The variations of a model disc near the two ends

Where a strip converges exponentially its derivative in the chart at the limit is bounded.  So
near the ends the velocities of the moving slots of a model disc are bounded, and the derivative
of its variations grows at most like `1 + exp (-π t)`.

## Main results

* `FloerAnalysis.NICE.exists_bound_top`, `FloerAnalysis.NICE.exists_bound_bottom`: the velocity
  near the ends.
* `FloerAnalysis.NICE.IsModelVariation.exists_end_bound`: the bound of the variations.
-/

open Set Metric Filter Topology SymmetricProductSpace Complex
open HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Where a strip converges exponentially, it tends to the limit and its derivative in the chart
there is bounded. -/
theorem exists_bound_of_convergesExponentially {f : ℝ × ℝ → X} {y : X}
    (h : ConvergesExponentially 𝓘(ℝ, E) f y) :
    Tendsto f (comap Prod.snd atTop ⊓ 𝓟 openStrip) (𝓝 y) ∧
      ∃ B : ℝ, ∀ᶠ q in comap Prod.snd atTop ⊓ 𝓟 openStrip,
        DifferentiableAt ℝ (fun p => extChartAt 𝓘(ℝ, E) y (f p)) q ∧
          ‖fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E) y (f p)) q‖ ≤ B := by
  obtain ⟨δ, hδ, R, hmaps, hcd, hdec⟩ := h
  obtain ⟨C₀, hC₀⟩ := hdec 0
  obtain ⟨C₁, hC₁⟩ := hdec 1
  set l := comap (Prod.snd : ℝ × ℝ → ℝ) atTop ⊓ 𝓟 openStrip
  have hev : ∀ᶠ q in l, halfStrip R ∈ 𝓝 q := by
    filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually_gt_atTop R,
      mem_inf_of_right (mem_principal_self _)] with q hR hq
    exact mem_of_superset ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨hq.1, hR⟩)
      fun p hp => ⟨Ioo_subset_Icc_self hp.1, mem_Ici.2 (mem_Ioi.1 hp.2).le⟩
  set e := extChartAt 𝓘(ℝ, E) y
  have hsmall : Tendsto (fun q : ℝ × ℝ => C₀ * Real.exp (-δ * q.2)) l (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (r := -δ) (by linarith) :
        Tendsto (fun t : ℝ => -δ * t) atTop atBot))).comp
      (tendsto_comap.mono_left inf_le_left : Tendsto Prod.snd l atTop)
    simpa [Function.comp_def] using h.const_mul C₀
  have he : Tendsto (fun q => e (f q)) l (𝓝 (e y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ hsmall
    filter_upwards [hev] with q hq
    simpa using hC₀ q (mem_of_mem_nhds hq)
  refine ⟨?_, |C₁| * Real.exp (-δ * R), ?_⟩
  · have h1 := (continuousAt_extChartAt_symm y).tendsto.comp he
    rw [e.left_inv (mem_extChartAt_source y)] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with q hq
    exact e.left_inv (hmaps (mem_of_mem_nhds hq))
  · filter_upwards [hev] with q hq
    have hd : DifferentiableAt ℝ (fun p => e (f p)) q :=
      (hcd.contDiffAt hq).differentiableAt (by simp)
    refine ⟨hd, ?_⟩
    have h := hC₁ q (mem_of_mem_nhds hq)
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffWithinAt_of_mem_nhds hq),
      fderivWithin_of_mem_nhds hq, fderiv_sub_const] at h
    refine h.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (abs_nonneg _))
    nlinarith [mem_Ici.1 (mem_of_mem_nhds hq).2]

/-- The velocity near the upper end of a disc with exponential ends. -/
theorem exists_bound_top {u : C(closedBall (0 : ℂ) 1, X)} {x y : X}
    (h : HasExponentialEnds 𝓘(ℝ, E) u x y) :
    Tendsto (stripForm u) (comap Prod.snd atTop ⊓ 𝓟 openStrip) (𝓝 y) ∧
      ∃ B : ℝ, ∀ᶠ q in comap Prod.snd atTop ⊓ 𝓟 openStrip,
        ‖fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E) y (stripForm u p)) q‖ ≤ B := by
  obtain ⟨h1, B, hB⟩ := exists_bound_of_convergesExponentially h.2
  exact ⟨h1, B, hB.mono fun q hq => hq.2⟩

/-- The velocity near the lower end of a disc with exponential ends. -/
theorem exists_bound_bottom {u : C(closedBall (0 : ℂ) 1, X)} {x y : X}
    (h : HasExponentialEnds 𝓘(ℝ, E) u x y) :
    Tendsto (stripForm u) (comap Prod.snd atBot ⊓ 𝓟 openStrip) (𝓝 x) ∧
      ∃ B : ℝ, ∀ᶠ q in comap Prod.snd atBot ⊓ 𝓟 openStrip,
        ‖fderiv ℝ (fun p => extChartAt 𝓘(ℝ, E) x (stripForm u p)) q‖ ≤ B := by
  obtain ⟨h1, B, hB⟩ := exists_bound_of_convergesExponentially h.1
  set T : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) with hT
  have hTl : Tendsto T (comap Prod.snd atBot ⊓ 𝓟 openStrip)
      (comap Prod.snd atTop ⊓ 𝓟 openStrip) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact tendsto_neg_atBot_atTop.comp (tendsto_comap.mono_left inf_le_left)
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with q hq
      exact ⟨hq.1, trivial⟩
  have hTT : ∀ q, T (T q) = q := fun q => by simp [hT]
  refine ⟨(h1.comp hTl).congr fun q => ?_, |B| * ‖T‖, ?_⟩
  · simp [hT]
  · filter_upwards [hTl.eventually hB] with q hq
    have heq : (fun p => extChartAt 𝓘(ℝ, E) x (stripForm u p)) =
        (fun p => extChartAt 𝓘(ℝ, E) x (stripForm u (p.1, -p.2))) ∘ T := by
      funext p; simp [hT]
    rw [heq, (hq.1.hasFDerivAt.comp q T.hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hq.2.trans (le_abs_self B)) (norm_nonneg _))

namespace IsModelVariation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {C : DiscChart S} {I : Finset (Fin d)} {c : Fin d → S} {e : ℂ → Fin n → ℂ}
  {de : ℂ → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)} {Λ : ℂ → ℂ → (Fin d → ℂ) →L[ℂ] ℂ} {θ : Fin d → ℝ}
  {τ : Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d} {r : Fin d → ℂ}

open Classical in
/-- **The bound at an end.** Along a filter of points of the open strip, on which the disc tends
to a tuple of the model with bounded derivative in the chart there, the derivative of the
variations grows at most like `1 + exp (-π t)`. -/
theorem exists_end_bound (h : IsModelVariation C I c e de Λ θ τ u W)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    (hθ : ∀ k ∉ I, θ k ∈ Icc (0 : ℝ) π) {y : SymmetricProductSpace S d}
    (hr : ∀ k ∈ I, ‖r k‖ ≤ 1) (hri : InjOn r I) (hy : SymmetricProductSpace.mk (I.piecewise (C.param ∘ r) c) = y)
    {l : Filter (ℝ × ℝ)} (hl : l ≤ 𝓟 openStrip) (ht : Tendsto (stripForm u) l (𝓝 y)) {B : ℝ}
    (hB : ∀ᶠ q in l,
      ‖fderiv ℝ (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) y (stripForm u p)) q‖ ≤ B) :
    ∃ K : ℝ, ∀ᶠ q in l,
      ‖fderiv ℝ (fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) y (W (planePoint q) z)) 0‖ ≤
        K * (1 + Real.exp (-(π * q.2))) := by
  subst hy
  obtain ⟨-, Ω, σ, hσ⟩ := exists_isSlotSection hr hri h.injOn h.notMem
  set p₀ := I.piecewise (C.param ∘ r) c with hp
  set X₀ : SymmetricProductSpace S d := SymmetricProductSpace.mk p₀
  have hp₀ : ∀ k ∉ I, p₀ k = c k := fun k hk => Finset.piecewise_eq_of_notMem _ _ _ hk
  set E := extChartAt 𝓘(ℝ, Fin d → ℂ) X₀
  -- the derivative of the slots in the chart at the limit
  have hH : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X in 𝓝 X₀, X ∈ Ω ∧ X ∈ E.source ∧
      DifferentiableAt ℝ (fun w => chartAt ℂ (p₀ k) (σ (E.symm w) k)) (E X) ∧
      ‖fderiv ℝ (fun w => chartAt ℂ (p₀ k) (σ (E.symm w) k)) (E X)‖ ≤ M := by
    intro k
    set O := E.target ∩ E.symm ⁻¹' Ω
    have hO : IsOpen O := (continuousOn_extChartAt_symm X₀).isOpen_inter_preimage
      (isOpen_extChartAt_target X₀) hσ.isOpen
    have hX₀ : E X₀ ∈ O := ⟨mem_extChartAt_target X₀, by
      rw [mem_preimage, E.left_inv (mem_extChartAt_source X₀)]; exact hσ.mem⟩
    have hHs : ContDiffOn ℝ ∞ (fun w => chartAt ℂ (p₀ k) (σ (E.symm w) k)) O :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_chart.comp ((hσ.smooth k).comp
        ((contMDiffOn_extChartAt_symm X₀).mono inter_subset_left) fun w hw => hw.2)
          fun w hw => hσ.mem_source _ hw.2 k)
    have hc := hHs.continuousOn_fderiv_of_isOpen hO (by simp)
    refine ⟨‖fderiv ℝ (fun w => chartAt ℂ (p₀ k) (σ (E.symm w) k)) (E X₀)‖ + 1, by positivity, ?_⟩
    filter_upwards [hσ.isOpen.mem_nhds hσ.mem,
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) X₀,
      (continuousAt_extChartAt X₀).preimage_mem_nhds (inter_mem (hO.mem_nhds hX₀)
        ((hc.continuousAt (hO.mem_nhds hX₀)).norm.eventually_le_const (lt_add_one _)))]
      with X hXΩ hXs hX
    exact ⟨hXΩ, hXs, (hHs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hX.1), hX.2⟩
  choose M hM0 hM using hH
  obtain ⟨Kn, hKn, N, hN, hbound⟩ := exists_norm_fderiv_mk_le (Fin d → ℂ) (p₀ := p₀)
    (φ := fun k => chartAt ℂ (p₀ k)) (fun k => IsManifold.chart_mem_maximalAtlas _)
    fun k => mem_chart_source ℂ _
  obtain ⟨CΛ, hCΛ⟩ := h.family.rate_le
  set b : Fin d → ℝ := fun k => M k * |B| * |CΛ| + ‖τ k‖
  have hb : ∀ k, 0 ≤ b k := fun k => by have := hM0 k; positivity
  have hσt : Tendsto σ (𝓝 X₀) (𝓝 p₀) := tendsto_pi_nhds.2 fun k => by
    have := ((hσ.smooth k).continuousOn.continuousAt (hσ.isOpen.mem_nhds hσ.mem)).tendsto
    rwa [hσ.apply_mk] at this
  refine ⟨Kn * ∑ k, b k, ?_⟩
  filter_upwards [hB, hl (mem_principal_self _), (hσt.comp ht).eventually hN,
    eventually_all.2 fun k => ht.eventually (hM k),
    ht.eventually (hσ.isOpen.mem_nhds hσ.mem)] with q hqB hq hqN hqM hqΩ
  have hsN : strip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hq) fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, trivial⟩
  have hud := hu.contMDiffAt hsN
  obtain ⟨hW, hslot⟩ := h.fderiv_slot hu hσ hp₀ hq hqΩ
  have hW0 : W (planePoint q) 0 = stripForm u q := h.apply_zero (mem_of_mem_nhds hsN)
  have hpos : 0 ≤ 1 + Real.exp (-(π * q.2)) := by positivity
  have hle : ∀ k, ‖fderiv ℝ (fun z => chartAt ℂ (p₀ k) (σ (W (planePoint q) z) k)) 0‖ ≤
      (∑ k, b k) * (1 + Real.exp (-(π * q.2))) := by
    intro k
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      (Finset.sum_nonneg fun k _ => hb k) hpos) fun v => ?_
    rw [(hslot k).2 v]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ k)) hpos) (norm_nonneg v))
    have hk0 := hM0 k
    split_ifs with hk
    · obtain ⟨-, hsrc, hHd, hHM⟩ := hqM k
      have hder : ‖fderiv ℝ (fun q' => chartAt ℂ (p₀ k) (σ (stripForm u q') k)) q (0, 1)‖ ≤
          M k * |B| := by
        have hf : DifferentiableAt ℝ (fun p => E (stripForm u p)) q :=
          mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_extChartAt'
            (n := ∞) (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])).mdifferentiableAt
              (by simp)).comp q
              (hud.mdifferentiableAt (by simp)) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ)
                𝓘(ℝ, Fin d → ℂ) (fun p => E (stripForm u p)) q)
        have hev : (fun q' => chartAt ℂ (p₀ k) (σ (stripForm u q') k)) =ᶠ[𝓝 q]
            (fun w => chartAt ℂ (p₀ k) (σ (E.symm w) k)) ∘ fun p => E (stripForm u p) := by
          filter_upwards [hud.continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source X₀).mem_nhds hsrc)] with p hp
          simp only [Function.comp_apply]
          rw [E.left_inv hp]
        rw [hev.fderiv_eq, fderiv_comp q hHd hf, ContinuousLinearMap.comp_apply]
        refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hHM
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hqB.trans (le_abs_self B))
            (show ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 by simp [Prod.norm_def]) (norm_nonneg _)
            (abs_nonneg _)))
          (norm_nonneg _) hk0)).trans (by rw [mul_one])
      obtain ⟨m, hm, hmk⟩ := (hσ.apply_eq hqΩ (h.family.norm_le _
        (by simpa using Ioo_subset_Icc_self hq.1))
        (h.points_disc q (mem_of_mem_nhds hsN))).2.2 k hk
      have hrate : ‖Λ (planePoint q) (C.coord (σ (stripForm u q) k)) v‖ ≤
          |CΛ| * (1 + Real.exp (-(π * q.2))) * ‖v‖ := by
        rw [hmk, C.coord_param m (mem_closedBall_zero_iff.2 (h.family.norm_le _
          (by simpa using Ioo_subset_Icc_self hq.1) m hm))]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((hCΛ _ (by simpa using Ioo_subset_Icc_self hq.1) m hm).trans ?_) (norm_nonneg _))
        simpa using mul_le_mul_of_nonneg_right (le_abs_self CΛ) hpos
      rw [norm_mul]
      refine (mul_le_mul hder hrate (norm_nonneg _) (by positivity)).trans ?_
      have : M k * |B| * (|CΛ| * (1 + Real.exp (-(π * q.2))) * ‖v‖) =
          M k * |B| * |CΛ| * ((1 + Real.exp (-(π * q.2))) * ‖v‖) := by ring
      rw [this, mul_assoc (b k)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
    · rw [norm_mul, norm_mul]
      have he := norm_exp_angle_le (hθ k hk).1 (hθ k hk).2 (planePoint q)
      rw [show (planePoint q).im = q.2 by simp [planePoint]] at he
      refine (mul_le_mul (norm_le_pi_norm v k) (mul_le_mul_of_nonneg_right he (norm_nonneg _))
        (by positivity) (norm_nonneg v)).trans ?_
      have : ‖v‖ * ((1 + Real.exp (-(π * q.2))) * ‖τ k‖) =
          ‖τ k‖ * ((1 + Real.exp (-(π * q.2))) * ‖v‖) := by ring
      rw [this, mul_assoc (b k)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hev : (fun z => E (W (planePoint q) z)) =ᶠ[𝓝 0]
      fun z => E (SymmetricProductSpace.mk (σ (W (planePoint q) z))) := hW.mono fun z hz => by
    show E _ = E _
    rw [hσ.mk_apply _ hz]
  rw [hev.fderiv_eq, mul_assoc]
  exact hbound (fun z => σ (W (planePoint q) z)) 0 (by rw [hW0]; exact hqN)
    (fun k => (hslot k).1) _ (mul_nonneg (Finset.sum_nonneg fun k _ => hb k) hpos) hle

end IsModelVariation

end NICE

end FloerAnalysis
