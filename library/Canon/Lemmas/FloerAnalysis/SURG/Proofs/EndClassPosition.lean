/-
General position of the families of a step of the winding.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.SURG.EndClassStep
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassDiagram
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassMiddle

/-!
# General position of a step

Let the zeros of the wave of the middle family and those of the wave of the last one be off the
lower circles on the cores.  For small heights the middle family meets the winding family in the
band of the meridian only next to the two ends of the middle, once each and transversally, so off
the lower circles; and for waves that are much smaller still all four families are in general
position.

## Main results

* `FloerAnalysis.Surgery.exists_pos_step_meets`: the crossings close in on the ends of the middle.
* `FloerAnalysis.Surgery.eventually_crosses_waveGraph`: small waves cross what their cores cross.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_pos_isStepQuadruple`: the position.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Surgery

open Isotopy (IsBandFamily wave waveGraph)

/-- **The crossings close in.**  For small `ζ` and much smaller `r` the function
`2 π step + ζ dip + r` is a whole number of turns only within `δ` outside the middle, and there
its derivative is not zero. -/
theorem exists_pos_step_meets {e δ : ℝ} (he : |e| ≤ 1 / 128) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 16)) :
    ∃ ζ₀ > 0, ∀ ζ ∈ Ioo 0 ζ₀, ∃ ξ > 0, ∀ r : ℝ → ℝ, Differentiable ℝ r → (∀ θ, |r θ| < ξ) →
      (∀ θ, |deriv r θ| < ξ) → ∀ θ, |θ| ≤ π →
        (∃ k : ℤ, 2 * π * stepTurns θ + ζ * dipHeight e θ + r θ = k * (2 * π)) →
        (θ ∈ Ioo (-(1 / 4) - δ) (-(1 / 4)) ∨ θ ∈ Ioo (1 / 4) (1 / 4 + δ)) ∧
          deriv (fun t => 2 * π * stepTurns t + ζ * dipHeight e t + r t) θ ≠ 0 := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hπ := Real.pi_gt_three
  obtain ⟨ζ₁, hζ₁, hcross⟩ := exists_step_crossings he
  set α := Real.smoothStep (-(1 / 2) : ℝ) (-(1 / 4)) (-(1 / 4) - δ)
  set β := Real.smoothStep (1 / 4 : ℝ) (1 / 2) (1 / 4 + δ)
  have hα : α < 1 := by
    have h := Real.strictMonoOn_smoothStep (lo := (-(1 / 2) : ℝ)) (hi := -(1 / 4))
      (a := -(1 / 4) - δ) (b := -(1 / 4)) ⟨by linarith, by linarith⟩ (by norm_num) (by linarith)
    rwa [Real.smoothStep_of_ge (by norm_num : (-(1 / 2) : ℝ) < -(1 / 4)) le_rfl] at h
  have hβ : 0 < β := by
    have h := Real.strictMonoOn_smoothStep (lo := (1 / 4 : ℝ)) (hi := 1 / 2)
      (a := 1 / 4) (b := 1 / 4 + δ) (by norm_num) ⟨by linarith, by linarith⟩ (by linarith)
    rwa [Real.smoothStep_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) le_rfl] at h
  refine ⟨min ζ₁ (min (π * (1 - α)) (π * β)), lt_min hζ₁ (lt_min (by positivity) (by positivity)),
    fun ζ hζ => ?_⟩
  obtain ⟨hζ1, hζα, hζβ⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).1 hζ.2
  obtain ⟨ξ, hξ, h⟩ := hcross ζ hζ.1 hζ1
  refine ⟨min ξ ζ, lt_min hξ hζ.1, fun r hr hr0 hr1 θ hθ hk => ?_⟩
  obtain ⟨u, hu, v, hv, hiff, hval, hdu, hdv⟩ := h r hr
    (fun t => (hr0 t).trans_le (min_le_left _ _)) fun t => (hr1 t).trans_le (min_le_left _ _)
  have hmem := (hiff θ (abs_le.1 hθ)).1 hk
  have hθuv : θ ∈ ({u, v} : Set ℝ) := by simpa using hmem
  obtain ⟨hθ0, hθ1⟩ : -(11 / 32) < θ ∧ θ < 1 / 2 := by
    rcases hmem with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hdip : ∀ {t}, -(11 / 32) ≤ t → t ≤ 1 / 2 → dipHeight e t = 1 := fun h1 h2 =>
    dipHeight_eq_one he (by linarith) (by linarith) (Or.inr h1)
  have hstep : 2 * π * (1 - stepTurns θ) < 2 * ζ := by
    have h1 := hval θ hθuv
    rw [hdip hθ0.le hθ1.le] at h1
    linarith [(abs_lt.1 (hr0 θ)).2, min_le_right ξ ζ]
  refine ⟨?_, ?_⟩
  · rcases hmem with rfl | rfl
    · refine Or.inl ⟨not_le.1 fun hle => ?_, hu.2⟩
      have hA : stepTurns θ ≤ α := by
        rw [stepTurns_eq.1 (by linarith)]
        exact Real.monotone_smoothStep (by norm_num) hle
      nlinarith [mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ π by linarith)]
    · refine Or.inr ⟨hv.1, not_le.1 fun hle => ?_⟩
      have hB : stepTurns θ ≤ 1 - β := by
        rw [stepTurns_eq.2 (by linarith)]
        exact sub_le_sub_left (Real.monotone_smoothStep (by norm_num) hle) 1
      nlinarith [mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ π by linarith)]
  · have hev : (fun t => 2 * π * stepTurns t + ζ * dipHeight e t + r t) =ᶠ[𝓝 θ]
        fun t => 2 * π * stepTurns t + ζ + r t := by
      filter_upwards [Ioo_mem_nhds hθ0 hθ1] with t ht
      rw [hdip ht.1.le ht.2.le, mul_one]
    rw [hev.deriv_eq, show deriv (fun t => 2 * π * stepTurns t + ζ + r t) θ =
        2 * π * deriv stepTurns θ + deriv r θ from
      (((((contDiff_stepTurns.differentiable (by simp)) θ).hasDerivAt.const_mul (2 * π)).add_const
        ζ).add (hr θ).hasDerivAt).deriv]
    rcases hmem with rfl | rfl
    exacts [hdu.ne', hdv.ne]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

/-- **Small waves cross what their cores cross.** -/
theorem eventually_crosses_waveGraph {K : Set S} {G : Fin d → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (has : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hbs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hab : CurveFamily.Crosses a b) (hcore : ∀ i, range (b i) = range fun t => G i (t, 0)) :
    ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∀ c : Fin d → Circle → S,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) →
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (∀ i, range (c i) = range fun t => G i (t, wave u t)) → CurveFamily.Crosses a c := by
  have hexp : ∀ (e : Fin d → Circle → S) i, range (e i ∘ Circle.exp) = range (e i) :=
    fun e i => Circle.exp_surjective.range_comp _
  have hα : Isotopy.IsCircleSystem (∅ : Set S) fun i => a i ∘ Circle.exp :=
    Isotopy.isCircleSystem_comp_exp has ha.disjoint fun i => disjoint_empty _
  have h0 : Isotopy.IsTransverse (fun i => a i ∘ Circle.exp) (waveGraph G 0) :=
    (Isotopy.isTransverse_comp_exp has hbs hab).of_range_eq
      (Isotopy.isCircleSystem_comp_exp hbs hb (K := ∅) fun i => disjoint_empty _)
      (hG.isCircleSystem_waveGraph (by simp)) fun i => ⟨i, by
        rw [hexp b i, hcore i]
        exact congrArg range (funext fun t => by simp [waveGraph, wave])⟩
  have hw0 : waveGraph G 0 = fun i t => G i (t, 0) := by funext i t; simp [waveGraph, wave]
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), |u.1| + |u.2| < 1 ∧
      Isotopy.IsTransverse (fun i => a i ∘ Circle.exp) (waveGraph G u) := by
    refine ((continuous_fst.abs.add continuous_snd.abs).continuousAt.eventually_lt
      continuousAt_const (by simp)).and (eventually_all.2 fun j => eventually_all.2 fun i => ?_)
    refine (hG.isBand i).eventually_transverse_wave (hα.contMDiff j) (hα.periodic j) fun σ θ h => ?_
    have := h0 j i σ θ (by rw [hw0]; exact h)
    rwa [hw0] at this
  filter_upwards [hev] with u ⟨hu, hT⟩ c hcs hc hr
  have hγ : Isotopy.IsCircleSystem (∅ : Set S) fun i => c i ∘ Circle.exp :=
    Isotopy.isCircleSystem_comp_exp hcs hc fun i => disjoint_empty _
  intro i j s t hst
  have := (hT.of_range_eq (hG.isCircleSystem_waveGraph hu) hγ fun i => ⟨i, by
    rw [hexp c i, hr i]; rfl⟩).velocity_circleDescent hα hγ i j s t
  simp only [Manifold.circleDescent_comp_exp] at this
  exact this hst

/-- One turn on the levels differ by the step. -/
theorem graphLevel_succ_sub (s₀ κ : ℝ) (a b : ℕ) (h h' : ℝ → ℝ) (θ : ℝ) :
    graphLevel s₀ κ (a + 1) b h θ - graphLevel s₀ κ a (b + 1) h' θ =
      -(2 * π * stepTurns θ + κ * h θ - κ * h' θ) := by
  simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift]
  ring

namespace WindingFrame

variable {F : WindingFrame S d} {κ : ℝ} {L : ℝ × ℝ → S}

omit [CompactSpace S] in
/-- Just outside the middle the wound longitude is off the lower circles. -/
theorem exists_pos_winding_notMem_lower (F : WindingFrame S d) (a b : ℕ) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 16), ∀ θ, θ ∈ Ioo (-(1 / 4) - δ) (-(1 / 4)) ∨
      θ ∈ Ioo (1 / 4) (1 / 4 + δ) →
        F.winding a b F.μ (Circle.exp θ) ∉ circleSet F.lower := by
  set E := {θ ∈ Icc (-1 : ℝ) 1 | F.winding a b F.μ (Circle.exp θ) ∈ circleSet F.lower}
  have hE : E.Finite := by
    refine Set.Finite.of_finite_image (f := fun θ => F.winding a b F.μ (Circle.exp θ))
      ((finite_curves_inter F.isCurveFamily_lower (F.isCurveFamily_winding a b)
        (F.crosses_lower_winding a b)).subset ?_) ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨hθ.2, mem_iUnion.2 ⟨F.μ, mem_range_self _⟩⟩
    · exact fun x hx y hy h => Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) hx.1 hy.1
        ((F.isCurveFamily_winding a b).injective F.μ h)
  have hc : ∀ x : ℝ, ∀ᶠ t in 𝓝 x, t ∉ E \ {x} := fun x =>
    (hE.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (hc (-(1 / 4)))
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff.1 (hc (1 / 4))
  refine ⟨min (min ε ε₂) (1 / 16), ⟨lt_min (lt_min hε hε₂) (by norm_num), min_le_right _ _⟩,
    fun θ hθ hmem => ?_⟩
  have h1 := min_le_left (min ε ε₂) (1 / 16)
  have h2 := min_le_right (min ε ε₂) (1 / 16)
  rcases hθ with hθ | hθ
  · refine hε' (y := θ) ?_ ⟨⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hmem⟩, hθ.2.ne⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, min_le_left ε ε₂]
  · refine hε₂' (y := θ) ?_ ⟨⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hmem⟩, hθ.1.ne'⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, min_le_right ε ε₂]

/-- **General position of a step.**  For all small heights of the middle family and all much
smaller waves the four families are in general position. -/
theorem IsLongitudeBand.exists_pos_isStepQuadruple (hL : F.IsLongitudeBand κ L) (a b : ℕ)
    {e ψ c φ : ℝ}
    (he : |e| ≤ 1 / 128) (hc : c ∈ Ioc (0 : ℝ) 1)
    (hband : IsBandFamily ∅ (F.dippedBand L (a + 1) b e ψ c)) (hφ : |φ| < 1 / 4)
    (hψ : ψ + π / 2 < φ) (hψ' : φ < ψ + 3 * π / 2)
    (hoff : ∀ (j : Fin d) (k : ℤ),
      F.dippedBand L (a + 1) b e ψ c j (π / 2 + k * π, 0) ∉ circleSet F.lower)
    (hzeros : ∀ j s, Real.sin (s - φ) = 0 →
      F.windingBand L a (b + 1) j (s, 0) ∉ circleSet F.lower) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ A₀ > 0, ∀ A ∈ Ioo 0 A₀,
      F.IsStepQuadruple L a b (F.middleHeight e ψ c η)
        (A * Real.cos φ, -(A * Real.sin φ)) := by
  have hπ := Real.pi_gt_three
  obtain ⟨ζs, hζs, hζs2, hsys⟩ := hL.exists_pos_isSystem_graphFamily
  obtain ⟨δ, hδ, hδoff⟩ := F.exists_pos_winding_notMem_lower a (b + 1)
  obtain ⟨ζ₀, hζ₀, hmeet⟩ := exists_pos_step_meets he hδ
  have hBF : IsBandFamily ∅ (F.windingBand L a (b + 1)) :=
    ⟨fun j => hL.isBand_windingBand j, hL.windingBand_disjoint, fun _ _ _ => notMem_empty _⟩
  have hcoreB : ∀ j, range (F.winding a (b + 1) j) =
      range fun t => F.windingBand L a (b + 1) j (t, 0) := fun j => by
    rw [← Circle.exp_surjective.range_comp (F.winding a (b + 1) j)]
    exact congrArg range (funext fun s => hL.winding_exp j s)
  have hcrossC := eventually_crosses_waveGraph hBF F.isCurveFamily_lower F.lower_isSmoothEmbedding
    (F.isSmoothEmbedding_winding a (b + 1)) (F.isCurveFamily_winding a (b + 1)).disjoint
    (F.crosses_lower_winding a (b + 1)) hcoreB
  have hcrossM := eventually_crosses_waveGraph hband F.isCurveFamily_lower
    F.lower_isSmoothEmbedding (F.isSmoothEmbedding_winding (a + 1) b)
    (F.isCurveFamily_winding (a + 1) b).disjoint (F.crosses_lower_winding (a + 1) b)
    fun j => (hL.range_dippedBand_core e ψ c j).symm
  obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.eventually_nhds_iff.1 hcrossM
  obtain ⟨τ, hτ, hτ'⟩ := Metric.eventually_nhds_iff.1 hcrossC
  refine ⟨min (min η₁ ζs) ζ₀, lt_min (lt_min hη₁ hζs) hζ₀, fun η hη => ?_⟩
  obtain ⟨⟨hηη₁, hηζs⟩, hηζ₀⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).1 hη.2
  have hη1 : η < 1 := by linarith
  have hζ : κ * (c * η) ∈ Ioo 0 ζ₀ := ⟨mul_pos hL.pos (mul_pos hc.1 hη.1),
    ((mul_le_of_le_one_left (by nlinarith [hc.1, hη.1]) hL.le_one).trans
      (mul_le_of_le_one_left hη.1.le hc.2)).trans_lt hηζ₀⟩
  obtain ⟨ξ, hξ, hmeets⟩ := hmeet _ hζ
  obtain ⟨hfs, hfp, hfb⟩ := F.middleHeight_spec (e := e) (ψ := ψ) (c := c) (η := η)
    (by rw [abs_of_pos hc.1]; exact hc.2) (by rw [abs_of_pos hη.1]; exact hη1)
  set f := F.middleHeight e ψ c η
  have hfη : ∀ j s, |f j s| < ζs := fun j s =>
    ((hfb j s).1.trans_eq (abs_of_pos hη.1)).trans_lt hηζs
  have hf1 : ∀ j s, |f j s| < 1 := fun j s => (hfb j s).2
  have hM := hsys (a + 1) b f hfs hfp hfη
  have hfμ : f F.μ = fun θ => c * η * dipHeight e θ := by
    simp only [f, middleHeight, update_self]
  have hfne : ∀ j ≠ F.μ, f j = fun s => -(η * Real.cos (s - ψ)) := fun j hj => by
    simp only [f, middleHeight, update_of_ne hj]
  -- the middle family and the winding family
  have hz0 : ∀ (j : Fin d) (s : ℝ), |(0 : Fin d → ℝ → ℝ) j s| < 1 := fun _ _ => by simp
  have hzp : ∀ j : Fin d, Periodic ((0 : Fin d → ℝ → ℝ) j) (2 * π) := fun _ _ => rfl
  have hBM : ∀ {θ}, |θ| ≤ π → (∃ k : ℤ, graphLevel F.s₀ κ (a + 1) b (f F.μ) θ -
      graphLevel F.s₀ κ a (b + 1) 0 θ = k * (2 * π)) →
      (θ ∈ Ioo (-(1 / 4) - δ) (-(1 / 4)) ∨ θ ∈ Ioo (1 / 4) (1 / 4 + δ)) ∧
        deriv (fun t => 2 * π * stepTurns t + κ * (c * η) * dipHeight e t + (0 : ℝ)) θ ≠ 0 :=
    fun {θ} hθ ⟨k, hk⟩ => hmeets (fun _ => 0) (differentiable_const _) (fun _ => by simpa using hξ)
      (fun _ => by simpa using hξ) θ hθ ⟨-k, by
        simp only [graphLevel_succ_sub, hfμ, Pi.zero_apply, mul_zero, sub_zero] at hk
        push_cast
        linarith⟩
  have hxBM : ∀ {i j : Fin d} {u w : Circle},
      F.winding a (b + 1) i u = F.graphFamily L (a + 1) b f j w →
      i = j ∧ u = w ∧ ((i = F.μ ∧ ∃ θ, Circle.exp θ = u ∧
          (θ ∈ Ioo (-(1 / 4) - δ) (-(1 / 4)) ∨ θ ∈ Ioo (1 / 4) (1 / 4 + δ))) ∨
        (i ≠ F.μ ∧ ∃ k : ℤ, Circle.exp (ψ + π / 2 + k * π) = u)) := by
    intro i j u w he
    rw [← hL.graphFamily_zero] at he
    obtain ⟨rfl, rfl⟩ := hL.eq_of_graphFamily_eq (f := 0) hzp hfp hz0 hf1 he
    refine ⟨rfl, rfl, ?_⟩
    rcases eq_or_ne i F.μ with rfl | hi
    · obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ π ∧ Circle.exp θ = u :=
        ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg u⟩
      rw [graphFamily_self, graphFamily_self] at he
      exact Or.inl ⟨rfl, θ, rfl, (hBM hθ ((hL.windingGraph_eq_iff (F.isBand _) (hfp _) (hzp _)
        (hf1 _) (hz0 _) hθ).1 he.symm)).1⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      have h0 := (hL.graphFamily_eq_iff_of_ne (f := 0) hzp hfp hz0 hf1 hi s).1 he
      simp only [hfne i hi, Pi.zero_apply, zero_eq_neg, mul_eq_zero, hη.1.ne', false_or] at h0
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
      exact Or.inr ⟨hi, k, by rw [show ψ + π / 2 + k * π = s by linarith]⟩
  have hLBM : circleSet F.lower ∩ circleSet (F.winding a (b + 1)) ∩
      circleSet (F.graphFamily L (a + 1) b f) = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hxB⟩, hxM⟩ => ?_
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxB
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hxM
    obtain ⟨-, -, h | ⟨hi, k, rfl⟩⟩ := hxBM hw.symm
    · obtain ⟨rfl, θ, rfl, hθ⟩ := h
      exact hδoff θ hθ hx
    · refine hoff i k ?_
      rwa [dippedBand, update_of_ne hi, show π / 2 + k * π + ψ = ψ + π / 2 + k * π by ring,
        F.windingBand_of_ne L _ _ hi, ← F.windingBand_of_ne L a (b + 1) hi, ← hL.winding_exp]
  have hxM : CurveFamily.Crosses F.lower (F.graphFamily L (a + 1) b f) :=
    hη₁' (y := (0, -η)) (by simp [abs_of_pos hη.1, hηη₁, hη₁]) _
      hM.isSmoothEmbedding hM.disjoint fun j => hL.range_middle
        (by rw [abs_of_pos hc.1]; exact hc.2) (by rw [abs_of_pos hη.1]; exact hη1) j
  obtain ⟨s₁, hs₁, hthin⟩ := exists_pos_notMem_band (G := F.windingBand L a (b + 1))
    (fun j => hL.isBand_windingBand j)
    (finite_curves_inter F.isCurveFamily_lower (hL.isCurveFamily_graphFamily hfs hfp hf1)
      hxM)
    fun j t ht => hLBM.le ⟨⟨ht.1, mem_iUnion.2 ⟨j, Circle.exp t, hL.winding_exp j t⟩⟩, ht.2⟩
  refine ⟨min (min (min η ξ) s₁) (τ / 2), lt_min (lt_min (lt_min hη.1 hξ) hs₁.1) (half_pos hτ),
    fun A hA => ?_⟩
  obtain ⟨⟨⟨hAη, hAξ⟩, hAs⟩, hAτ⟩ :=
    (lt_min_iff.trans (and_congr_left' (lt_min_iff.trans (and_congr_left' lt_min_iff)))).1 hA.2
  set v : ℝ × ℝ := (A * Real.cos φ, -(A * Real.sin φ))
  have hwave : ∀ t, wave v t = A * Real.sin (t - φ) := Isotopy.wave_phase A φ
  have hvA : ∀ t, |wave v t| ≤ A := fun t => by
    rw [hwave, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)
  have hvs : ∀ (_ : Fin d) t, |wave v t| < ζs := fun _ t => (hvA t).trans_lt (hAη.trans hηζs)
  have hv1 : ∀ (_ : Fin d) t, |wave v t| < 1 := fun _ t => (hvA t).trans_lt (hAη.trans hη1)
  have hvp : ∀ _ : Fin d, Periodic (wave v) (2 * π) := fun _ => Isotopy.periodic_wave v
  have hC := hsys a (b + 1) (fun _ => wave v) (fun _ => Isotopy.contDiff_wave v) hvp hvs
  have hdwave : ∀ t, HasDerivAt (wave v) (A * Real.cos (t - φ)) t := fun t => by
    rw [show wave v = fun t => A * Real.sin (t - φ) from funext hwave]
    simpa using ((hasDerivAt_id t).sub_const φ).sin.const_mul A
  have hsmooth : ∀ (a b : ℕ) {h : ℝ → ℝ}, ContDiff ℝ ∞ h →
      Differentiable ℝ (graphLevel F.s₀ κ a b h) := fun a b h hh =>
    ((contDiff_const.sub (contDiff_const.mul hh)).add
      (isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b).contDiff).differentiable (by simp)
  have hdiff : ∀ {a b a' b' : ℕ} {h h' : ℝ → ℝ}, ContDiff ℝ ∞ h → ContDiff ℝ ∞ h' → ∀ {t : ℝ},
      deriv (graphLevel F.s₀ κ a b h) t = deriv (graphLevel F.s₀ κ a' b' h') t →
        deriv (fun t => graphLevel F.s₀ κ a b h t - graphLevel F.s₀ κ a' b' h' t) t = 0 :=
    fun {a b a' b' h h'} hh hh' {t} he => by
      rw [deriv_fun_sub (hsmooth a b hh t) (hsmooth a' b' hh' t)]
      exact sub_eq_zero.2 he
  -- the winding family and the last one
  have hxBC : ∀ {i j : Fin d} {u w : Circle},
      F.winding a (b + 1) i u = F.graphFamily L a (b + 1) (fun _ => wave v) j w →
      i = j ∧ u = w ∧ ∃ t, Circle.exp t = u ∧ Real.sin (t - φ) = 0 := by
    intro i j u w he
    rw [← hL.graphFamily_zero] at he
    obtain ⟨rfl, rfl⟩ := hL.eq_of_graphFamily_eq (f := 0) hzp hvp hz0 hv1 he
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    refine ⟨rfl, rfl, t, rfl, ?_⟩
    rw [hL.graphFamily_exp hzp, hL.graphFamily_exp hvp] at he
    have h0 := ((hL.isBand_windingBand i).injective (t, _) (t, _) (hz0 i t) (hv1 i t) he).1
    have h1 : A * Real.sin (t - φ) = 0 := (hwave t).symm.trans h0.symm
    exact (mul_eq_zero.1 h1).resolve_left hA.1.ne'
  refine
    { middle := hM
      last := hC
      crosses_middle := hxM
      crosses_last := hτ' (y := v) ?_ _ hC.isSmoothEmbedding hC.disjoint fun j => ?_
      crosses_winding_middle := ?_
      crosses_winding_last := ?_
      crosses_middle_last := ?_
      no_triple₃ := hLBM
      no_triple₂ := ?_
      no_triple₁ := ?_
      no_triple₀ := ?_ }
  · have h1 : ∀ x, |x| ≤ 1 → |A| * |x| < τ := fun x hx => by
      rw [abs_of_pos hA.1]
      exact (mul_le_of_le_one_right hA.1.le hx).trans_lt (hAτ.trans (half_lt_self hτ))
    simp [v, h1 _ (Real.abs_cos_le_one φ),
      h1 _ (Real.abs_sin_le_one φ)]
  · rw [← Circle.exp_surjective.range_comp (F.graphFamily L a (b + 1) _ j)]
    exact congrArg range (funext fun t => hL.graphFamily_exp hvp j t)
  · rw [← hL.graphFamily_zero]
    refine hL.crosses_graphFamily hzp hfp hz0 hf1 (fun _ => contDiff_const) hfs
      (fun j hj s h0 => ?_) fun θ hθ k hk hd => ?_
    · simp only [hfne j hj, Pi.zero_apply, zero_eq_neg, mul_eq_zero, hη.1.ne', false_or] at h0
      rw [hfne j hj, show deriv (fun s => -(η * Real.cos (s - ψ))) s = η * Real.sin (s - ψ) from
        ((((hasDerivAt_id s).sub_const ψ).cos.const_mul η).neg.congr_deriv (by simp)).deriv]
      simp only [deriv_const, Pi.zero_def, ne_eq, zero_eq_mul, hη.1.ne', false_or]
      intro hs
      linarith [Real.sin_sq_add_cos_sq (s - ψ), show Real.sin (s - ψ) ^ 2 = 0 by rw [hs]; ring,
        show Real.cos (s - ψ) ^ 2 = 0 by rw [h0]; ring]
    · refine (hBM hθ ⟨-k, by push_cast; simp only [Pi.zero_apply] at hk ⊢; linarith⟩).2 ?_
      have hfun : (fun t => 2 * π * stepTurns t + κ * (c * η) * dipHeight e t + (0 : ℝ)) =
          fun t => graphLevel F.s₀ κ a (b + 1) 0 t - graphLevel F.s₀ κ (a + 1) b (f F.μ) t :=
        funext fun t => by
          have := graphLevel_succ_sub F.s₀ κ a b (f F.μ) 0 t
          simp only [hfμ, Pi.zero_apply] at this ⊢
          linarith
      rw [hfun]
      exact hdiff contDiff_const (hfs F.μ) hd
  · rw [← hL.graphFamily_zero]
    refine hL.crosses_graphFamily hzp hvp hz0 hv1 (fun _ => contDiff_const)
      (fun _ => Isotopy.contDiff_wave v) (fun j hj s h0 => ?_) fun θ hθ k hk hd => ?_
    · simp only [Pi.zero_apply, hwave, zero_eq_mul, hA.1.ne', false_or] at h0
      rw [(hdwave s).deriv]
      simp only [Pi.zero_def, deriv_const, ne_eq, zero_eq_mul, hA.1.ne', false_or]
      intro hcos
      linarith [Real.sin_sq_add_cos_sq (s - φ), show Real.sin (s - φ) ^ 2 = 0 by rw [h0]; ring,
        show Real.cos (s - φ) ^ 2 = 0 by rw [hcos]; ring]
    · have hfun : (fun t => κ * (A * Real.sin (t - φ))) = fun t =>
          graphLevel F.s₀ κ a (b + 1) 0 t - graphLevel F.s₀ κ a (b + 1) (wave v) t :=
        funext fun t => by simp only [graphLevel, Pi.zero_apply, hwave]; ring
      have h1 := congrFun hfun θ
      have hsmall : |κ * (A * Real.sin (θ - φ))| < 1 := by
        rw [abs_mul, abs_of_pos hL.pos, ← hwave]
        exact (mul_le_of_le_one_left (abs_nonneg _) hL.le_one).trans_lt (hv1 F.μ θ)
      rw [Pi.zero_apply, ← h1] at hk
      rw [Pi.zero_apply] at hd
      obtain rfl : k = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hsmall
        nlinarith
      rw [Int.cast_zero, zero_mul, mul_eq_zero, or_iff_right hL.pos.ne', mul_eq_zero,
        or_iff_right hA.1.ne'] at hk
      have h2 : deriv (fun t => κ * (A * Real.sin (t - φ))) θ = 0 := by
        rw [hfun]
        exact hdiff contDiff_const (Isotopy.contDiff_wave v) hd
      rw [((((hasDerivAt_id' θ).sub_const φ).sin.const_mul A).const_mul κ).deriv] at h2
      simp [hA.1.ne', hL.pos.ne'] at h2
      linarith [Real.sin_sq_add_cos_sq (θ - φ), show Real.sin (θ - φ) ^ 2 = 0 by rw [hk]; ring,
        show Real.cos (θ - φ) ^ 2 = 0 by rw [h2]; ring]
  · refine hL.crosses_graphFamily hfp hvp hf1 hv1 hfs (fun _ => Isotopy.contDiff_wave v)
      (fun j hj s h0 => ?_) fun θ hθ k hk hd => ?_
    · rw [hfne j hj, hwave] at h0
      rw [hfne j hj, (hdwave s).deriv, show deriv (fun s => -(η * Real.cos (s - ψ))) s =
        η * Real.sin (s - ψ) from
        ((((hasDerivAt_id s).sub_const ψ).cos.const_mul η).neg.congr_deriv (by simp)).deriv]
      intro hd
      simp only at h0
      have e : η ^ 2 = A ^ 2 := by
        linear_combination (η * Real.sin (s - ψ) + A * Real.cos (s - φ)) * hd +
          (-(η * Real.cos (s - ψ)) + A * Real.sin (s - φ)) * h0 +
          A ^ 2 * Real.sin_sq_add_cos_sq (s - φ) - η ^ 2 * Real.sin_sq_add_cos_sq (s - ψ)
      exact hAη.ne' ((sq_eq_sq₀ hη.1.le hA.1.le).1 e)
    · have hr0 : ∀ t, |-(κ * wave v t)| < ξ := fun t => by
        rw [abs_neg, abs_mul, abs_of_pos hL.pos]
        exact ((mul_le_of_le_one_left (abs_nonneg _) hL.le_one).trans (hvA t)).trans_lt hAξ
      have hrd : ∀ t, HasDerivAt (fun t => -(κ * wave v t)) (-(κ * (A * Real.cos (t - φ)))) t :=
        fun t => ((hdwave t).const_mul κ).neg
      have hr1 : ∀ t, |deriv (fun t => -(κ * wave v t)) t| < ξ := fun t => by
        rw [(hrd t).deriv, abs_neg, abs_mul, abs_of_pos hL.pos, abs_mul, abs_of_pos hA.1]
        exact ((mul_le_of_le_one_left (mul_nonneg hA.1.le (abs_nonneg _)) hL.le_one).trans
          (mul_le_of_le_one_right hA.1.le (Real.abs_cos_le_one _))).trans_lt hAξ
      have hfun : (fun t => 2 * π * stepTurns t + κ * (c * η) * dipHeight e t +
          -(κ * wave v t)) = fun t => graphLevel F.s₀ κ a (b + 1) (wave v) t -
            graphLevel F.s₀ κ (a + 1) b (f F.μ) t := funext fun t => by
        have := graphLevel_succ_sub F.s₀ κ a b (f F.μ) (wave v) t
        simp only [hfμ] at this ⊢
        linarith
      refine (hmeets _ (fun t => (hrd t).differentiableAt) hr0 hr1 θ hθ ⟨-k, by
        have := congrFun hfun θ
        push_cast
        linarith⟩).2 ?_
      rw [hfun]
      exact hdiff (Isotopy.contDiff_wave v) (hfs F.μ) hd.symm
  · refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hxB⟩, hxC⟩ => ?_
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxB
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hxC
    obtain ⟨-, -, t, rfl, ht⟩ := hxBC hw.symm
    exact hzeros i t ht (hL.winding_exp i t ▸ hx)
  · refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hxM⟩, hxC⟩ => ?_
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxC
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hL.graphFamily_exp hvp] at hx hxM
    exact hthin i t _ ((hvA t).trans_lt hAs) ⟨hx, hxM⟩
  · refine eq_empty_of_forall_notMem fun x ⟨⟨hxB, hxM⟩, hxC⟩ => ?_
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hxB
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hxM
    obtain ⟨l, w', hw'⟩ := mem_iUnion.1 hxC
    obtain ⟨-, -, t, ht, hsin⟩ := hxBC hw'.symm
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
    obtain ⟨-, -, ⟨-, θ, hθu, hθ⟩ | ⟨-, k, hk⟩⟩ := hxBM hw.symm
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hθu.trans ht.symm)
      obtain ⟨h1, h2⟩ := abs_lt.1 hφ
      have hlt : |θ - φ| < 1 * π := by
        rw [abs_lt]
        rcases hθ with h | h <;> constructor <;> linarith [h.1, h.2, hδ.2]
      rw [show θ - φ = ((n + 2 * m : ℤ) : ℝ) * π by push_cast; linarith, abs_mul,
        abs_of_pos Real.pi_pos] at hlt
      have h3 : |((n + 2 * m : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt Real.pi_pos.le
      have h4 : n + 2 * m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      have h5 : ((n + 2 * m : ℤ) : ℝ) = 0 := by exact_mod_cast h4
      push_cast at h5
      rcases hθ with h | h <;> nlinarith [h.1, h.2, congrArg (· * π) h5]
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hk.trans ht.symm)
      have h1 : ((n + 2 * m - k : ℤ) : ℝ) * π = ψ + π / 2 - φ := by push_cast; linarith
      have h2 : ((n + 2 * m - k : ℤ) : ℝ) < 0 := by nlinarith
      have h3 : (-1 : ℝ) < ((n + 2 * m - k : ℤ) : ℝ) := by nlinarith
      norm_cast at h2 h3
      omega

end WindingFrame

end FloerAnalysis.Surgery
