/-
Lifts of simplices to circle bundles.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.ChernSimons.CircleLevel.Logarithm
import Canon.Lemmas.CobordismLow.CW.DiscLift
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lifts of simplices to circle bundles

Simplices of the base of a principal bundle lift; a smooth simplex of the base of a smooth circle
bundle lifts smoothly, and two smooth lifts differ by a logarithm that is smooth inside.

## Main results

* `CircleLevel.exists_lift`, `CircleLevel.exists_smooth_lift`, `CircleLevel.exists_phase`.
-/

open Set Filter Manifold MulOpposite Bundle
open scoped ContDiff Topology

noncomputable section

namespace CircleLevel

variable {k : ℕ}

/-- A continuous map of the simplex to the base of a principal bundle lifts. -/
theorem exists_lift {G P X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P]
    [TopologicalSpace X] [MulAction G P] {q : P → X} (h : IsPrincipalBundle G q)
    {f : (Fin k → ℝ) → X} (hf : ContinuousOn f (affineSimplex k)) :
    ∃ L : (Fin k → ℝ) → P, Continuous L ∧ ∀ x ∈ affineSimplex k, q (L x) = f x := by
  obtain ⟨L, hL, hq⟩ := CobordismLow.exists_lift_closedBall h (f := f ∘ retract)
    (hf.comp_continuous continuous_retract retract_mem).continuousOn
  refine ⟨fun x => L ⟨retract x, mem_closedBall_zero_iff.2 (norm_le_one (retract_mem x))⟩,
    hL.comp (continuous_retract.subtype_mk _), fun x hx => (hq _).trans ?_⟩
  exact congrArg f ((congrArg retract (retract_of_mem hx)).trans (retract_of_mem hx))

variable {X : Type} [TopologicalSpace X] {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] (hP : P.IsSmooth IX (𝓡 1) IP)

include hP in
/-- The action moves a smooth family of points smoothly. -/
theorem contMDiffAt_smul {s : (Fin k → ℝ) → P.E} {g : (Fin k → ℝ) → Circle} {x : Fin k → ℝ}
    (hs : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) IP ∞ s x) (hg : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) (𝓡 1) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, Fin k → ℝ) IP ∞ (fun y => op (g y) • s y) x :=
  (hP.contMDiff_smul (s x, g x)).comp x (hs.prodMk hg)

include hP in
/-- A continuous lift of a smooth map differs from a smooth one by a phase. -/
theorem exists_lift_near {g : (Fin k → ℝ) → X} (hg : ContMDiff 𝓘(ℝ, Fin k → ℝ) IX ∞ g)
    {L : (Fin k → ℝ) → P.E} (hL : Continuous L) {y : Fin k → ℝ} (hy : P.proj (L y) = g y) :
    ∃ (W : Set (Fin k → ℝ)) (θ : (Fin k → ℝ) → ℝ) (σ : (Fin k → ℝ) → P.E)
      (e : Trivialization Circle P.proj), IsOpen W ∧ y ∈ W ∧ ContinuousOn θ W ∧
        ContMDiffOn 𝓘(ℝ, Fin k → ℝ) IP ∞ σ W ∧ W ⊆ g ⁻¹' e.baseSet ∧
        (∀ p ∈ e.source, ∀ c : Circle, (e (op c • p)).2 = (e p).2 * c) ∧
        ContMDiffOn IP (IX.prod (𝓡 1)) ∞ e e.source ∧
        ∀ z ∈ W, P.proj (L z) = g z → L z = op (Circle.exp (θ z)) • σ z := by
  obtain ⟨e, hb, he, hes, hesymm⟩ := hP.exists_trivialization (g y)
  set W₀ : Set (Fin k → ℝ) := g ⁻¹' e.baseSet ∩ L ⁻¹' e.source
  have hW₀ : IsOpen W₀ :=
    (e.open_baseSet.preimage hg.continuous).inter (e.open_source.preimage hL)
  have hy₀ : y ∈ W₀ := ⟨hb, e.mem_source.2 (hy.symm ▸ hb)⟩
  set u : (Fin k → ℝ) → Circle := fun z => (e (L z)).2
  have hu : ContinuousOn u W₀ :=
    continuous_snd.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn.comp hL.continuousOn
        fun z (hz : z ∈ W₀) => hz.2)
  have hcoe : ∀ a : Circle, Continuous fun c : Circle => ((a * c : Circle) : ℂ) := fun a =>
    contMDiff_circle_coe.continuous.comp (continuous_const_mul a)
  set W : Set (Fin k → ℝ) := W₀ ∩ u ⁻¹' {c | (((u y)⁻¹ * c : Circle) : ℂ) ∈ Complex.slitPlane}
  have hW : IsOpen W := hu.isOpen_inter_preimage hW₀
    (Complex.isOpen_slitPlane.preimage (hcoe _))
  have hyW : y ∈ W := ⟨hy₀, by simp [Complex.one_mem_slitPlane]⟩
  refine ⟨W, fun z => Complex.arg (u y : ℂ) + Complex.arg (((u y)⁻¹ * u z : Circle) : ℂ),
    fun z => e.toOpenPartialHomeomorph.symm (g z, 1), e, hW, hyW, ?_, ?_, fun z hz => hz.1.1, he,
    hes, fun z hz hLz => ?_⟩
  · refine continuousOn_const.add fun z hz => ?_
    have hc : ContinuousWithinAt (fun z => (((u y)⁻¹ * u z : Circle) : ℂ)) W z :=
      (hcoe _).continuousAt.comp_continuousWithinAt ((hu.mono inter_subset_left) z hz)
    exact (Complex.continuousAt_arg hz.2).comp_continuousWithinAt (f := fun z =>
      (((u y)⁻¹ * u z : Circle) : ℂ)) hc
  · exact hesymm.comp (hg.contMDiffOn.prodMk contMDiffOn_const) fun z hz => e.mem_target.2 hz.1.1
  · simp only [Circle.exp_add, Circle.exp_arg, mul_inv_cancel_left]
    rw [← P.symm_mk_eq_smul he hz.1.1]
    exact ((congrArg e.toOpenPartialHomeomorph.symm
      (Prod.ext (hLz.symm.trans (e.coe_fst hz.1.2).symm) rfl : (g z, u z) = e (L z))).trans
        (e.toOpenPartialHomeomorph.left_inv hz.1.2)).symm

include hP in
/-- A smooth map of the coordinate space to the base lifts smoothly over the simplex. -/
theorem exists_smooth_lift {g : (Fin k → ℝ) → X} (hg : ContMDiff 𝓘(ℝ, Fin k → ℝ) IX ∞ g)
    (hb : letI : MulAction Circle P.E :=
        MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle Circle P.proj) :
    ∃ s : (Fin k → ℝ) → P.E, ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s ∧
      ∀ x ∈ affineSimplex k, P.proj (s x) = g x := by
  let : MulAction Circle P.E := MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
  obtain ⟨L₀, hL₀, hπ⟩ := CobordismLow.exists_lift_closedBall hb
    (f := fun y : Fin k → ℝ => g ((2 : ℝ) • y))
    (hg.continuous.comp (continuous_const_smul _)).continuousOn
  let clip : (Fin k → ℝ) → Fin k → ℝ := fun y => (max 2 ‖y‖)⁻¹ • y
  have hclip : Continuous clip := ((continuous_const.max continuous_norm).inv₀
    fun y => (lt_of_lt_of_le two_pos (le_max_left _ _)).ne').smul continuous_id
  have hclip1 : ∀ y, clip y ∈ Metric.closedBall (0 : Fin k → ℝ) 1 := fun y => by
    have hpos : (0 : ℝ) < max 2 ‖y‖ := lt_of_lt_of_le two_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_le_one₀ hpos]
    exact le_max_right _ _
  set L : (Fin k → ℝ) → P.E := fun y => L₀ ⟨clip y, hclip1 y⟩
  have hL : Continuous L := hL₀.comp (hclip.subtype_mk _)
  have hLg : ∀ y, ‖y‖ ≤ 2 → P.proj (L y) = g y := fun y hy => by
    refine (hπ _).trans (congrArg g ?_)
    show (2 : ℝ) • ((max 2 ‖y‖)⁻¹ • y) = y
    rw [max_eq_left hy, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  choose W θ σ e hW hyW hθ hσ hWb he hes hLσ using fun y : Metric.ball (0 : Fin k → ℝ) 2 =>
    exists_lift_near hP hg hL (hLg y.1 (mem_ball_zero_iff.1 y.2).le)
  set U : Metric.ball (0 : Fin k → ℝ) 2 → Set (Fin k → ℝ) := fun i => W i ∩ Metric.ball 0 2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin k → ℝ)
    (Metric.isClosed_closedBall (x := (0 : Fin k → ℝ)) (ε := 3 / 2)) U
    (fun i => (hW i).inter Metric.isOpen_ball) fun y hy => by
      have hy2 : y ∈ Metric.ball (0 : Fin k → ℝ) 2 :=
        Metric.closedBall_subset_ball (by norm_num) hy
      exact mem_iUnion.2 ⟨⟨y, hy2⟩, hyW ⟨y, hy2⟩, hy2⟩
  set Θ : (Fin k → ℝ) → ℝ := fun z => ∑ᶠ i, ρ i z • θ i z
  set s : (Fin k → ℝ) → P.E := fun z => op (Circle.exp (-Θ z)) • L z
  have hs : ∀ z, ‖z‖ < 3 / 2 → ContMDiffAt 𝓘(ℝ, Fin k → ℝ) IP ∞ s z := by
    intro z hz
    have hz2 : z ∈ Metric.ball (0 : Fin k → ℝ) 2 :=
      mem_ball_zero_iff.2 (hz.trans (by norm_num))
    set i₀ : Metric.ball (0 : Fin k → ℝ) 2 := ⟨z, hz2⟩
    have hz0 : z ∈ W i₀ := hyW i₀
    have hterm : ∀ i, z ∈ tsupport (ρ i) →
        ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, ℝ) ∞ (fun w => θ i w - θ i₀ w) z := by
      intro i hi
      have hzi : z ∈ W i := (hρ i hi).1
      have hn : W i ∩ W i₀ ∩ Metric.ball 0 2 ∈ 𝓝 z :=
        inter_mem (inter_mem ((hW i).mem_nhds hzi) ((hW i₀).mem_nhds hz0))
          (Metric.isOpen_ball.mem_nhds hz2)
      refine contMDiffAt_iff_contDiffAt.2 (contDiffAt_of_exp
        (((hθ i).continuousAt ((hW i).mem_nhds hzi)).sub
          ((hθ i₀).continuousAt ((hW i₀).mem_nhds hz0))) ?_)
      have hsrc : σ i z ∈ (e i₀).source ∧ σ i₀ z ∈ (e i₀).source := by
        have h1 := hLσ i z hzi (hLg z (mem_ball_zero_iff.1 hz2).le)
        have h2 := hLσ i₀ z hz0 (hLg z (mem_ball_zero_iff.1 hz2).le)
        constructor <;> refine (e i₀).mem_source.2 ?_
        · rw [← P.proj_smul (op (Circle.exp (θ i z))), ← h1, hLg z (mem_ball_zero_iff.1 hz2).le]
          exact hWb i₀ hz0
        · rw [← P.proj_smul (op (Circle.exp (θ i₀ z))), ← h2, hLg z (mem_ball_zero_iff.1 hz2).le]
          exact hWb i₀ hz0
      have hsi := (hσ i).contMDiffAt ((hW i).mem_nhds hzi)
      have hs0 := (hσ i₀).contMDiffAt ((hW i₀).mem_nhds hz0)
      have hei : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) (𝓡 1) ∞ (fun w => (e i₀ (σ i w)).2) z :=
        contMDiffAt_snd.comp z
          (((hes i₀).contMDiffAt ((e i₀).open_source.mem_nhds hsrc.1)).comp z hsi)
      have he0 : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) (𝓡 1) ∞ (fun w => (e i₀ (σ i₀ w)).2) z :=
        contMDiffAt_snd.comp z
          (((hes i₀).contMDiffAt ((e i₀).open_source.mem_nhds hsrc.2)).comp z hs0)
      refine (he0.mul hei.inv).congr_of_eventuallyEq ?_
      filter_upwards [hn] with w hw
      have h1 := hLσ i w hw.1.1 (hLg w (mem_ball_zero_iff.1 hw.2).le)
      have h2 := hLσ i₀ w hw.1.2 (hLg w (mem_ball_zero_iff.1 hw.2).le)
      have hm : ∀ p : P.E, ∀ c : Circle, op c • p = L w → p ∈ (e i₀).source := fun p c hc =>
        (e i₀).mem_source.2 (by
          rw [← P.proj_smul (op c), hc, hLg w (mem_ball_zero_iff.1 hw.2).le]
          exact hWb i₀ hw.1.2)
      have key := congrArg (fun p => (e i₀ p).2) (h1.symm.trans h2)
      simp only [he i₀ _ (hm _ _ h1.symm), he i₀ _ (hm _ _ h2.symm)] at key
      show Circle.exp (θ i w - θ i₀ w) = _
      rw [Circle.exp_sub, div_eq_mul_inv, mul_inv_eq_iff_eq_mul]
      show Circle.exp (θ i w) = (e i₀ (σ i₀ w)).2 * (e i₀ (σ i w)).2⁻¹ * Circle.exp (θ i₀ w)
      rw [mul_right_comm, ← key, mul_comm (e i₀ (σ i w)).2, mul_inv_cancel_right]
    have hsum := ρ.contMDiffAt_finsum (g := fun i w => θ i w - θ i₀ w) hterm
    refine (contMDiffAt_smul hP ((hσ i₀).contMDiffAt ((hW i₀).mem_nhds hz0))
      ((contMDiff_circleExp _).comp z hsum.neg)).congr_of_eventuallyEq ?_
    have hn : W i₀ ∩ Metric.ball 0 (3 / 2) ∈ 𝓝 z :=
      inter_mem ((hW i₀).mem_nhds hz0) (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
    filter_upwards [hn] with w hw
    have hw2 : ‖w‖ ≤ 2 := (mem_ball_zero_iff.1 hw.2).le.trans (by norm_num)
    have hsub : (∑ᶠ i, ρ i w • (θ i w - θ i₀ w)) = Θ w - θ i₀ w := by
      have hf : (Function.support fun i => ρ i w).Finite := ρ.locallyFinite.point_finite w
      have h1 : θ i₀ w = ∑ᶠ i, ρ i w * θ i₀ w := by
        rw [← finsum_mul' _ _ hf, ρ.sum_eq_one (Metric.ball_subset_closedBall hw.2), one_mul]
      conv_rhs => rw [h1]
      simp only [Θ, smul_eq_mul]
      rw [← finsum_sub_distrib (hf.subset fun i hi => left_ne_zero_of_mul hi)
        (hf.subset fun i hi => left_ne_zero_of_mul hi)]
      exact finsum_congr fun i => mul_sub _ _ _
    show s w = _
    simp only [Function.comp_apply, hsub, s]
    rw [hLσ i₀ w hw.1 (hLg w hw2), smul_smul, ← op_mul, ← Circle.exp_add,
      show -(Θ w - θ i₀ w) = θ i₀ w + -Θ w by ring]
  let χ : ContDiffBump (0 : Fin k → ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  have hh : ∀ y : Fin k → ℝ, ‖χ y • y‖ < 3 / 2 := fun y => by
    by_cases hy : ‖y‖ < 3 / 2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) hy
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 hy), zero_smul, norm_zero]
      norm_num
  refine ⟨fun y => s (χ y • y), fun y => ?_, fun x hx => ?_⟩
  · have hc : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (fun y => χ y • y) y :=
      contMDiffAt_iff_contDiffAt.2 (χ.contDiff.contDiffAt.smul contDiffAt_id)
    exact (hs _ (hh y)).comp (f := fun y => χ y • y) y hc
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (norm_le_one hx))
    show P.proj (s (χ x • x)) = g x
    rw [h1, one_smul]
    show P.proj (op (Circle.exp (-Θ x)) • L x) = g x
    rw [P.proj_smul, hLg x ((norm_le_one hx).trans one_le_two)]

include hP in
/-- Two smooth lifts over the simplex differ by a phase that is smooth inside. -/
theorem exists_phase {s s' : (Fin k → ℝ) → P.E} (hs : ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s)
    (hs' : ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s')
    (h : ∀ x ∈ affineSimplex k, P.proj (s' x) = P.proj (s x)) :
    ∃ θ : (Fin k → ℝ) → ℝ, Continuous θ ∧
      (∀ x ∈ affineSimplex k, s' x = op (Circle.exp (θ x)) • s x) ∧
      ∀ x ∈ interior (affineSimplex k), ContDiffAt ℝ ∞ θ x := by
  classical
  set φ : (Fin k → ℝ) → Circle := fun x =>
    if hx : x ∈ affineSimplex k then (P.exists_smul_eq (h x hx).symm).choose else 1
  have hφ : ∀ x ∈ affineSimplex k, op (φ x) • s x = s' x := fun x hx => by
    simp only [φ, dif_pos hx]
    exact (P.exists_smul_eq (h x hx).symm).choose_spec
  have hloc : ∀ x ∈ affineSimplex k,
      ContMDiffWithinAt 𝓘(ℝ, Fin k → ℝ) (𝓡 1) ∞ φ (affineSimplex k) x := by
    intro x hx
    obtain ⟨e, hb, he, hes, -⟩ := hP.exists_trivialization (P.proj (s x))
    have h1 : s x ∈ e.source := e.mem_source.2 hb
    have h2 : s' x ∈ e.source := e.mem_source.2 ((h x hx).symm ▸ hb)
    have hf : ∀ t : (Fin k → ℝ) → P.E, ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ t → t x ∈ e.source →
        ContMDiffAt 𝓘(ℝ, Fin k → ℝ) (𝓡 1) ∞ (fun z => (e (t z)).2) x := fun t ht htx =>
      contMDiffAt_snd.comp x ((hes.contMDiffAt (e.open_source.mem_nhds htx)).comp x (ht x))
    have hev : ∀ᶠ z in 𝓝[affineSimplex k] x, φ z = (e (s z)).2⁻¹ * (e (s' z)).2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hs.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h1))] with z hz hzs
      rw [← hφ z hz, he (s z) hzs (φ z), inv_mul_cancel_left]
    exact ((hf s hs h1).inv.mul (hf s' hs' h2)).contMDiffWithinAt.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hx)
  obtain ⟨θ, hθ, hθe⟩ := exists_log_of_continuousOn fun x hx => (hloc x hx).continuousWithinAt
  refine ⟨θ, hθ, fun x hx => by rw [hθe x hx, hφ x hx], fun x hx => ?_⟩
  refine contDiffAt_of_exp hθ.continuousAt ?_
  refine ((hloc x (interior_subset hx)).contMDiffAt
    (mem_interior_iff_mem_nhds.1 hx)).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with z hz using hθe z hz

end CircleLevel
