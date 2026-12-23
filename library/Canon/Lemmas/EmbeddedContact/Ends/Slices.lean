/-
Slices of smooth functions on the cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm

/-!
# Slices

A smooth function of height and angle is a path of loops, and its derivative in the norm of loops
is the path of its partial derivative.

## Main definitions

* `EmbeddedContact.Ends.slice f s`: the loop at height `s`.
* `EmbeddedContact.Ends.IsPeriodicOn J f`: `f` is smooth and periodic at the heights in `J`.

## Main results

* `EmbeddedContact.Ends.hasDerivAt_slice`: the derivative of a path of slices.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

open Classical in
/-- The loop `f (s, ·)`, zero if this is no loop. -/
def slice (f : ℝ × ℝ → ℂ) (s : ℝ) : loops :=
  if h : (fun t => f (s, t)) ∈ loops then ⟨_, h⟩ else 0

theorem slice_congr {f g : ℝ × ℝ → ℂ} {s : ℝ} (h : ∀ t, f (s, t) = g (s, t)) :
    slice f s = slice g s := by
  classical
  exact congrArg (fun k : ℝ → ℂ => if h : k ∈ loops then (⟨k, h⟩ : loops) else 0) (funext h)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

theorem hasDerivAt_height {f : ℝ × ℝ → F} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s => f (s, z.2)) (fderiv ℝ f z (1, 0)) z.1 :=
  HasFDerivAt.comp_hasDerivAt (f := fun s => (s, z.2)) z.1 hf.hasFDerivAt
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))

theorem hasDerivAt_angle {f : ℝ × ℝ → F} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t => f (z.1, t)) (fderiv ℝ f z (0, 1)) z.2 :=
  HasFDerivAt.comp_hasDerivAt (f := fun t => (z.1, t)) z.2 hf.hasFDerivAt
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))

/-- The function `f` is smooth and of period one in the angle at the heights in `J`. -/
structure IsPeriodicOn (J : Set ℝ) (f : ℝ × ℝ → F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f {z | z.1 ∈ J}
  map_add_one (s t : ℝ) : s ∈ J → f (s, t + 1) = f (s, t)

variable {J : Set ℝ} {f : ℝ × ℝ → ℂ} {f' : ℝ × ℝ → F}

theorem isOpen_heights (hJ : IsOpen J) : IsOpen {z : ℝ × ℝ | z.1 ∈ J} := hJ.preimage continuous_fst

theorem IsPeriodicOn.contDiffAt (hf : IsPeriodicOn J f') (hJ : IsOpen J) {z : ℝ × ℝ}
    (hz : z.1 ∈ J) : ContDiffAt ℝ ∞ f' z :=
  hf.contDiffOn.contDiffAt ((isOpen_heights hJ).mem_nhds hz)

theorem IsPeriodicOn.differentiableAt (hf : IsPeriodicOn J f') (hJ : IsOpen J) {z : ℝ × ℝ}
    (hz : z.1 ∈ J) : DifferentiableAt ℝ f' z :=
  (hf.contDiffAt hJ hz).differentiableAt (by simp)

protected theorem IsPeriodicOn.add {g' : ℝ × ℝ → F} (hf : IsPeriodicOn J f')
    (hg : IsPeriodicOn J g') : IsPeriodicOn J fun z => f' z + g' z :=
  ⟨hf.contDiffOn.add hg.contDiffOn, fun s t hs => by
    rw [hf.map_add_one s t hs, hg.map_add_one s t hs]⟩

protected theorem IsPeriodicOn.clm_apply {A : ℝ × ℝ → F →L[ℝ] G} (hA : IsPeriodicOn J A)
    (hf : IsPeriodicOn J f') : IsPeriodicOn J fun z => A z (f' z) :=
  ⟨hA.contDiffOn.clm_apply hf.contDiffOn, fun s t hs => by
    rw [hA.map_add_one s t hs, hf.map_add_one s t hs]⟩

protected theorem IsPeriodicOn.neg (hf : IsPeriodicOn J f') : IsPeriodicOn J fun z => -f' z :=
  ⟨hf.contDiffOn.neg, fun s t hs => by rw [hf.map_add_one s t hs]⟩

theorem isPeriodicOn_const (c : F) : IsPeriodicOn J fun _ => c :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

theorem IsPeriodicOn.mem_loops (hf : IsPeriodicOn J f) (hJ : IsOpen J) {s : ℝ} (hs : s ∈ J) :
    (fun t => f (s, t)) ∈ loops :=
  ⟨contDiff_iff_contDiffAt.2 fun t => (hf.contDiffAt hJ hs).comp t
    (contDiff_prodMk_right s).contDiffAt, fun t => hf.map_add_one s t hs⟩

theorem slice_apply (hf : IsPeriodicOn J f) (hJ : IsOpen J) {s : ℝ} (hs : s ∈ J) (t : ℝ) :
    (slice f s : ℝ → ℂ) t = f (s, t) := by
  rw [slice, dif_pos (hf.mem_loops hJ hs)]

theorem slice_add {g : ℝ × ℝ → ℂ} (hf : IsPeriodicOn J f) (hg : IsPeriodicOn J g) (hJ : IsOpen J)
    {s : ℝ} (hs : s ∈ J) : slice (fun z => f z + g z) s = slice f s + slice g s := by
  refine Subtype.ext (funext fun t => ?_)
  rw [slice_apply (hf.add hg) hJ hs, ← slice_apply hf hJ hs, ← slice_apply hg hJ hs]
  rfl

theorem IsPeriodicOn.fderiv (hf : IsPeriodicOn J f') (hJ : IsOpen J) (v : ℝ × ℝ) :
    IsPeriodicOn J fun z => fderiv ℝ f' z v where
  contDiffOn := (hf.contDiffOn.fderiv_of_isOpen (isOpen_heights hJ) (by simp)).clm_apply
    contDiffOn_const
  map_add_one s t hs := by
    have h : (fun z => f' (z + (0, 1))) =ᶠ[𝓝 (s, t)] f' := by
      filter_upwards [(isOpen_heights hJ).mem_nhds (show (s, t).1 ∈ J from hs)] with z hz
      have := hf.map_add_one z.1 z.2 hz
      rwa [show z + (0, 1) = (z.1, z.2 + 1) by ext <;> simp]
    rw [← h.fderiv_eq, fderiv_comp_add_right]
    simp

/-- The second derivatives are symmetric. -/
theorem fderiv_fderiv_comm (hf : IsPeriodicOn J f') (hJ : IsOpen J) {z : ℝ × ℝ} (hz : z.1 ∈ J)
    (v w : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ f' z v) z w = fderiv ℝ (fun z => fderiv ℝ f' z w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f') z :=
    ((hf.contDiffAt hJ hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  have h := (hf.contDiffAt hJ hz).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top (a := 2)))
  simpa using h w v

/-- A continuous periodic function is uniformly close to its value at one height near it. -/
theorem IsPeriodicOn.eventually_norm_sub_le (hf : IsPeriodicOn J f') (hJ : IsOpen J) {s : ℝ}
    (hs : s ∈ J) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ σ in 𝓝 s, ∀ t, ‖f' (σ, t) - f' (s, t)‖ ≤ ε := by
  have h1 : ∀ᶠ σ in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1, ‖f' (σ, t) - f' (s, t)‖ ≤ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : ContinuousAt (fun z : ℝ × ℝ => ‖f' (z.1, z.2) - f' (s, z.2)‖) (s, t) := by
      have h2 : ContinuousAt (fun z : ℝ × ℝ => f' (s, z.2)) (s, t) :=
        ContinuousAt.comp (f := fun z : ℝ × ℝ => (s, z.2)) (hf.contDiffAt hJ hs).continuousAt
          (by fun_prop)
      exact ((hf.contDiffAt hJ (z := (s, t)) hs).continuousAt.sub h2).norm
    refine (hc.eventually_lt_const ?_).mono fun z hz => le_of_lt hz
    simpa using hε
  filter_upwards [h1, hJ.mem_nhds hs] with σ h2 hσ t
  have hp : Function.Periodic (fun t => f' (σ, t) - f' (s, t)) 1 := fun t => by
    dsimp only
    rw [hf.map_add_one σ t hσ, hf.map_add_one s t hs]
  obtain ⟨t', ht', htt⟩ := hp.exists_mem_Ico₀ one_pos t
  exact (congrArg norm htt).trans_le (h2 t' (Ico_subset_Icc_self ht'))

/-- **The derivative of a path of slices** is the path of the partial derivative. -/
theorem hasDerivAt_slice (hf : IsPeriodicOn J f) (hJ : IsOpen J) {s : ℝ} (hs : s ∈ J) :
    HasDerivAt (slice f) (slice (fun z => fderiv ℝ f z (1, 0)) s) s := by
  have hg := hf.fderiv hJ (1, 0)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hg.eventually_norm_sub_le hJ hs hε).and (hJ.mem_nhds hs))
  filter_upwards [Metric.ball_mem_nhds s hδ] with σ hσ
  refine norm_le_of_forall_le fun t => ?_
  have hd : ∀ x ∈ Metric.ball s δ, HasDerivWithinAt
      (fun x => f (x, t) - (x - s) • fderiv ℝ f (s, t) (1, 0))
      (fderiv ℝ f (x, t) (1, 0) - fderiv ℝ f (s, t) (1, 0)) (Metric.ball s δ) x := fun x hx => by
    have h1 : HasDerivAt (fun x => f (x, t)) (fderiv ℝ f (x, t) (1, 0)) x :=
      hasDerivAt_height (hf.differentiableAt hJ (z := (x, t)) (hball x hx).2)
    have h2 := ((hasDerivAt_id x).sub_const s).smul_const (fderiv ℝ f (s, t) (1, 0))
    rw [one_smul] at h2
    exact (h1.sub h2).hasDerivWithinAt
  have h := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => (hball x hx).1 t) (Metric.mem_ball_self hδ) hσ
  have e : ((slice f σ - slice f s - (σ - s) • slice (fun z => fderiv ℝ f z (1, 0)) s : loops) :
      ℝ → ℂ) t = f (σ, t) - f (s, t) - (σ - s) • fderiv ℝ f (s, t) (1, 0) := by
    rw [← slice_apply hf hJ (hball σ hσ).2, ← slice_apply hf hJ hs, ← slice_apply hg hJ hs]
    rfl
  rw [e]
  simpa [sub_right_comm] using h

theorem loopDeriv_slice (hf : IsPeriodicOn J f) (hJ : IsOpen J) {s : ℝ} (hs : s ∈ J) :
    loopDeriv (slice f s) = slice (fun z => fderiv ℝ f z (0, 1)) s := by
  refine Subtype.ext (funext fun t => ?_)
  rw [slice_apply (hf.fderiv hJ _) hJ hs]
  have h1 : (slice f s : ℝ → ℂ) = fun t => f (s, t) := funext (slice_apply hf hJ hs)
  exact (congrArg (deriv · t) h1).trans
    (hasDerivAt_angle (hf.differentiableAt hJ (z := (s, t)) hs)).deriv

/-- A path of slices is continuous. -/
theorem continuousOn_slice (hf : IsPeriodicOn J f) (hJ : IsOpen J) : ContinuousOn (slice f) J :=
  fun _ hs => (hasDerivAt_slice hf hJ hs).continuousAt.continuousWithinAt

end EmbeddedContact.Ends
