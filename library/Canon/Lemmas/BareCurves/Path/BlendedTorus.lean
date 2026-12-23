/-
A family of solid tori between the shifted conormal of a knot and its deformation.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Fold
import Canon.Lemmas.Manifold.CloseImmersion
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd

/-!
# Solid tori between the members of a deformation

The last member of a deformation of the shifted conormal of a knot is joined to another member by
tori that follow the deformation up to a distance, and beyond it a segment.  As the members approach
each other far out, at the scale of the distance, these tori are embedded there.

## Main definitions and results

* `BareCurves.polarPoint`: polar coordinates of the solid torus.
* `BareCurves.blendedTorus F r a b`: the tori between `F 1` and `F (1 - b)`, with the segment beyond
  the distance `exp r`.
* `BareCurves.exists_forall_scaled`: far out these tori are embedded.
-/

open ConifoldTransition Filter Function Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The point of the solid torus with the angle `x.1` whose second coordinate has the logarithm
`x.2.2 + i x.2.1`. -/
def polarPoint (x : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))

/-- Polar coordinates are smooth. -/
theorem contDiff_polarPoint : ContDiff ℝ ∞ polarPoint :=
  contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp

/-- Polar coordinates are an immersion. -/
theorem injective_fderiv_polarPoint (x : ℝ × ℝ × ℝ) : Injective (fderiv ℝ polarPoint x) := by
  have h1 : HasFDerivAt polarPoint _ x := hasFDerivAt_fst.prodMk
    (((Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd.snd).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd.fst).mul_const Complex.I)).cexp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [h1.fderiv] at hv
  obtain ⟨v₁, v₂, v₃⟩ := v
  obtain rfl : v₁ = 0 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp only [ContinuousLinearMap.prod_apply, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul, Prod.snd_zero] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (Complex.exp_ne_zero _)
  have h4 : v₃ = 0 := by simpa using congrArg Complex.re h3
  have h5 : v₂ = 0 := by simpa using congrArg Complex.im h3
  rw [h4, h5]
  rfl

/-- Near the unit covectors the retraction is smooth, with bounds. -/
theorem exists_bound_cotangentRetraction : ∃ ε > 0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 → ∀ z, ‖z - a‖ ≤ ε → z.1 ≠ 0 ∧
      ‖fderiv ℝ cotangentRetraction z‖ ≤ M ∧ ‖cotangentRetraction z - a‖ ≤ M * ‖z - a‖ := by
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | z.1 ≠ 0} :=
    isOpen_ne_fun continuous_fst continuous_const
  have hc : ContinuousOn (fderiv ℝ cotangentRetraction)
      {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | z.1 ≠ 0} := fun z hz =>
    ((contDiffAt_cotangentRetraction hz).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hK : IsCompact ({z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | 1 / 2 ≤ ‖z.1‖} ∩
      Metric.closedBall 0 2) :=
    (ProperSpace.isCompact_closedBall _ _).inter_left
      (isClosed_le continuous_const continuous_fst.norm)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono fun z hz h0 => by
    have h1 : 1 / 2 ≤ ‖z.1‖ := hz.1
    rw [h0, norm_zero] at h1
    norm_num at h1)
  have h1 : ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 → ∀ z, ‖z - a‖ ≤ 1 / 2 →
      z ∈ {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | 1 / 2 ≤ ‖z.1‖} ∩
        Metric.closedBall 0 2 := fun a ha ha' z hz => by
    have h2 : ‖z.1 - a.1‖ ≤ 1 / 2 := (norm_fst_le (z - a)).trans hz
    have h3 := norm_sub_norm_le a.1 z.1
    have h4 : ‖a‖ = 1 := by rw [Prod.norm_def, ha.1, ha', max_self]
    rw [norm_sub_rev, ha.1] at h3
    refine ⟨show 1 / 2 ≤ ‖z.1‖ by linarith, mem_closedBall_zero_iff.2 ?_⟩
    have h5 := norm_sub_norm_le z a
    linarith
  have h2 : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | 1 / 2 ≤ ‖z.1‖} ∩
      Metric.closedBall 0 2, z.1 ≠ 0 := fun z hz h0 => by
    have h1 : 1 / 2 ≤ ‖z.1‖ := hz.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  refine ⟨1 / 2, by norm_num, max M 0, le_max_right _ _, fun a ha ha' z hz => ⟨?_, ?_, ?_⟩⟩
  · exact h2 z (h1 a ha ha' z hz)
  · exact (hM z (h1 a ha ha' z hz)).trans (le_max_left _ _)
  · have h3 := (convex_closedBall a (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
      (f := cotangentRetraction) (C := max M 0) (𝕜 := ℝ) (fun y hy =>
        (contDiffAt_cotangentRetraction (h2 y (h1 a ha ha' y (mem_closedBall_iff_norm.1
          hy)))).differentiableAt (by simp)) (fun y hy => (hM y (h1 a ha ha' y
            (mem_closedBall_iff_norm.1 hy))).trans (le_max_left _ _))
      (Metric.mem_closedBall_self (by norm_num)) (mem_closedBall_iff_norm.2 hz)
    rwa [cotangentRetraction_eq ha] at h3

/-- Bounds for a product of a function with a vector. -/
theorem norm_smul_le_of_bounds {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Y → ℝ} {G : Y → V} {x : Y} {A η : ℝ}
    (hc : DifferentiableAt ℝ c x) (hG : DifferentiableAt ℝ G x) (h0 : |c x| ≤ A)
    (h1 : ‖fderiv ℝ c x‖ ≤ A) (h2 : ‖G x‖ ≤ η) (h3 : ‖fderiv ℝ G x‖ ≤ η) :
    DifferentiableAt ℝ (fun y => c y • G y) x ∧ ‖c x • G x‖ ≤ 2 * A * η ∧
      ‖fderiv ℝ (fun y => c y • G y) x‖ ≤ 2 * A * η := by
  have hA := (abs_nonneg _).trans h0
  have hη := (norm_nonneg _).trans h2
  refine ⟨hc.smul hG, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul h0 h2 (norm_nonneg _) hA]
  · rw [fderiv_fun_smul hc hG]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    nlinarith [mul_le_mul h0 h3 (norm_nonneg _) hA, mul_le_mul h1 h2 (norm_nonneg _) hA]

variable {β : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)} {δ c : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The difference of a torus from the first one in polar coordinates, moved back by the Liouville
flow. -/
def endDifference (F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (u : ℝ)
    (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  liouvilleFlow (-x.2.2) (F u (polarPoint x) - F 0 (polarPoint x))

/-- The difference is small far out, with its derivative. -/
theorem endDifference_le (h : IsTorusDeformation β γ δ C F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.2) : DifferentiableAt ℝ (endDifference F u) x ∧
      ‖endDifference F u x‖ ≤ max (C 0) (C 1) * Real.exp (-δ * x.2.2) ∧
      ‖fderiv ℝ (endDifference F u) x‖ ≤ max (C 0) (C 1) * Real.exp (-δ * x.2.2) := by
  have h1 : ContDiff ℝ ∞ fun x => F u (polarPoint x) - F 0 (polarPoint x) :=
    ((h.isProperSolidTorus u hu).1.comp contDiff_polarPoint).sub
      ((h.isProperSolidTorus 0 (by simp)).1.comp contDiff_polarPoint)
  have h2 : ContDiff ℝ ∞ (endDifference F u) :=
    h1.fst.prodMk (contDiff_snd.snd.neg.exp.smul h1.snd)
  refine ⟨h2.differentiable (by simp) x, ?_, ?_⟩
  · refine (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := endDifference F u)).symm.trans_le
      ((h.norm_le 0 u hu x.1 x.2.1 x.2.2 hx).trans ?_)
    gcongr
    exact le_max_left _ _
  · refine (norm_iteratedFDeriv_one _).symm.trans_le
      ((h.norm_le 1 u hu x.1 x.2.1 x.2.2 hx).trans ?_)
    gcongr
    exact le_max_right _ _

/-- The tori `F (1 - a b)` near the core and, far out, the segment from `F 1` to `F (1 - b)`. -/
def blendedTorus (F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (r a b : ℝ) (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (1 - Real.smoothTransition (Real.log ‖x.2‖ - r)) • F (1 - a * b) x +
    Real.smoothTransition (Real.log ‖x.2‖ - r) • ((1 - a) • F 1 x + a • F (1 - b) x)

/-- The cut-off function of the distance from the core is smooth. -/
theorem contDiff_smoothTransition_log {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ fun v : ℂ => Real.smoothTransition (Real.log ‖v‖ - r) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  by_cases hv : v = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds v one_pos] with z hz
    rw [hv, mem_ball_zero_iff] at hz
    exact Real.smoothTransition.zero_of_nonpos
      (by linarith [Real.log_nonpos (norm_nonneg z) hz.le])
  · exact Real.smoothTransition.contDiff.contDiffAt.comp v
      (((contDiffAt_norm ℝ hv).log (norm_ne_zero_iff.2 hv)).sub contDiffAt_const)

/-- The blended tori form a smooth family. -/
theorem contDiff_blendedTorus
    {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => F p.1 p.2) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => blendedTorus F r q.1 q.2.1 q.2.2 := by
  have h1 := (contDiff_smoothTransition_log hr).comp (contDiff_snd.snd.snd :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => q.2.2.2)
  have h2 : ∀ u : ℝ × ℝ × ℝ × ℂ → ℝ, ContDiff ℝ ∞ u →
      ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F (u q) q.2.2 := fun u hu =>
    hF.comp (hu.prodMk contDiff_snd.snd)
  exact ((contDiff_const.sub h1).smul (h2 _ (contDiff_const.sub
    (contDiff_fst.mul contDiff_snd.fst)))).add (h1.smul (((contDiff_const.sub contDiff_fst).smul
      (h2 _ contDiff_const)).add (contDiff_fst.smul (h2 _ (contDiff_const.sub
        contDiff_snd.fst)))))

/-- What the blended torus differs by from the unit conormal, in polar coordinates and moved back by
the Liouville flow. -/
def blendedRemainder (F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (T : ℝ → EuclideanSpace ℝ (Fin 4)) (c r a b : ℝ) (x : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  Real.exp (-x.2.2) • (0, c • T x.1) +
    ((1 - Real.smoothTransition (x.2.2 - r)) • endDifference F (1 - a * b) x +
      ((Real.smoothTransition (x.2.2 - r) * (1 - a)) • endDifference F 1 x +
        (Real.smoothTransition (x.2.2 - r) * a) • endDifference F (1 - b) x))

/-- The blended torus in polar coordinates. -/
theorem liouvilleFlow_blendedTorus (h0 : F 0 = displacedTorus γ T N N' c) (r a b : ℝ)
    (x : ℝ × ℝ × ℝ) : liouvilleFlow (-x.2.2) (blendedTorus F r a b (polarPoint x)) =
      unitConormalTorus γ N N' (x.1, x.2.1) + blendedRemainder F T c r a b x := by
  have h1 := IsKnotFrame.displacedTorus_deviation (γ := γ) (T := T) (e₁ := N) (e₂ := N') c x.1 x.2.1
    x.2.2
  have h2 : Real.log ‖(polarPoint x).2‖ = x.2.2 := by
    simp [polarPoint, Complex.norm_exp]
  have h3 : liouvilleFlow (-x.2.2) (F 0 (polarPoint x)) =
      unitConormalTorus γ N N' (x.1, x.2.1) + Real.exp (-x.2.2) • (0, c • T x.1) := by
    rw [h0, ← h1, add_sub_cancel]
    rfl
  rw [blendedRemainder, ← add_assoc, ← h3]
  simp only [blendedTorus, h2, endDifference]
  generalize F 0 (polarPoint x) = A₀
  generalize F 1 (polarPoint x) = A₁
  generalize F (1 - b) (polarPoint x) = A₂
  generalize F (1 - a * b) (polarPoint x) = A₃
  refine Prod.ext ?_ ?_
  · simp only [liouvilleFlow, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
    module
  · simp only [liouvilleFlow, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
    module

/-- The derivative of a function of the last coordinate. -/
theorem norm_fderiv_comp_snd_le {φ : ℝ → ℝ} {x : ℝ × ℝ × ℝ} (hφ : DifferentiableAt ℝ φ x.2.2) :
    DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => φ x.2.2) x ∧
      ‖fderiv ℝ (fun x : ℝ × ℝ × ℝ => φ x.2.2) x‖ ≤ |deriv φ x.2.2| := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => φ x.2.2) _ x :=
    hφ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).snd
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv, norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
  exact mul_le_one₀ (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _)
    (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × ℝ))

/-- **Far out the remainder is small**, with its derivative. -/
theorem exists_forall_blendedRemainder_le (h : IsTorusDeformation β γ δ C F)
    (hT : ContDiff ℝ ∞ T) (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s₁, 0 ≤ s₁ ∧
      ∀ r, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ × ℝ, |x.1| ≤ 10 → s₁ ≤ x.2.2 →
        DifferentiableAt ℝ (blendedRemainder F T c r a b) x ∧
          ‖blendedRemainder F T c r a b x‖ ≤ ε ∧
          ‖fderiv ℝ (blendedRemainder F T c r a b) x‖ ≤ ε := by
  obtain ⟨K, hK, hK'⟩ := Gauge.Uhlenbeck.exists_smoothTransition_deriv_le
  set m := max (C 0) (C 1)
  -- the field along the core
  let g (θ : ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, c • T θ)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk (hT.const_smul c)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-10 : ℝ)) (b := 10)).exists_bound_of_continuousOn
    (hg.continuous.norm.add (hg.continuous_fderiv (by simp)).norm).continuousOn
  have hM' : ∀ x : ℝ × ℝ × ℝ, |x.1| ≤ 10 → DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => g x.1) x ∧
      ‖g x.1‖ ≤ M ∧ ‖fderiv ℝ (fun x : ℝ × ℝ × ℝ => g x.1) x‖ ≤ M := fun x hx => by
    have h1 : ‖g x.1‖ + ‖fderiv ℝ g x.1‖ ≤ M := (le_abs_self _).trans (hM x.1 (abs_le.1 hx))
    have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => g x.1) _ x :=
      (hg.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
    refine ⟨h2.differentiableAt, by linarith [norm_nonneg (fderiv ℝ g x.1)], ?_⟩
    rw [h2.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ))).trans ?_)
    linarith [norm_nonneg (g x.1)]
  -- the choice of the distance
  have hlim : Tendsto (fun s : ℝ => 2 * Real.exp (-s) * M + 3 * (2 * (1 + K) *
      (m * Real.exp (-δ * s)))) atTop (𝓝 (2 * 0 * M + 3 * (2 * (1 + K) * (m * 0)))) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (-δ * s)) atTop (𝓝 0) := by
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop h.rate_pos)
      exact h2.congr fun s => by simp [neg_mul]
    exact ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).mul_const M).add
      (((h1.const_mul m).const_mul _).const_mul 3)
  simp only [mul_zero, zero_mul, add_zero] at hlim
  obtain ⟨s₁, hs₁, h0⟩ := ((hlim.eventually_lt_const hε).and (eventually_ge_atTop 0)).exists
  refine ⟨s₁, h0, fun r a ha b hb x hx hxs => ?_⟩
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hl := fun s => (⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ :
    Real.smoothTransition s ∈ Icc (0 : ℝ) 1)
  have h1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x.2.2 → |φ x.2.2| ≤ 1 →
      |deriv φ x.2.2| ≤ K → DifferentiableAt ℝ (fun y => φ y.2.2 • endDifference F u y) x ∧
        ‖φ x.2.2 • endDifference F u x‖ ≤ 2 * (1 + K) * (m * Real.exp (-δ * s₁)) ∧
        ‖fderiv ℝ (fun y => φ y.2.2 • endDifference F u y) x‖ ≤
          2 * (1 + K) * (m * Real.exp (-δ * s₁)) := fun u hu φ hφ h1 h2 => by
    obtain ⟨h3, h4, h5⟩ := endDifference_le h hu (h0.trans hxs)
    have hm : 0 ≤ m := by
      by_contra hm
      have := (norm_nonneg _).trans h4
      nlinarith [Real.exp_pos (-δ * x.2.2), mul_neg_of_neg_of_pos (not_le.1 hm)
        (Real.exp_pos (-δ * x.2.2))]
    have h6 : m * Real.exp (-δ * x.2.2) ≤ m * Real.exp (-δ * s₁) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [h.rate_pos])) hm
    obtain ⟨h7, h8⟩ := norm_fderiv_comp_snd_le hφ
    exact norm_smul_le_of_bounds h7 h3 (by linarith) (by linarith) (h4.trans h6) (h5.trans h6)
  have h2 : ∀ s, DifferentiableAt ℝ (fun s => Real.smoothTransition (s - r)) s := fun s =>
    (hd (s - r)).comp s (differentiableAt_id.sub_const r)
  have h3 : deriv (fun s => Real.smoothTransition (s - r)) x.2.2 =
    deriv Real.smoothTransition (x.2.2 - r) := deriv_comp_sub_const _ _ _
  have h4 := (hK' (x.2.2 - r)).1
  obtain ⟨h5, h6⟩ := hl (x.2.2 - r)
  obtain ⟨d₁, e₁, f₁⟩ := h1 (1 - a * b) ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2], by
      nlinarith [mul_nonneg ha.1 hb.1]⟩ (fun s => 1 - Real.smoothTransition (s - r))
    ((h2 _).const_sub 1) (abs_le.2 ⟨by linarith, by linarith⟩) (by
      rwa [deriv_const_sub, h3, abs_neg])
  obtain ⟨d₂, e₂, f₂⟩ := h1 1 (by simp) (fun s => Real.smoothTransition (s - r) * (1 - a))
    ((h2 _).mul_const _) (by
      rw [abs_mul, abs_of_nonneg h5, abs_of_nonneg (by linarith [ha.2])]
      nlinarith [ha.1, ha.2]) (by
      rw [deriv_mul_const (h2 _), h3, abs_mul, abs_of_nonneg (by linarith [ha.2] : 0 ≤ 1 - a)]
      nlinarith [ha.1, ha.2, abs_nonneg (deriv Real.smoothTransition (x.2.2 - r))])
  obtain ⟨d₃, e₃, f₃⟩ := h1 (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (fun s => Real.smoothTransition (s - r) * a) ((h2 _).mul_const _) (by
      rw [abs_mul, abs_of_nonneg h5, abs_of_nonneg ha.1]
      nlinarith [ha.1, ha.2]) (by
      rw [deriv_mul_const (h2 _), h3, abs_mul, abs_of_nonneg ha.1]
      nlinarith [ha.1, ha.2, abs_nonneg (deriv Real.smoothTransition (x.2.2 - r))])
  obtain ⟨h7, h8, h9⟩ := hM' x hx
  have h10 : DifferentiableAt ℝ (fun s : ℝ => Real.exp (-s)) x.2.2 := by fun_prop
  have h11 : Real.exp (-x.2.2) ≤ Real.exp (-s₁) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨h12, h13⟩ := norm_fderiv_comp_snd_le h10
  obtain ⟨d₀, e₀, f₀⟩ := norm_smul_le_of_bounds (A := Real.exp (-s₁)) h12 h7
    (by rwa [abs_of_pos (Real.exp_pos _)]) (h13.trans (by
      rw [deriv_exp (by fun_prop)]
      simpa using h11)) h8 h9
  have h14 : HasFDerivAt (blendedRemainder F T c r a b) _ x := d₀.hasFDerivAt.add
    (d₁.hasFDerivAt.add (d₂.hasFDerivAt.add d₃.hasFDerivAt))
  refine ⟨h14.differentiableAt, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans
      ((add_le_add_right (add_le_add_right (norm_add_le _ _) _) _).trans ?_))
    linarith
  · rw [h14.fderiv]
    refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans
      ((add_le_add_right (add_le_add_right (norm_add_le _ _) _) _).trans ?_))
    linarith

/-- The Liouville flow is a flow. -/
theorem liouvilleFlow_add (s t : ℝ) (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    liouvilleFlow (s + t) a = liouvilleFlow s (liouvilleFlow t a) := by
  simp only [liouvilleFlow, Real.exp_add, mul_smul]

/-- The retracted torus near the distance `exp s`, at that scale. -/
theorem cotangentRetraction_blendedTorus (h0 : F 0 = displacedTorus γ T N N' c) (r a b s : ℝ)
    (x : ℝ × ℝ × ℝ) :
    cotangentRetraction (blendedTorus F r a b (polarPoint ((0, 0, s) + x))) =
      liouvilleFlow s (liouvilleFlow x.2.2 (cotangentRetraction (unitConormalTorus γ N N'
        (x.1, x.2.1) + blendedRemainder F T c r a b ((0, 0, s) + x)))) := by
  have h1 := liouvilleFlow_blendedTorus h0 r a b ((0, 0, s) + x)
  have h2 : ((0, 0, s) + x : ℝ × ℝ × ℝ).2.2 = s + x.2.2 := rfl
  have h3 : ((0, 0, s) + x : ℝ × ℝ × ℝ).1 = x.1 := zero_add _
  have h4 : ((0, 0, s) + x : ℝ × ℝ × ℝ).2.1 = x.2.1 := zero_add _
  rw [h2, h3, h4] at h1
  rw [← h1, ← cotangentRetraction_liouvilleFlow, ← cotangentRetraction_liouvilleFlow,
    ← liouvilleFlow_add, ← liouvilleFlow_add]
  congr 1
  rw [add_neg_cancel]
  simp [liouvilleFlow]

/-- The cone over the unit conormal. -/
theorem liouvilleFlow_unitConormalTorus (s : ℝ) (x : ℝ × ℝ) :
    liouvilleFlow s (unitConormalTorus γ N N' x) =
      displacedTorus γ T N N' 0 (polarPoint (x.1, x.2, s)) := by
  have h1 := IsKnotFrame.displacedTorus_deviation (γ := γ) (T := T) (e₁ := N) (e₂ := N') 0 x.1 x.2 s
  rw [zero_smul, Prod.mk_zero_zero, smul_zero, sub_eq_zero] at h1
  rw [show (x.1, x.2) = x from rfl] at h1
  rw [← h1, ← liouvilleFlow_add, add_neg_cancel]
  simp [liouvilleFlow, polarPoint]

/-- An integer multiple of the period that is at most half a period is zero. -/
theorem eq_zero_of_abs_le_pi {k : ℤ} {t : ℝ} (h : t = k * (2 * Real.pi)) (ht : |t| ≤ Real.pi) :
    t = 0 := by
  have h1 : |(k : ℝ)| < 1 := by
    rw [h, abs_mul, abs_of_pos Real.two_pi_pos] at ht
    nlinarith [Real.pi_pos]
  have h2 : k = 0 := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h1
    exact Int.abs_lt_one_iff.1 h1
  rw [h, h2, Int.cast_zero, zero_mul]

/-- **Tori near the cone are embedded**, at the scale of the distance. -/
theorem exists_forall_close (hF : IsKnotFrame γ T N N') : ∃ ε > 0,
    ∀ p : ℝ × ℝ × ℝ → (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
      (∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10,
        DifferentiableAt ℝ p x ∧ ‖p x‖ ≤ ε ∧ ‖fderiv ℝ p x‖ ≤ ε) →
      ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10,
        |x.1 - y.1| ≤ Real.pi → |x.2.1 - y.2.1| ≤ Real.pi →
        (liouvilleFlow x.2.2 (cotangentRetraction (unitConormalTorus γ N N' (x.1, x.2.1) + p x)) =
          liouvilleFlow y.2.2 (cotangentRetraction (unitConormalTorus γ N N' (y.1, y.2.1) + p y)) →
            x = y) ∧
        Injective (fderiv ℝ (fun x => liouvilleFlow x.2.2 (cotangentRetraction
          (unitConormalTorus γ N N' (x.1, x.2.1) + p x))) x) := by
  let R (z : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) × ℝ) :=
    liouvilleFlow z.2 (cotangentRetraction z.1)
  let f (y : ℝ × ℝ × ℝ) : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) × ℝ :=
    (unitConormalTorus γ N N' (y.1, y.2.1), y.2.2)
  have hRf : R ∘ f = displacedTorus γ T N N' 0 ∘ polarPoint := funext fun y => by
    simp only [comp_apply, R, f]
    rw [cotangentRetraction_eq (hF.unitConormalTorus_mem _).1,
      liouvilleFlow_unitConormalTorus (T := T)]
  have hf : ContDiff ℝ 1 f := by
    have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => unitConormalTorus γ N N' (y.1, y.2.1) :=
      hF.contDiff_unitConormalTorus.comp (contDiff_fst.prodMk contDiff_snd.fst)
    exact (h1.prodMk contDiff_snd.snd).of_le (by simp)
  have hR : ∀ y, ContDiffAt ℝ 1 R (f y) := fun y => by
    have h1 : ContDiffAt ℝ ∞ (fun z : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) × ℝ =>
        cotangentRetraction z.1) (f y) :=
      (contDiffAt_cotangentRetraction (b := (f y).1) (fst_ne_zero
        (hF.unitConormalTorus_mem _).1)).comp (f y) contDiffAt_fst
    exact (h1.fst.prodMk (contDiffAt_snd.exp.smul h1.snd)).of_le (by simp)
  have hd : ∀ y, Injective (fderiv ℝ (R ∘ f) y) := fun y => by
    rw [hRf, fderiv_comp y (((hF.contDiff_displacedTorus 0).differentiable (by simp)) _)
      (contDiff_polarPoint.differentiable (by simp) _)]
    exact (hF.injective_fderiv_displacedTorus 0 _).comp (injective_fderiv_polarPoint y)
  let B := Metric.closedBall (0 : ℝ × ℝ × ℝ) 10
  let Q : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    B ×ˢ B ∩ ({q | |q.1.1 - q.2.1| ≤ Real.pi} ∩ {q | |q.1.2.1 - q.2.2.1| ≤ Real.pi})
  have hQ : IsCompact Q := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_le ?_ continuous_const).inter (isClosed_le ?_ continuous_const)) <;> fun_prop
  obtain ⟨ε, hε, h⟩ := Manifold.exists_pos_forall_injective_of_close (convex_closedBall 0 10) hf
    (fun y _ => hR y) (fun y _ => hd y) hQ inter_subset_left fun q hq hqq => by
      have h1 : displacedTorus γ T N N' 0 (polarPoint q.1) =
          displacedTorus γ T N N' 0 (polarPoint q.2) :=
        (congrFun hRf q.1).symm.trans (hqq.trans (congrFun hRf q.2))
      obtain ⟨-, h2, k, hk⟩ := hF.displacedTorus_eq h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h3 : q.1.2.2 = q.2.2.2 := by simpa using congrArg Complex.re hn
      have h4 : q.1.2.1 - q.2.2.1 = n * (2 * Real.pi) := by
        have h5 := congrArg Complex.im hn
        simp at h5
        linarith
      exact Prod.ext (sub_eq_zero.1 (eq_zero_of_abs_le_pi hk hq.2.1))
        (Prod.ext (sub_eq_zero.1 (eq_zero_of_abs_le_pi h4 hq.2.2)) h3)
  refine ⟨ε, hε, fun p hp x hx y hy h1 h2 => ?_⟩
  have h3 := h (fun x => (p x, 0)) fun x hx => by
    obtain ⟨h4, h5, h6⟩ := hp x hx
    refine ⟨h4.prodMk (differentiableAt_const _), ?_, ?_⟩
    · rwa [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    · rw [(h4.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) x)).fderiv,
        ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact h6
  have h4 := (h3 (x, y) ⟨⟨hx, hy⟩, h1, h2⟩).1
  have h5 := (h3 (x, x) ⟨⟨hx, hx⟩, by simp [Real.pi_pos.le]⟩).2 rfl
  simp only [R, f, Prod.mk_add_mk, add_zero] at h4 h5
  exact ⟨h4, h5⟩

/-- Each angle is up to a period within half a period of a given one. -/
theorem exists_abs_add_sub_le (t t₀ : ℝ) : ∃ k : ℤ, |t + k * (2 * Real.pi) - t₀| ≤ Real.pi := by
  refine ⟨-round ((t - t₀) / (2 * Real.pi)), ?_⟩
  have h1 := abs_sub_round ((t - t₀) / (2 * Real.pi))
  have h2 : t + (-round ((t - t₀) / (2 * Real.pi)) : ℤ) * (2 * Real.pi) - t₀ =
      ((t - t₀) / (2 * Real.pi) - round ((t - t₀) / (2 * Real.pi))) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [h2, abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

/-- The tori of a deformation are periodic. -/
theorem apply_add_period (h : IsTorusDeformation β γ δ C F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (θ : ℝ) (v : ℂ) (k : ℤ) : F u (θ + k * (2 * Real.pi), v) = F u (θ, v) :=
  ((show Periodic (fun θ => F u (θ, v)) (2 * Real.pi) from fun θ =>
    (h.isProperSolidTorus u hu).2.1 θ v).int_mul k) θ

/-- The blended tori are periodic. -/
theorem blendedTorus_add_period (h : IsTorusDeformation β γ δ C F) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (r θ : ℝ) (v : ℂ) (k : ℤ) :
    blendedTorus F r a b (θ + k * (2 * Real.pi), v) = blendedTorus F r a b (θ, v) := by
  simp only [blendedTorus]
  rw [apply_add_period h ⟨by nlinarith [ha.1, ha.2, hb.1, hb.2], by
      nlinarith [mul_nonneg ha.1 hb.1]⟩, apply_add_period h (by simp),
    apply_add_period h ⟨by linarith [hb.2], by linarith [hb.1]⟩]

/-- A point off the core in polar coordinates, with any choice of the angles. -/
theorem polarPoint_add_eq (x : ℝ × ℂ) (hx : x.2 ≠ 0) (s : ℝ) (k j : ℤ) :
    polarPoint ((0, 0, s) + (x.1 + k * (2 * Real.pi), x.2.arg + j * (2 * Real.pi),
      Real.log ‖x.2‖ - s)) = (x.1 + k * (2 * Real.pi), x.2) := by
  refine Prod.ext (zero_add _) ?_
  have h1 : ((0, 0, s) + (x.1 + k * (2 * Real.pi), x.2.arg + j * (2 * Real.pi),
      Real.log ‖x.2‖ - s) : ℝ × ℝ × ℝ).2.2 = Real.log ‖x.2‖ := add_sub_cancel _ _
  have h2 : ((0, 0, s) + (x.1 + k * (2 * Real.pi), x.2.arg + j * (2 * Real.pi),
      Real.log ‖x.2‖ - s) : ℝ × ℝ × ℝ).2.1 = x.2.arg + j * (2 * Real.pi) := zero_add _
  simp only [polarPoint, h1, h2]
  have h3 : (Real.log ‖x.2‖ : ℂ) + ((x.2.arg + j * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      Complex.log x.2 + j * (2 * Real.pi * Complex.I) := by
    rw [Complex.log]
    push_cast
    ring
  rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hx]

/-- **The blended tori at the scale of the distance**: near each distance far out they are close to
the cone over the unit conormal. -/
theorem exists_forall_scaled (h : IsTorusDeformation β γ δ C F) : ∃ s₁, 0 ≤ s₁ ∧
    ∀ r, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ s, s₁ ≤ s →
      ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10,
        (blendedTorus F r a b (polarPoint ((0, 0, s) + x))).1 ≠ 0 ∧
        (3 / 4 * Real.exp x.2.2 ≤ ‖(liouvilleFlow (-s) (cotangentRetraction
          (blendedTorus F r a b (polarPoint ((0, 0, s) + x))))).2‖ ∧
        ‖(liouvilleFlow (-s) (cotangentRetraction
          (blendedTorus F r a b (polarPoint ((0, 0, s) + x))))).2‖ ≤ 5 / 4 * Real.exp x.2.2) ∧
        Injective (fderiv ℝ (fun x => liouvilleFlow (-s) (cotangentRetraction
          (blendedTorus F r a b (polarPoint ((0, 0, s) + x))))) x) ∧
        ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10, |x.1 - y.1| ≤ Real.pi →
          |x.2.1 - y.2.1| ≤ Real.pi →
          cotangentRetraction (blendedTorus F r a b (polarPoint ((0, 0, s) + x))) =
            cotangentRetraction (blendedTorus F r a b (polarPoint ((0, 0, s) + y))) → x = y := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  obtain ⟨ε₁, hε₁, hclose⟩ := exists_forall_close hF
  obtain ⟨ε₂, hε₂, M, hM0, hM⟩ := exists_bound_cotangentRetraction
  have hε : 0 < min ε₁ (min ε₂ (4 * (M + 1))⁻¹) := by positivity
  obtain ⟨s₀, hs₀, hrem⟩ := exists_forall_blendedRemainder_le h hF.contDiff_tangent c hε
  refine ⟨s₀ + 10, by positivity, fun r a ha b hb s hs x hx => ?_⟩
  let p (x : ℝ × ℝ × ℝ) := blendedRemainder F T c r a b ((0, 0, s) + x)
  have hp : ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) 10,
      DifferentiableAt ℝ p x ∧ ‖p x‖ ≤ min ε₁ (min ε₂ (4 * (M + 1))⁻¹) ∧
        ‖fderiv ℝ p x‖ ≤ min ε₁ (min ε₂ (4 * (M + 1))⁻¹) := fun x hx => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at hx
    obtain ⟨h1, h2, h3⟩ := hrem r a ha b hb ((0, 0, s) + x) (by
      rw [Prod.fst_add, zero_add]
      exact hx.1) (by
      change s₀ ≤ s + x.2.2
      linarith [(abs_le.1 hx.2.2).1])
    refine ⟨h1.comp x ((differentiableAt_const _).add differentiableAt_id), h2, ?_⟩
    rwa [fderiv_comp_add_left]
  have hrep : ∀ x : ℝ × ℝ × ℝ, liouvilleFlow (-s) (cotangentRetraction
      (blendedTorus F r a b (polarPoint ((0, 0, s) + x)))) = liouvilleFlow x.2.2
        (cotangentRetraction (unitConormalTorus γ N N' (x.1, x.2.1) + p x)) := fun x => by
    rw [cotangentRetraction_blendedTorus h0, ← liouvilleFlow_add, neg_add_cancel]
    simp [liouvilleFlow, p]
  have hcl := hclose p fun x hx => ⟨(hp x hx).1, (hp x hx).2.1.trans (min_le_left _ _),
    (hp x hx).2.2.trans (min_le_left _ _)⟩
  have h2 := (hp x hx).2.1
  obtain ⟨h4, h5⟩ := hF.unitConormalTorus_mem (x.1, x.2.1)
  obtain ⟨h6, -, h7⟩ := hM _ h4 h5 (unitConormalTorus γ N N' (x.1, x.2.1) + p x) (by
    rw [add_sub_cancel_left]
    exact h2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨?_, ?_, ?_, fun y hy h1 h2 h3 => (hcl x hx y hy h1 h2).1 ?_⟩
  · have h3 := congrArg Prod.fst (liouvilleFlow_blendedTorus h0 r a b ((0, 0, s) + x))
    simp only [liouvilleFlow, Prod.fst_add, Prod.snd_add, zero_add] at h3
    rw [h3]
    exact h6
  · rw [add_sub_cancel_left] at h7
    have h8 : ‖cotangentRetraction (unitConormalTorus γ N N' (x.1, x.2.1) + p x) -
        unitConormalTorus γ N N' (x.1, x.2.1)‖ ≤ 1 / 4 := by
      refine h7.trans ((mul_le_mul_of_nonneg_left (h2.trans ((min_le_right _ _).trans
        (min_le_right _ _))) hM0).trans ?_)
      rw [mul_inv, ← mul_assoc, mul_comm M, mul_assoc, ← div_eq_mul_inv M]
      have : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    have h9 := (norm_snd_le _).trans h8
    rw [Prod.snd_sub] at h9
    have h10 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans h9)
    rw [h5] at h10
    rw [hrep]
    simp only [liouvilleFlow, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    have h11 := Real.exp_pos x.2.2
    constructor <;> nlinarith
  · simp only [hrep]
    exact (hcl x hx x hx (by simp [Real.pi_pos.le]) (by simp [Real.pi_pos.le])).2
  · rw [← hrep, ← hrep, h3]

end BareCurves
