/-
A Hermitian metric glued from those of two pieces.
-/
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric

/-!
# Gluing two Hermitian metrics

A surface covered by two pieces, each identified holomorphically with an open set of a surface
with a Hermitian metric, has a Hermitian metric that is the transported one where only one piece
is present and is bounded by the sum of the two where both are.

## Main results

* `FloerAnalysis.Stab.exists_hermitianMetric_gluing`: the glued metric.
-/

open Bundle Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  (f : OpenPartialHomeomorph S S') (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
  (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

omit [RiemannSurface S] [RiemannSurface S'] in
include hf hf' in
/-- The derivatives of a local biholomorphism and of its inverse. -/
theorem biholomorphism_derivative :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
      (∀ y ∈ f.target, Function.Bijective (planeDeriv f.symm y) ∧
        ∀ v : ℂ, planeDeriv f.symm y (Complex.I * v) = Complex.I * planeDeriv f.symm y v) ∧
      ∀ x ∈ f.source, ∀ v : ℂ, planeDeriv f.symm (f x) (planeDeriv f x v) = v := by
  have hr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source := fun x hx =>
    ⟨(hf x hx).1, ((hf x hx).2.restrict_scalars ℝ).of_le le_top⟩
  have hr' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target := fun x hx =>
    ⟨(hf' x hx).1, ((hf' x hx).2.restrict_scalars ℝ).of_le le_top⟩
  have hmd : f.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hr.mdifferentiableOn (by simp), hr'.mdifferentiableOn (by simp)⟩
  exact ⟨hr', fun y hy => ⟨hmd.symm.mfderiv_bijective hy, fun v =>
    HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
      ((hf'.mdifferentiableOn (by simp)).mdifferentiableAt (f.open_target.mem_nhds hy)) v⟩,
    fun x hx v => ContinuousLinearMap.ext_iff.1 (hmd.symm_comp_deriv hx) v⟩

/-- Symmetric positive forms of the plane for which multiplication by `i` is an isometry. -/
private def invariantForms : Set (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  {B | (∀ v w : ℂ, B v w = B w v) ∧ (∀ v : ℂ, v ≠ 0 → 0 < B v v) ∧
    ∀ v w : ℂ, B (Complex.I * v) (Complex.I * w) = B v w}

/-- These forms are a convex set. -/
private theorem convex_invariantForms : Convex ℝ invariantForms := by
  intro B ⟨hs, hp, hi⟩ B' ⟨hs', hp', hi'⟩ a b ha hb₀ hab
  refine ⟨fun v w => ?_, fun v hv => ?_, fun v w => ?_⟩
  · simp [hs v w, hs' v w]
  · have h1 := hp v hv
    have h2 := hp' v hv
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp_all
    · positivity
  · simp [hi v w, hi' v w]

/-- The unit disc of such a form is bounded. -/
private theorem isVonNBounded_of_mem_invariantForms {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hB : B ∈ invariantForms) : Bornology.IsVonNBounded ℝ {v : ℂ | B v v < 1} := by
  obtain ⟨hs, hp, hI⟩ := hB
  have h1 : 0 < B 1 1 := hp _ one_ne_zero
  refine (NormedSpace.isVonNBounded_ball ℝ ℂ (Real.sqrt (1 / B 1 1))).subset fun v hv => ?_
  rw [mem_ofPred_eq, eq_mul_re_of_invariant B hs hI,
    show ((starRingEnd ℂ) v * v).re = Complex.normSq v by
      rw [Complex.normSq_apply]; simp [Complex.mul_re],
    mul_comm, ← lt_div_iff₀ h1] at hv
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_def]
  exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg v) hv

omit [RiemannSurface S'] in
include hf hf' in
/-- A transported form is symmetric, positive and invariant. -/
private theorem pullbackForm_mem_invariantForms
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : IsInvariantI g) {y : S'} (hy : y ∈ f.target) :
    pullbackForm g f.symm y ∈ invariantForms := by
  obtain ⟨hb, hI⟩ := (biholomorphism_derivative f hf hf').2.1 y hy
  set D : ℂ →L[ℝ] ℂ := planeDeriv f.symm y with hD
  refine ⟨fun v w => g.symm _ _ _, fun v hv => g.pos _ _ fun h => hv (hb.1 ?_), fun v w => ?_⟩
  · exact h.trans (map_zero D).symm
  · rw [pullbackForm_apply, pullbackForm_apply]
    exact (congrArg₂ (fun a b => g.inner (f.symm y) a b) (hI v) (hI w)).trans (hg _ _ _)

omit [RiemannSurface S'] in
include hf hf' in
/-- The transported form at an image is the form at the point. -/
theorem pullbackForm_symm_apply
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) {x : S}
    (hx : x ∈ f.source) (v w : ℂ) :
    pullbackForm g f.symm (f x) (planeDeriv f x v) (planeDeriv f x w) = g.inner x v w := by
  rw [pullbackForm_apply]
  refine (congrArg₂ (fun a b => g.inner (f.symm (f x)) a b)
    ((biholomorphism_derivative f hf hf').2.2 x hx v)
    ((biholomorphism_derivative f hf hf').2.2 x hx w)).trans ?_
  rw [f.left_inv hx]

variable {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace ℂ S₂] [RiemannSurface S₂]
  (f₂ : OpenPartialHomeomorph S₂ S') (hf₂ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂ f₂.source)
  (hf₂' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f₂.symm f₂.target)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
  (g₂ : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S₂ => TangentSpace 𝓘(ℝ, ℂ) p)

/-- The forms at `y` allowed by the two pieces. -/
private def gluingForms (y : S') : Set (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  {B | B ∈ invariantForms ∧
    (y ∈ f.target → y ∉ f₂.target → B = pullbackForm g f.symm y) ∧
    (y ∉ f.target → y ∈ f₂.target → B = pullbackForm g₂ f₂.symm y) ∧
    (y ∈ f.target → y ∈ f₂.target →
      ∀ v : ℂ, B v v ≤ pullbackForm g f.symm y v v + pullbackForm g₂ f₂.symm y v v)}

omit [RiemannSurface S'] in
/-- They are a convex set. -/
private theorem convex_gluingForms (y : S') : Convex ℝ (gluingForms f f₂ g g₂ y) := by
  rintro B ⟨hB, h1, h2, h3⟩ B' ⟨hB', h1', h2', h3'⟩ a b ha hb hab
  refine ⟨convex_invariantForms hB hB' ha hb hab, fun h h' => ?_, fun h h' => ?_,
    fun h h' v => ?_⟩
  · rw [h1 h h', h1' h h']
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    show a * _ + b * _ = _
    rw [← add_mul, hab, one_mul]; rfl
  · rw [h2 h h', h2' h h']
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    show a * _ + b * _ = _
    rw [← add_mul, hab, one_mul]; rfl
  · refine (add_le_add (mul_le_mul_of_nonneg_left (h3 h h' v) ha)
      (mul_le_mul_of_nonneg_left (h3' h h' v) hb)).trans (le_of_eq ?_)
    rw [← add_mul, hab, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
include hf hf' hf₂ hf₂' in
/-- **Gluing two Hermitian metrics.**  The glued metric is the transported one where only one
piece is present, and at most the sum of the two where both are. -/
theorem exists_hermitianMetric_gluing [SigmaCompactSpace S']
    (hcov : ∀ y, y ∈ f.target ∨ y ∈ f₂.target) (hg : IsInvariantI g) (hg₂ : IsInvariantI g₂) :
    ∃ g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p,
      IsInvariantI g' ∧
      (∀ x ∈ f.source, f x ∉ f₂.target → ∀ v w : ℂ,
        g'.inner (f x) (planeDeriv f x v) (planeDeriv f x w) = g.inner x v w) ∧
      (∀ x ∈ f₂.source, f₂ x ∉ f.target → ∀ v w : ℂ,
        g'.inner (f₂ x) (planeDeriv f₂ x v) (planeDeriv f₂ x w) = g₂.inner x v w) ∧
      ∀ y ∈ f.target, y ∈ f₂.target → ∀ v : ℂ,
        g'.inner y v v ≤ pullbackForm g f.symm y v v + pullbackForm g₂ f₂.symm y v v := by
  have hnn : ∀ {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}, B ∈ invariantForms → ∀ v : ℂ, 0 ≤ B v v := by
    intro B hB v
    rcases eq_or_ne v 0 with rfl | hv
    · exact (map_zero (B 0)).ge
    · exact (hB.2.1 v hv).le
  have hloc : ∀ y₀ : S', ∃ U ∈ 𝓝 y₀, ∃ B : S' → ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
        (fun y : S' => TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
          (E := fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) y
          (B y)) U ∧ ∀ y ∈ U, B y ∈ gluingForms f f₂ g g₂ y := by
    intro y₀
    rcases hcov y₀ with hy₀ | hy₀
    · refine ⟨f.target, f.open_target.mem_nhds hy₀, pullbackForm g f.symm,
        fun y hy => (contMDiffAt_pullbackForm g ((biholomorphism_derivative f hf hf').1.contMDiffAt
          (f.open_target.mem_nhds hy))).contMDiffWithinAt, fun y hy =>
        ⟨pullbackForm_mem_invariantForms f hf hf' g hg hy, fun _ _ => rfl,
          fun h => absurd hy h, fun _ h v => ?_⟩⟩
      exact le_add_of_nonneg_right (hnn (pullbackForm_mem_invariantForms f₂ hf₂ hf₂' g₂ hg₂ h) v)
    · refine ⟨f₂.target, f₂.open_target.mem_nhds hy₀, pullbackForm g₂ f₂.symm,
        fun y hy => (contMDiffAt_pullbackForm g₂
          ((biholomorphism_derivative f₂ hf₂ hf₂').1.contMDiffAt
            (f₂.open_target.mem_nhds hy))).contMDiffWithinAt, fun y hy =>
        ⟨pullbackForm_mem_invariantForms f₂ hf₂ hf₂' g₂ hg₂ hy, fun _ h => absurd hy h,
          fun _ _ => rfl, fun h _ v => ?_⟩⟩
      exact le_add_of_nonneg_left (hnn (pullbackForm_mem_invariantForms f hf hf' g hg h) v)
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := ⊤)
    (fun y : S' => TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ)
    (fun y => gluingForms f f₂ g g₂ y) (fun y => convex_gluingForms f f₂ g g₂ y) hloc
  refine ⟨⟨fun y => σ y, fun y v w => (hσ y).1.1 v w, fun y v hv => (hσ y).1.2.1 v hv,
    fun y => isVonNBounded_of_mem_invariantForms (hσ y).1, σ.contMDiff⟩,
    fun y v w => (hσ y).1.2.2 v w, fun x hx hn v w => ?_, fun x hx hn v w => ?_,
    fun y hy hy' v => (hσ y).2.2.2 hy hy' v⟩
  · exact (congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B (planeDeriv f x v) (planeDeriv f x w))
      ((hσ (f x)).2.1 (f.map_source hx) hn)).trans (pullbackForm_symm_apply f hf hf' g hx v w)
  · exact (congrArg (fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => B (planeDeriv f₂ x v) (planeDeriv f₂ x w))
      ((hσ (f₂ x)).2.2.1 hn (f₂.map_source hx))).trans
      (pullbackForm_symm_apply f₂ hf₂ hf₂' g₂ hx v w)

end FloerAnalysis.Stab
