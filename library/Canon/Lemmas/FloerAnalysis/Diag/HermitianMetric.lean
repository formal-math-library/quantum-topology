/-
Hermitian metrics on Riemann surfaces.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Hermitian metrics on Riemann surfaces

The flat inner product of the plane, pulled back to the tangent spaces by a chart, is invariant
under multiplication by `i`, because the changes of charts are holomorphic.  A partition of unity
glues these local metrics, so a σ-compact Riemann surface has a smooth Riemannian metric for
which multiplication by `i` is an isometry: the metric of a Kähler form.

## Main results

* `FloerAnalysis.Diag.exists_hermitianMetric`: such a metric exists.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace FloerAnalysis.Diag

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The bilinear form `Re (conj u * v) = u.re * v.re + u.im * v.im` on the plane. -/
private def flatForm : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.reCLM + Complex.imCLM.smulRight Complex.imCLM

/-- The formula of the bilinear form. -/
private theorem flatForm_apply (u v : ℂ) : flatForm u v = u.re * v.re + u.im * v.im := by
  simp [flatForm]

/-- Multiplication by `i` is an isometry of the flat inner product of the plane. -/
private theorem flatForm_mul_I (u v : ℂ) :
    flatForm (Complex.I * u) (Complex.I * v) = flatForm u v := by
  simp only [flatForm_apply, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  ring

/-- The flat inner product is positive. -/
private theorem flatForm_pos {v : ℂ} (hv : v ≠ 0) : 0 < flatForm v v := by
  rw [flatForm_apply, ← Complex.normSq_apply]
  exact Complex.normSq_pos.2 hv

/-- The symmetric positive forms on a tangent plane of which multiplication by `i` is an
isometry. -/
private def hermitianForms : Set (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  {B | (∀ v w : ℂ, B v w = B w v) ∧ (∀ v : ℂ, v ≠ 0 → 0 < B v v) ∧
    ∀ v w : ℂ, B (Complex.I * v) (Complex.I * w) = B v w}

/-- The derivative at `y` of the chart at `x₀`, as a map of the plane. -/
private def chartDerivative (x₀ y : S) : ℂ →L[ℝ] ℂ :=
  (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).continuousLinearMapAt ℝ y

/-- The pullback of the flat inner product by the derivative of the chart at `x₀`. -/
private def localForm (x₀ y : S) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  flatForm.bilinearComp (chartDerivative x₀ y) (chartDerivative x₀ y)

/-- The symmetric positive `i`-invariant forms are a convex set. -/
private theorem convex_hermitianForms : Convex ℝ hermitianForms := by
  intro B ⟨hs, hp, hi⟩ B' ⟨hs', hp', hi'⟩ a b ha hb hab
  refine ⟨fun v w => ?_, fun v hv => ?_, fun v w => ?_⟩
  · simp [hs v w, hs' v w]
  · have h1 := hp v hv
    have h2 := hp' v hv
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp_all
    · positivity
  · simp [hi v w, hi' v w]

/-- A symmetric positive `i`-invariant form is a multiple of the flat one, so its unit disc is
bounded. -/
private theorem isVonNBounded_setOf_lt_one {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hB : B ∈ hermitianForms) :
    Bornology.IsVonNBounded ℝ {v : ℂ | B v v < 1} := by
  obtain ⟨hs, hp, hI⟩ := hB
  have h1 : 0 < B 1 1 := hp _ one_ne_zero
  have hi : B Complex.I Complex.I = B 1 1 := by simpa using hI 1 1
  have hc : B 1 Complex.I = 0 := by
    have h := hI 1 Complex.I
    rw [mul_one, Complex.I_mul_I, map_neg, hs Complex.I 1] at h
    linarith
  have key : ∀ v : ℂ, B v v = Complex.normSq v * B 1 1 := by
    intro v
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
      simp [Complex.real_smul]]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hi, hc, hs Complex.I 1]
    rw [Complex.normSq_apply]
    ring
  refine (NormedSpace.isVonNBounded_ball ℝ ℂ (Real.sqrt (1 / B 1 1))).subset fun v hv => ?_
  rw [mem_ofPred_eq, key, ← lt_div_iff₀ h1] at hv
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_def]
  exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg v) hv

/-- The local form is symmetric, positive and `i`-invariant on the domain of its chart. -/
private theorem localForm_mem {x₀ y : S} (hy : y ∈ (chartAt ℂ x₀).source) :
    localForm x₀ y ∈ hermitianForms := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ with he
  have hy' : y ∈ e.baseSet := hy
  have heI : ∀ v : ℂ, chartDerivative x₀ y (Complex.I * v) =
      Complex.I * chartDerivative x₀ y v := by
    intro v
    change e.linearMapAt ℝ y (Complex.I * v) = Complex.I * e.linearMapAt ℝ y v
    rw [e.coe_linearMapAt_of_mem hy']
    exact ComplexStructurePath.trivializationAt_smul_I hy v
  refine ⟨fun v w => ?_, fun v hv => flatForm_pos fun h0 => hv ?_, fun v w => ?_⟩
  · simp [localForm, ContinuousLinearMap.bilinearComp_apply, flatForm_apply,
      mul_comm]
  · have h := e.symmL_continuousLinearMapAt (R := ℝ) hy' v
    change e.continuousLinearMapAt ℝ y v = 0 at h0
    rw [← h, h0, map_zero]
    rfl
  · simp only [localForm, ContinuousLinearMap.bilinearComp_apply, heI]
    exact flatForm_mul_I _ _

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A σ-compact Riemann surface has a smooth Riemannian metric for which multiplication by `i`
is an isometry. -/
theorem exists_hermitianMetric [SigmaCompactSpace S] :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p,
      ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w := by
  have hloc : ∀ x₀ : S, ∃ U ∈ 𝓝 x₀,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) ∞
        (fun y : S => TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
          (E := fun x : S => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ)
          y (localForm x₀ y)) U ∧ ∀ y ∈ U, localForm x₀ y ∈ hermitianForms := by
    intro x₀
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ with he
    refine ⟨(chartAt ℂ x₀).source, (chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀),
      ?_, fun y hy => localForm_mem hy⟩
    rw [Trivialization.contMDiffOn_section_iff
      (trivializationAt (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) x₀)
      (chartAt ℂ x₀).open_source (fun z hz => by simpa [hom_trivializationAt_baseSet] using hz)]
    refine (contMDiffOn_const (c := flatForm)).congr (fun z hz => ?_)
    have hz' : z ∈ e.baseSet := hz
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, localForm,
      chartDerivative, Trivialization.linearMapAt_apply, TangentSpace, hz, ← he,
      ContinuousLinearMap.bilinearComp_apply]
    exact congrArg₂ (fun a b => flatForm a b) (e.continuousLinearMapAt_symmL hz' v)
      (e.continuousLinearMapAt_symmL hz' w)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := ⊤)
    (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ)
    (fun _ => hermitianForms) (fun _ => convex_hermitianForms)
    (fun x₀ => let ⟨U, hU, h, h'⟩ := hloc x₀; ⟨U, hU, localForm x₀, h, h'⟩)
  exact ⟨⟨fun x => s x, fun x v w => (hs x).1 v w, fun x v hv => (hs x).2.1 v hv,
    fun x => isVonNBounded_setOf_lt_one (hs x), s.contMDiff⟩, fun x v w => (hs x).2.2 v w⟩

end FloerAnalysis.Diag
