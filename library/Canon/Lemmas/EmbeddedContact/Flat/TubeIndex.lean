/-
The Conley–Zehnder index of a closed orbit and the normal form of its linearised flow.
-/
import Canon.Lemmas.EmbeddedContact.Flat.LoopIndex
import Canon.Lemmas.EmbeddedContact.Flat.OrbitType
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.EmbeddedContact.Index.PlanarShear
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LeafMaps
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.FormAlongMap

/-!
# The index of a closed orbit and its normal form

In a contact tube the Conley–Zehnder indices of the covers of the orbit, in the frame of the tube,
are those of the linear flow of the tube.  They do not change along a path of linear flows without
periodic solutions.

## Main result

* `EmbeddedContact.Flat.IsContactTube.eq_conleyZehnderIndex`: the indices of an orbit are those of
  the normal form of its linearised flow.
-/

open Complex Manifold3 Set
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat.IsContactTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The value of a smooth form on continuous vector fields along a map is continuous. -/
private theorem continuousAt_form {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) {X : Type*} [TopologicalSpace X] {f : X → M} {x₀ : X}
    {v : X → Fin k → EuclideanSpace ℝ (Fin 3)} (hf : ContinuousAt f x₀)
    (hv : ∀ i, ContinuousAt (fun x => (⟨f x, v x i⟩ : TangentBundle (𝓡 3) M)) x₀) :
    ContinuousAt (fun x => η (f x) (v x)) x₀ := by
  let w (x : X) (i : Fin k) : EuclideanSpace ℝ (Fin 3) :=
    tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) (v x i)
  have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) × (Fin k → EuclideanSpace ℝ (Fin 3)) =>
      Manifold.formInChartB (𝓡 3) (f x₀) η p.1 p.2) (extChartAt (𝓡 3) (f x₀) (f x₀), w x₀) :=
    (Manifold.contDiffAt_form_apply (n := 0) (((hη (f x₀)).contDiffAt
      (extChartAt_target_mem_nhds (f x₀))).of_le (by simp)).fst'
        fun i => (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) i).contDiffAt.snd').continuousAt
  have h2 : ContinuousAt w x₀ := continuousAt_pi.2 fun i =>
    ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3)) _).1 (hv i)).2
  refine (h1.comp (x := x₀) (f := fun x => (extChartAt (𝓡 3) (f x₀) (f x), w x))
    (((continuousAt_extChartAt (f x₀)).comp hf).prodMk h2)).congr ?_
  filter_upwards [hf (extChartAt_source_mem_nhds (I := 𝓡 3) (f x₀))] with x hx
  have h4 (u : EuclideanSpace ℝ (Fin 3)) : tangentCoordChange (𝓡 3) (f x₀) (f x) (f x)
      (tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) u) = u :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  refine Eq.trans (congrArg (fun y : M => η y fun i =>
    tangentCoordChange (𝓡 3) (f x₀) y y (w x i)) ((extChartAt (𝓡 3) (f x₀)).left_inv hx)) ?_
  exact congrArg (η (f x)) (funext fun i => h4 (v x i))

variable {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α)
  {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ} (h : IsContactTube α T ρ Ψ H)
include hα h

/-- The derivative of the contact form along the axis. -/
private theorem extDeriv_axis (t : ℝ) (u v : ℝ × ℂ) :
    Manifold.extDeriv (𝓡 3) α (Ψ (t, 0)) ![modelDeriv Ψ (t, 0) u, modelDeriv Ψ (t, 0) v] =
      u.2.re * v.2.im - u.2.im * v.2.re := by
  refine (h.extDeriv_apply (h.norm_axis_lt t) (hα.1.differentiableWithinAt _) u v).trans ?_
  rw [h.fderiv_zero]
  simp [Complex.inner]
  ring

omit hα in
/-- The vectors of the tube along the axis. -/
private theorem continuous_modelDeriv (u : ℝ × ℂ) :
    Continuous fun t : ℝ => (⟨Ψ (t, 0), modelDeriv Ψ (t, 0) u⟩ : TangentBundle (𝓡 3) M) := by
  have h1 := (Manifold.contMDiffOn_mfderiv_along (I := 𝓡 3)
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const) h.contMDiffOn
    (ξ := fun _ => u) fun p _ => (contMDiffAt_vectorSpace_iff_contDiffAt.2
      contDiffAt_const).contMDiffWithinAt).continuousOn
  exact h1.comp_continuous (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop) h.norm_axis_lt

/-- The linearised Reeb flow from a point of the axis on. -/
private theorem flowDifferential_axis [T2Space M] {φ : ℝ → M → M} (hφ : IsReebFlow α φ)
    (hT : T ≠ 0) {Φ : ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v) (I * hessian H t (Φ t v)) t) (t a σ : ℝ) (v : ℂ) :
    flowDifferential φ t (Ψ (a, 0)) (modelDeriv Ψ (a, 0) (σ, Φ a v)) =
      modelDeriv Ψ (t + a, 0) (σ, Φ (t + a) v) := by
  have h1 (t : ℝ) : modelDeriv Ψ (t, 0) (1, 0) = Reeb.field hα (Ψ (t, 0)) := by
    have h2 := (h.eventually_modelDeriv hα t).self_of_nhds
    rwa [reebField, gradient_axis h.contDiff (h.fderiv_zero t), h.apply_zero, mul_zero,
      inner_zero_right, zero_div, add_zero, sub_zero, inv_one, one_smul] at h2
  have h2 (t : ℝ) := h.flowDifferential_eq hα hφ hT hΦ0
    (fun t v => by simpa only [gradient_quadraticPart h.contDiff] using hΦ t v) t v
  have h3 (w : ℂ) : (σ, w) = σ • (1, 0) + (0, w) := by simp
  rw [h3, h3, map_add, map_add, map_add, map_smul, map_smul, map_smul, h1, h1,
    flowDifferential_field hα hφ, ← h2 (t + a), flowDifferential_add hα hφ, h.flow_apply hα hφ, h2,
    flow_trajectory hα hφ h.isReebTrajectory]

variable [T2Space M] {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The index of an orbit is that of the linear flow of the tube. -/
private theorem eq_conleyZehnderIndex_hessian (hΨ : IsReebOrbit α (fun t => Ψ (t, 0)) T)
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hψ : ∀ t, ψ (Ψ (t, 0)) = modelDeriv Ψ (t, 0) (0, 1)) {k : ℕ} {n : ℤ}
    (hn : HasOrbitIndex α J ψ (range fun t => Ψ (t, 0)) k n) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦc : Continuous Φ)
    (hΦi : ∀ t, Function.Injective (Φ t))
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v) (I * hessian H t (Φ t v)) t) :
    n = conleyZehnderIndex Φ (k * T) := by
  obtain ⟨-, -, hpos, -, hJ, φ, γ, τ, hφ, hγ, hC, -, rfl⟩ := hn
  obtain ⟨hτ, a, ha⟩ := exists_shift hα hΨ hγ hC
  rw [hτ]
  -- the second vector of the frame
  choose q hq using fun t => (h.bijective_modelDeriv hα t).2 (J (Ψ (t, 0)) (ψ (Ψ (t, 0))))
  let b (t : ℝ) : ℂ := (q t).2
  have hb (t : ℝ) (u : ℝ × ℂ) : Manifold.extDeriv (𝓡 3) α (Ψ (t, 0))
      ![modelDeriv Ψ (t, 0) u, J (Ψ (t, 0)) (ψ (Ψ (t, 0)))] =
        u.2.re * (b t).im - u.2.im * (b t).re := by
    rw [← hq]
    exact extDeriv_axis hα h t u (q t)
  have hb' (t : ℝ) : Manifold.extDeriv (𝓡 3) α (Ψ (t, 0))
      ![ψ (Ψ (t, 0)), J (Ψ (t, 0)) (ψ (Ψ (t, 0)))] = (b t).im := by
    have h1 := hb t (0, 1)
    rw [← hψ] at h1
    simpa using h1
  have hb0 (t : ℝ) : 0 < (b t).im := (hpos _ (mem_range_self t)).trans_eq (hb' t)
  have hbc : Continuous b := by
    have h1 (u : ℝ × ℂ) : Continuous fun t => u.2.re * (b t).im - u.2.im * (b t).re := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      have h2 := continuousAt_form hα.1.extDeriv (x₀ := t)
        (v := fun t => ![modelDeriv Ψ (t, 0) u, J (Ψ (t, 0)) (ψ (Ψ (t, 0)))])
        hΨ.2.1.1.continuous.continuousAt (Fin.forall_fin_two.2
          ⟨(continuous_modelDeriv h u).continuousAt,
            (hJ.comp_continuous hΨ.2.1.1.continuous mem_range_self).continuousAt⟩)
      exact h2.congr (.of_forall fun t => hb t u)
    have h2 (t : ℝ) : b t = -((-(b t).re : ℝ) : ℂ) + (b t).im * I := by
      simp [re_add_im]
    have h3 := h1 (0, 1)
    have h4 := h1 (0, I)
    simp only [one_re, one_im, I_re, I_im, one_mul, zero_mul, sub_zero, zero_sub] at h3 h4
    rw [funext h2]
    exact (continuous_ofReal.comp h4).neg.add ((continuous_ofReal.comp h3).mul continuous_const)
  -- the linearised flow in both frames
  let c (t : ℝ) : ℂ := (I - (b (t + a)).re) / (b (t + a)).im
  refine conleyZehnderIndex_eq_of_shift (b := c) (s := a)
    (P := (reCLM.smulRight (1 : ℂ) + imCLM.smulRight (c 0)).comp (Φ a))
    (mul_nonneg k.cast_nonneg hΨ.1.le) hΦc hΦi (fun t z => ?_) ?_
    (fun t => by simp [c, hb0 (t + a)]) ?_ fun t z => ?_
  · have h1 := (periodic_hessian h.periodic).nat_mul k
    have h2 := eq_linearFlow hΨ.1.ne' (contDiff_hessian h.contDiff).continuous
      (periodic_hessian h.periodic) hΦ0 hΦ (w := fun t => Φ (t + k * T) z)
      (fun t => by simpa only [h1 t] using (hΦ (t + k * T) z).comp_add_const t (k * T)) t
    simpa using h2
  · have h1 : Continuous fun t => b (t + a) := hbc.comp (continuous_add_const a)
    exact (continuous_const.sub (continuous_ofReal.comp (continuous_re.comp h1))).div
      (continuous_ofReal.comp (continuous_im.comp h1)) fun t => ofReal_ne_zero.2 (hb0 _).ne'
  · have h1 : q (k * T + a) = q (0 + a) := by
      have h2 : modelDeriv Ψ (k * T + a, 0) = modelDeriv Ψ (0 + a, 0) := by
        simpa [add_comm] using h.modelDeriv_add_mul (h.norm_axis_lt a) k
      have h3 : Ψ (k * T + a, 0) = Ψ (0 + a, 0) := by
        rw [add_comm, zero_add]
        exact hΨ.2.2.1.nat_mul k a
      refine (h.bijective_modelDeriv hα (0 + a)).1 ?_
      rw [hq, ← h3, ← hq, h2]
    simp only [c, b]
    rw [h1]
  · set ζ := (reCLM.smulRight (1 : ℂ) + imCLM.smulRight (c 0)).comp (Φ a) z with hζ
    have h1 : frameVector J ψ (Ψ (a, 0)) ζ =
        modelDeriv Ψ (a, 0) (ζ.im * (q a).1, Φ a z) := by
      have h2 : (q a).2.im ≠ 0 := (hb0 a).ne'
      have h3 : (ζ.im * (q a).1, Φ a z) = ζ.re • (0, 1) + ζ.im • q a := by
        refine Prod.ext (by simp) (Complex.ext ?_ ?_)
        · simp [hζ, c, b]
          field_simp
          ring
        · simp [hζ, c, b]
          field_simp
      rw [h3, map_add, map_smul, map_smul, hq, ← hψ]
      rfl
    have h3 : φ t (Ψ (a, 0)) = Ψ (t + a, 0) := flow_trajectory hα hφ hΨ.2.1 t a
    have h4 := (hb0 (t + a)).ne'
    rw [framedFlow_apply, ha, zero_add, h3, h1, flowDifferential_axis hα h hφ hΨ.1.ne' hΦ0 hΦ]
    refine Complex.ext ((congrArg₂ (· / ·) (hb _ _) (hb' _)).trans ?_)
      ((congrArg₂ (· / ·) (?_ : _ = (Φ (t + a) z).im) (hb' _)).trans ?_)
    · simp [c]
      field_simp
      ring
    · rw [hψ]
      refine (extDeriv_axis hα h _ _ _).trans ?_
      simp
    · simp [c]
      field_simp

/-- **The indices of a closed orbit** are those of the normal form of its linearised flow. -/
theorem eq_conleyZehnderIndex (hΨ : IsReebOrbit α (fun t => Ψ (t, 0)) T)
    {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) (hB0 : ∀ t, B (0, t) = hessian H t)
    (hB' : ∀ τ, IsNondegenerateLoop T fun t => B (τ, t))
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hψ : ∀ t, ψ (Ψ (t, 0)) = modelDeriv Ψ (t, 0) (0, 1)) {k : ℕ} {n : ℤ}
    (hn : HasOrbitIndex α J ψ (range fun t => Ψ (t, 0)) k n) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (I * B (1, t) (Φ t z)) t) :
    n = conleyZehnderIndex Φ (k * T) := by
  choose G hG0 hG using fun τ => LinearEquationLine.exists_solution
    (((hB' τ).contDiff.continuous).const_smul I)
  have h1 (τ t : ℝ) (z : ℂ) : HasDerivAt (fun s => G τ s z) (I * B (τ, t) (G τ t z)) t :=
    ((hG τ t).clm_apply (hasDerivAt_const t z)).congr_deriv (by simp)
  have h2 : Φ = G 1 := funext fun t => ContinuousLinearMap.ext fun z => by
    have h3 := eq_linearFlow hΨ.1.ne' (hB' 1).contDiff.continuous (hB' 1).periodic (hG0 1) (h1 1)
      (fun t => hΦ t z) t
    rwa [hΦ0] at h3
  rw [h2, ← conleyZehnderIndex_eq_of_isNondegenerateLoop hΨ.1 hB hB' hG0 hG hn.1 0 1]
  exact eq_conleyZehnderIndex_hessian hα h hΨ hψ hn (hG0 0)
    (continuous_iff_continuousAt.2 fun t => (hG 0 t).continuousAt)
    (fun t => (LinearMap.equivOfDetNeZero _ ((det_flow (hB' 0).inner_right (hG0 0) (hG 0)
      t).trans_ne one_ne_zero)).injective) (by simpa only [hB0] using h1 0)

end EmbeddedContact.Flat.IsContactTube
