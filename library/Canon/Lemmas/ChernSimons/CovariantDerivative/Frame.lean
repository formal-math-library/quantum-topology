/-
The covariant derivative of a unitary connection on a line bundle over the connections.
-/
import Canon.Lemmas.ChernSimons.CovariantDerivative.Basic
import Canon.Lemmas.ChernSimons.FrameTransport
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothAlongPaths

/-!
# The covariant derivative of a unitary connection

A unitary connection on a Hermitian line bundle over the connections of a surface bundle is given by
its form `θ` in a unit section `e`, and by its transports. In the frame `e` it is `d + 2πi θ`. This
is a unitary covariant derivative of the smooth sections along families of connections, and its
parallel sections give the transports.

## Main results

* `ChernSimons.SurfaceBundle.UnitaryDerivative.congr`: covariant derivatives of isomorphic bundles.
* `ChernSimons.SurfaceBundle.phaseDerivative`: the covariant derivative `d + 2πi θ`.
* `ChernSimons.SurfaceBundle.isPhaseTransport_iff_isTransport`: its transports are the phases.
* `ChernSimons.IsUnitaryConnection.exists_unitaryDerivative`: every unitary connection comes from a
  covariant derivative.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G}

section Congr

variable {L L' : P.Connection → Type} [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  [∀ A, AddCommGroup (L' A)] [∀ A, Module ℂ (L' A)] {unit : ∀ A, Set (L A)}
  {unit' : ∀ A, Set (L' A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
  {smooth' : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L' (γ v)) → Prop}

/-- A unitary covariant derivative, read through isomorphisms of Hermitian line bundles. -/
def UnitaryDerivative.congr (D : UnitaryDerivative P L' unit' smooth') (ε : ∀ A, L A ≃ₗ[ℂ] L' A)
    (hu : ∀ A, unit A = ε A ⁻¹' unit' A)
    (hs : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ → ∀ σ, smooth V γ σ ↔
        smooth' V γ fun v => ε (γ v) (σ v)) :
    UnitaryDerivative P L unit smooth where
  deriv V _ _ _ γ σ v :=
    ((ε (γ v)).symm.restrictScalars ℝ).toLinearMap ∘ₗ D.deriv V γ (fun v => ε (γ v) (σ v)) v
  smooth_deriv {V} _ _ _ {γ} hγ {σ} hσ u := (hs V γ hγ _).2 (by
    simpa using D.smooth_deriv hγ ((hs V γ hγ σ).1 hσ) u)
  deriv_add {V} _ _ _ {γ} hγ {σ τ} hσ hτ v u := by
    simp [D.deriv_add hγ ((hs V γ hγ σ).1 hσ) ((hs V γ hγ τ).1 hτ)]
  deriv_smul {V} _ _ _ {γ} hγ {f} hf {σ} hσ v u := by
    simp [D.deriv_smul hγ hf ((hs V γ hγ σ).1 hσ)]
  deriv_comp {V W} _ _ _ _ _ _ {γ} hγ {σ} hσ {r} hr w x := by
    simp [D.deriv_comp hγ ((hs V γ hγ σ).1 hσ) hr]
  deriv_unit {V} _ _ _ {γ} hγ {σ} hσ h v u := by
    obtain ⟨c, hc⟩ := D.deriv_unit hγ ((hs V γ hγ σ).1 hσ) (fun v => (hu (γ v)).subset (h v)) v u
    exact ⟨c, by simp [hc]⟩

/-- The transports of a covariant derivative that is read through isomorphisms of the lines. -/
theorem UnitaryDerivative.isTransport_congr {D : UnitaryDerivative P L' unit' smooth'}
    {ε : ∀ A, L A ≃ₗ[ℂ] L' A} {hu : ∀ A, unit A = ε A ⁻¹' unit' A}
    {hs : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ → ∀ σ, smooth V γ σ ↔
        smooth' V γ fun v => ε (γ v) (σ v)} {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    {a b : ℝ} {T : L (γ a) →ₗ[ℂ] L (γ b)} :
    (D.congr ε hu hs).IsTransport γ a b T ↔
      D.IsTransport γ a b ((ε (γ a)).arrowCongr (ε (γ b)) T) := by
  have hp : ∀ σ : ∀ t, L (γ t), (D.congr ε hu hs).IsParallel γ σ ↔
      D.IsParallel γ fun t => ε (γ t) (σ t) := fun σ =>
    and_congr (hs ℝ γ hγ σ) (forall_congr' fun t => (ε (γ t)).symm.map_eq_zero_iff)
  refine ⟨fun h σ hσ => ?_, fun h σ hσ => (ε (γ b)).injective ?_⟩
  · have h1 := h (fun t => (ε (γ t)).symm (σ t)) ((hp _).2 (by simpa using hσ))
    simp [h1]
  · simpa using h _ ((hp σ).1 hσ)

end Congr

section Phase

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Classical in
/-- The variations of a smooth family of connections. -/
def variations (γ : V → P.Connection) (v : V) : V →ₗ[ℝ] P.Variation :=
  if hγ : P.IsSmoothFamily γ then (exists_hasVariation hγ).choose v else 0

/-- They are the derivatives of the family. -/
theorem IsSmoothFamily.hasVariation {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) (v u : V) :
    P.HasVariation γ v u (variations γ v u) := by
  rw [variations, dif_pos hγ]
  exact (exists_hasVariation hγ).choose_spec.1 v u

/-- The variations of a family that is pulled back along a map of parameters. -/
theorem IsSmoothFamily.variations_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {r : W → V} (hr : ContDiff ℝ ∞ r) (w x : W) :
    variations (fun w => γ (r w)) w x = variations γ (r w) (fderiv ℝ r w x) :=
  ((hγ.comp hr).hasVariation w x).unique fun q u => by
    have h := ((hγ.contDiff_apply ⟨q, u⟩).differentiable (by simp) (r w)).hasFDerivAt
    rw [(hγ.hasVariation (r w) (fderiv ℝ r w x) q u).unique (h.hasLineDerivAt _)]
    exact (h.comp w (hr.differentiable (by simp) w).hasFDerivAt).hasLineDerivAt x

/-- A function that is smooth on curves is smooth. -/
theorem isCurvewiseSmooth_iff [FiniteDimensional ℝ V] {γ : V → P.Connection} {f : V → ℂ} :
    IsCurvewiseSmooth V γ f ↔ ContDiff ℝ ∞ f :=
  ⟨fun h => contDiffOn_univ.1 (FurtherProofs.HitchinFlatness.contDiffOn_of_smooth_curves
    isOpen_univ fun c hc _ => h c hc), fun h _ hc => h.comp hc⟩

/-- The derivative of a function with values in the circle is an imaginary multiple of it. -/
theorem exists_fderiv_eq {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (h : ∀ v, f v ∈ Metric.sphere 0 1)
    (v u : V) : ∃ c : ℝ, fderiv ℝ f v u = ((c : ℂ) * Complex.I) • f v := by
  have hn : ∀ v, ‖f v‖ = 1 := fun v => mem_sphere_zero_iff_norm.1 (h v)
  have h1 := (hf.differentiable (by simp) v).hasFDerivAt.norm_sq
  have h2 : (fun v => ‖f v‖ ^ 2) = fun _ => (1 : ℝ) := funext fun v => by rw [hn, one_pow]
  rw [h2] at h1
  have h3 := congrArg (fun L : V →L[ℝ] ℝ => L u) (h1.unique (hasFDerivAt_const (1 : ℝ) v))
  have h4 : ((starRingEnd ℂ) (f v) * fderiv ℝ f v u).re = 0 := by
    rw [mul_comm, ← Complex.inner]
    have h5 : 2 • inner ℝ (f v) (fderiv ℝ f v u) = 0 := h3
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  refine ⟨((starRingEnd ℂ) (f v) * fderiv ℝ f v u).im, ?_⟩
  have h5 : f v * (starRingEnd ℂ) (f v) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  have h6 := Complex.re_add_im ((starRingEnd ℂ) (f v) * fderiv ℝ f v u)
  rw [h4, Complex.ofReal_zero, zero_add] at h6
  rw [h6, smul_eq_mul, mul_comm, ← mul_assoc, h5, one_mul]

variable {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ} (hθ : P.IsSmoothOneForm θ)

/-- The covariant derivative `d + 2πi θ` of the trivial line. -/
def phaseDerivative : UnitaryDerivative P (fun _ => ℂ) (fun _ => Metric.sphere 0 1)
    IsCurvewiseSmooth where
  deriv V _ _ _ γ f v := (fderiv ℝ f v : V →ₗ[ℝ] ℂ) +
    (LinearMap.toSpanSingleton ℝ ℂ (2 * Real.pi * Complex.I * f v)) ∘ₗ θ (γ v) ∘ₗ variations γ v
  smooth_deriv {V} _ _ _ {γ} hγ {f} hf u := isCurvewiseSmooth_iff.2 (by
    have hf := isCurvewiseSmooth_iff.1 hf
    exact ((hf.fderiv_right (by simp)).clm_apply contDiff_const).add
      ((hθ V γ (fun v u => variations γ v u) hγ hγ.hasVariation u).smul (contDiff_const.mul hf)))
  deriv_add {V} _ _ _ {γ} hγ {f g} hf hg v u := by
    have hf := (isCurvewiseSmooth_iff.1 hf).differentiable (by simp) v
    have hg := (isCurvewiseSmooth_iff.1 hg).differentiable (by simp) v
    simp [fderiv_fun_add hf hg]
    ring
  deriv_smul {V} _ _ _ {γ} hγ {f} hf {g} hg v u := by
    have hf := hf.differentiable (by simp) v
    have hg := (isCurvewiseSmooth_iff.1 hg).differentiable (by simp) v
    simp [fderiv_fun_mul hf hg]
    ring
  deriv_comp {V W} _ _ _ _ _ _ {γ} hγ {f} hf {r} hr w x := by
    have hf := (isCurvewiseSmooth_iff.1 hf).differentiable (by simp) (r w)
    simp [fderiv_fun_comp w hf (hr.differentiable (by simp) w), hγ.variations_comp hr]
  deriv_unit {V} _ _ _ {γ} hγ {f} hf h v u := by
    obtain ⟨c, hc⟩ := exists_fderiv_eq (isCurvewiseSmooth_iff.1 hf) h v u
    refine ⟨c + 2 * Real.pi * θ (γ v) (variations γ v u), ?_⟩
    simp [hc]
    ring

/-- The phases of `θ` are the transports of `d + 2πi θ`. -/
theorem isPhaseTransport_iff_isTransport {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {a b : ℝ}
    {T : ℂ →ₗ[ℂ] ℂ} : IsPhaseTransport θ γ a b T ↔ (phaseDerivative hθ).IsTransport γ a b T := by
  have hg := contDiff_integrand hθ hγ fun t => hγ.hasVariation t 1
  set g : ℝ → ℝ := fun t => θ (γ t) (variations γ t 1) with hgdef
  have hF : ∀ t, HasDerivAt (fun t => ∫ u in a..t, g u) (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable a t)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  let e : ℝ → ℂ := fun t =>
    Complex.exp (-2 * Real.pi * Complex.I * ((∫ u in a..t, g u : ℝ) : ℂ))
  have he : ∀ t, HasDerivAt e (e t * (-2 * Real.pi * Complex.I * g t)) t := fun t =>
    ((hF t).ofReal_comp.const_mul _).cexp
  have hea : e a = 1 := by simp [e]
  have hes : ContDiff ℝ ∞ e := by
    have hF' : ContDiff ℝ ∞ fun t => ∫ u in a..t, g u := contDiff_infty_iff_deriv.2
      ⟨fun t => (hF t).differentiableAt, by rw [deriv_eq hF]; exact hg⟩
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hF')).cexp
  have hp : (phaseDerivative hθ).IsParallel γ e := ⟨isCurvewiseSmooth_iff.2 hes, fun t => by
    show fderiv ℝ e t 1 + g t • (2 * Real.pi * Complex.I * e t) = 0
    rw [fderiv_apply_one_eq_deriv, (he t).deriv, Complex.real_smul]
    ring⟩
  have hT : IsPhaseTransport θ γ a b T ↔ T 1 = e b := by
    rw [isPhaseTransport_iff]
    refine ⟨fun ⟨d, hd, h⟩ => ?_, fun h => ⟨_, fun t => hγ.hasVariation t 1, ?_⟩⟩
    · obtain rfl : d = _ := funext fun t => (hd t).unique (hγ.hasVariation t 1)
      exact h.trans (mul_one _)
    · exact h.trans (mul_one _).symm
  have key : ∀ σ : ℝ → ℂ, (phaseDerivative hθ).IsParallel γ σ → σ b = σ a * e b := fun σ hσ => by
    have h2 : ∀ t, fderiv ℝ σ t 1 + g t • (2 * Real.pi * Complex.I * σ t) = 0 := hσ.2
    have hd : ∀ t, HasDerivAt σ (-(g t • (2 * Real.pi * Complex.I * σ t))) t := fun t => by
      have h1 := ((isCurvewiseSmooth_iff.1 hσ.1).differentiable (by simp) t).hasDerivAt
      rwa [← fderiv_apply_one_eq_deriv, eq_neg_of_add_eq_zero_left (h2 t)] at h1
    have hq : ∀ t, HasDerivAt (fun t => σ t / e t) 0 t := fun t => by
      have h1 := (hd t).fun_div (he t) (Complex.exp_ne_zero _)
      rwa [Complex.real_smul, show -((g t : ℂ) * (2 * Real.pi * Complex.I * σ t)) * e t -
        σ t * (e t * (-2 * Real.pi * Complex.I * g t)) = 0 by ring, zero_div] at h1
    have hc := is_const_of_deriv_eq_zero (fun t => (hq t).differentiableAt)
      (fun t => (hq t).deriv) a b
    rw [hea, div_one] at hc
    rw [hc, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  rw [hT]
  refine ⟨fun h σ hσ => ?_, fun h => ?_⟩
  · have h1 : T (σ a) = σ a * T 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h1, h, key σ hσ]
  · rw [← h e hp, hea]

end Phase

end ChernSimons.SurfaceBundle

namespace ChernSimons

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {L : P.Connection → Type} [∀ A, AddCommGroup (L A)]
  [∀ A, Module ℂ (L A)] {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
  {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop}

/-- **A unitary connection has a covariant derivative.** Its transports are those of a unitary
covariant derivative of smooth sections. -/
theorem IsUnitaryConnection.exists_unitaryDerivative (h : IsUnitaryConnection P L unit smooth R) :
    ∃ D : UnitaryDerivative P L unit smooth, ∀ γ, P.IsSmoothFamily γ → ∀ a b T,
      R γ a b T ↔ D.IsTransport γ a b T := by
  obtain ⟨ε, θ, hθ, hu, hs, hR⟩ := h.exists_equiv
  refine ⟨(phaseDerivative hθ).congr ε hu hs, fun γ hγ a b T => ?_⟩
  rw [hR γ hγ, UnitaryDerivative.isTransport_congr hγ, isPhaseTransport_iff_isTransport hθ hγ]

end ChernSimons

end
