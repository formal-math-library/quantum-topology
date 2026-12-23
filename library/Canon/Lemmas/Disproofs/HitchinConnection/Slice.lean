/-
Charts of a circle bundle adapted to a chart of its base, and the connection on their slices.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.ChartForm
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint
import Canon.Lemmas.Disproofs.HitchinConnection.RawDeriv
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# Slices of an adapted chart

A submersion `π : P → M` has near every point a chart `e` whose second component is `π` read in a
chart `c` of `M` (`Disproofs.exists_isAdaptedChart`).  On a slice `x ↦ e⁻¹ (s₀, x)`, a local
section of `π`, a connection form on `P` is a smooth covector field with the curvature of the base
(`Disproofs.IsAdaptedChart.fderiv_sliceForm_sub`), and the covariant derivative of a section is
that of its restriction (`Disproofs.IsAdaptedChart.covDeriv_slice`).  In any parametrisation it
is the one in the frame that the parametrisation gives (`Disproofs.covDeriv_mfderiv`).
-/

open Set Filter Module QuantumRep.SUn
open scoped Manifold Topology ContDiff

noncomputable section

namespace Disproofs

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a Hausdorff manifold a function that is smooth near a point agrees near it with a smooth
function on the whole manifold. -/
theorem exists_contMDiff_eventuallyEq_of_eventually [T2Space M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {x : M} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ f y) :
    ∃ f' : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f' ∧ f' =ᶠ[𝓝 x] f := by
  obtain ⟨r, -, hr⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hf
  refine ⟨fun y => r y • f y, contMDiff_of_tsupport fun y hy => ?_, ?_⟩
  · exact r.contMDiffAt.smul (hr (tsupport_smul_subset_left (r : M → ℝ) f hy))
  · filter_upwards [r.eventuallyEq_one] with y hy
    simp [hy]

end Extension

/-- The covariant derivative of a section along a parametrisation `ε` is that of the section read
in `ε`. -/
theorem covDeriv_mfderiv {E H P V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) {ε : V → P}
    {f : P → ℂ} {y : V} (hε : MDifferentiableAt 𝓘(ℝ, V) I ε y)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (ε y)) (k : ℕ) (v : V) :
    covDeriv I θ k f (ε y) (mfderiv 𝓘(ℝ, V) I ε y v) = frameCov (pullForm θ ε) k (f ∘ ε) y v := by
  have h1 := (hf.hasMFDerivAt.comp y hε.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h1
  have h2 : frameCov (pullForm θ ε) k (f ∘ ε) y v = fderiv ℝ (f ∘ ε) y v +
      f (ε y) * (k * Complex.I) * (pullForm θ ε y v : ℂ) := rfl
  have h3 : fderiv ℝ (f ∘ ε) y v =
      (id (mfderiv I 𝓘(ℝ, ℂ) f (ε y) (mfderiv 𝓘(ℝ, V) I ε y v)) : ℂ) := by rw [h1]; rfl
  have h4 : covDeriv I θ k f (ε y) (mfderiv 𝓘(ℝ, V) I ε y v) =
      (id (mfderiv I 𝓘(ℝ, ℂ) f (ε y) (mfderiv 𝓘(ℝ, V) I ε y v)) : ℂ) +
        (k * pullForm θ ε y v : ℝ) * Complex.I * f (ε y) := rfl
  rw [h2, h3, h4]
  push_cast
  ring

/-- The chart `e` of the total space of `π` is adapted to the chart `c` of the base: its second
component is `π` read in `c`, and both are smooth in both directions. -/
structure IsAdaptedChart {F E W H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P M : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [TopologicalSpace M] [ChartedSpace E M] (π : P → M) (e : OpenPartialHomeomorph P (W × E))
    (c : OpenPartialHomeomorph M E) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, W × E) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, W × E) I ∞ e.symm e.target
  contMDiffOn_base : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source
  contMDiffOn_base_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target
  mem_source : ∀ q ∈ e.source, π q ∈ c.source
  snd_eq : ∀ q ∈ e.source, (e q).2 = c (π q)

section Adapted

variable {F E H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [NormedAddCommGroup E] [NormedSpace ℝ E] {P M : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace E M] {π : P → M}

/-- Near every point a submersion has an adapted chart. -/
theorem exists_isAdaptedChart [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ P] [IsManifold 𝓘(ℝ, E) ∞ M] (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π) {p : P}
    (hp : Function.Surjective (mfderiv I 𝓘(ℝ, E) π p)) :
    ∃ e : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin (finrank ℝ F - finrank ℝ E)) × E),
      p ∈ e.source ∧ IsAdaptedChart I π e (chartAt E (π p)) := by
  obtain ⟨A, e, hpe, -, hes, hev, he, hei⟩ := Manifold.exists_submersionChart hπ hp
  refine ⟨e, hpe, he, hei, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · exact contMDiffOn_chart
  · exact contMDiffOn_chart_symm
  · simpa using hes hq
  · rw [hev q hq]
    simp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : OpenPartialHomeomorph P (W × E)}
  {c : OpenPartialHomeomorph M E}

namespace IsAdaptedChart

variable (h : IsAdaptedChart I π e c) {y : W × E} (hy : y ∈ e.target)
include h hy

/-- The second component of a point of the target lies in that of the base chart. -/
theorem snd_mem_target : y.2 ∈ c.target := by
  have h1 := h.snd_eq _ (e.map_target hy)
  rw [e.right_inv hy] at h1
  exact h1 ▸ c.map_source (h.mem_source _ (e.map_target hy))

/-- In an adapted chart `π` is the second component. -/
theorem proj_symm : π (e.symm y) = c.symm y.2 := by
  have h1 := h.snd_eq _ (e.map_target hy)
  rw [e.right_inv hy] at h1
  rw [h1, c.left_inv (h.mem_source _ (e.map_target hy))]

/-- In an adapted chart the differential of `π` is the second component. -/
theorem rawDeriv_proj (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π) (v : W × E) :
    rawDeriv I 𝓘(ℝ, E) π (e.symm y) (rawDeriv 𝓘(ℝ, W × E) I e.symm y v) =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y.2 v.2 := by
  have h1 : π ∘ e.symm =ᶠ[𝓝 y] c.symm ∘ Prod.snd := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact h.proj_symm hz
  have h2 := ((hπ.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y.2 :=
    (h.contMDiffOn_base_symm.contMDiffAt
      (c.open_target.mem_nhds (h.snd_mem_target hy))).mdifferentiableAt (by simp)
  have h4 := h3.hasMFDerivAt.comp (I := 𝓘(ℝ, W × E)) y
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).hasMFDerivAt
  have h5 := h2.mfderiv.symm.trans (h1.mfderiv_eq.trans h4.mfderiv)
  exact congrArg (fun L : W × E →L[ℝ] E => L v) h5

end IsAdaptedChart

/-- A field of maps of the tangent spaces, read in a chart. -/
def chartEnd (c : OpenPartialHomeomorph M E) (J : M → E → E) (x v : E) : E :=
  (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x).inverse (J (c.symm x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x v))

section Chart

variable (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source)
  (hci : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target) {x : E} (hx : x ∈ c.target)
include hc hci hx

/-- The differential of the inverse of a chart is invertible. -/
theorem exists_equiv_eq_rawDeriv :
    ∃ D : E ≃L[ℝ] E, (D : E →L[ℝ] E) = rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x := by
  have hd : c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  exact ⟨hd.symm.mfderiv hx, rfl⟩

/-- A field that takes smooth vector fields to smooth ones is smooth in every chart. -/
theorem contDiffAt_chartEnd [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {J : M → E → E}
    (hJ : ∀ X : Π m : M, TangentSpace 𝓘(ℝ, E) m,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle 𝓘(ℝ, E) M)) →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun m => (⟨m, J m (X m)⟩ : TangentBundle 𝓘(ℝ, E) M))) (v : E) :
    ContDiffAt ℝ ∞ (fun x => chartEnd c J x v) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨X, hX, hXe⟩ := exists_coordinateField hc hci (c.map_target hx) v
  have h1 := ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞) (f := c.symm) (x₀ := x)
    (hJ X hX (c.symm x)) (hci.contMDiffAt (c.open_target.mem_nhds hx))
    (exists_equiv_eq_rawDeriv hc hci hx) (by simp)
  refine (contMDiffAt_vectorSpace_iff_contDiffAt.1 h1).congr_of_eventuallyEq ?_
  filter_upwards [(c.continuousAt_symm hx).eventually hXe, c.open_target.mem_nhds hx] with z hz hzt
  have h2 : X (c.symm z) = rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z v := by
    rw [hz, c.right_inv hzt]
    rfl
  exact (VectorField.mpullback_apply.trans (congrArg (fun u : E =>
    (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z).inverse (J (c.symm z) u)) h2)).symm

end Chart

/-- The connection form `θ` on the slice `x ↦ (s₀, x)` of a chart. -/
def sliceForm (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (e : OpenPartialHomeomorph P (W × E))
    (s₀ : W) (x : E) : E →L[ℝ] ℝ :=
  (pullForm θ e.symm (s₀, x)).comp (ContinuousLinearMap.inr ℝ W E)

namespace IsAdaptedChart

variable (h : IsAdaptedChart I π e c) {s₀ : W} {x : E} (hx : (s₀, x) ∈ e.target)
include h hx

/-- The covariant derivative along a slice is that of the section read on the slice. -/
theorem covDeriv_slice (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) {f : P → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (e.symm (s₀, x))) (k : ℕ) (v : E) :
    covDeriv I θ k f (e.symm (s₀, x)) (rawDeriv 𝓘(ℝ, W × E) I e.symm (s₀, x) (0, v)) =
      frameCov (sliceForm θ e s₀) k (fun x => f (e.symm (s₀, x))) x v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, W × E) I e.symm (s₀, x) :=
    (h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (f ∘ e.symm) (s₀, x) := (hf.comp _ h1).differentiableAt
  have h3 : HasFDerivAt (fun x : E => (s₀, x)) (ContinuousLinearMap.inr ℝ W E) x :=
    hasFDerivAt_prodMk_right s₀ x
  have h4 : fderiv ℝ (fun x => f (e.symm (s₀, x))) x =
      (fderiv ℝ (f ∘ e.symm) (s₀, x)).comp (ContinuousLinearMap.inr ℝ W E) :=
    (h2.hasFDerivAt.comp x h3).fderiv
  refine (covDeriv_mfderiv θ h1 hf k (0, v)).trans ?_
  rw [frameCov, frameCov, h4]
  rfl

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
  [IsManifold I ∞ P] [T2Space P] {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
  (hθ : ∀ X : Π p : P, TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
      ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
include hθ

/-- The connection form is smooth on a slice. -/
theorem contDiffAt_sliceForm : ContDiffAt ℝ ∞ (sliceForm θ e s₀) x := by
  have h1 := (contDiffOn_pullForm hθ h.contMDiffOn h.contMDiffOn_symm).contDiffAt
    (e.open_target.mem_nhds hx)
  exact (h1.comp x (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const

/-- The curvature on a slice is the curvature form on the base. -/
theorem fderiv_sliceForm_sub (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π)
    {Ω : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hΩ : HasCurvatureForm I θ fun p v w =>
      Ω (π p) (rawDeriv I 𝓘(ℝ, E) π p v) (rawDeriv I 𝓘(ℝ, E) π p w)) (v w : E) :
    fderiv ℝ (sliceForm θ e s₀) x v w - fderiv ℝ (sliceForm θ e s₀) x w v =
      -(2 * Real.pi) * Ω (c.symm x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x v)
        (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x w) := by
  have h1 := ((contDiffOn_pullForm hθ h.contMDiffOn h.contMDiffOn_symm).contDiffAt
    (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have h2 : ∀ v w, fderiv ℝ (sliceForm θ e s₀) x v w =
      fderiv ℝ (pullForm θ e.symm) (s₀, x) (0, v) (0, w) := fun v w => by
    have h4 : HasFDerivAt (fun x : E => (s₀, x)) (ContinuousLinearMap.inr ℝ W E) x :=
      hasFDerivAt_prodMk_right s₀ x
    have h5 : fderiv ℝ (sliceForm θ e s₀) x = _ :=
      (((ContinuousLinearMap.compL ℝ E (W × E) ℝ).flip
        (ContinuousLinearMap.inr ℝ W E)).hasFDerivAt.comp x (h1.hasFDerivAt.comp x h4)).fderiv
    rw [h5]
    rfl
  have h3 := fderiv_pullForm_sub hθ h.contMDiffOn h.contMDiffOn_symm hΩ hx (0, v) (0, w)
  rw [h2, h2, h3, h.proj_symm hx]
  exact congrArg₂ (fun a b => -(2 * Real.pi) * Ω (c.symm x) a b) (h.rawDeriv_proj hx hπ (0, v))
    (h.rawDeriv_proj hx hπ (0, w))

end IsAdaptedChart

end Adapted

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
