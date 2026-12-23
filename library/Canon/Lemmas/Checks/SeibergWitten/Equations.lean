/-
The Seiberg-Witten equations of a spin-c structure are those of the frame model.
-/
import Canon.Lemmas.Checks.SeibergWitten.Configuration
import Canon.Lemmas.Checks.SeibergWitten.Curvature

/-!
# The Seiberg-Witten equations on the spinor bundle

Let `S` be the spinor bundle of a spin-c structure on a closed three-manifold with an orthonormal
frame.  The configuration of the frame model that belongs to a section `s` of `S` and a spin-c
connection is a monopole when `s` and the connection solve the Seiberg-Witten equations.

## Main definitions and results

* `Checks.SeibergWitten.quadraticMap c s v`: the quadratic map of spinors.
* `Checks.SeibergWitten.IsSolution e c η cov K s`: the perturbed Seiberg-Witten equations.
* `Checks.SeibergWitten.IsFrameModel.quadraticMap_eq`: the quadratic map of the frame model.
* `Checks.SeibergWitten.IsFrameModel.quadraticPolar_eq`: its polarisation.
* `Checks.SeibergWitten.IsGaugeField.isMonopole_iff`: the monopoles are the solutions.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten MeasureTheory Manifold.FrameHodge
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]

/-- The value `q(s)(v) = -(1/2) ⟨c(v) s, s⟩` of the quadratic map on spinors; the Hermitian scalar
product is complex linear in its first entry. -/
def quadraticMap {x : M} (c : TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x) (s : S x)
    (v : TangentSpace I x) : ℂ :=
  -(1 / 2) * ⟪s, c v s⟫_ℂ

/-- The section `s` and the spin-c connection `cov`, with the curvature tensor `K`, solve the
Seiberg-Witten equations `D_A s = 0` and `∗(F_A + i η) = (1/2) q(s)` perturbed by the two-form
`i η`.  In the orthonormal frame `e` the Hodge star of the two-form `β` has the components
`β(e (k + 1), e (k + 2))`, and `F_A` is the complex trace of `K`. -/
structure IsSolution (e : Fin 3 → (x : M) → TangentSpace I x)
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (cov : ComplexVectorBundle.Connection I F S)
    (K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (S x →L[ℂ] S x)) (s : (x : M) → S x) :
    Prop where
  /-- The Dirac equation. -/
  dirac_eq_zero : ∀ x, ∑ i, c x (e i x) (cov.toFun s x (e i x)) = 0
  /-- The curvature equation. -/
  curvature_eq : ∀ x k, LinearMap.trace ℂ (S x) (K x ![e (k + 1) x, e (k + 2) x] : S x →L[ℂ] S x) +
    Complex.I * η x ![e (k + 1) x, e (k + 2) x] = 1 / 2 * quadraticMap (c x) (s x) (e k x)

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x} {cov : ComplexVectorBundle.Connection I F S}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

omit [FiniteDimensional ℝ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F S]
  [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I] in
/-- The quadratic map of the frame model. -/
theorem IsFrameModel.quadraticMap_eq (h : IsFrameModel F he c u Φ) (x : M) (q : ℍ[ℝ])
    (v : Fin 3 → ℝ) :
    quadraticMap (c x) (Φ x q) (∑ i, v i • e i x) = quadratic (direction he u x) q v := by
  rw [quadraticMap, ← h.map_clifford, h.inner_map]
  rfl

omit [FiniteDimensional ℝ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F S]
  [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I] in
/-- The polarisation of the quadratic map in the frame model. -/
theorem IsFrameModel.quadraticPolar_eq (h : IsFrameModel F he c u Φ) (x : M) (q q' : ℍ[ℝ])
    (v : Fin 3 → ℝ) :
    quadraticPolar (direction he u x) q q' v = 1 / 4 *
      (quadraticMap (c x) (Φ x q + Φ x q') (∑ i, v i • e i x) -
        quadraticMap (c x) (Φ x q - Φ x q') (∑ i, v i • e i x)) := by
  rw [quadraticPolar, ← h.quadraticMap_eq, ← h.quadraticMap_eq, map_add, map_sub]

/-- The values of the quadratic map are imaginary. -/
theorem re_quadratic (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) : (quadratic n ψ v).re = 0 := by
  simp [quadratic, spinorInner, clifford, re_mul, imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK]
  ring

/-- **The Seiberg-Witten equations at a point.** -/
theorem IsGaugeField.seibergWittenAt_eq_zero_iff [BoundarylessManifold I M]
    (h : IsFrameModel F he c u Φ) {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a)
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (S x →L[ℂ] S x)} (hK : cov.IsCurvatureTensor K)
    {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    seibergWittenAt he u η x ((ψ x, a x), fun i => frameDeriv e i (fun y => (ψ y, a y)) x) = 0 ↔
      ∑ i, c x (e i x) (cov.toFun (fun y => Φ y (ψ y)) x (e i x)) = 0 ∧
      ∀ k, LinearMap.trace ℂ (S x) (K x ![e (k + 1) x, e (k + 2) x] : S x →L[ℂ] S x) +
        Complex.I * η x ![e (k + 1) x, e (k + 2) x] =
          1 / 2 * quadraticMap (c x) (Φ x (ψ x)) (e k x) := by
  have hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) (fun y => (ψ y, a y)) x :=
    (hψ.prodMk_space ha.contMDiff x).mdifferentiableAt (by simp)
  have h1 : ∀ i, (frameDeriv e i (fun y => (ψ y, a y)) x).1 = frameDeriv e i ψ x := fun i =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hv).symm
  have h2 : ∀ i, (frameDeriv e i (fun y => (ψ y, a y)) x).2 = frameDeriv e i a x := fun i =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) hv).symm
  have hq : ∀ k, quadraticMap (c x) (Φ x (ψ x)) (e k x) =
      quadratic (direction he u x) (ψ x) (Pi.single k 1) := fun k => by
    rw [← h.quadraticMap_eq]
    simp [Pi.single_apply, ite_smul]
  rw [ha.sum_clifford_eq_dirac h hψ, LinearEquiv.map_eq_zero_iff, seibergWittenAt, Prod.mk_eq_zero]
  simp only [h1, h2, hq, ha.trace_curvature h hK]
  refine and_congr Iff.rfl (funext_iff.trans (forall_congr' fun k => ?_))
  rw [Pi.zero_apply, sub_eq_zero, eq_comm, Complex.ext_iff]
  simp [re_quadratic]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The monopoles are the solutions of the Seiberg-Witten equations.** -/
theorem IsGaugeField.isMonopole_iff (h : IsFrameModel F he c u Φ) {a : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ cov a)
    {K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (S x →L[ℂ] S x)} (hK : cov.IsCurvatureTensor K)
    {s : (x : M) → S x} (hs : CMDiff ∞ (T% s)) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, Continuous fun x => η x ![e (k + 1) x, e (k + 2) x]) :
    IsMonopole he u η (configuration h hs ha.contMDiff) ↔ IsSolution e c η cov K s := by
  have hψ := h.contMDiff_symm hs
  have h1 := fun x => ha.seibergWittenAt_eq_zero_iff h hK hψ η x
  simp only [LinearEquiv.apply_symm_apply] at h1
  have h2 : IsSolution e c η cov K s ↔ ∀ x, seibergWittenAt he u η x
      (((Φ x).symm (s x), a x), fun i => frameDeriv e i (fun y => ((Φ y).symm (s y), a y)) x) = 0 :=
    ⟨fun hS x => (h1 x).2 ⟨hS.1 x, hS.2 x⟩, fun hS => ⟨fun x => ((h1 x).1 (hS x)).1,
      fun x => ((h1 x).1 (hS x)).2⟩⟩
  have h3 : IsMonopole he u η (configuration h hs ha.contMDiff) ↔ ∀ᵐ x ∂frameVolume e,
      seibergWittenAt he u η x (((Φ x).symm (s x), a x),
        fun i => frameDeriv e i (fun y => ((Φ y).symm (s y), a y)) x) = 0 :=
    Filter.eventually_congr ((coeFn_smoothJet he (hψ.prodMk_space ha.contMDiff)).mono
      fun x hx => by rw [configuration, hx])
  rw [h2, h3]
  refine ⟨fun h4 => ?_, fun h4 => Filter.Eventually.of_forall h4⟩
  have := isOpenPosMeasure_frameVolume he
  have hdir := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hE : ∀ i, CMDiff ∞ (T% (e i)) := fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  have hv := hψ.prodMk_space ha.contMDiff
  have hd := fun i => (contMDiff_frameDeriv (hE i) hv).continuous
  have hdn := fun i => (contMDiff_frameDeriv (hE i) hdir).continuous
  have hB := fun i => (contMDiff_baseConnection hdir i).continuous
  have hS := fun i => (contMDiff_spinCoeff (he := he) i).continuous
  have hc := fun i j k => (contMDiff_structureFunction he i j k).continuous
  have hn := hdir.continuous
  have hn' : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hn
  have hψc := hψ.continuous
  have hac := ha.contMDiff.continuous
  have hq : ∀ k : Fin 3, Continuous fun x =>
      (quadratic (direction he u x) ((Φ x).symm (s x)) (Pi.single k 1)).im := fun k => by
    simp only [im_quadratic_eq_cliffordCLM]
    fun_prop
  have hcont : Continuous fun x => seibergWittenAt he u η x (((Φ x).symm (s x), a x),
      fun i => frameDeriv e i (fun y => ((Φ y).symm (s y), a y)) x) := by
    simp only [seibergWittenAt, dirac, clifford, spinorDeriv_eq_covariantJet, covariantJet,
      curvature, dotProduct, cross_apply, Fin.sum_univ_three]
    fun_prop
  exact congrFun ((hcont.ae_eq_iff_eq (frameVolume e) continuous_const).1 h4)

end Checks.SeibergWitten
