/-
Tests for the Chern-Simons functional, the degree and the mod 8 grading.
-/
import Canon.Gauge.ChernSimons.Sanity
import Canon.InstantonFloer.Closed.Grading
import Canon.InstantonFloer.Closed.Trajectory.Sanity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GaugeGrade
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.GaugeAnalysis.ClosedNotPath
import Canon.Lemmas.GaugeAnalysis.ClosedTwoSpheresGrade
import Canon.Lemmas.GaugeAnalysis.GradeSpectralFlow
import Canon.Lemmas.GaugeAnalysis.HalfTurnNoShift
import Canon.Lemmas.GaugeAnalysis.SphereGeneric
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.IndexOne
import Canon.Lemmas.GaugeAnalysis.TorusTrajectoryShift
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsForm
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge
import Canon.Lemmas.InstantonFloer.Closed.DegreeAdditive
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.Closed.HessianCovariance
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.SphereModel
import Canon.Lemmas.InstantonFloer.Closed.TorusAbelianFlow
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.InstantonFloer.EmptyModel
import Canon.Lemmas.InstantonFloer.PhaseForm
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.InstantonFloer.TorusReducible
import Canon.Lemmas.InstantonFloer.TorusSpectralGap
import Canon.Lemmas.Manifold.Integral.FrameVolume
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.FurtherNotions.PoincareClasses.Classes
import Canon.Lemmas.FurtherNotions.PoincareGrade.PoincareValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for the Chern-Simons functional, the degree and the grading

On the flat torus of volume one the constant connection `(i, j, k)` has the value `-1 / π²` of the
cubic term and the connection `(0, cos (2π q₀) j, sin (2π q₀) j)` the value `1 / (2π)` of the
quadratic term.  The inverse stereographic projection and the identity of the three-sphere have
degree one; the degree is additive, the same for all positive frames, and it is the Chern-Simons
value of a pure gauge.  On a closed manifold the graph of the shifted Hessian is its defining set,
so its eigenvectors are those of `L - δ`.  No finite order of differentiability makes a path.

Every connection of a closed manifold has exactly one grade, whatever the path and the number `δ`,
and its gauge transforms have the same; at an irreducible critical point it is the flow for every
shift, where there is one.  Degenerate flat connections have a grade as well: an irreducible one on
the half-turn manifold, where no shift exists, and an abelian one on the torus with the grade `4`.
The trivial connection of the torus and of the three-sphere has the grade `0`, and on the sphere
eight eigenvalues cross along a loop of degree one.  A connection on two spheres has the grade `3`,
which tells it from its negative.  On the Poincaré sphere the flat connection `(i, j, k)` of the
quaternion frame has the grade `4`, and that of each generator is minus the spectral flow of the odd
signature operators for the metric of the frame and the opposite orientation; there a shift exists
beside irreducible critical points.  On every homology sphere the grade of a connection, less three,
is without a perturbation that flow for the metric and the orientation of the frame.  On a perturbed
torus the grade falls by one along a trajectory of index one, while without the perturbation its two
ends have the same grade.
-/

namespace InstantonFloer.Closed

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set

noncomputable section

/-- The trivial connection has the value `0`. -/
theorem chernSimons_zero : chernSimons torusModel 0 = 0 := by
  simp [chernSimons, l2Inner]

/-- The cubic term: `-(1 / 4π²) (1 - 1/3) · 3 · 2 = -1 / π²`. -/
theorem chernSimons_constForm_ijk :
    chernSimons torusModel (fun a _ => SingularInstanton.imUnit a) = -(1 / Real.pi ^ 2) := by
  have h : ∀ q, ∑ a, ⟪SingularInstanton.imUnit a,
      (starCurvature torusModel (fun a _ => SingularInstanton.imUnit a) -
        (1 / 3 : ℝ) • fun a (_ : Manifold.FlatTorus 3) =>
          ⁅SingularInstanton.imUnit (a + 1), SingularInstanton.imUnit (a + 2)⁆) a q⟫ = 4 :=
    fun q => by
    simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, starCurvature,
      torusModel_structureFunction, torusModel_deriv_const]
    simp [Quaternion.inner_def]
    norm_num
  rw [chernSimons, l2Inner]
  simp only [h, frameVolume_torusModel, integral_const]
  simp

/-- The quadratic term: `⟨A, *dA⟩ = -2π`. -/
theorem chernSimons_phaseForm :
    chernSimons torusModel (phaseForm qj) = 1 / (2 * Real.pi) := by
  have h : ∀ q, ∑ a, ⟪phaseForm qj a q, (starCurvature torusModel (phaseForm qj) -
      (1 / 3 : ℝ) • fun a x => ⁅phaseForm qj (a + 1) x, phaseForm qj (a + 2) x⁆) a q⟫ =
      -(2 * Real.pi) := fun q => by
    have hn := Manifold.FlatTorus.norm_torusPhase ![1, 0, 0] q
    have hs : (Manifold.FlatTorus.torusPhase ![1, 0, 0] q).re ^ 2 +
        (Manifold.FlatTorus.torusPhase ![1, 0, 0] q).im ^ 2 = 1 := by
      have h1 := Complex.sq_norm (Manifold.FlatTorus.torusPhase ![1, 0, 0] q)
      rw [hn, Complex.normSq_apply] at h1
      linarith [h1]
    simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, starCurvature,
      torusModel_structureFunction, deriv_phaseForm]
    simp [phaseForm, Quaternion.inner_def]
    linear_combination -(2 * Real.pi) * hs
  rw [chernSimons, l2Inner]
  simp only [h, frameVolume_torusModel, integral_const]
  have := Real.pi_ne_zero
  simp
  field_simp
  ring

/-- A constant has degree `0`. -/
theorem gaugeDegree_const (p : ℍ[ℝ]) : gaugeDegree torusModel (fun _ => p) = 0 := by
  simp [gaugeDegree, torusModel_deriv_const]

/-- The inverse stereographic projection of `ℝ³` has degree one. -/
theorem gaugeDegree_stereo : gaugeDegree euclideanFrameModel stereo = 1 := by
  have := Real.pi_ne_zero
  simp only [gaugeDegree, tripleProduct_stereo, frameVolume_euclideanFrameModel,
    integral_stereoDensity]
  field_simp

/-- It is a gauge transformation. -/
theorem stereo_mem_gaugeGroup : stereo ∈ gaugeGroup (EuclideanSpace ℝ (Fin 3)) :=
  ⟨contDiff_stereo.contMDiff, norm_stereo⟩

/-! ### The degree -/

section Degree

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The Chern-Simons value of a pure gauge `g⁻¹ dg` is the degree of `g`: the trivial connection
moves by the degree. -/
theorem chernSimons_gaugeTransform_zero {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    chernSimons e (gaugeTransform e g 0) = gaugeDegree e g := by
  have hA : gaugeTransform e g 0 = fun a x => (g x)⁻¹ * e.deriv a g x := by
    funext a x
    simp [gaugeTransform]
  have hre : ∀ a x, ((g x)⁻¹ * e.deriv a g x).re = 0 := fun a x => by
    rw [inv_eq_star_of_mem_gaugeGroup hg]
    exact re_star_mul_deriv e hg a x
  have h : ∀ x, (∑ a, ⟪gaugeTransform e g 0 a x, (starCurvature e (gaugeTransform e g 0) -
      (1 / 3 : ℝ) • fun a x => ⁅gaugeTransform e g 0 (a + 1) x,
        gaugeTransform e g 0 (a + 2) x⁆) a x⟫) =
      -2 * ⟪(g x)⁻¹ * e.deriv 0 g x,
        ((g x)⁻¹ * e.deriv 1 g x) * ((g x)⁻¹ * e.deriv 2 g x)⟫ := fun x => by
    rw [starCurvature_gaugeTransform_zero e hg, hA]
    have h0 := hre 0 x
    have h1 := hre 1 x
    have h2 := hre 2 x
    simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, zero_sub,
      Ring.lie_def, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    generalize (g x)⁻¹ * e.deriv 0 g x = u at *
    generalize (g x)⁻¹ * e.deriv 1 g x = v at *
    generalize (g x)⁻¹ * e.deriv 2 g x = w at *
    simp [Quaternion.inner_def, h0, h1, h2]
    ring
  simp only [chernSimons, gaugeDegree, l2Inner, h, integral_const_mul]
  ring

variable [T2Space M] [CompactSpace M]

/-- On a closed manifold the degree of a product is the sum of the degrees. -/
theorem gaugeDegree_mul {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M) :
    gaugeDegree e (fun x => g x * h x) = gaugeDegree e g + gaugeDegree e h := by
  simp only [gaugeDegree]
  rw [integral_tripleProduct_mul e hg hh, mul_add]

/-- The degree of the inverse is the negative. -/
theorem gaugeDegree_inv {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeDegree e (fun x => (g x)⁻¹) = -gaugeDegree e g := by
  simp only [inv_eq_star_of_mem_gaugeGroup hg]
  have h := gaugeDegree_mul e hg (star_mem_gaugeGroup hg)
  rw [show (fun x => g x * star (g x)) = fun _ => (1 : ℍ[ℝ]) from
    funext (mul_star_of_mem_gaugeGroup hg),
    show gaugeDegree e (fun _ => (1 : ℍ[ℝ])) = 0 by simp [gaugeDegree, deriv_const]] at h
  linarith

/-- A constant factor does not change the degree. -/
theorem gaugeDegree_const_mul {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    gaugeDegree e (fun x => p * g x) = gaugeDegree e g := by
  rw [gaugeDegree_mul e (g := fun _ => p) ⟨contMDiff_const, fun _ => hp⟩ hg,
    show gaugeDegree e (fun _ => p) = 0 by simp [gaugeDegree, deriv_const], zero_add]

end Degree

/-- The map of the three-sphere that reads a point as a unit quaternion. -/
def sphereQuaternion (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4))

/-- It is a gauge transformation. -/
theorem sphereQuaternion_mem_gaugeGroup :
    sphereQuaternion ∈ gaugeGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact ⟨Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp_contMDiff
    contMDiff_coe_sphere, fun p =>
    (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans (norm_eq_of_mem_sphere p)⟩

/-- On the three-sphere with its standard orientation and the frame `p i, p j, p k` the identity
has degree one: there its logarithmic derivative is `(i, j, k)`, and the volume is `2π²`. -/
theorem gaugeDegree_sphereQuaternion : gaugeDegree sphereModel sphereQuaternion = 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hd : ∀ a p, sphereModel.deriv a sphereQuaternion p =
      sphereQuaternion p * SingularInstanton.imUnit a := fun a p => by
    change Manifold.frameDeriv sphereModel.toFun a
      (fun q =>
        Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
          (q : EuclideanSpace ℝ (Fin 4))) p = _
    rw [Manifold.frameDeriv_clm_apply sphereModel.toFun a _
      ((contMDiff_coe_sphere p).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))]
    change Quaternion.linearIsometryEquivTuple.symm
      (mvfderiv (𝓡 3) Subtype.val p (Manifold.quatFrame p (EuclideanSpace.single a 1))) = _
    rw [Manifold.mvfderiv_coe_quatFrame]
    rw [sphereQuaternion]
    have hv : ∀ v : EuclideanSpace ℝ (Fin 4),
        (Quaternion.linearIsometryEquivTuple.symm v).re = v 0 ∧
          (Quaternion.linearIsometryEquivTuple.symm v).imI = v 1 ∧
          (Quaternion.linearIsometryEquivTuple.symm v).imJ = v 2 ∧
          (Quaternion.linearIsometryEquivTuple.symm v).imK = v 3 := fun _ =>
      ⟨rfl, rfl, rfl, rfl⟩
    ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hv,
        imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK] <;>
      fin_cases a <;>
      simp [Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one,
        Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]
  have h : ∀ p, ⟪(sphereQuaternion p)⁻¹ * sphereModel.deriv 0 sphereQuaternion p,
      ((sphereQuaternion p)⁻¹ * sphereModel.deriv 1 sphereQuaternion p) *
        ((sphereQuaternion p)⁻¹ * sphereModel.deriv 2 sphereQuaternion p)⟫ =
      Manifold.quatVolume p ![sphereModel.toFun 0 p, sphereModel.toFun 1 p,
        sphereModel.toFun 2 p] := fun p => by
    have hne : sphereQuaternion p ≠ 0 := fun h0 => by
      simpa [h0] using sphereQuaternion_mem_gaugeGroup.2 p
    rw [show (![sphereModel.toFun 0 p, sphereModel.toFun 1 p, sphereModel.toFun 2 p] :
      Fin 3 → TangentSpace (𝓡 3) p) = Manifold.quatTriple p from rfl,
      Manifold.quatVolume_quatTriple]
    simp only [hd, inv_mul_cancel_left₀ hne, Quaternion.inner_def, Quaternion.re_mul]
    simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
  rw [gaugeDegree]
  simp only [h]
  rw [← Manifold.integral_eq_integral_frameVolume_three (𝓡 3) (Manifold.sphereOrientation 3)
    sphereModel.isFrame sphereModel.positive
    Manifold.isSmoothForm_quatVolume.continuousInCharts, Manifold.integral_quatVolume]
  field_simp

/-! ### Shifts -/

/-- The pair of the form `(0, cos i, sin i)` has the eigenvalue `-2π` at the trivial connection. -/
theorem hessian_zero_phaseForm (π : constantFamily.Element) :
    hessian constantFamily π 0 (0, phaseForm qi) = (-(2 * Real.pi)) • (0, phaseForm qi) := by
  change extendedHessian torusModel 0 (0, phaseForm qi) +
    ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), constantFamily.gradientDeriv π 0 _) = _
  rw [gradientDeriv_constantFamily]
  have h0 : ∀ a x, torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 := fun a x =>
    torusModel_deriv_const a 0 x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [extendedHessian, covAdjoint, torusModel_frameDivergence, deriv_phaseForm]
  · fin_cases a <;>
      simp [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction, h0,
        deriv_phaseForm]
    simp [phaseForm]

/-- A shift is positive. -/
theorem not_isShift_of_nonpos (π : constantFamily.Element) {δ : ℝ} (h : δ ≤ 0) :
    ¬ IsShift constantFamily π δ := fun hs => (hs.1.trans_le h).false

/-- On the torus a number from `2π` on is no shift: the negative eigenvalue `-2π` obstructs. -/
theorem not_isShift_two_pi (π : constantFamily.Element) {δ : ℝ} (h : 2 * Real.pi ≤ δ) :
    ¬ IsShift constantFamily π δ := by
  rintro ⟨-, hs⟩
  have hne : ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), phaseForm qi) ≠ 0 := fun h0 => by
    have h1 := congrArg QuaternionAlgebra.imI
      (congrFun (congrFun (congrArg Prod.snd h0) 1) (0 : Manifold.FlatTorus 3))
    simp [phaseForm, ← Manifold.FlatTorus.proj_zero, Manifold.FlatTorus.torusPhase_proj] at h1
  have := hs 0 (-(2 * Real.pi)) (Or.inl ⟨rfl, by simp [Real.pi_ne_zero]⟩)
    ⟨_, ⟨contMDiff_const, fun _ => by simp, isConnection_phaseForm qi_re⟩, hne,
      hessian_zero_phaseForm π⟩
  rw [abs_neg, abs_of_pos (by positivity)] at this
  linarith

/-- On the torus the shifts are exactly the numbers between `0` and `2π`: there is no irreducible
flat connection, and the smallest non-zero eigenvalue at the trivial connection is `2π` in
absolute value, the zero eigenvalue of the constants not counting. -/
theorem isShift_torus_iff (π : constantFamily.Element) (δ : ℝ) :
    IsShift constantFamily π δ ↔ 0 < δ ∧ δ < 2 * Real.pi := by
  refine ⟨fun h => ⟨h.1, lt_of_not_ge fun h' => not_isShift_two_pi π h' h⟩, fun h => ⟨h.1, ?_⟩⟩
  rintro A μ (⟨rfl, hμ⟩ | ⟨⟨hA, hF⟩, hirr⟩) ⟨u, ⟨hu1, -, hu2⟩, hne, hu⟩
  · by_contra hle
    refine hne (eq_zero_of_extendedHessian_zero_eq_smul hu1 (fun a => (hu2 a).1) ?_ hμ
      ((not_lt.1 hle).trans_lt h.2))
    rw [← hu]
    change extendedHessian torusModel 0 u =
      extendedHessian torusModel 0 u + (0, constantFamily.gradientDeriv π 0 u.2)
    rw [gradientDeriv_constantFamily]
    simp
  · exact absurd hirr (not_isIrreducible_of_flat_torus hA
      (by simpa [vectorField, gradient_constantFamily] using hF))

/-- A smaller positive number is a shift as well. -/
theorem IsShift.mono {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
    {π : P.Element} {δ δ' : ℝ} (h : IsShift P π δ) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsShift P π δ' :=
  ⟨h0, fun A μ hA hu => hle.trans_lt (h.2 A μ hA hu)⟩

/-- A shift exists only where the Hessian is injective on smooth pairs at every irreducible
critical point: zero would be an eigenvalue of absolute value less than the shift. -/
theorem IsShift.eq_zero_of_hessian_eq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
    {P : PerturbationFamily e} {π : P.Element} {δ : ℝ} (hshift : IsShift P π δ) {B : Form M}
    (hcrit : B ∈ criticalSet P π) (hB : IsIrreducible e B) {v : Pair M} (hv : IsSmoothPair v)
    (hker : hessian P π B v = 0) : v = 0 := by
  by_contra hne
  have hlt := hshift.2 B 0 (.inr ⟨hcrit, hB⟩) ⟨v, hv, hne, hker.trans (zero_smul ℝ v).symm⟩
  linarith [abs_zero (α := ℝ), hshift.1]

section Regime

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- Where the trivial connection is up to gauge the only reducible one, a shift is exactly a
positive number below every non-zero eigenvalue of every critical point, the reducible ones
included: those have the eigenvalues of the trivial connection. -/
theorem isShift_zero_iff_forall_critical (hP : HasOnlyTrivialReducible P P.zero) {δ : ℝ}
    (hnd : ∀ A ∈ criticalSet P P.zero, IsIrreducible e A → ∀ u, IsSmoothPair u → u ≠ 0 →
      hessian P P.zero A u ≠ 0) :
    IsShift P P.zero δ ↔ 0 < δ ∧ ∀ A ∈ criticalSet P P.zero, ∀ μ : ℝ, μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P P.zero A u = μ • u) → δ < |μ| := by
  refine ⟨fun h => ⟨h.1, fun A hA μ hμ ⟨u, hu, hne, he⟩ => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · by_cases hirr : IsIrreducible e A
    · exact h.2 A μ (Or.inr ⟨hA, hirr⟩) ⟨u, hu, hne, he⟩
    obtain ⟨g, hg, rfl⟩ := hP.2.2 A hA hirr
    have hs := star_mem_gaugeGroup hg
    refine h.2 0 μ (Or.inl ⟨rfl, hμ⟩) ⟨_, hu.gaugeConj hs, fun h0 => hne ?_, ?_⟩
    · have hz : ∀ (v : ℍ[ℝ]) x, star (star (g x)) * v * star (g x) = 0 → v = 0 := fun v x hv => by
        have := congrArg (fun w => star (g x) * w * g x) hv
        simpa [mul_assoc, star_mul_of_mem_gaugeGroup hg, ← mul_assoc (star (g x)) (g x)] using this
      exact Prod.ext (funext fun x => hz _ x (congrFun (congrArg Prod.fst h0) x))
        (funext fun a => funext fun x => hz _ x (congrFun (congrFun (congrArg Prod.snd h0) a) x))
    · rw [hessian_zero] at he ⊢
      have hc := extendedHessian_gaugeTransform e hs (gaugeTransform e g 0) hu
      have hback : gaugeTransform e (fun y => star (g y)) (gaugeTransform e g 0) = 0 := by
        rw [← gaugeTransform_mul e hg hs, show (fun x => g x * star (g x)) = fun _ => (1 : ℍ[ℝ])
          from funext (mul_star_of_mem_gaugeGroup hg)]
        funext a x
        simp [gaugeTransform, deriv_const]
      rw [hback, he] at hc
      rw [hc]
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;> simp
  · rintro A μ (⟨rfl, hμ⟩ | ⟨hA, hirr⟩) ⟨u, hu, hne, he⟩
    · exact h.2 0 hP.1 μ hμ ⟨u, hu, hne, he⟩
    · refine h.2 A hA μ (fun h0 => hnd A hA hirr u hu hne ?_) ⟨u, hu, hne, he⟩
      rw [he, h0, zero_smul]

/-- On a closed homology sphere a shift bounds the non-zero eigenvalues at all flat connections,
the reducible ones included. -/
theorem IsShift.lt_abs_of_flat [T2Space M] [CompactSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {δ : ℝ} (hδ : IsShift P P.zero δ)
    (hnd : ∀ A ∈ criticalSet P P.zero, IsIrreducible e A → ∀ u, IsSmoothPair u → u ≠ 0 →
      hessian P P.zero A u ≠ 0)
    {A : Form M} (hA : IsConnection A) (hF : starCurvature e A = 0) {μ : ℝ} (hμ : μ ≠ 0)
    {u : Pair M} (hu : IsSmoothPair u) (hne : u ≠ 0)
    (he : extendedHessian e A u = μ • u) : δ < |μ| :=
  ((isShift_zero_iff_forall_critical P (hasOnlyTrivialReducible_zero P hM) hnd).1 hδ).2 A
    (by rw [criticalSet_zero]; exact ⟨hA, hF⟩) μ hμ ⟨u, hu, hne, by rw [hessian_zero, he]⟩

end Regime

/-! ### Paths -/

section Paths

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A A' : Form M} {B : ℝ → Form M}

/-- A smooth change of parameter that fixes the ends gives a path again. -/
theorem IsPath.reparam (h : IsPath A A' B) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) : IsPath A A' fun t => B (φ t) :=
  ⟨by simp [h0, h.1], by simp [h1, h.2.1], fun t => h.2.2.1 (φ t), fun a =>
    (h.2.2.2 a).comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩

/-- A path run backwards is a path between the ends in the other order. -/
theorem IsPath.symm (h : IsPath A A' B) : IsPath A' A fun t => B (1 - t) :=
  ⟨by simp [h.2.1], by simp [h.1], fun t => h.2.2.1 (1 - t), fun a =>
    (h.2.2.2 a).comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)⟩

/-- The power `n + 1 / 2` is not smooth at the origin. -/
theorem not_contDiff_rpow (n : ℕ) : ¬ ContDiff ℝ ∞ fun t : ℝ => t ^ (n + 1 / 2 : ℝ) := fun h => by
  have h1 := (h.iterate_deriv n).differentiable (by simp) 0
  rw [show deriv^[n] (fun t : ℝ => t ^ (n + 1 / 2 : ℝ)) = fun t =>
      (descPochhammer ℝ n).eval (n + 1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) from
    funext fun t => (Real.iter_deriv_rpow_const _ t n).trans (by rw [add_sub_cancel_left])] at h1
  have hc : (descPochhammer ℝ n).eval (n + 1 / 2 : ℝ) ≠ 0 :=
    (descPochhammer_pos (by linarith)).ne'
  refine Real.not_differentiableAt_rpow_const_zero (r := 1 / 2) (by norm_num) (by norm_num) ?_
  exact (h1.const_mul ((descPochhammer ℝ n).eval (n + 1 / 2 : ℝ))⁻¹).congr_of_eventuallyEq
    (.of_forall fun t => (inv_mul_cancel_left₀ hc _).symm)

/-- No finite order of differentiability is enough: from the trivial connection to another one `α`
the connections `t ^ (n + 1 / 2) α` are `n` times differentiable in time and point together, and no
path. -/
theorem not_isPath_rpow {α : Form M} (hα : IsConnection α) (hne : α ≠ 0) (n : ℕ) :
    (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) n
      fun p : ℝ × M => (p.1 ^ (n + 1 / 2 : ℝ) • α) a p.2) ∧
      ¬ IsPath 0 α fun t => t ^ (n + 1 / 2 : ℝ) • α := by
  refine ⟨fun a => ?_, fun h => ?_⟩
  · exact ((Real.contDiff_rpow_const_of_le (by linarith)).contMDiff.comp contMDiff_fst).smul
      (((hα a).1.of_le (by exact_mod_cast le_top)).comp contMDiff_snd)
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
    have h1 : ContDiff ℝ ∞ fun t : ℝ => t ^ (n + 1 / 2 : ℝ) • α a x :=
      ((h.2.2.2 a).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have h2 := (h1.inner ℝ (contDiff_const (c := α a x))).mul
      (contDiff_const (c := (⟪α a x, α a x⟫)⁻¹))
    refine not_contDiff_rpow n (contDiff_iff_contDiffAt.2 fun t =>
      h2.contDiffAt.congr_of_eventuallyEq (.of_forall fun t => ?_))
    beta_reduce
    rw [real_inner_smul_left, mul_assoc, mul_inv_cancel₀ (inner_self_ne_zero.2 hx), mul_one]

end Paths

/-- A jump in time is no path, although each of its values is a connection and the ends are
right. -/
theorem not_isPath_jump :
    ¬ IsPath (0 : Form (Manifold.FlatTorus 3)) (abelianForm 1)
      (fun t => if t < 1 / 2 then 0 else abelianForm 1) := fun h => by
  have hc : Continuous fun t : ℝ =>
      ((if t < 1 / 2 then (0 : Form (Manifold.FlatTorus 3)) else abelianForm 1) 0 0).imI :=
    Quaternion.continuous_imI.comp
      (((h.2.2.2 0).continuous).comp (continuous_id.prodMk continuous_const))
  have hv : (abelianForm 1 0 0).imI = (1 : ℝ) := by
    rw [show abelianForm 1 0 0 = (1 : ℝ) • SingularInstanton.imUnit 0 from rfl, one_smul]
    rfl
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num [hv])
  by_cases hlt : t < 1 / 2
  · simp only [if_pos hlt, Pi.zero_apply, Quaternion.imI_zero] at ht
    norm_num at ht
  · simp only [if_neg hlt, hv] at ht
    norm_num at ht

/-! ### Gradings -/

/-- The straight path to a connection is a path. -/
theorem isPath_line {α : Form (Manifold.FlatTorus 3)} (hα : IsConnection α) :
    IsPath 0 α fun t => t • α := by
  refine ⟨zero_smul ℝ α, one_smul ℝ α, fun t a => ⟨?_, fun x => ?_⟩, fun a => ?_⟩
  · exact (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := t)).smul (hα a).1
  · simp [(hα a).2 x]
  · exact contMDiff_fst.smul ((hα a).1.comp contMDiff_snd)

/-- A path has the given ends: the constant path does not lead to another connection. -/
theorem not_isPath_const {α : Form (Manifold.FlatTorus 3)} (hα : α ≠ 0) :
    ¬ IsPath 0 α fun _ => 0 :=
  fun h => hα h.2.1.symm

/-- A path consists of connections at every time: the real forms `t (1 - t)` of the torus start and
end at the trivial connection, but are no connections in between. -/
theorem not_isPath_real :
    ¬ IsPath (0 : Form (Manifold.FlatTorus 3)) 0 (fun t _ _ => ((t * (1 - t) : ℝ) : ℍ[ℝ])) :=
  fun h => by
    have h1 := (h.2.2.1 (1 / 2) 0).2 0
    rw [Quaternion.re_coe] at h1
    norm_num at h1

/-- Continuity is not enough: some jointly continuous family of connections of the torus starting
at the trivial one is no path, having a corner in time. -/
theorem exists_continuous_not_isPath :
    ∃ B : ℝ → Form (Manifold.FlatTorus 3), B 0 = 0 ∧ (∀ t, IsConnection (B t)) ∧
      (∀ a, Continuous fun p : ℝ × Manifold.FlatTorus 3 => B p.1 a p.2) ∧
        ¬ IsPath 0 (B 1) B := by
  refine ⟨GaugeAnalysis.ClosedNotPath.corner, ?_, fun t a => ?_, fun a => ?_, fun h => ?_⟩
  · funext a x
    norm_num [GaugeAnalysis.ClosedNotPath.corner, GaugeAnalysis.ClosedNotPath.scalarForm]
  · rw [show GaugeAnalysis.ClosedNotPath.corner t a = fun _ => GaugeAnalysis.ClosedNotPath.corner t a 0
      from funext fun _ => rfl]
    refine ⟨contMDiff_const, fun x => ?_⟩
    by_cases ha : a = 0 <;>
      simp [GaugeAnalysis.ClosedNotPath.corner, GaugeAnalysis.ClosedNotPath.scalarForm, ha,
        SingularInstanton.re_imUnit]
  · by_cases ha : a = 0 <;>
      simp [GaugeAnalysis.ClosedNotPath.corner, GaugeAnalysis.ClosedNotPath.scalarForm, ha] <;> fun_prop
  · refine GaugeAnalysis.ClosedNotPath.not_isPath_corner ?_
    convert h using 1
    funext a x
    norm_num [GaugeAnalysis.ClosedNotPath.corner, GaugeAnalysis.ClosedNotPath.scalarForm]

/-- Smoothness in the time at each point is not enough either: a family of connections of the
torus can have it and be no path, not being continuous in time and point together. -/
theorem exists_separately_smooth_not_isPath :
    ∃ B : ℝ → Form (Manifold.FlatTorus 3), B 0 = 0 ∧ (∀ t, IsConnection (B t)) ∧
      (∀ a x, ContDiff ℝ ∞ fun t => B t a x) ∧ ¬ IsPath 0 (B 1) B :=
  ⟨GaugeAnalysis.ClosedNotPath.separate, by
    funext a x
    simp [GaugeAnalysis.ClosedNotPath.separate, GaugeAnalysis.ClosedNotPath.scalarForm],
    GaugeAnalysis.ClosedNotPath.isConnection_separate, GaugeAnalysis.ClosedNotPath.contDiff_separate,
    GaugeAnalysis.ClosedNotPath.not_isPath_separate⟩

/-- Only connections have grades: a form with a real component has none. -/
theorem not_isGrade_real (π : constantFamily.Element) (i : ZMod 8) :
    ¬ IsGrade constantFamily π (fun _ _ => 1) i := by
  rintro ⟨δ, B, n, -, ⟨-, h1, hc, -⟩, -⟩
  have h := (hc 1 0).2 (0 : Manifold.FlatTorus 3)
  rw [h1] at h
  simp at h

section Graph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A : Form M} (δ : ℝ)

/-- At a connection of a closed manifold the pairs `(u, L u - δ u)` already form a subspace: the
graph of the shifted Hessian has no other elements. -/
theorem mem_shiftGraph_iff (hA : IsConnection A) {p : Pair M × Pair M} :
    p ∈ Submodule.span ℝ {q : Pair M × Pair M |
        IsSmoothPair q.1 ∧ q.2 = hessian P π A q.1 - δ • q.1} ↔
      IsSmoothPair p.1 ∧ p.2 = hessian P π A p.1 - δ • p.1 := by
  refine ⟨fun hp => ?_, fun h => Submodule.subset_span h⟩
  induction hp using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    have h := hessian_smul P π hA (isSmoothPair_zero (M := M)) 0
    rw [zero_smul, zero_smul] at h
    exact ⟨isSmoothPair_zero, by simp [h]⟩
  | add x y _ _ ihx ihy =>
    refine ⟨ihx.1.add ihy.1, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, ihx.2, ihy.2, hessian_add P π hA ihx.1 ihy.1, smul_add]
    abel
  | smul c x _ ih =>
    refine ⟨ih.1.smul c, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, ih.2, hessian_smul P π hA ih.1, smul_sub,
      smul_comm c δ]

/-- The shifted Hessian takes the value `L u - δ u` at every smooth pair and is defined at no
other pair. -/
theorem shiftedHessian_apply (hA : IsConnection A) :
    (∀ u, u ∈ (shiftedHessian P π δ A).domain ↔ IsSmoothPair u) ∧
      ∀ u : (shiftedHessian P π δ A).domain, shiftedHessian P π δ A u =
        hessian P π A (u : Pair M) - δ • (u : Pair M) := by
  have hfun : ∀ x ∈ Submodule.span ℝ {q : Pair M × Pair M |
      IsSmoothPair q.1 ∧ q.2 = hessian P π A q.1 - δ • q.1}, x.1 = 0 → x.2 = 0 := fun x hx h0 => by
    have h := hessian_smul P π hA (isSmoothPair_zero (M := M)) 0
    rw [zero_smul, zero_smul] at h
    rw [((mem_shiftGraph_iff P π δ hA).1 hx).2, h0, h, smul_zero, sub_zero]
  refine ⟨fun u => ⟨?_, fun hu => ?_⟩, fun u =>
    ((mem_shiftGraph_iff P π δ hA).1 (Submodule.mem_graph_toLinearPMap hfun u)).2⟩
  · rintro ⟨p, hp, rfl⟩
    exact ((mem_shiftGraph_iff P π δ hA).1 hp).1
  · exact ⟨(u, hessian P π A u - δ • u), Submodule.subset_span ⟨hu, rfl⟩, rfl⟩

/-- The eigenvectors of the shifted Hessian for `μ` are the smooth eigenvectors of `L` for
`μ + δ`. -/
theorem mem_eigenspace_shiftedHessian_iff (hA : IsConnection A) {μ : ℝ} {u : Pair M} :
    u ∈ SpectralFlow.eigenspace (shiftedHessian P π δ A) μ ↔
      IsSmoothPair u ∧ hessian P π A u = (μ + δ) • u := by
  obtain ⟨hdom, hval⟩ := shiftedHessian_apply P π δ hA
  simp only [SpectralFlow.eigenspace, Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : shiftedHessian P π δ A w = μ • (w : Pair M) := sub_eq_zero.1 hw
    rw [hval w, sub_eq_iff_eq_add, ← add_smul] at hw'
    exact ⟨(hdom _).1 w.2, hw'⟩
  · rintro ⟨hu, he⟩
    refine ⟨⟨u, (hdom u).2 hu⟩, sub_eq_zero.2 ?_, rfl⟩
    refine (hval ⟨u, (hdom u).2 hu⟩).trans ?_
    rw [he, add_smul, add_sub_cancel_right]
    rfl

end Graph

/-- The eigenvalue `-2π` of `L` at the trivial connection is the eigenvalue `-3π` of `L - π`. -/
theorem mem_eigenspace_phaseForm (π : constantFamily.Element) :
    ((0 : Manifold.FlatTorus 3 → ℍ[ℝ]), phaseForm qi) ∈
      SpectralFlow.eigenspace (shiftedHessian constantFamily π Real.pi 0) (-(3 * Real.pi)) := by
  rw [mem_eigenspace_shiftedHessian_iff constantFamily π Real.pi isConnection_zero,
    hessian_zero_phaseForm]
  exact ⟨⟨contMDiff_const, fun _ => by simp, isConnection_phaseForm qi_re⟩, by ring_nf⟩

/-- For a shift the shifted Hessian at the trivial connection of the torus has no eigenvalue in
`[-π/2, π/2]` when the shift is `π`. -/
theorem eigenspace_shiftedHessian_torus (π : constantFamily.Element) {μ : ℝ}
    (hμ : |μ| ≤ Real.pi / 2) :
    SpectralFlow.eigenspace (shiftedHessian constantFamily π Real.pi 0) μ = ⊥ := by
  have h1 := Real.pi_pos
  have h2 := abs_le.1 hμ
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  obtain ⟨hs, he⟩ :=
    (mem_eigenspace_shiftedHessian_iff constantFamily π Real.pi isConnection_zero).1 hu
  refine eq_zero_of_extendedHessian_zero_eq_smul hs.1 (fun a => (hs.2.2 a).1) ?_ (μ := μ + Real.pi)
    (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← he]
  simp [hessian, gradientDeriv_constantFamily]

/-- The trivial connection of the torus has the grade `0`: the constant path has no flow. -/
theorem isGrade_torus_zero (π : constantFamily.Element) : IsGrade constantFamily π 0 0 := by
  have h1 := Real.pi_pos
  have hbot : ∀ s : Set ℝ, s ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) →
      SpectralFlow.spectralSubspace (shiftedHessian constantFamily π Real.pi 0) s = ⊥ :=
    fun s hs => by
      simp only [SpectralFlow.spectralSubspace, iSup_eq_bot]
      exact fun μ hμ => eigenspace_shiftedHessian_torus π (abs_le.2 (hs hμ))
  refine ⟨Real.pi, fun _ => 0, 0, ⟨h1, fun A μ hA hμ => ((isShift_torus_iff π Real.pi).2
    ⟨h1, by linarith⟩).2 A μ (.inl ⟨hA.elim id id, hμ⟩)⟩,
    ⟨rfl, rfl, fun _ a => ⟨contMDiff_const, fun _ => by simp⟩, fun _ => contMDiff_const⟩,
    ⟨1, fun i => (i : ℝ), fun _ => Real.pi / 2, by simp, by simp, fun i hi => ?_, by simp⟩, by simp⟩
  obtain rfl : i = 0 := by omega
  refine ⟨by simp, by linarith, fun t _ => ⟨eigenspace_shiftedHessian_torus π ?_,
    eigenspace_shiftedHessian_torus π ?_, ?_,
    fun x _ y _ _ _ => Filter.Eventually.of_forall fun _ => rfl⟩⟩
  · rw [abs_of_pos (by linarith)]
  · rw [abs_neg, abs_of_pos (by linarith)]
  · rw [hbot _ subset_rfl]
    infer_instance

section Choices

open FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- **On a closed manifold every connection has exactly one grade**, whatever the path and the
number `δ`, also where the Hessian has a kernel. -/
theorem existsUnique_isGrade {α : Form M} (hα : IsConnection α) : ∃! i, IsGrade P π α i :=
  FarTopology.InstantonClosed.existsUnique_isGrade P π hα

/-- So it is in particular on a closed manifold with a shift. -/
theorem IsShift.exists_isGrade {δ : ℝ} (_ : IsShift P π δ) {α : Form M} (hα : IsConnection α) :
    ∃ i, IsGrade P π α i :=
  (existsUnique_isGrade hα).exists

/-- On a closed manifold gauge equivalent connections have the same grade: along a loop the flow is
eight times a degree. -/
theorem isGrade_gaugeTransform_iff {α : Form M} (hα : IsConnection α) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (i : ZMod 8) :
    IsGrade P π (gaugeTransform e g α) i ↔ IsGrade P π α i :=
  FarTopology.InstantonClosed.isGrade_gaugeTransform_iff P π hα hg i

open Filter Topology in
/-- **Small positive `δ`**: along a path to any connection, also one where the Hessian has a kernel,
they all give one flow, and its class is the only grade. -/
theorem exists_flow_isGrade_iff {α : Form M} {B : ℝ → Form M} (hB : IsPath 0 α B) :
    ∃ n : ℤ, (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) ∧
      ∀ i, IsGrade P π α i ↔ i = n := by
  obtain ⟨n, hn⟩ := exists_eventually_isSpectralFlow P π hB
  exact ⟨n, hn, fun i => ⟨fun hi => (eq_of_isGrade hi hB hn.frequently).symm,
    fun hi => (isGrade_iff_eventually P π).2 ⟨B, n, hB, hn, hi.symm⟩⟩⟩

/-- Where one number `δ` serves as a shift for all irreducible critical points, the grade of each is
the flow of `L - δ` for that number, along any path. -/
theorem IsShift.isGrade_iff {δ : ℝ} (hδ : IsShift P π δ) {α : Form M} (hα : α ∈ criticalSet P π)
    (hirr : IsIrreducible e α) {B : ℝ → Form M} (hB : IsPath 0 α B) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) (i : ZMod 8) :
    IsGrade P π α i ↔ i = n := by
  have h := (isGrade_iff_of_isShift P π hδ (.inr ⟨hα, hirr⟩)).2 ⟨B, n, hB, hn, rfl⟩
  exact ⟨fun hi => (existsUnique_isGrade hα.1).unique hi h, fun hi => hi ▸ h⟩

/-- The convention at the ends: if `m` is the flow of the Hessians themselves, for which an
eigenvalue zero counts as non-negative, the grade is `m` plus the dimension of the kernel at the
trivial connection less that at `α`. -/
theorem isGrade_iff_eq_add_kernels {α : Form M} {B : ℝ → Form M} (hB : IsPath 0 α B) {m : ℤ}
    (hm : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π 0 (B t)) 0 1 m) (i : ZMod 8) :
    IsGrade P π α i ↔ i = m + SpectralFlow.eigenCount (shiftedHessian P π 0 0) {0} -
      SpectralFlow.eigenCount (shiftedHessian P π 0 α) {0} := by
  rw [isGrade_iff_of_isSpectralFlow P π hB hm, sub_add_eq_add_sub]

open Filter Topology in
/-- **The relative grading**: along a path from `α` to `β` the grade changes by the flow of `L - δ`
for small positive `δ`. -/
theorem isGrade_iff_eq_add_flow {α β : Form M} {B : ℝ → Form M} (hB : IsPath α β B) {n : ℤ}
    (hn : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n)
    {i : ZMod 8} (hi : IsGrade P π α i) (j : ZMod 8) : IsGrade P π β j ↔ j = i + n := by
  have h := isGrade_add hi hB hn.frequently
  exact ⟨fun hj => (existsUnique_isGrade (hB.2.1 ▸ hB.2.2.1 1)).unique hj h, fun hj => hj ▸ h⟩

end Choices

/-- The trivial connection of the torus has the grade `0` and no other, for any loop. -/
theorem isGrade_torus_zero_iff (π : constantFamily.Element) (i : ZMod 8) :
    IsGrade constantFamily π 0 i ↔ i = 0 :=
  ⟨fun h => (existsUnique_isGrade isConnection_zero).unique h (isGrade_torus_zero π),
    fun h => h ▸ isGrade_torus_zero π⟩

/-- On the round three-sphere, where no irreducible connection is critical, a shift exists, and the
trivial connection has the grade `0` and no other. -/
theorem exists_isShift_sphere (π : sphereFamily.Element) :
    (∃ δ, IsShift sphereFamily π δ) ∧ ∀ i : ZMod 8, IsGrade sphereFamily π 0 i ↔ i = 0 := by
  have h : ∀ A ∈ criticalSet sphereFamily π, ¬ IsIrreducible sphereModel A := fun _ =>
    GaugeAnalysis.not_isIrreducible_of_mem_criticalSet_sphere π
  have := GaugeAnalysis.isEmpty_irreducibleCriticalClass_sphere π
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨δ, hδ⟩ := FarTopology.InstantonClosed.exists_isShift sphereFamily π
    fun A hA hirr => absurd hirr (h A hA)
  refine ⟨⟨δ, hδ⟩, fun i => ?_⟩
  have hc : IsPath (0 : Form (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 0 fun _ => 0 :=
    ⟨rfl, rfl, fun _ => isConnection_trivial, fun _ => contMDiff_const⟩
  obtain ⟨m, hm⟩ := FarTopology.InstantonClosed.exists_isSpectralFlow_shiftedHessian sphereFamily
    π δ hc
  have hg : IsGrade sphereFamily π 0 0 :=
    (FarTopology.InstantonClosed.isGrade_iff_of_isShift sphereFamily π hδ (.inl rfl)).2
      ⟨_, m, hc, hm, by simp [hm.eq_zero_of_constant]⟩
  exact ⟨fun hi => (existsUnique_isGrade isConnection_trivial).unique hi hg, fun hi => hi ▸ hg⟩

/-- Along every path on the three-sphere from the trivial connection to its transform by the
identity, of degree one, exactly eight eigenvalues pass from negative to positive: the sign of the
flow, and why the grade is taken modulo eight. -/
theorem isSpectralFlow_sphereQuaternion (π : sphereFamily.Element) (δ : ℝ)
    {B : ℝ → Form (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hB : IsPath 0 (gaugeTransform sphereModel sphereQuaternion 0) B) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian sphereFamily π δ (B t)) 0 1 8 := by
  obtain ⟨n, hn, hdeg⟩ := FarTopology.InstantonClosed.exists_isSpectralFlow_eq_gaugeDegree
    sphereModel sphereFamily π δ sphereQuaternion_mem_gaugeGroup hB
  rw [gaugeDegree_sphereQuaternion, mul_one] at hdeg
  rwa [show n = 8 by exact_mod_cast hdeg] at hn

/-- Three, not five: on two three-spheres, the second of radius `10 000`, the connection that is
`(i, j, k) / 100` on the first and trivial on the second has the grade `3` alone, as three
eigenvalues rise along every path. -/
theorem isGrade_twoSpheres
    (π : (loopFreeFamily (GaugeAnalysis.SphereGrade.twoModel
      (show (0 : ℝ) < (1 / 100) ^ 2 by norm_num))).Element) (i : ZMod 8) :
    IsGrade (loopFreeFamily (GaugeAnalysis.SphereGrade.twoModel
      (show (0 : ℝ) < (1 / 100) ^ 2 by norm_num))) π (GaugeAnalysis.SphereGrade.twoForm (1 / 100)) i ↔
      i = 3 :=
  GaugeAnalysis.SphereGrade.isGrade_twoForm_iff (s := 1 / 100) (by norm_num) (by norm_num) π i

/-- The irreducible points count: the half-turn manifold, whose flat quaternion-group connection
is degenerate, has no shift. -/
theorem not_isShift_halfTurn (π : (loopFreeFamily halfTurnModel).Element)
    (δ : ℝ) : ¬ IsShift (loopFreeFamily halfTurnModel) π δ :=
  GaugeAnalysis.HalfTurnFlat.not_isShift π δ

/-- A degenerate example: that irreducible flat connection, where the Hessian has a kernel, has
exactly one grade all the same. -/
theorem exists_isGrade_halfTurn (π : (loopFreeFamily halfTurnModel).Element) :
    ∃ A ∈ criticalSet (loopFreeFamily halfTurnModel) π, IsIrreducible halfTurnModel A ∧
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian (loopFreeFamily halfTurnModel) π A u = 0) ∧
      ∃! i, IsGrade (loopFreeFamily halfTurnModel) π A i :=
  ⟨_, GaugeAnalysis.criticalSet_loopFreeFamily π ▸ GaugeAnalysis.HalfTurnFlat.mem_criticalSet_zero _,
    GaugeAnalysis.HalfTurnFlat.isIrreducible_connection,
    GaugeAnalysis.HalfTurnFlat.exists_ne_zero_hessian_eq_zero π,
    existsUnique_isGrade GaugeAnalysis.HalfTurnFlat.isConnection_connection⟩

/-- Shifts depend on the perturbation: on the torus a number that is one without perturbation is
none for some perturbation, whose Hessian at a critical point has a smaller eigenvalue. -/
theorem exists_isShift_not_isShift :
    ∃ (P : PerturbationFamily torusModel) (π : P.Element) (δ : ℝ),
      IsShift constantFamily constantFamily.zero δ ∧ ¬ IsShift P π δ := by
  obtain ⟨P, π, hπ⟩ := GaugeAnalysis.TorusTrajectory.exists_isAxisPerturbation
  exact ⟨P.toPerturbationFamily, π, 1 / 16,
    (isShift_torus_iff _ _).2 ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
    fun h => (GaugeAnalysis.TorusTrajectory.lt_of_isShift hπ h).false⟩

open scoped Matrix.Norms.L2Operator in
/-- The grade against the spectral flow of the odd signature operators: on the Poincaré sphere
there are generators, and each has minus the class of that flow for the metric of the frame and
the opposite orientation. -/
theorem exists_isGrade_neg_isSpectralFlow_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : Manifold3.SphereQuotient Quaternion.binaryIcosahedral => TangentSpace (𝓡 3) x)),
      (∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0) ∧
      Nonempty (IrreducibleCriticalClass (loopFreeFamily e) (loopFreeFamily e).zero) ∧
      ∀ B : IrreducibleCriticalPoint (loopFreeFamily e) (loopFreeFamily e).zero,
        ∃ (hB : IsConnection B.1) (i : ZMod 8),
          Gauge.IsSpectralFlow g
            (-Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral)
            (gaugeConnection e hB) i ∧
          IsGrade (loopFreeFamily e) (loopFreeFamily e).zero B.1 (-i) :=
  GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_grade

/-- The value at a generator: on the Poincaré sphere, in the frame to which the quaternion frame of
the three-sphere descends, the connection `(i, j, k)` is an irreducible critical point with the
grade `4` and no other, so Floer's degree is `1`: four eigenvalues rise along `t (i, j, k)`. -/
theorem exists_isGrade_poincare_iff
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      (∀ a x, mfderiv (𝓡 3) (𝓡 3) (Manifold3.sphereCover Quaternion.binaryIcosahedral) x
        (sphereModel.toFun a x) =
          e.toFun a (Manifold3.sphereCover Quaternion.binaryIcosahedral x)) ∧
      ∀ π : (loopFreeFamily e).Element,
        (fun a _ => SingularInstanton.imUnit a) ∈ criticalSet (loopFreeFamily e) π ∧
        IsIrreducible e (fun a _ => SingularInstanton.imUnit a) ∧
        ∀ i : ZMod 8, IsGrade (loopFreeFamily e) π (fun a _ => SingularInstanton.imUnit a) i ↔
          i = 4 := by
  obtain ⟨e, he⟩ := GaugeAnalysis.exists_orientedFrame_sphereQuotient Quaternion.binaryIcosahedral
  exact ⟨e, he, fun π => ⟨GaugeAnalysis.criticalSet_loopFreeFamily π ▸
      GaugeAnalysis.unitForm_mem_criticalSet_zero he (loopFreeFamily e),
    (GaugeAnalysis.isIrreducible_unitForm_iff he).2 GaugeAnalysis.exists_not_commute_binaryIcosahedral,
    FurtherNotions.PoincareGrade.isGrade_unitForm_iff he π⟩⟩

/-- A shift beside irreducible critical points: on the Poincaré sphere, in the frame to which the
quaternion frame of the three-sphere descends, there are such points and there is a shift. -/
theorem exists_isShift_poincare
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral),
      (∀ a x, mfderiv (𝓡 3) (𝓡 3) (Manifold3.sphereCover Quaternion.binaryIcosahedral) x
        (sphereModel.toFun a x) =
          e.toFun a (Manifold3.sphereCover Quaternion.binaryIcosahedral x)) ∧
      ∀ π : (loopFreeFamily e).Element,
        (∃ A ∈ criticalSet (loopFreeFamily e) π, IsIrreducible e A) ∧
          ∃ δ, IsShift (loopFreeFamily e) π δ := by
  obtain ⟨e, he, h⟩ := exists_isGrade_poincare_iff
  refine ⟨e, he, fun π => ⟨⟨_, (h π).1, (h π).2.1⟩, ?_⟩⟩
  obtain ⟨x₀⟩ : Nonempty (Manifold3.SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  have := Manifold3.SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
  have hcard : Nat.card (IrreducibleCriticalClass (loopFreeFamily e) π) = 2 :=
    FurtherNotions.PoincareClasses.card_irreducibleCriticalClass fun A => by
      rw [GaugeAnalysis.criticalSet_loopFreeFamily, criticalSet_zero_eq_flat]
      rfl
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne two_ne_zero)
  exact FarTopology.InstantonClosed.exists_isShift _ π fun A hA _ =>
    GaugeAnalysis.isNondegenerate_loopFreeFamily_of_finite (x₀ := x₀) hA

section Unperturbed

open FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

open scoped Matrix.Norms.L2Operator in
/-- **Without a perturbation the grade gives back the spectral flow of the odd signature
operators**: on a closed homology sphere any connection has the grade `i` exactly if that flow, for
the metric and the orientation of the frame, has the class `i - 3`, as the kernel at the trivial
connection has dimension three and counts as non-negative there. -/
theorem isGrade_zero_iff_isSpectralFlow (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {e : OrientedFrame o} {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (P : PerturbationFamily e) {A : Form M} (hA : IsConnection A) (i : ZMod 8) :
    IsGrade P P.zero A i ↔ Gauge.IsSpectralFlow g o (gaugeConnection e hA) (i - 3) := by
  rw [isSpectralFlow_iff_isGrade hg P hA, eigenCount_shiftedHessian_trivial hM P, Nat.cast_ofNat,
    sub_add_cancel]

open scoped Matrix.Norms.L2Operator in
/-- The case of an irreducible flat connection where a shift exists, as for generic data. -/
theorem IsShift.isGrade_zero_iff_isSpectralFlow
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {e : OrientedFrame o} {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    (P : PerturbationFamily e) {δ : ℝ} (_ : IsShift P P.zero δ) {A : Form M}
    (hA : A ∈ criticalSet P P.zero) (_ : IsIrreducible e A) (i : ZMod 8) :
    IsGrade P P.zero A i ↔ Gauge.IsSpectralFlow g o (gaugeConnection e hA.1) (i - 3) :=
  Closed.isGrade_zero_iff_isSpectralFlow hM hg P hA.1 i

end Unperturbed

/-- On the empty manifold the only grade of the trivial connection is `0`: there is no eigenvalue,
and the spectral flow is not shifted by three. -/
theorem isGrade_empty_iff :
    ∀ i : ZMod 8, IsGrade emptyFamily emptyFamily.zero (0 : Form EmptyThreeManifold) i ↔ i = 0 := by
  have hP : Subsingleton (Pair EmptyThreeManifold) :=
    ⟨fun _ _ => Prod.ext (funext fun x => isEmptyElim x) (form_eq _ _)⟩
  have hn : ∀ (T : Pair EmptyThreeManifold →ₗ.[ℝ] Pair EmptyThreeManifold) (s : Set ℝ),
      SpectralFlow.eigenCount T s = 0 := fun T s => Module.finrank_zero_of_subsingleton
  refine fun i => ⟨?_, ?_⟩
  · rintro ⟨δ, B, n, -, -, ⟨k, t, a, -, -, -, rfl⟩, rfl⟩
    simp [hn]
  · rintro rfl
    refine ⟨1, fun _ => 0, 0,
      ⟨one_pos, fun A μ _ _ ⟨u, _, hu, _⟩ => absurd (Subsingleton.elim u 0) hu⟩,
      ⟨rfl, rfl, fun _ a => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
        fun _ p => isEmptyElim p.2⟩,
      ⟨1, fun i => (i : ℝ), fun _ => 1, by simp, by simp, fun j _ => ⟨by simp, one_pos, fun _ _ =>
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, inferInstance, fun _ _ _ _ _ _ =>
          Filter.Eventually.of_forall fun _ => rfl⟩⟩, by simp [hn]⟩, by simp⟩

/-- Below `5π/4` the non-zero eigenvalues of the Hessian at the abelian connection `(3π/8 i, 0, 0)`
of the torus are `3π/4` in absolute value. -/
theorem abs_eigenvalue_abelianForm {μ : ℝ} (hμ : μ ≠ 0) (hlt : |μ| < 5 * Real.pi / 4)
    {u : Pair (Manifold.FlatTorus 3)} (hu : IsSmoothPair u) (hne : u ≠ 0)
    (h : extendedHessian torusModel (abelianForm (3 * Real.pi / 8)) u = μ • u) :
    |μ| = 3 * Real.pi / 4 := by
  have hpos := Real.pi_pos
  have key : ∀ {μ : ℝ} {u : Pair (Manifold.FlatTorus 3)}, 0 < μ → μ < 5 * Real.pi / 4 →
      IsSmoothPair u → u ≠ 0 →
      extendedHessian torusModel (abelianForm (3 * Real.pi / 8)) u = μ • u →
      μ = 3 * Real.pi / 4 := fun h0 h1 hu hne h => by
    by_contra hcon
    exact hne ((mem_range_abelianEigen (by positivity) h0 (by linarith) hu h).2 fun he =>
      hcon (by linarith))
  rcases hμ.lt_or_gt with h0 | h0
  · -- a change of signs on the constant pairs carries `μ` to `-μ`
    rw [abs_of_neg h0] at hlt ⊢
    have hc := eq_const_of_extendedHessian_abelianForm_eq_smul (c := 3 * Real.pi / 8)
      (by positivity) (by rw [abs_of_neg h0]; linarith) hu h
    have hu' : u = ((fun _ => u.1 0, fun a _ => u.2 a 0) : Pair (Manifold.FlatTorus 3)) :=
      Prod.ext (funext fun q => (hc q).1) (funext fun a => funext fun q => (hc q).2 a)
    rw [hu', extendedHessian_abelianForm_const] at h
    have e := congrFun (congrArg Prod.fst h) 0
    have e0 := congrFun (congrFun (congrArg Prod.snd h) 0) 0
    have e1 := congrFun (congrFun (congrArg Prod.snd h) 1) 0
    have e2 := congrFun (congrFun (congrArg Prod.snd h) 2) 0
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e e0 e1 e2
    refine key (u := (fun _ => u.1 0, fun a _ => (![-u.2 0 0, u.2 1 0, -u.2 2 0] : Fin 3 → ℍ[ℝ]) a))
      (neg_pos.2 h0) hlt
      ⟨contMDiff_const, fun _ => hu.2.1 0, fun a => ⟨contMDiff_const, fun _ => ?_⟩⟩
      (fun hz => hne ?_) ?_
    · fin_cases a <;> simp [(hu.2.2 _).2]
    · have z := congrFun (congrArg Prod.fst hz) 0
      have z0 := congrFun (congrFun (congrArg Prod.snd hz) 0) 0
      have z1 := congrFun (congrFun (congrArg Prod.snd hz) 1) 0
      have z2 := congrFun (congrFun (congrArg Prod.snd hz) 2) 0
      simp at z z0 z1 z2
      rw [hu']
      refine Prod.ext (funext fun q => z) (funext fun a => funext fun q => ?_)
      fin_cases a <;> assumption
    · have hlie : ∀ v w : ℍ[ℝ], ⁅v, -w⁆ = -⁅v, w⁆ := fun v w => by
        simp only [Ring.lie_def, mul_neg, neg_mul, neg_sub_neg, neg_sub]
      rw [extendedHessian_abelianForm_const]
      refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
      · simp [← e, hlie]
      · fin_cases a <;> simp [← e0, ← e1, ← e2, hlie]
  · rw [abs_of_pos h0] at hlt ⊢
    exact key h0 hlt hu hne h

/-- The abelian connection `(3π/8 i, 0, 0)` of the torus, a flat one where the Hessian has a kernel,
has the grade `4` and no other: along the straight path exactly four eigenvalues of `L - π/2` pass
from negative to positive. -/
theorem isGrade_torus_abelianForm_iff (π : constantFamily.Element) (i : ZMod 8) :
    IsGrade constantFamily π (abelianForm (3 * Real.pi / 8)) i ↔ i = 4 := by
  have hpos := Real.pi_pos
  have he : ∀ t : ℝ, t • abelianForm (3 * Real.pi / 8) = abelianForm (3 * Real.pi / 8 * t) :=
    fun t => by
      funext a x
      simp only [abelianForm, Pi.smul_apply]
      split <;> simp [smul_smul, mul_comm]
  have h4 : IsGrade constantFamily π (abelianForm (3 * Real.pi / 8)) 4 := by
    refine ⟨Real.pi / 2, fun t => t • abelianForm (3 * Real.pi / 8), 4,
      ⟨by positivity, fun A μ hA hμ hex => ?_⟩,
      isPath_line (isConnection_abelianForm _), isSpectralFlow_abelianForm _ fun t μ u => ?_,
      by simp⟩
    · rcases hA with rfl | rfl
      · exact ((isShift_torus_iff π _).2 ⟨by positivity, by linarith⟩).2 0 μ (.inl ⟨rfl, hμ⟩) hex
      · obtain ⟨u, hu, hne, h⟩ := hex
        rcases lt_or_ge |μ| (5 * Real.pi / 4) with hlt | hge
        · rw [abs_eigenvalue_abelianForm hμ hlt hu hne
            (by simpa [hessian, gradientDeriv_constantFamily, Prod.mk_zero_zero] using h)]
          linarith
        · linarith
    · simp only [he]
      rw [mem_eigenspace_shiftedHessian_iff constantFamily π _ (isConnection_abelianForm _)]
      simp [hessian, gradientDeriv_constantFamily, Prod.mk_zero_zero]
  exact ⟨fun h => (existsUnique_isGrade (isConnection_abelianForm _)).unique h h4, fun h => h ▸ h4⟩

/-! ### A perturbed torus -/

section Perturbed

open FarTopology.InstantonClosed GaugeAnalysis.TorusTrajectory SingularInstanton Filter Topology
open Manifold (FlatTorus)

/-- At the connection `s (i, j, k)` of the torus the unperturbed operator `L` keeps the constant
fields, and there `(L - 4 s) (L + 2 s) = 0`. -/
theorem extendedHessianEnd_extendedHessianEnd_constField (s : ℝ) (p : imaginaryValues) :
    extendedHessianEnd (e := torusModel) (isConnection_diagForm s)
        (extendedHessianEnd (e := torusModel) (isConnection_diagForm s) (constField p)) =
      (2 * s) • extendedHessianEnd (e := torusModel) (isConnection_diagForm s) (constField p) +
        (8 * s ^ 2) • constField p := by
  have h : ∀ (q : ℍ[ℝ]) (b : Fin 3 → ℍ[ℝ]),
      extendedHessian torusModel (diagForm s) (fun _ => q, fun a _ => b a) =
        (fun _ => -∑ a, ⁅s • imUnit a, b a⁆, fun a _ => ⁅s • imUnit a, q⁆ +
          (⁅s • imUnit (a + 1), b (a + 2)⁆ - ⁅s • imUnit (a + 2), b (a + 1)⁆)) := fun q b => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, torusModel_deriv_const, torusModel_frameDivergence,
        diagForm]
    · simp [extendedHessian, covDeriv, starCovCurl, torusModel_deriv_const,
        torusModel_structureFunction, diagForm]
  -- the brackets with the three units in coordinates
  have h0 : ∀ q : ℍ[ℝ], (⁅s • imUnit 0, q⁆).re = 0 ∧ (⁅s • imUnit 0, q⁆).imI = 0 ∧
      (⁅s • imUnit 0, q⁆).imJ = -(2 * s * q.imK) ∧ (⁅s • imUnit 0, q⁆).imK = 2 * s * q.imJ :=
    fun q => by simp; constructor <;> ring
  have h1 : ∀ q : ℍ[ℝ], (⁅s • imUnit 1, q⁆).re = 0 ∧ (⁅s • imUnit 1, q⁆).imI = 2 * s * q.imK ∧
      (⁅s • imUnit 1, q⁆).imJ = 0 ∧ (⁅s • imUnit 1, q⁆).imK = -(2 * s * q.imI) :=
    fun q => by simp; constructor <;> ring
  have h2 : ∀ q : ℍ[ℝ], (⁅s • imUnit 2, q⁆).re = 0 ∧ (⁅s • imUnit 2, q⁆).imI = -(2 * s * q.imJ) ∧
      (⁅s • imUnit 2, q⁆).imJ = 2 * s * q.imI ∧ (⁅s • imUnit 2, q⁆).imK = 0 :=
    fun q => by simp; constructor <;> ring
  have hp : ∀ k, (p.1 k).re = 0 := p.2
  refine toPair_injective ?_
  simp only [map_add, map_smul, toPair_extendedHessianEnd, toPair_constField, h]
  refine Prod.ext (funext fun _ => ?_) (funext fun a => funext fun _ => ?_)
  · ext <;> simp [-lie_quaternion, -smul_lie, -lie_smul, -lie_add, -lie_sub, Fin.sum_univ_three,
      h0, h1, h2, hp] <;> ring
  · fin_cases a <;> ext <;> simp [-lie_quaternion, -smul_lie, -lie_smul, -lie_add, -lie_sub,
      Fin.sum_univ_three, h0, h1, h2, hp] <;> ring

/-- For `s` between `1/16` and `1/8` it has no eigenvalue near zero. -/
theorem eq_zero_of_extendedHessianEnd_diagForm {s ν : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8))
    (hν : |ν| < 1 / 8) {w : PairFields torusModel}
    (hw : extendedHessianEnd (e := torusModel) (isConnection_diagForm s) w = ν • w) : w = 0 := by
  have hsym := isSymmetric_extendedHessianEnd (e := torusModel) (isConnection_diagForm s)
  obtain ⟨h1, h2⟩ := abs_lt.1 hν
  obtain ⟨hs1, hs2⟩ := hs
  have hz : IsMeanZero w := fun p => by
    have h := congrArg (⟪·, w⟫) (extendedHessianEnd_extendedHessianEnd_constField s p)
    simp only [inner_add_left, real_inner_smul_left, hsym _ w, hw, real_inner_smul_right] at h
    have h0 : (4 * s - ν) * (ν + 2 * s) * ⟪constField p, w⟫ = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h0).resolve_left (mul_pos (by linarith) (by linarith)).ne'
  have h6 := le_norm_extendedHessianEnd_zero hz
  have hd := norm_extendedHessianEnd_diag_sub_le (s := s) ⟨by linarith, hs2⟩ w
  have ht := norm_le_insert (extendedHessianEnd (e := torusModel) (isConnection_diagForm s) w)
    (extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) w)
  rw [hw, norm_smul, Real.norm_eq_abs] at ht
  rw [hw] at hd
  refine norm_le_zero_iff.1 ?_
  nlinarith [norm_nonneg w]

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- With the perturbation along the three axes it has near zero only the eigenvalue of the direction
`(i, j, k)`. -/
theorem eq_zero_of_hessianEnd_diagForm (h : IsAxisPerturbation P π) {s ν : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (hν : |ν| < 1 / 8) {w : PairFields torusModel}
    (hw : hessianEnd P π (isConnection_diagForm s) w = ν • w)
    (ht : ⟪constField traceVec, w⟫ = 0) : w = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hν
  obtain ⟨hr0, hr1⟩ := rate_div_mem hs
  set m : imaginaryValues →ₗ[ℝ] ℝ := (innerₛₗ ℝ w).comp constField with hm
  have hmp : ∀ p, m p = ⟪constField p, w⟫ := fun p => by
    rw [hm, LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_comm]
  have hker : ∀ p q, hessianEnd P π (isConnection_diagForm s) (constField p) = constField q →
      m q = ν * m p := fun p q hpq => by
    rw [hmp, hmp, ← hpq, (solvableOperator_hessianEnd P π _).isSymmetric, hw,
      real_inner_smul_right]
  have hne : ∀ (c : ℝ) p, c ≠ ν → hessianEnd P π (isConnection_diagForm s) (constField p) =
      constField (c • p) → m p = 0 := fun c p hc hp => by
    have h0 := hker _ _ hp
    rw [map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc)
  have hplane : ∀ i, m (unitAt 0 i) = 0 ∧ m (skewVec i) = 0 := fun i => by
    have e1 := hker _ _ (hessianEnd_unit h hs i)
    have e2 := hker _ _ (hessianEnd_skewVec h hs i)
    simp only [map_add, map_smul, smul_eq_mul] at e1 e2
    have h0 : (8 * s ^ 2 + rate s / s * ν - ν ^ 2) * m (unitAt 0 i) = 0 := by
      linear_combination (ν - rate s / s) * e1 - 2 * s * e2
    have h3 : m (unitAt 0 i) = 0 := (mul_eq_zero.1 h0).resolve_left (by nlinarith [hs.1])
    rw [h3, mul_zero] at e1
    exact ⟨h3, (mul_eq_zero.1 e1).resolve_left (by linarith [hs.1])⟩
  have hz : m = 0 := linearMap_eq_zero (fun i => (hplane i).1) (fun i => (hplane i).2)
    (fun i => hne _ _ (by linarith [hs.1]) (hessianEnd_symVec h hs i))
    (fun i => hne _ _ (by linarith [hs.1]) (hessianEnd_diffVec h hs i)) ((hmp _).trans ht)
  have h6 := le_norm_extendedHessianEnd_zero (w := w) fun p => by
    rw [← hmp, hz, LinearMap.zero_apply]
  have hd := norm_hessianEnd_diag_sub_le h hs w
  have hi := norm_le_insert (hessianEnd P π (isConnection_diagForm s) w)
    (extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) w)
  rw [hw, norm_smul, Real.norm_eq_abs] at hi
  rw [hw] at hd
  refine norm_le_zero_iff.1 ?_
  nlinarith [norm_nonneg w]

/-- The straight path from `(i, j, k) / 16` to `(i, j, k) / 8`. -/
theorem isPath_diagForm :
    IsPath (diagForm (1 / 16)) (diagForm (1 / 8)) fun t => diagForm (1 / 16 + t / 16) :=
  ⟨by norm_num, by norm_num, fun t => isConnection_diagForm _, fun a =>
    (((contDiff_const.add (contDiff_id.div_const 16)).smul contDiff_const).contMDiff).comp
      contMDiff_fst⟩

/-- Along that path no eigenvalue crosses zero without a perturbation. -/
theorem isSpectralFlow_zero_diagForm (P : PerturbationFamily torusModel) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian P P.zero δ (diagForm (1 / 16 + t / 16))) 0 1 0 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with δ hδ
  have h := SpectralFlow.isSpectralFlow_of_eigenspace_eq_map
    (0 : (Fin 0 → ℝ) →ₗ[ℝ] Pair (FlatTorus 3)) (fun v w _ => Subsingleton.elim v w)
    (Pi.basisFun ℝ (Fin 0)) (fun _ => 0) (fun _ i => i.elim0) (fun _ i => i.elim0)
    (fun t => shiftedHessian P P.zero δ (diagForm (1 / 16 + t / 16))) (α := 0) (β := 1)
    (a := 1 / 16) zero_le_one (by norm_num) (fun _ _ i => i.elim0) (fun i => i.elim0)
    fun t ht μ hμ => by
      rw [Submodule.map_zero, eq_bot_iff]
      intro u hu
      obtain ⟨hs, he⟩ :=
        (mem_eigenspace_shiftedHessian_iff P P.zero δ (isConnection_diagForm _)).1 hu
      rw [hessian_zero] at he
      have hw := eq_zero_of_extendedHessianEnd_diagForm (s := 1 / 16 + t / 16) (ν := μ + δ)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (abs_lt.2 ⟨by linarith [hμ.1, hδ.1], by linarith [hμ.2, hδ.2]⟩)
        (w := ofPair torusModel u hs) (toPair_injective (by
          rw [toPair_extendedHessianEnd, toPair_ofPair, he, map_smul, toPair_ofPair]))
      rw [Submodule.mem_bot, ← toPair_ofPair (e := torusModel) u hs, hw, map_zero]
  simpa using h

/-- With the perturbation along the three axes one eigenvalue crosses zero, downwards. -/
theorem isSpectralFlow_neg_one_diagForm (h : IsAxisPerturbation P π) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), SpectralFlow.IsSpectralFlow
      (fun t => shiftedHessian P π δ (diagForm (1 / 16 + t / 16))) 0 1 (-1) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num)] with δ hδ
  set T := constField traceVec
  have hT0 : T ≠ 0 := fun h0 => by
    have h1 := congrArg QuaternionAlgebra.imI
      (congrFun (congrFun (congrArg Prod.snd (congrArg toPair h0)) 0) (0 : FlatTorus 3))
    rw [toPair_constField, map_zero] at h1
    simp [traceVec, unitAt, Fin.sum_univ_three, imUnit_imI] at h1
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, hessianEnd P π (isConnection_diagForm (1 / 16 + t / 16)) T =
      (1 / 16 - t / 8) • T := fun t ht => by
    rw [hessianEnd_traceVec h ⟨by linarith [ht.1], by linarith [ht.2]⟩, map_smul]
    congr 1
    ring
  set c : (Fin 1 → ℝ) →ₗ[ℝ] Pair (FlatTorus 3) :=
    (LinearMap.toSpanSingleton ℝ _ (toPair T)).comp (LinearMap.proj 0)
  have hc : ∀ v, c v = toPair (v 0 • T) := fun v => by
    rw [map_smul]
    rfl
  have hinj : Function.Injective c := fun v w hvw => by
    rw [hc, hc] at hvw
    exact funext fun i => by
      rw [Subsingleton.elim i 0]
      exact smul_left_injective ℝ hT0 (toPair_injective hvw)
  have hflow := SpectralFlow.isSpectralFlow_of_eigenspace_eq_map c hinj (Pi.basisFun ℝ (Fin 1))
    (fun t => (1 / 16 - t / 8 - δ) • (1 : Module.End ℝ (Fin 1 → ℝ)))
    (fun t _ => 1 / 16 - t / 8 - δ) (fun t i => by simp)
    (fun t => shiftedHessian P π δ (diagForm (1 / 16 + t / 16))) (α := 0) (β := 1)
    (a := 3 / 32) zero_le_one (by norm_num)
    (fun t ht _ => abs_lt.2 ⟨by linarith [ht.2, hδ.2], by linarith [ht.1, hδ.1]⟩)
    (fun _ => by fun_prop) fun t ht μ hμ => by
      have hs : 1 / 16 + t / 16 ∈ Icc (1 / 16 : ℝ) (1 / 8) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ext u
      rw [mem_eigenspace_shiftedHessian_iff P π δ (isConnection_diagForm _), Submodule.mem_map]
      constructor
      · rintro ⟨hu, he⟩
        set w := ofPair torusModel u hu
        have hw : hessianEnd P π (isConnection_diagForm (1 / 16 + t / 16)) w = (μ + δ) • w :=
          toPair_injective (by rw [toPair_hessianEnd, toPair_ofPair, he, map_smul, toPair_ofPair])
        have hm : (1 / 16 - t / 8 - (μ + δ)) * ⟪T, w⟫ = 0 := by
          have h1 := (solvableOperator_hessianEnd P π
            (isConnection_diagForm (1 / 16 + t / 16))).isSymmetric T w
          rw [hT t ht, hw, real_inner_smul_left, real_inner_smul_right] at h1
          rw [sub_mul, h1, sub_self]
        set r := ⟪T, w⟫ / ‖T‖ ^ 2
        have hr : (1 / 16 - t / 8 - (μ + δ)) * r = 0 := by rw [← mul_div_assoc, hm, zero_div]
        have hw0 : w - r • T = 0 := by
          refine eq_zero_of_hessianEnd_diagForm h hs (ν := μ + δ)
            (abs_lt.2 ⟨by linarith [hμ.1, hδ.1], by linarith [hμ.2, hδ.2]⟩) ?_ ?_
          · rw [map_sub, map_smul, hT t ht, hw, smul_sub, smul_smul, smul_smul]
            congr 2
            linear_combination hr
          · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hT0)), sub_self]
        refine ⟨fun _ => r, Module.End.mem_eigenspace_iff.2 (funext fun _ => ?_), ?_⟩
        · simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination hr
        · rw [hc, ← sub_eq_zero.1 hw0, toPair_ofPair]
      · rintro ⟨v, hv, rfl⟩
        have h0 := congrFun (Module.End.mem_eigenspace_iff.1 hv) 0
        simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul] at h0
        rw [hc]
        refine ⟨isSmoothPair_toPair _, ?_⟩
        rw [← toPair_hessianEnd P π (isConnection_diagForm _), map_smul, hT t ht,
          ← map_smul toPair, smul_smul, smul_smul]
        congr 2
        linear_combination h0
  have h1 : {i : Fin 1 | (0 : ℝ) ≤ 1 / 16 - 1 / 8 - δ} = ∅ :=
    eq_empty_of_forall_notMem fun _ hi => by
      linarith [show (0 : ℝ) ≤ 1 / 16 - 1 / 8 - δ from hi, hδ.1]
  have h0 : {i : Fin 1 | (0 : ℝ) ≤ 1 / 16 - 0 / 8 - δ} = univ :=
    eq_univ_of_forall fun _ => show (0 : ℝ) ≤ 1 / 16 - 0 / 8 - δ by linarith [hδ.2]
  rw [h1, h0] at hflow
  simpa using hflow

/-- **The perturbation belongs to the operator.**  For some perturbation of the torus a trajectory
of index one joins two irreducible critical points, and the grade falls by one along it, as the
degree of the differential asks.  The flow of the unperturbed operators gives both the same
grade. -/
theorem exists_isGrade_iff_sub_one :
    ∃ (P : PerturbationSpace torusModel) (π : P.toPerturbationFamily.Element)
      (α β : Form (FlatTorus 3)) (A : ℝ → Form (FlatTorus 3)),
      (α ∈ criticalSet P.toPerturbationFamily π ∧ IsIrreducible torusModel α) ∧
      (β ∈ criticalSet P.toPerturbationFamily π ∧ IsIrreducible torusModel β) ∧
      IsFlowLine P.toPerturbationFamily π α β A ∧ HasIndexOne P.toPerturbationFamily π A ∧
      (∀ i, IsGrade P.toPerturbationFamily π α i ↔ IsGrade P.toPerturbationFamily π β (i - 1)) ∧
      ∀ i, IsGrade P.toPerturbationFamily P.toPerturbationFamily.zero α i ↔
        IsGrade P.toPerturbationFamily P.toPerturbationFamily.zero β i := by
  obtain ⟨P, π, h⟩ := exists_isAxisPerturbation
  have key : ∀ {ρ : P.toPerturbationFamily.Element} {n : ℤ}, (∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P.toPerturbationFamily ρ δ
        (diagForm (1 / 16 + t / 16))) 0 1 n) → ∀ i, IsGrade P.toPerturbationFamily ρ
      (diagForm (1 / 16)) i ↔ IsGrade P.toPerturbationFamily ρ (diagForm (1 / 8)) (i + n) :=
    fun {ρ _} hn i => by
      obtain ⟨j, hj, hu⟩ := existsUnique_isGrade (P := P.toPerturbationFamily) (π := ρ)
        (isConnection_diagForm (1 / 16))
      rw [isGrade_iff_eq_add_flow isPath_diagForm hn hj, add_left_inj]
      exact ⟨hu i, fun hi => hi ▸ hj⟩
  have hsin : ∀ {s : ℝ}, 0 < s → s < 1 → Real.sin s ≠ 0 := fun h0 h1 =>
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_gt_three])).ne'
  refine ⟨P, π, _, _, _, ⟨diagForm_mem_criticalSet h (.inl rfl),
    isIrreducible_diagForm (hsin (by norm_num) (by norm_num))⟩,
    ⟨diagForm_mem_criticalSet h (.inr rfl),
      isIrreducible_diagForm (hsin (by norm_num) (by norm_num))⟩,
    isFlowLine_diagPath h, hasIndexOne_diagPath h,
    fun i => by simpa [sub_eq_add_neg] using key (isSpectralFlow_neg_one_diagForm h) i,
    fun i => by simpa using key (isSpectralFlow_zero_diagForm P.toPerturbationFamily) i⟩

end Perturbed

end

noncomputable section

section Variation

open FarTopology.InstantonClosed
open scoped Matrix.Norms.L2Operator

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- On a closed manifold the functional is multivalued by integers only: every gauge transformation
changes its value at every connection by the integer degree. -/
theorem exists_int_chernSimons_gaugeTransform {A : Form M} (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    ∃ k : ℤ, chernSimons e (gaugeTransform e g A) = chernSimons e A + k := by
  obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq e hg
  exact ⟨k, by rw [chernSimons_gaugeTransform e hA hg, hk]⟩

/-- The first variation: along the line from `A` in the direction `b` the derivative is
`-(1/2π²) ⟨*F_A, b⟩`. -/
theorem hasDerivAt_chernSimons_line {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => chernSimons e (A + s • b))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (starCurvature e A) b) 0 := by
  have hsm : IsSmoothPath fun s : ℝ => A + s • b := fun a =>
    ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have h := hasDerivAt_chernSimons e hsm (fun s => hA.add (hb.smul s)) 0
  have hv : formVelocity (fun s : ℝ => A + s • b) 0 = b := funext fun a => funext fun x => by
    simpa [formVelocity] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (b a x)).const_add (A a x)).deriv
  simpa [hv] using h

/-- **The critical points of the functional are the flat connections**: its derivative vanishes in
every direction exactly where the curvature does. -/
theorem forall_hasDerivAt_chernSimons_zero_iff {A : Form M} (hA : IsConnection A) :
    (∀ b, IsConnection b → HasDerivAt (fun s : ℝ => chernSimons e (A + s • b)) 0 0) ↔
      starCurvature e A = 0 := by
  refine ⟨fun h => ?_, fun h b hb => ?_⟩
  · have hF := isConnection_starCurvature (e := e) hA
    have h0 := (h _ hF).unique (hasDerivAt_chernSimons_line e hA hF)
    have hne : -(1 / (2 * Real.pi ^ 2)) ≠ 0 := neg_ne_zero.2 (by positivity)
    have hsum : ∫ x, ∑ a, ⟪starCurvature e A a x, starCurvature e A a x⟫
        ∂Manifold.frameVolume e.toFun = 0 := (mul_eq_zero.1 h0.symm).resolve_left hne
    have hc : ∀ a, Continuous (starCurvature e A a) := continuous_starCurvature e hA
    have hz := eq_zero_of_integral_eq_zero (e := e)
      (continuous_finsetSum _ fun a _ => (hc a).inner (hc a))
      (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
      (integrable_inner_forms e hc hc) hsum
    funext a x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg).1
      (congrFun hz x) a (Finset.mem_univ a)
    exact inner_self_eq_zero.1 hx
  · simpa [h, l2Inner] using hasDerivAt_chernSimons_line e hA hb

/-- It is the functional `Gauge.chernSimons` of the same connection, read as a form with values in
`su(2)` and integrated for the orientation of the frame. -/
theorem chernSimons_eq_gauge {A : Form M} (hA : IsConnection A) :
    Gauge.chernSimons o (gaugeConnection e hA) = (chernSimons e A : ℂ) :=
  gauge_chernSimons_gaugeConnection e hA

/-- The degree depends on the orientation alone: all positive frames give the same. -/
theorem gaugeDegree_eq_of_frames (e' : OrientedFrame o) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeDegree e g = gaugeDegree e' g := by
  have hA := isConnection_gaugeTransform e hg isConnection_trivial
  have hA' := isConnection_gaugeTransform e' hg isConnection_trivial
  have hd : ∀ a x, e'.deriv a g x =
      ∑ k, e.isFrame.coeff k x (e'.toFun a x) • e.deriv k g x := fun a x => by
    have h := congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x)
      (eq_sum_coeff_smul (e := e) x (e'.toFun a x))
    simp only [map_sum, map_smul] at h
    exact h
  have h : (gaugeConnection e hA).toFun = (gaugeConnection e' hA').toFun :=
    funext fun x => oneForm_eq_of_frame (e := e') _ _ fun a =>
      (Manifold.ofFrame_apply e.isFrame _ x (e'.toFun a x)).trans (Eq.trans
        (by simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add, hd,
          Finset.mul_sum, mul_smul_comm, map_sum, map_smul])
        (gaugeConnection_apply_frame hA' a x).symm)
  have hc : Gauge.chernSimons o (gaugeConnection e hA) =
      Gauge.chernSimons o (gaugeConnection e' hA') := by
    delta Gauge.chernSimons Gauge.chernSimons.form
    rw [h]
  rw [chernSimons_eq_gauge, chernSimons_eq_gauge, Complex.ofReal_inj] at hc
  rw [← chernSimons_gaugeTransform_zero e hg, hc, chernSimons_gaugeTransform_zero e' hg]

end Variation

end

end InstantonFloer.Closed
