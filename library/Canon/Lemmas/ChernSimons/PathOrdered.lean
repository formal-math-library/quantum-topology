import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Lemmas.Analysis.PeriodicCoefficients
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laws of the Wilson loop observable

For a smooth connection the equation of the path-ordered exponential has exactly one solution, so
that any solution computes the Wilson loop `ChernSimons.wilsonLine`.

## Main results

* `ChernSimons.PathOrdered.wilsonLine_eq_trace`: a solution gives the Wilson loop.
* `ChernSimons.PathOrdered.wilsonLine_comp`: invariance under changes of the parameter.
* `ChernSimons.PathOrdered.wilsonLine_gauge`: invariance under gauge transformations.
* `ChernSimons.PathOrdered.wilsonLine_abelian`: the exponential of the integral of the connection,
  for a one-dimensional Lie algebra.
-/

open Set
open scoped Manifold ContDiff

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace ChernSimons.PathOrdered

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]
  (T : Module.Basis ι ℝ 𝔤) {A A' : GaugeField ι M} (γ : SmoothLoop M)
  (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R))

/-- The velocity of a loop. -/
def velocity (t : ℝ) : TangentSpace (𝓡 3) (γ.toFun t) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)

/-- The value `∑ A^a ρ(T_a)` of a connection in a representation on a tangent vector. -/
def formIn (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) : R →L[ℂ] R :=
  ∑ a, A.coeff x u a • ρ (T a)

/-- A connection with values in the real form acts by the value of the representation. -/
theorem formIn_of_real (w : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M)
    (u : TangentSpace (𝓡 3) x) : formIn T ρ ⟨w, 0⟩ x u = ρ (∑ a, w x u a • T a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  ext v
  simp [GaugeField.coeff]

/-- The velocity of a loop whose parameter is changed by `φ` is `φ'` times the velocity. -/
theorem velocity_comp {γ' : SmoothLoop M} {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h : ∀ t, γ'.toFun t = γ.toFun (φ t)) {X : Type*} (F : ∀ x : M, TangentSpace (𝓡 3) x → X)
    (t : ℝ) : F (γ'.toFun t) (velocity γ' t) = F (γ.toFun (φ t)) (φ' t • velocity γ (φ t)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ'.toFun t
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun (φ t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (φ' t))) :=
    ((γ.contMDiff.mdifferentiable (by simp) (φ t)).hasMFDerivAt.comp t
      (hφ t).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall h)
  rw [velocity, h1.mfderiv]
  have e : ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun (φ t)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (φ' t))) (1 : ℝ) = φ' t • velocity γ (φ t) := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun (φ t)
    show L ((1 : ℝ) • φ' t) = φ' t • L 1
    rw [← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  exact (congrArg (F (γ'.toFun t)) e).trans
    (congrArg (fun x : M => F x (φ' t • velocity γ (φ t))) (h t))

/-- An expression in the point and the velocity of a loop has period one. -/
theorem periodic_velocity {X : Type*} (F : ∀ x : M, TangentSpace (𝓡 3) x → X) :
    Function.Periodic (fun t => F (γ.toFun t) (velocity γ t)) 1 := fun t => by
  have h := velocity_comp γ (γ' := γ) (φ := fun t => t + 1) (φ' := fun _ => 1)
    (fun t => (hasDerivAt_id' t).add_const 1) (fun t => (γ.periodic t).symm) F t
  exact (h.trans (by rw [one_smul])).symm

/-- The point and the velocity of a loop depend continuously on the parameter. -/
theorem continuous_velocity :
    Continuous fun t : ℝ => (⟨γ.toFun t, velocity γ t⟩ : TangentBundle (𝓡 3) M) :=
  (ContMDiff.continuous_tangentMap γ.contMDiff (by simp)).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))))

/-- The coefficients of a smooth connection on the velocity of a loop are continuous. -/
theorem continuous_coeff (hA : A.IsSmooth) (a : ι) :
    Continuous fun t => A.coeff (γ.toFun t) (velocity γ t) a :=
  (Complex.continuous_ofReal.comp ((continuous_apply a).comp
    (hA.contMDiff_re.continuous.comp (continuous_velocity γ)))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply a).comp
      (hA.contMDiff_im.continuous.comp (continuous_velocity γ)))))

theorem continuous_formIn (hA : A.IsSmooth) :
    Continuous fun t => formIn T ρ A (γ.toFun t) (velocity γ t) :=
  continuous_finsetSum _ fun a _ => (continuous_coeff γ hA a).smul continuous_const

variable [FiniteDimensional ℂ R]

/-- For a smooth connection the equation of the path-ordered exponential has exactly one
solution. -/
theorem existsUnique_transport (hA : A.IsSmooth) : ∃! U : ℝ → R →L[ℂ] R, U 0 = 1 ∧
    ∀ t, HasDerivAt U (U t * formIn T ρ A (γ.toFun t) (velocity γ t)) t :=
  have : FiniteDimensional ℝ (R →L[ℂ] R) := Module.Finite.trans ℂ _
  BoundedLinearEquation.existsUnique_solution_of_periodic (continuous_formIn T γ ρ hA)
    (periodic_velocity γ (formIn T ρ A)) 1

/-- A solution of the equation of the path-ordered exponential computes the Wilson loop. -/
theorem wilsonLine_eq_trace (hA : A.IsSmooth) {U : ℝ → R →L[ℂ] R} (h0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U (U t * formIn T ρ A (γ.toFun t) (velocity γ t)) t) :
    wilsonLine T A γ ρ = LinearMap.trace ℂ R (U 1) := by
  have h := Classical.epsilon_spec (p := fun W : ℝ → R →L[ℂ] R => W 0 = 1 ∧ ∀ t, HasDerivAt W
    (W t * formIn T ρ A (γ.toFun t) (velocity γ t)) t) ⟨U, h0, hU⟩
  exact congrArg (fun W : ℝ → R →L[ℂ] R => LinearMap.trace ℂ R (W 1))
    ((existsUnique_transport T γ ρ hA).unique h ⟨h0, hU⟩)

/-- The Wilson loop does not change when the parameter of the loop is changed by a map `φ` with
`φ (t + 1) = φ t + 1`, a shift of the base point included. -/
theorem wilsonLine_comp (hA : A.IsSmooth) {γ' : SmoothLoop M} {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (h1 : φ 1 = φ 0 + 1) (h : ∀ t, γ'.toFun t = γ.toFun (φ t)) :
    wilsonLine T A γ' ρ = wilsonLine T A γ ρ := by
  have : FiniteDimensional ℝ (R →L[ℂ] R) := Module.Finite.trans ℂ _
  obtain ⟨U, ⟨h0, hU⟩, -⟩ := existsUnique_transport T γ ρ hA
  obtain ⟨W, g, k, hW0, hW, hgk, hW1⟩ := BoundedLinearEquation.exists_solution_comp
    (continuous_formIn T γ ρ hA) (periodic_velocity γ (formIn T ρ A)) h0 hU
    (fun t => (hφ t).hasDerivAt) h1
  rw [wilsonLine_eq_trace T γ ρ hA h0 hU, wilsonLine_eq_trace T γ' ρ hA hW0 fun t => ?_, hW1]
  · rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul,
      LinearMap.trace_mul_cycle, ← ContinuousLinearMap.toLinearMap_mul, hgk]
    rfl
  · refine (hW t).congr_deriv (congrArg (W t * ·) ?_)
    rw [velocity_comp γ (fun t => (hφ t).hasDerivAt) h (formIn T ρ A) t]
    simp only [formIn, GaugeField.coeff, map_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring

omit [FiniteDimensional ℂ R] [NormedAddCommGroup R] [NormedSpace ℂ R] in
/-- The derivative of a map to a normed space along a loop. -/
theorem hasDerivAt_comp_loop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, F) g) (t : ℝ) : HasDerivAt (fun t => g (γ.toFun t))
      (NormedSpace.fromTangentSpace _ (mfderiv (𝓡 3) 𝓘(ℝ, F) g (γ.toFun t) (velocity γ t))) t := by
  let L : ℝ →L[ℝ] F := (mfderiv (𝓡 3) 𝓘(ℝ, F) g (γ.toFun t)).comp
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t)
  have h : HasFDerivAt (fun t => g (γ.toFun t)) L t := ((hg (γ.toFun t)).hasMFDerivAt.comp t
    (γ.contMDiff.mdifferentiable (by simp) t).hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt

/-- The Wilson loop does not change under a gauge transformation `A' = g⁻¹ A g + g⁻¹ dg`, read in
the representation. -/
theorem wilsonLine_gauge (hA : A.IsSmooth) (hA' : A'.IsSmooth) (g : M → (R →L[ℂ] R)ˣ)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, R →L[ℂ] R) fun x => (g x : R →L[ℂ] R))
    (h : ∀ x (u : TangentSpace (𝓡 3) x), formIn T ρ A' x u =
      ↑(g x)⁻¹ * (formIn T ρ A x u * g x + NormedSpace.fromTangentSpace _
        (mfderiv (𝓡 3) 𝓘(ℝ, R →L[ℂ] R) (fun x => (g x : R →L[ℂ] R)) x u))) :
    wilsonLine T A' γ ρ = wilsonLine T A γ ρ := by
  obtain ⟨U, ⟨h0, hU⟩, -⟩ := existsUnique_transport T γ ρ hA
  have h1 : g (γ.toFun 1) = g (γ.toFun 0) := by simpa using congrArg g (γ.periodic 0)
  rw [wilsonLine_eq_trace T γ ρ hA h0 hU, wilsonLine_eq_trace T γ ρ hA'
    (U := fun t => ↑(g (γ.toFun 0))⁻¹ * (U t * g (γ.toFun t))) (by simp [h0]) fun t => ?_]
  · rw [h1, ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm,
      ← ContinuousLinearMap.toLinearMap_mul, mul_assoc, Units.mul_inv, mul_one]
  · refine (((hU t).mul (hasDerivAt_comp_loop γ hg t)).const_mul _).congr_deriv ?_
    rw [h]
    simp only [mul_assoc, mul_add, Units.mul_inv_cancel_left]

/-- In a one-dimensional representation the Wilson loop is the exponential of the integral of the
connection along the loop. -/
theorem wilsonLine_abelian (hA : A.IsSmooth) (ρ : 𝔤 →ₗ⁅ℝ⁆ (ℂ →L[ℂ] ℂ)) :
    wilsonLine T A γ ρ =
      Complex.exp (∫ t in (0 : ℝ)..1, formIn T ρ A (γ.toFun t) (velocity γ t) 1) := by
  let c : ℝ → ℂ := fun t => formIn T ρ A (γ.toFun t) (velocity γ t) 1
  have hc : Continuous c := (continuous_formIn T γ ρ hA).clm_apply continuous_const
  have hF : ∀ t, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, c u) (c t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [wilsonLine_eq_trace T γ ρ hA
    (U := fun t => Complex.exp (∫ u in (0 : ℝ)..t, c u) • (1 : ℂ →L[ℂ] ℂ)) (by simp) fun t => ?_]
  · simp [c]
  · refine ((hF t).cexp.smul_const (1 : ℂ →L[ℂ] ℂ)).congr_deriv ?_
    ext
    simp [c]

end ChernSimons.PathOrdered
