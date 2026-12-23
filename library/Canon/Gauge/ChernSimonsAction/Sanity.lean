/-
Tests for the Chern–Simons action of an `SU(n)`-connection.
-/
import Canon.Gauge.ChernSimonsAction
import Canon.Gauge.ChernSimons.Sanity
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Models.ChernSimonsLevelEuclideanModels

/-!
# Tests for `Gauge.chernSimonsAction`

* The three-form: its value on three tangent vectors in terms of the connection form and its
  exterior derivative.
* The action is the real number whose image in `ℂ` is the functional `Gauge.chernSimons` for
  arbitrary matrix groups, so that the two declarations agree on `SU(n)`.
* It vanishes on the trivial connection and changes sign with the orientation.
* Values: `-(1 / π²) ∫ χ ^ 3` for the `SU(2)`-connection `χ (i σ₃ dx₀ + i σ₂ dx₁ + i σ₁ dx₂)`
  over `ℝ³`, where only the cubic term contributes; `1 / (4 π²) ∫ χ ^ 2` for
  `χ (dx₀ + x₂ dx₁) i σ₃` over `ℝ³`, where only the term `A ∧ dA` contributes; `-t ^ 3 / π²` for
  `t (i σ₃ dx₀ + i σ₂ dx₁ + i σ₁ dx₂)` on the three-torus, a closed three-manifold, where this
  connection is not flat for `t ≠ 0`; every real number is a value on the torus; `1` and `-1`
  for the connection `x⁻¹ dx` on the three-sphere with its two orientations.
-/

namespace Gauge.ChernSimonsActionSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The three-form on tangent vectors.**  On `u`, `v`, `w` the integrand has the value
`Re trace (A u dA (v, w) - A v dA (u, w) + A w dA (u, v)) + 2 Re trace (A u (A v A w - A w A v))`:
the first summand is `A ∧ dA`, and the second is `(2 / 3) A ∧ A ∧ A`, a sum over the six
orders of the three vectors. -/
theorem chernSimonsAction_form_apply
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) (x : M)
    (u v w : TangentSpace I x) :
    chernSimonsAction.form A x ![u, v, w] =
      (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]).trace.re +
        2 * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace.re := by
  have h := Connection.csForm_apply (2 / 3) A x u v w
  rw [reTrace_apply, reTrace_apply] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- The integrand is the real part of the complex Chern–Simons form of `Gauge.chernSimons`. -/
theorem chernSimonsAction_form_eq
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) (x : M) :
    chernSimonsAction.form A x =
      Complex.reCLM.compContinuousAlternatingMap (chernSimons.form A x) :=
  ContinuousAlternatingMap.ext fun _ => rfl

/-- **The link with the functional for all matrix groups.**  The Chern–Simons functional
`Gauge.chernSimons` of an `SU(n)`-connection, a complex number, is the real number
`Gauge.chernSimonsAction`: the two declarations give the same number. -/
theorem ofReal_chernSimonsAction (o : Manifold.Orientation I M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    ((chernSimonsAction o A : ℝ) : ℂ) = chernSimons o A := by
  rw [chernSimons_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup o A]
  unfold chernSimonsAction
  exact congrArg (fun α => ((1 / (8 * Real.pi ^ 2) * Manifold.integral I o α : ℝ) : ℂ))
    (funext fun x => chernSimonsAction_form_eq A x)

/-- The action is the real part of the functional `Gauge.chernSimons`, whose imaginary part
vanishes on `SU(n)`-connections. -/
theorem chernSimonsAction_eq_re (o : Manifold.Orientation I M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    chernSimonsAction o A = (chernSimons o A).re := by
  rw [← ofReal_chernSimonsAction, Complex.ofReal_re]

/-- The action of the trivial connection is zero. -/
theorem chernSimonsAction_trivial (o : Manifold.Orientation I M) :
    chernSimonsAction o (Connection.trivial I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) = 0 := by
  rw [chernSimonsAction_eq_re, chernSimons_trivial, Complex.zero_re]

/-- The action depends on the orientation: reversing the orientation changes its sign. -/
theorem chernSimonsAction_neg_orientation (o : Manifold.Orientation I M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    chernSimonsAction (-o) A = -chernSimonsAction o A := by
  rw [chernSimonsAction_eq_re, chernSimonsAction_eq_re, chernSimons_neg_orientation,
    Complex.neg_re]

/-- Convention: on a manifold whose dimension is not three the action is zero. -/
theorem chernSimonsAction_of_finrank_ne (o : Manifold.Orientation I M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ))
    (h : Module.finrank ℝ E ≠ 3) : chernSimonsAction o A = 0 := by
  rw [chernSimonsAction_eq_re, chernSimons_of_finrank_ne o A h, Complex.zero_re]

end General

/-- **An `SU(2)`-connection over `ℝ³`.**  For `A = χ (I dx₀ + J dx₁ + K dx₂)`, where `I`, `J`,
`K` are the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and `(0, i), (i, 0)`, that
is `i σ₃`, `i σ₂`, `i σ₁` for the Pauli matrices, and `χ` is smooth of compact support, the
action is `-(1 / π²) ∫ χ ^ 3`. -/
theorem chernSimonsAction_su2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsAction (Manifold.Orientation.euclidean 3) A =
      -(1 / Real.pi ^ 2) * ∫ x, χ x ^ 3 := by
  rw [chernSimonsAction_eq_re, chernSimons_su2 χ hχ hc A hA]
  exact Complex.ofReal_re _

/-- **The term `A ∧ dA`.**  For the `SU(2)`-connection `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`, with
`I` the matrix with rows `(i, 0), (0, -i)` and `χ` smooth of compact support, the values of `A`
commute, the term `A ∧ A ∧ A` vanishes, and the action is `1 / (4 π²) ∫ χ ^ 2`. -/
theorem chernSimonsAction_abelian (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I])) :
    chernSimonsAction (Manifold.Orientation.euclidean 3) A =
      1 / (4 * Real.pi ^ 2) * ∫ x, χ x ^ 2 := by
  have hX : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    have h := su2Linear_mem_lieAlgebra (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [su2Linear_apply] at h
    convert h using 1
    simp [SU2Rep.su2Mat]
  rw [chernSimonsAction_eq_re, chernSimons_of_apply_eq_smul_abelian
    Matrix.specialUnitaryGroup_le_unitaryGroup hX χ hχ hc A hA]
  have htr : (!![Complex.I, 0; 0, -Complex.I] * !![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ).trace = ((-2 : ℝ) : ℂ) := by
    simp [Matrix.trace_fin_two]
    norm_num
  have hval : -(1 / (8 * (Real.pi : ℂ) ^ 2)) * ((-2 : ℝ) : ℂ) * ((∫ x, χ x ^ 2 : ℝ) : ℂ) =
      ((1 / (4 * Real.pi ^ 2) * ∫ x, χ x ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [htr, hval, Complex.ofReal_re]

/-- **A closed three-manifold.**  For `A = t (I dx₀ + J dx₁ + K dx₂)` on the flat torus
`ℝ³ / ℤ³`, with `I`, `J`, `K` as above and `t` a real number, the action is `-t ^ 3 / π²`. -/
theorem chernSimonsAction_flatTorus_su2 (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = t •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsAction (FlatTorus.orientation 3) A = -(t ^ 3 / Real.pi ^ 2) := by
  rw [chernSimonsAction_eq_re, chernSimons_flatTorus_su2 t A hA]
  exact Complex.ofReal_re _

/-- On the `SU(2)`-connections over the three-torus the action takes every real value. -/
theorem exists_connection_flatTorus_chernSimonsAction_eq (c : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      chernSimonsAction (FlatTorus.orientation 3) A = c := by
  obtain ⟨A, hA⟩ := exists_connection_flatTorus_chernSimons_eq c
  refine ⟨A, ?_⟩
  rw [chernSimonsAction_eq_re, hA]
  exact Complex.ofReal_re _

section ThreeSphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The action does not vanish on all flat connections of a closed three-manifold, nor is it an
integer there: on the three-sphere of unit quaternions with the standard orientation the flat
`SU(2)`-connection `x⁻¹ dx` has action `1`, and `-1` for the opposite orientation, while the
trivial connection, to which it is gauge equivalent, has action `0`. -/
theorem chernSimonsAction_sphere_eq_one
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : Quaternion ℝ) 1))
    (ho : IsStandardSphereOrientation o)
    (A : Connection (𝓡 3) (Metric.sphere (0 : Quaternion ℝ) 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : Metric.sphere (0 : Quaternion ℝ) 1) (v : TangentSpace (𝓡 3) x),
      A x ![v] = (fun q : Quaternion ℝ =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : Quaternion ℝ) *
          mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : Quaternion ℝ) 1 → Quaternion ℝ) x v)) :
    chernSimonsAction o A = 1 ∧ chernSimonsAction (-o) A = -1 := by
  rw [chernSimonsAction_eq_re, chernSimonsAction_eq_re,
    chernSimons_sphere_eq_one o ho A hA, chernSimons_neg_sphere_eq_neg_one o ho A hA]
  simp

end ThreeSphere

section Listed

/-- Reading a matrix as an array of complex numbers, as a continuous linear map from the
matrices with the norm of operators to the arrays with the supremum norm. -/
noncomputable def toArrayCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap

/-- The two ways of writing the cubic term: `2 Re trace (a₀ (a₁ a₂ - a₂ a₁))`, from the wedge
product, and `2 Re trace ((a₀ a₁ - a₁ a₀) a₂)`, from the bracket. -/
theorem reTrace_wedge_eq_reTrace_bracket {n : ℕ}
    (a₀ a₁ a₂ d₁₂ d₀₂ d₀₁ : Matrix (Fin n) (Fin n) ℂ) :
    (a₀ * d₁₂ - a₁ * d₀₂ + a₂ * d₀₁).trace.re +
        3 * (2 / 3) * (a₀ * (a₁ * a₂ - a₂ * a₁)).trace.re =
      (a₀ * d₁₂).trace.re - (a₁ * d₀₂).trace.re + (a₂ * d₀₁).trace.re +
        2 * ((a₀ * a₁ - a₁ * a₀) * a₂).trace.re := by
  have hcyc : (a₀ * (a₂ * a₁)).trace = (a₁ * (a₀ * a₂)).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm (a₀ * a₂) a₁]
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, mul_sub, sub_mul,
    mul_assoc, hcyc]
  ring

/-- The standard volume form of `ℝ³` is `1` on the standard frame. -/
theorem detForm_single :
    ChernSimons.EuclideanModels.detForm
      (fun i : Fin 3 => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) = 1 := by
  have h : (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) =
      ⇑ChernSimons.EuclideanModels.stdBasis := by
    funext i; simp
  change ChernSimons.EuclideanModels.stdBasis.det (fun i ↦ EuclideanSpace.single i 1) = 1
  rw [h, Module.Basis.det_self]

end Listed

end Gauge.ChernSimonsActionSanity
