/-
Tests for the Chern–Simons functional.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.ChernSimons.Euclidean
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Manifold.Integral.Sanity
import Canon.Gauge.Connection.Sanity
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.SpecialLinear
import Canon.Gauge.ChernSimons.Witnesses.Unitary
import Canon.Gauge.ChernSimons.Witnesses.ThreeSphere
import Canon.Gauge.ChernSimons.Witnesses.ProjectiveSpace
import Canon.Gauge.Irreducible.Witnesses.MaurerCartanStabilizer

/-!
# Tests for `Gauge.chernSimons`

* The three-form: its value on three tangent vectors, in terms of the connection form and its
  exterior derivative; for a flat connection it is `-(1 / 3) trace (A ∧ A ∧ A)`.
* Unitary groups: for a group of unitary matrices, such as `SU(n)`, the trace of the three-form
  is real, and the functional is the real number
  `1 / (8 π²) ∫ Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`.
* Constant gauge transformations: `CS(a⁻¹ A a) = CS(A)` for an invertible matrix `a`.
* The functional: it vanishes on the trivial connection, changes sign with the orientation, and
  for a flat connection it is `-1 / (24 π²) ∫ trace (A ∧ A ∧ A)`.
* Values over `ℝ³`: for `A = χ (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` only the cubic term contributes,
  for `A = χ (dx₀ + x₂ dx₁) X` only the quadratic term; on `SU(2)`-connections over `ℝ³` the
  functional takes every real value.
* A closed three-manifold, the flat torus `ℝ³ / ℤ³`: for `A = X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with
  constant coefficients `CS(A) = 1 / (4 π²) trace (X₀ (X₁ X₂ - X₂ X₁))`, for every matrix group;
  such a connection is flat exactly when the `Xᵢ` commute, and then `CS(A) = 0`; on
  `SU(2)`-connections the functional takes every real value.
* A group that is not unitary: for the `SL(2, ℂ)`-connection `i t (I dx₀ + J dx₁ + K dx₂)` on the
  torus `CS = i t³ / π²`, which is not real.
* The first variation on the torus: the derivative of `CS(A + t B)` at `t = 0` is
  `1 / (4 π²) ∫ trace (B ∧ F)`, so flat connections are critical points, and the functional is
  constant along a line of flat connections.
* A closed three-manifold with a group that is not abelian, the three-sphere of unit
  quaternions: the Chern–Simons form of the Maurer–Cartan connection `θ = x⁻¹ dx` is four times
  the volume form, and `CS(θ) = 1` for the standard orientation.  As `θ` is the gauge transform
  of the trivial connection by a map of degree one, a gauge transformation can change the
  functional by a non-zero integer.
* Flat connections: for a group whose Lie algebra is commutative the functional vanishes on them,
  although it is not zero on all connections; for `SU(2)` over `ℝ³`, which is not compact, it
  takes every real value on them (flat connections with Euler angles); on the three-sphere two
  gauge equivalent flat connections have the values `0` and `1`, two numbers and one class
  modulo the integers.
* A closed three-manifold with a value that is not an integer: on real projective three-space
  an `SU(2)`-connection whose pull-back to the three-sphere is `x⁻¹ dx` (its holonomy is `-1`)
  is flat and has `CS = 1 / 2` or `-1 / 2`, according to the orientation, so that its class modulo
  the integers is that of `1 / 2` for every orientation.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The Chern–Simons form on three vectors.**  With `dA (u, v) = (D_u A) v - (D_v A) u`, the
form `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` has on `u`, `v`, `w` the value
`trace (A u dA (v, w) - A v dA (u, w) + A w dA (u, v)) + 2 trace (A u (A v A w - A w A v))`. -/
theorem chernSimons_form_apply (A : Connection I M G) (x : M) (u v w : TangentSpace I x) :
    chernSimons.form A x ![u, v, w] =
      (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]).trace +
        2 * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace := by
  refine (Connection.csFormOf_apply traceCLM_mul_comm (2 / 3) A x u v w).trans ?_
  simp only [traceCLM_apply, Complex.real_smul]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- For a flat connection `dA = -A ∧ A`, and the Chern–Simons form has on `u`, `v`, `w` the
value `-trace (A u (A v A w - A w A v))`: it is `-(1 / 3) trace (A ∧ A ∧ A)`. -/
theorem chernSimons_form_apply_of_isFlat {A : Connection I M G} (hA : A.IsFlat) (x : M)
    (u v w : TangentSpace I x) :
    chernSimons.form A x ![u, v, w] =
      -(A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace := by
  have h : chernSimons.form A x = ((2 / 3 : ℝ) - 1) • A.cubicFormOf (traceCLM n) x :=
    hA.csFormOf_eq (traceCLM n) (2 / 3) x
  rw [h, ContinuousAlternatingMap.smul_apply, Connection.cubicFormOf_apply traceCLM_mul_comm,
    traceCLM_apply]
  simp only [Complex.real_smul]
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The form written with the curvature.**  With the curvature `F = dA + A ∧ A`, the
Chern–Simons form is `trace (A ∧ F - (1 / 3) A ∧ A ∧ A)`. -/
theorem chernSimons_form_eq_curvature (A : Connection I M G) (x : M) :
    chernSimons.form A x =
      (LinearMap.toContinuousLinearMap
          (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
        ((Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
            A.curvature -
          (1 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
            A.toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
              A.toFun)) x) := by
  have h := Connection.comp_wedgeOne_curvature (traceCLM n) (-(1 / 3)) A x
  rw [neg_smul, ← sub_eq_add_neg] at h
  have h23 : (-(1 / 3) + 1 : ℝ) = 2 / 3 := by norm_num
  rw [h23] at h
  exact h.symm

/-- The Chern–Simons functional of the trivial connection is zero. -/
theorem chernSimons_trivial (o : Manifold.Orientation I M) :
    chernSimons o (Connection.trivial I M G) = 0 := by
  have h : chernSimons.form (Connection.trivial I M G) = fun x => 0 :=
    funext (Connection.csFormOf_trivial (traceCLM n) (2 / 3))
  unfold chernSimons
  rw [h, Manifold.integral_zero, mul_zero]

/-- The Chern–Simons functional depends on the orientation: reversing the orientation changes
its sign. -/
theorem chernSimons_neg_orientation (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimons (-o) A = -chernSimons o A := by
  unfold chernSimons
  rw [Manifold.integral_neg_orientation]
  ring

/-- Convention: on a manifold whose dimension is not three the Chern–Simons functional is
zero. -/
theorem chernSimons_of_finrank_ne (o : Manifold.Orientation I M) (A : Connection I M G)
    (h : Module.finrank ℝ E ≠ 3) : chernSimons o A = 0 := by
  unfold chernSimons
  rw [Manifold.integral_of_degree_ne I o _ (Ne.symm h), mul_zero]

/-- **Flat connections.**  The Chern–Simons functional of a flat connection is
`-1 / (24 π²) ∫_M trace (A ∧ A ∧ A)`. -/
theorem chernSimons_of_isFlat (o : Manifold.Orientation I M) {A : Connection I M G}
    (hA : A.IsFlat) :
    chernSimons o A = -(1 / (24 * Real.pi ^ 2)) * Manifold.integral I o (fun x =>
      (LinearMap.toContinuousLinearMap
          (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
            A.toFun) x)) := by
  have h : chernSimons.form A = fun x => ((2 / 3 : ℝ) - 1) • A.cubicFormOf (traceCLM n) x :=
    funext (hA.csFormOf_eq (traceCLM n) (2 / 3))
  unfold chernSimons
  rw [h, Manifold.integral_smul]
  show _ = -(1 / (24 * Real.pi ^ 2)) * Manifold.integral I o (A.cubicFormOf (traceCLM n))
  rw [Complex.real_smul]
  push_cast
  ring

/-- The Chern–Simons functional of a flat connection whose values commute is zero. -/
theorem chernSimons_of_isFlat_of_commute (o : Manifold.Orientation I M) {A : Connection I M G}
    (hA : A.IsFlat)
    (hcomm : ∀ (x : M) (u v : TangentSpace I x), A x ![u] * A x ![v] = A x ![v] * A x ![u]) :
    chernSimons o A = 0 := by
  have h : chernSimons.form A = fun x => 0 :=
    funext (hA.csFormOf_eq_zero_of_commute traceCLM_mul_comm hcomm (2 / 3))
  unfold chernSimons
  rw [h, Manifold.integral_zero, mul_zero]

end General

section Unitary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The Chern–Simons form is real for unitary groups.**  For a group `G` of unitary matrices,
such as `SU(n)`, the complex number `trace (A ∧ dA + (2 / 3) A ∧ A ∧ A) (v₀, v₁, v₂)` is
real. -/
theorem im_chernSimons_form_of_le_unitaryGroup (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (A : Connection I M G) (x : M) (v : Fin 3 → TangentSpace I x) :
    (chernSimons.form A x v).im = 0 := by
  have h : chernSimons.form A x =
      Complex.ofRealCLM.compContinuousAlternatingMap (A.csForm (2 / 3) x) :=
    A.csFormOf_traceCLM_of_le_unitaryGroup hG (2 / 3) x
  rw [h]
  exact Complex.ofReal_im _

/-- **The source's real functional.**  For a group `G` of unitary matrices, such as `SU(n)`, the
Chern–Simons functional is the real number
`1 / (8 π²) ∫_M Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`. -/
theorem chernSimons_of_le_unitaryGroup (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimons o A =
      ((1 / (8 * Real.pi ^ 2) * Manifold.integral I o (fun x =>
        Complex.reCLM.compContinuousAlternatingMap (chernSimons.form A x)) : ℝ) : ℂ) :=
  chernSimons_eq_ofReal_of_le_unitaryGroup hG o A

/-- For a group of unitary matrices the Chern–Simons functional is real. -/
theorem im_chernSimons_of_le_unitaryGroup (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (o : Manifold.Orientation I M) (A : Connection I M G) : (chernSimons o A).im = 0 := by
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup hG o A]
  exact Complex.ofReal_im _

end Unitary

section GaugeConst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **Constant gauge transformations.**  The Chern–Simons functional is invariant under the
gauge transformations with a constant invertible value `a`: if `A' = a⁻¹ A a` then
`CS(A') = CS(A)`. -/
theorem chernSimons_eq_of_carries_const (o : Manifold.Orientation I M)
    {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsUnit a) (g : GaugeTransformation I M G)
    (hg : ∀ x, g x = a) {A A' : Connection I M G} (h : g.Carries A A') :
    chernSimons o A' = chernSimons o A := by
  have h1 := (GaugeEquivalenceSanity.carries_const_iff g hg A A').mp h
  obtain ⟨L, hLapp⟩ : ∃ L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, L X = Ring.inverse a * X * a :=
    ⟨(ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip a ∘L
      ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ) (Ring.inverse a), fun X => rfl⟩
  have hinv : a * Ring.inverse a = 1 := Ring.mul_inverse_cancel a ha
  have hLmul : ∀ X Y, L (X * Y) = L X * L Y := by
    intro X Y
    rw [hLapp, hLapp, hLapp]
    calc Ring.inverse a * (X * Y) * a = Ring.inverse a * X * 1 * Y * a := by
          noncomm_ring
      _ = Ring.inverse a * X * a * (Ring.inverse a * Y * a) := by
          rw [← hinv]
          noncomm_ring
  have hLtr : ∀ X, traceCLM n (L X) = traceCLM n X := by
    intro X
    rw [traceCLM_apply, traceCLM_apply, hLapp, Matrix.trace_mul_comm, ← mul_assoc, hinv,
      one_mul]
  have hA' : A'.toFun = fun y => L.compContinuousAlternatingMap (A.toFun y) := by
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by
      funext j
      fin_cases j
      rfl
    rw [hv]
    exact (h1 y (v 0)).trans (hLapp _).symm
  have hform : chernSimons.form A' = chernSimons.form A :=
    Connection.csFormOf_eq_of_comp hLmul hLtr (2 / 3) hA'
  unfold chernSimons
  rw [hform]

end GaugeConst

section Euclidean

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- Over `ℝ³` there is a connection `χ (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` for every smooth function
`χ` and every linear map `Λ`, `Λ eᵢ = Xᵢ`, into the Lie algebra. -/
theorem exists_connection_smul_linear (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ v, Λ v ∈ lieAlgebra G) (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G,
      ∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] = χ x • Λ v :=
  ⟨Connection.smulLinear Λ hΛ χ hχ, fun _ _ => rfl⟩

/-- **The cubic term.**  For a group of unitary matrices and the connection
`A = χ (X₀ dx₀ + X₁ dx₁ + X₂ dx₂)` over `ℝ³`, with constant matrices `Xᵢ` and `χ` smooth of
compact support, `trace (A ∧ dA)` vanishes and
`CS(A) = 1 / (4 π²) trace (X₀ (X₁ X₂ - X₂ X₁)) ∫ χ ^ 3`. -/
theorem chernSimons_of_apply_eq_smul_linear (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (hΛ : ∀ v, Λ v ∈ lieAlgebra G)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] = χ x • Λ v) :
    chernSimons (Manifold.Orientation.euclidean 3) A =
      1 / (4 * Real.pi ^ 2) *
        (Λ (EuclideanSpace.single 0 1) *
          (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
            Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))).trace *
        ((∫ x, χ x ^ 3 : ℝ) : ℂ) := by
  have hAe : A = Connection.smulLinear Λ hΛ χ hχ := Connection.ext_of_apply hA
  have h := integral_csForm_smulLinear Λ hΛ χ hχ hc (2 / 3)
  rw [reTrace_apply] at h
  have hskew : ∀ v, (Λ v).conjTranspose = -Λ v := fun v =>
    (mem_lieAlgebra_unitaryGroup_iff _).mp fun t => hG (hΛ v t)
  have hre := Complex.conj_eq_iff_re.mp (star_trace_mul_commutator_of_conjTranspose_eq_neg
    (hskew (EuclideanSpace.single 0 1)) (hskew (EuclideanSpace.single 1 1))
    (hskew (EuclideanSpace.single 2 1)))
  subst hAe
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup hG, h]
  conv_rhs => rw [← hre]
  push_cast
  ring

/-- **An `SU(2)`-connection.**  For `A = χ (I dx₀ + J dx₁ + K dx₂)` over `ℝ³`, where `I`, `J`,
`K` are the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and `(0, i), (i, 0)`, a basis
of the Lie algebra of `SU(2)` with `I J = K`, and `χ` is smooth of compact support, `CS(A)` is
the real number `-(1 / π²) ∫ χ ^ 3`: the cubic term is `(2 / 3) · 6 χ ^ 3 trace (I J K)` times
the volume form, and `trace (I J K) = -2`. -/
theorem chernSimons_su2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimons (Manifold.Orientation.euclidean 3) A =
      ((-(1 / Real.pi ^ 2) * ∫ x, χ x ^ 3 : ℝ) : ℂ) := by
  have hAe : A = Connection.smulLinear su2Linear su2Linear_mem_lieAlgebra χ hχ :=
    Connection.ext_of_apply hA
  have h := integral_csForm_su2 χ hχ hc (2 / 3)
  subst hAe
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup, h]
  refine congrArg _ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- On the `SU(2)`-connections over `ℝ³` the Chern–Simons functional takes every real value. -/
theorem exists_connection_chernSimons_eq (c : ℝ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      chernSimons (Manifold.Orientation.euclidean 3) A = c := by
  obtain ⟨χ, hχ, hc, hint⟩ := exists_contDiff_integral_cube_eq (-(Real.pi ^ 2 * c))
  refine ⟨Connection.smulLinear su2Linear su2Linear_mem_lieAlgebra χ hχ, ?_⟩
  rw [chernSimons_su2 χ hχ hc _ fun _ _ => rfl, hint]
  refine congrArg _ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Over `ℝ³` there is a connection `χ (dx₀ + x₂ dx₁) X` for every smooth function `χ` and
every matrix `X` of the Lie algebra. -/
theorem exists_connection_smul_abelian {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieAlgebra G)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G,
      ∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] = χ x • ((v 0 + x 2 * v 1) • X) :=
  ⟨Connection.smulAbelian hX χ hχ, Connection.smulAbelian_apply hX χ hχ⟩

/-- **The quadratic term.**  For a group of unitary matrices and the connection
`A = χ (dx₀ + x₂ dx₁) X` over `ℝ³`, with one matrix `X` and `χ` smooth of compact support,
`trace (A ∧ A ∧ A)` vanishes and `CS(A) = -(1 / (8 π²)) trace (X X) ∫ χ ^ 2`. -/
theorem chernSimons_of_apply_eq_smul_abelian (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieAlgebra G) (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3), A x ![v] = χ x • ((v 0 + x 2 * v 1) • X)) :
    chernSimons (Manifold.Orientation.euclidean 3) A =
      -(1 / (8 * Real.pi ^ 2)) * (X * X).trace * ((∫ x, χ x ^ 2 : ℝ) : ℂ) := by
  have hAe : A = Connection.smulAbelian hX χ hχ :=
    Connection.ext_of_apply fun x v =>
      (hA x v).trans (Connection.smulAbelian_apply hX χ hχ x v).symm
  have h := integral_csForm_smulAbelian hX χ hχ hc (2 / 3)
  rw [reTrace_apply] at h
  have hskew : X.conjTranspose = -X := (mem_lieAlgebra_unitaryGroup_iff _).mp fun t => hG (hX t)
  have hre := Complex.conj_eq_iff_re.mp (star_trace_mul_of_conjTranspose_eq_neg hskew hskew)
  subst hAe
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup hG, h]
  conv_rhs => rw [← hre]
  push_cast
  ring

/-- **Flat connections of every value.**  Over `ℝ³`, which is not compact, the Chern–Simons
functional takes every real value on flat `SU(2)`-connections: the connection with Euler angles
`f (cos B J + sin B sin C K + sin B cos C L) dx + (B' / 2) (cos C K - sin C L) dy + (C' / 2) J dz`
is flat, and its value is `-1 / (8 π²) (∫ f) (∫ B' sin B) (∫ C')`. -/
theorem exists_connection_isFlat_chernSimons_eq (c : ℝ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ chernSimons (Manifold.Orientation.euclidean 3) A = c := by
  obtain ⟨A, hA, hI⟩ := exists_connection_isFlat_integral_csForm (8 * Real.pi ^ 2 * c)
  refine ⟨A, hA, ?_⟩
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup, hI]
  refine congrArg _ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Euclidean

section Torus

open Manifold

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- On the flat torus `ℝ³ / ℤ³`, a closed three-manifold, there is a connection
`X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients for every linear map `Λ`, `Λ eᵢ = Xᵢ`,
into the Lie algebra. -/
theorem exists_connection_flatTorus_linear
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hΛ : ∀ v, Λ v ∈ lieAlgebra G) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) G,
      ∀ (q : FlatTorus 3) (v : TangentSpace (𝓡 3) q), A q ![v] = Λ v :=
  ⟨Connection.flatTorusLinear Λ hΛ, fun _ _ => rfl⟩

/-- **A closed three-manifold.**  For every matrix group and the connection
`A = X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the flat torus `ℝ³ / ℤ³`, with its
standard orientation, `CS(A)` is the complex number `1 / (4 π²) trace (X₀ (X₁ X₂ - X₂ X₁))`. -/
theorem chernSimons_flatTorus_of_apply_eq_linear
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (A : Connection (𝓡 3) (FlatTorus 3) G)
    (hA : ∀ (q : FlatTorus 3) (v : TangentSpace (𝓡 3) q), A q ![v] = Λ v) :
    chernSimons (FlatTorus.orientation 3) A =
      1 / (4 * Real.pi ^ 2) *
        (Λ (EuclideanSpace.single 0 1) *
          (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
            Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))).trace := by
  have hΛ : ∀ v, Λ v ∈ lieAlgebra G := fun v =>
    hA 0 v ▸ A.mem_lieAlgebra' 0 ![v]
  have hAe : A = Connection.flatTorusLinear Λ hΛ := Connection.ext_of_apply hA
  have h := integral_csFormOf_flatTorusLinear Λ hΛ (τ := traceCLM n) traceCLM_mul_comm (2 / 3)
  rw [traceCLM_apply] at h
  subst hAe
  unfold chernSimons
  rw [show chernSimons.form (Connection.flatTorusLinear Λ hΛ) =
    (Connection.flatTorusLinear Λ hΛ).csFormOf (traceCLM n) (2 / 3) from rfl, h,
    Complex.real_smul]
  push_cast
  ring

/-- A connection `X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the flat torus is flat
exactly when the matrices `Xᵢ` commute, and then its Chern–Simons functional is zero. -/
theorem chernSimons_flatTorus_eq_zero_of_isFlat
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (A : Connection (𝓡 3) (FlatTorus 3) G)
    (hA : ∀ (q : FlatTorus 3) (v : TangentSpace (𝓡 3) q), A q ![v] = Λ v) :
    (A.IsFlat ↔ ∀ u v, Λ u * Λ v = Λ v * Λ u) ∧
      (A.IsFlat → chernSimons (FlatTorus.orientation 3) A = 0) := by
  have hΛ : ∀ v, Λ v ∈ lieAlgebra G := fun v =>
    hA 0 v ▸ A.mem_lieAlgebra' 0 ![v]
  have hAe : A = Connection.flatTorusLinear Λ hΛ := Connection.ext_of_apply hA
  have hiff : A.IsFlat ↔ ∀ u v, Λ u * Λ v = Λ v * Λ u := by
    rw [hAe]
    exact Connection.isFlat_flatTorusLinear_iff Λ hΛ
  refine ⟨hiff, fun hflat => ?_⟩
  rw [chernSimons_flatTorus_of_apply_eq_linear Λ A hA, hiff.1 hflat, sub_self, mul_zero]
  simp

/-- **An `SU(2)`-connection on the three-torus.**  For `A = t (I dx₀ + J dx₁ + K dx₂)` on the
flat torus, where `I`, `J`, `K` are the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)`
and `(0, i), (i, 0)` and `t` is a real number, `CS(A)` is the real number `-t ^ 3 / π²`. -/
theorem chernSimons_flatTorus_su2 (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = t •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimons (FlatTorus.orientation 3) A = ((-(t ^ 3 / Real.pi ^ 2) : ℝ) : ℂ) := by
  have hAe : A = Connection.flatTorusLinear (t • su2Linear)
      (fun v => smul_mem_lieAlgebra (su2Linear_mem_lieAlgebra v) t) :=
    Connection.ext_of_apply hA
  have h := integral_csForm_flatTorus_su2 t (2 / 3)
  subst hAe
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup, h]
  refine congrArg _ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- On the `SU(2)`-connections over the three-torus, a closed three-manifold, the Chern–Simons
functional takes every real value. -/
theorem exists_connection_flatTorus_chernSimons_eq (c : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      chernSimons (FlatTorus.orientation 3) A = c := by
  obtain ⟨t, ht⟩ := exists_cube_eq (-(Real.pi ^ 2 * c))
  refine ⟨Connection.flatTorusLinear (t • su2Linear)
    (fun v => smul_mem_lieAlgebra (su2Linear_mem_lieAlgebra v) t), ?_⟩
  rw [chernSimons_flatTorus_su2 t _ fun _ _ => rfl, ht]
  refine congrArg _ ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **The first variation.**  On the flat torus `ℝ³ / ℤ³`, for a group of unitary matrices, let
`A` be a connection, `B` a matrix-valued one-form and `C t` connections with `C t = A + t B`.
Then the derivative of `CS(A + t B)` at `t = 0` is the real number
`1 / (4 π²) ∫ Re trace (B ∧ F)`, where `F = dA + A ∧ A` is the curvature of `A`. -/
theorem hasDerivAt_chernSimons_flatTorus (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (A : Connection (𝓡 3) (FlatTorus 3) G)
    (B : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (C : ℝ → Connection (𝓡 3) (FlatTorus 3) G) (hC : ∀ t, (C t).toFun = A.toFun + t • B) :
    HasDerivAt (fun t => chernSimons (FlatTorus.orientation 3) (C t))
      ((1 / (4 * Real.pi ^ 2) * Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (fun q =>
        (Complex.reCLM ∘L LinearMap.toContinuousLinearMap
            (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
          (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
            A.curvature q)) : ℝ) : ℂ) 0 := by
  have h := (hasDerivAt_integral_csForm_flatTorus_curvature A B C hC).const_mul
    (1 / (8 * Real.pi ^ 2))
  have hval : 1 / (8 * Real.pi ^ 2) * (2 * Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
      (fun q => (reTrace n).compContinuousAlternatingMap
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
          A.curvature q))) =
      1 / (4 * Real.pi ^ 2) * Manifold.integral (𝓡 3) (FlatTorus.orientation 3) (fun q =>
        (reTrace n).compContinuousAlternatingMap
          (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
            A.curvature q)) := by
    ring
  rw [hval] at h
  have hfun : (fun t => chernSimons (FlatTorus.orientation 3) (C t)) = fun t =>
      ((1 / (8 * Real.pi ^ 2) * Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((C t).csForm (2 / 3)) : ℝ) : ℂ) :=
    funext fun t => chernSimons_eq_ofReal_of_le_unitaryGroup hG _ (C t)
  rw [hfun]
  exact h.ofReal_comp

/-- **Flat connections are critical points**: the equation of the critical points of the
Chern–Simons functional is `F = 0`.  On the flat torus, for a group of unitary matrices, if `A`
is flat then the derivative of `CS(A + t B)` at `t = 0` is zero for every variation `B`. -/
theorem hasDerivAt_chernSimons_flatTorus_of_isFlat (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {A : Connection (𝓡 3) (FlatTorus 3) G} (hA : A.IsFlat)
    (B : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (C : ℝ → Connection (𝓡 3) (FlatTorus 3) G) (hC : ∀ t, (C t).toFun = A.toFun + t • B) :
    HasDerivAt (fun t => chernSimons (FlatTorus.orientation 3) (C t)) 0 0 := by
  have h := hasDerivAt_chernSimons_flatTorus hG A B C hC
  have hz : (fun q : FlatTorus 3 => (Complex.reCLM ∘L LinearMap.toContinuousLinearMap
        (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
      (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) B
        A.curvature q)) = fun q => 0 := by
    funext q
    rw [wedgeOne_eq_zero_of_right _ _ _ (hA q)]
    ext v
    simp
  rw [hz, Manifold.integral_zero, mul_zero, Complex.ofReal_zero] at h
  exact h

/-- Variations exist: every connection `A` lies in the family `C t = A + t A` of its
multiples, along which the derivative of the Chern–Simons functional at `t = 0` is
`1 / (4 π²) ∫ trace (A ∧ F)`. -/
theorem exists_connection_add_smul_self (A : Connection (𝓡 3) (FlatTorus 3) G) :
    ∃ C : ℝ → Connection (𝓡 3) (FlatTorus 3) G, ∀ t, (C t).toFun = A.toFun + t • A.toFun :=
  ⟨fun t => Connection.smul (1 + t) A, fun t => by
    funext q
    refine ContinuousAlternatingMap.ext fun v => ?_
    show (1 + t) • A.toFun q v = A.toFun q v + t • A.toFun q v
    rw [add_smul, one_smul]⟩

/-- **Constancy along lines of flat connections.**  On the flat torus, for a group of unitary
matrices, if the connections `C t = C 0 + t B` are flat for every real `t`, then the
Chern–Simons functional takes the same value on all of them. -/
theorem chernSimons_flatTorus_eq_of_forall_isFlat (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (B : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (C : ℝ → Connection (𝓡 3) (FlatTorus 3) G) (hC : ∀ t, (C t).toFun = (C 0).toFun + t • B)
    (hflat : ∀ t, (C t).IsFlat) (t : ℝ) :
    chernSimons (FlatTorus.orientation 3) (C t) = chernSimons (FlatTorus.orientation 3) (C 0) := by
  have hd : ∀ t₀ : ℝ,
      HasDerivAt (fun s => chernSimons (FlatTorus.orientation 3) (C s)) 0 t₀ := by
    intro t₀
    have h := hasDerivAt_chernSimons_flatTorus_of_isFlat hG (hflat t₀) B (fun s => C (t₀ + s))
      (fun s => by
        rw [hC (t₀ + s), hC t₀]
        funext q
        refine ContinuousAlternatingMap.ext fun v => ?_
        show (C 0).toFun q v + (t₀ + s) • B q v = (C 0).toFun q v + t₀ • B q v + s • B q v
        rw [add_smul, add_assoc])
    have h' : HasDerivAt (fun s => chernSimons (FlatTorus.orientation 3) (C (t₀ + s))) 0
        (t₀ - t₀) := by
      rw [sub_self]
      exact h
    have h'' := h'.comp_sub_const t₀ t₀
    simp only [add_sub_cancel] at h''
    exact h''
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

end Torus


section SpecialLinear

open Manifold

/-- On the flat torus `ℝ³ / ℤ³` there is, for every real number `t`, a connection
`i t (I dx₀ + J dx₁ + K dx₂)` for the group `SL(2, ℂ)` of complex matrices of determinant one,
where `I`, `J`, `K` are the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and
`(0, i), (i, 0)`. -/
theorem exists_connection_flatTorus_specialLinear (t : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3)
        (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)),
      ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = (t * Complex.I) •
          !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
            -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)] :=
  ⟨Connection.flatTorusLinear ((t * Complex.I) • su2Linear) fun _ =>
    smul_mem_lieAlgebra_mker_det (SU2Rep.su2Mat_mem _ _ _).1 (SU2Rep.su2Mat_mem _ _ _).2 _,
    fun _ _ => rfl⟩

/-- **A group that is not unitary.**  For the `SL(2, ℂ)`-connection
`A = i t (I dx₀ + J dx₁ + K dx₂)` on the flat torus, with `t` real, the Chern–Simons functional
is the complex number `i t ^ 3 / π²`, which is not real for `t ≠ 0`: the trace is not replaced
by its real part. -/
theorem chernSimons_flatTorus_specialLinear (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = (t * Complex.I) •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimons (FlatTorus.orientation 3) A = Complex.I * t ^ 3 / Real.pi ^ 2 := by
  rw [chernSimons_flatTorus_of_apply_eq_linear ((t * Complex.I) • su2Linear) A hA]
  simp only [smul_apply]
  rw [trace_cubic_smul, trace_su2Linear_single]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  rw [mul_pow, hI]
  field_simp

/-- On the `SL(2, ℂ)`-connections over the three-torus the Chern–Simons functional takes every
purely imaginary value `i c`, `c` real. -/
theorem exists_connection_flatTorus_chernSimons_eq_mul_I (c : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3)
        (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)),
      chernSimons (FlatTorus.orientation 3) A = c * Complex.I := by
  obtain ⟨t, ht⟩ := exists_cube_eq (Real.pi ^ 2 * c)
  obtain ⟨A, hA⟩ := exists_connection_flatTorus_specialLinear t
  refine ⟨A, ?_⟩
  rw [chernSimons_flatTorus_specialLinear t A hA]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ^ 3 = (Real.pi : ℂ) ^ 2 * c := by exact_mod_cast ht
  rw [ht']
  field_simp

end SpecialLinear
section ThreeSphere

open Metric Module
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The orientation `o` of the three-sphere of unit quaternions is the standard one: at every
point `x`, the determinant of `x` and of a basis of the tangent space at `x` which defines `o`,
in the coordinates of quaternions, is positive. -/
def IsStandardSphereOrientation (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)) : Prop :=
  ∀ (x : sphere (0 : ℍ[ℝ]) 1)
    (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
    v.orientation = o.toFun x →
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ])) fun j : Fin 3 =>
          Quaternion.linearIsometryEquivTuple
            (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x
              (v (finCongr finrank_euclideanSpace_fin.symm j))))

/-- A connection on the unit sphere of the quaternions whose form is `x⁻¹ dx`, a quaternion `q`
being read as the matrix with rows `(q₀ + q₁ i, q₂ + q₃ i)`, `(-q₂ + q₃ i, q₀ - q₁ i)`, is the
Maurer–Cartan connection `Gauge.MaurerCartan.form`. -/
theorem eq_maurerCartan_form_of_apply
    {A : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    A = MaurerCartan.form :=
  Connection.ext_apply fun x v => (hA x v).trans (MaurerCartan.form_apply x v).symm

/-- **The form of the Maurer–Cartan connection.**  On the unit sphere of the quaternions, the
Chern–Simons form of the connection `θ = x⁻¹ dx` is four times the volume form of the round
sphere: its value at `x` on three tangent vectors is four times the determinant of `x` and
these vectors, in the coordinates of quaternions, a real number. -/
theorem chernSimons_form_sphere_apply
    (A : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v))
    (x : sphere (0 : ℍ[ℝ]) 1) (u : Fin 3 → TangentSpace (𝓡 3) x) :
    chernSimons.form A x u =
      ((4 * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ])) fun j =>
          Quaternion.linearIsometryEquivTuple
            (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x (u j))) : ℝ) : ℂ) := by
  rw [eq_maurerCartan_form_of_apply hA]
  have h : chernSimons.form MaurerCartan.form x =
      Complex.ofRealCLM.compContinuousAlternatingMap (MaurerCartan.form.csForm (2 / 3) x) :=
    MaurerCartan.form.csFormOf_traceCLM_of_le_unitaryGroup
      Matrix.specialUnitaryGroup_le_unitaryGroup (2 / 3) x
  rw [h]
  exact congrArg Complex.ofReal (MaurerCartan.csForm_apply_eq_det x u)

/-- **A closed three-manifold and a group that is not abelian.**  Let the three-sphere of unit
quaternions have the standard orientation (`Gauge.IsStandardSphereOrientation`).  Then the
`SU(2)`-connection `θ = x⁻¹ dx` has Chern–Simons functional `1`: four times the volume `2 π²`
of the sphere, divided by `8 π²`. -/
theorem chernSimons_sphere_eq_one (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o)
    (A : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    chernSimons o A = 1 := by
  rw [eq_maurerCartan_form_of_apply hA]
  exact MaurerCartan.chernSimons_form_of_det_pos o ho

/-- For the opposite orientation of the three-sphere the value is `-1`. -/
theorem chernSimons_neg_sphere_eq_neg_one (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o)
    (A : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    chernSimons (-o) A = -1 := by
  rw [chernSimons_neg_orientation, chernSimons_sphere_eq_one o ho A hA]

/-- **The example exists.**  The three-sphere of unit quaternions has the standard orientation
and an `SU(2)`-connection with form `x⁻¹ dx`.  This connection is flat and gauge equivalent to
the trivial connection, and its Chern–Simons functional is `1`, while that of the trivial
connection is `0`: a gauge transformation can change the functional by a non-zero integer. -/
theorem exists_isFlat_chernSimons_sphere_eq_one :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
      (B : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      IsStandardSphereOrientation o ∧
      (∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
        B x ![v] = (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
          (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) ∧
      B.IsFlat ∧ GaugeEquivalent (Connection.trivial _ _ _) B ∧ chernSimons o B = 1 :=
  ⟨Quaternion.sphereOrientation, MaurerCartan.form, MaurerCartan.det_pos_of_orientation_eq,
    MaurerCartan.form_apply, MaurerCartan.isFlat_form, MaurerCartan.gaugeEquivalent_trivial_form,
    MaurerCartan.chernSimons_sphereOrientation_form⟩

/-- **Why values are read modulo the integers.**  On the three-sphere with the standard orientation
there are two gauge equivalent flat `SU(2)`-connections whose Chern–Simons functionals differ by
`1`.  They are different numbers and define one class modulo the integers, but two classes modulo
`2`: the reduction modulo the integers makes the value gauge invariant here, and a reduction
modulo a larger period would not. -/
theorem exists_gaugeEquivalent_chernSimons_eq_add_one
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : IsStandardSphereOrientation o) :
    ∃ A B : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ B.IsFlat ∧ GaugeEquivalent A B ∧ chernSimons o B = chernSimons o A + 1 ∧
        (chernSimons o A : AddCircle (1 : ℂ)) = (chernSimons o B : AddCircle (1 : ℂ)) ∧
        (chernSimons o A : AddCircle (2 : ℂ)) ≠ (chernSimons o B : AddCircle (2 : ℂ)) := by
  have h1 := MaurerCartan.chernSimons_form_of_det_pos o ho
  refine ⟨Connection.trivial _ _ _, MaurerCartan.form, ConnectionSanity.isFlat_trivial,
    MaurerCartan.isFlat_form, MaurerCartan.gaugeEquivalent_trivial_form, ?_, ?_, fun h => ?_⟩
  · rw [h1, chernSimons_trivial, zero_add]
  · rw [h1, chernSimons_trivial, AddCircle.coe_period]
    rfl
  · rw [h1, chernSimons_trivial] at h
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h.symm
    have h2 : (m * 2 : ℝ) = 1 := by
      have h3 := congrArg Complex.re hm
      simpa using h3
    have h3 : m * 2 = 1 := by exact_mod_cast h2
    omega

end ThreeSphere

section Values

/-- **Flatness matters.**  Over `ℝ³` there is a `U(1)`-connection whose Chern–Simons functional is
`1 / 2`, while that of every flat `U(1)`-connection is `0`. -/
theorem exists_connection_chernSimons_unitaryGroup_one_eq_half :
    (∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.unitaryGroup (Fin 1) ℂ),
      chernSimons (Manifold.Orientation.euclidean 3) A = 1 / 2) ∧
    ∀ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.unitaryGroup (Fin 1) ℂ),
      A.IsFlat → chernSimons (Manifold.Orientation.euclidean 3) A = 0 := by
  refine ⟨?_, fun A hA => chernSimons_of_isFlat_of_commute _ hA fun x u v =>
    mul_comm_of_fin_one _ _⟩
  obtain ⟨χ, hχ, hc, hint⟩ := exists_contDiff_integral_sq_eq
    (c := 4 * Real.pi ^ 2) (by positivity)
  have hX : (Matrix.of ![![Complex.I]] : Matrix (Fin 1) (Fin 1) ℂ) ∈
      lieAlgebra (Matrix.unitaryGroup (Fin 1) ℂ) := by
    rw [mem_lieAlgebra_unitaryGroup_iff]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  have htr : ((Matrix.of ![![Complex.I]] : Matrix (Fin 1) (Fin 1) ℂ) *
      Matrix.of ![![Complex.I]]).trace = -1 := by
    simp [Matrix.trace]
  refine ⟨Connection.smulAbelian hX χ hχ, ?_⟩
  rw [chernSimons_of_apply_eq_smul_abelian le_rfl hX χ hχ hc _
    (Connection.smulAbelian_apply hX χ hχ), hint, htr]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

end Values

section ProjectiveSpace

open Metric
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **A closed three-manifold with a value that is not an integer: real projective
three-space.**  On `ℝP³ = S³ / {±1}`, let `A` be an `SU(2)`-connection whose pull-back to the
three-sphere of unit quaternions is `x⁻¹ dx`, a quaternion `q` being read as the matrix with
rows `(q₀ + q₁ i, q₂ + q₃ i)`, `(-q₂ + q₃ i, q₀ - q₁ i)`.  Then `A` is flat, and for each of the
two orientations its Chern–Simons functional is `1 / 2` or `-1 / 2`: four times half the volume
`2 π²` of the sphere, divided by `8 π²`. -/
theorem chernSimons_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (A : Connection (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (Manifold3.SphereQuotient.mk Quaternion.signSubgroup x)
          ![mfderiv (𝓡 3) (𝓡 3) (Manifold3.SphereQuotient.mk Quaternion.signSubgroup) x v] =
        (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    A.IsFlat ∧ (chernSimons o A = 1 / 2 ∨ chernSimons o A = -(1 / 2)) := by
  rw [MaurerCartan.eq_quotientForm_of_pullback Quaternion.signSubgroup A hA]
  exact ⟨MaurerCartan.isFlat_quotientForm _, MaurerCartan.chernSimons_quotientForm_signSubgroup o⟩

/-- For every orientation, the class modulo the integers of the Chern–Simons functional of such
a connection is the class of `1 / 2`, which is not zero. -/
theorem coe_chernSimons_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (A : Connection (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (Manifold3.SphereQuotient.mk Quaternion.signSubgroup x)
          ![mfderiv (𝓡 3) (𝓡 3) (Manifold3.SphereQuotient.mk Quaternion.signSubgroup) x v] =
        (fun q : ℍ[ℝ] =>
          !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
            -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
        (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    (chernSimons o A : AddCircle (1 : ℂ)) = ((1 / 2 : ℂ) : AddCircle (1 : ℂ)) ∧
      (chernSimons o A : AddCircle (1 : ℂ)) ≠ 0 := by
  rw [MaurerCartan.eq_quotientForm_of_pullback Quaternion.signSubgroup A hA,
    MaurerCartan.coe_chernSimons_quotientForm_signSubgroup o]
  exact ⟨rfl, MaurerCartan.coe_half_ne_zero⟩

/-- **The example exists.**  Real projective three-space has an orientation and an
`SU(2)`-connection whose pull-back to the three-sphere is `x⁻¹ dx`; the connection is flat and
its Chern–Simons functional for this orientation is `1 / 2`. -/
theorem exists_isFlat_chernSimons_projectiveSpace_eq_half :
    ∃ (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (A : Connection (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
        A (Manifold3.SphereQuotient.mk Quaternion.signSubgroup x)
            ![mfderiv (𝓡 3) (𝓡 3) (Manifold3.SphereQuotient.mk Quaternion.signSubgroup) x v] =
          (fun q : ℍ[ℝ] =>
            !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
              -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
          (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) ∧
      A.IsFlat ∧ chernSimons o A = 1 / 2 :=
  ⟨MaurerCartan.projectiveOrientation, MaurerCartan.quotientForm Quaternion.signSubgroup,
    fun x v => (MaurerCartan.form_apply_eq Quaternion.signSubgroup x v).symm.trans
      (MaurerCartan.form_apply x v),
    MaurerCartan.isFlat_quotientForm _, MaurerCartan.chernSimons_projectiveOrientation⟩

end ProjectiveSpace

end Gauge
