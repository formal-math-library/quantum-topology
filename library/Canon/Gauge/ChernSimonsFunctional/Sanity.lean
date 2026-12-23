/-
Tests for the Chern–Simons functional of a form on the Lie algebra.
-/
import Canon.Gauge.ChernSimonsFunctional
import Canon.Gauge.ChernSimonsAction.Sanity
import Canon.Lemmas.Gauge.ChernSimons.MulForm
import Canon.Lemmas.Gauge.ChernSimons.TraceInvariant
import Canon.Lemmas.Gauge.ChernSimons.Values

/-!
# Tests for `Gauge.chernSimonsFunctional`

* Invariant forms: the form `Re trace (X Y)` on complex matrices and its multiples are invariant
  forms for every group of matrices; an invariant form is the polarisation of a quadratic form
  on the Lie algebra that is invariant under the adjoint action; a form that is not symmetric,
  and a symmetric form that the adjoint action of `SU(2)` does not preserve, are not.
* The three-form on three tangent vectors, for any bilinear form.
* The functional is homogeneous in the form, vanishes on the trivial connection, changes sign
  with the orientation and is zero in dimensions other than three.
* For the form `Re trace (X Y)` on complex matrices and a group of unitary matrices it is the
  functional `Gauge.chernSimons`, and for `SU(n)` the action `Gauge.chernSimonsAction`.
* Values for the form `Re trace (X Y)`: `-(1 / π²) ∫ χ ^ 3` for the `SU(2)`-connection
  `χ (i σ₃ dx₀ + i σ₂ dx₁ + i σ₁ dx₂)` over `ℝ³`; `1 / (4 π²) ∫ χ ^ 2` for
  `χ (dx₀ + x₂ dx₁) i σ₃` over `ℝ³`; `-t ^ 3 / π²` for `t (i σ₃ dx₀ + i σ₂ dx₁ + i σ₁ dx₂)` on
  the three-torus; `1` and `-1` for `x⁻¹ dx` on the three-sphere with its two orientations, and
  `c` for the form `c Re trace (X Y)`; `1 / 2` for a `U(1)`-connection over `ℝ³`.
* On the three-sphere two gauge equivalent flat `SU(2)`-connections have values that differ
  by `1`.
-/

namespace Gauge.ChernSimonsFunctionalSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Manifold

open chernSimonsFunctional (IsInvariantForm)

/-! ### Invariant forms -/

section InvariantForm

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- **The trace form is invariant.**  The form `B (X, Y) = Re trace (X Y)` on complex matrices
is an invariant form for every group `G` of matrices: the trace of a product does not depend on
the order of the two factors, and `trace (g X g⁻¹ g Y g⁻¹) = trace (X Y)`. -/
theorem isInvariantForm_of_trace {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    {B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ}
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) : IsInvariantForm G B :=
  forall_symm_and_forall_conj_of_trace G hB

/-- The multiples `B (X, Y) = c Re trace (X Y)` of the trace form are invariant forms for every
group `G` of matrices. -/
theorem isInvariantForm_of_smul_trace {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    {B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ} {c : ℝ}
    (hB : ∀ X Y, B X Y = c * (X * Y).trace.re) : IsInvariantForm G B :=
  forall_symm_and_forall_conj_of_smul_trace G hB

/-- A multiple of an invariant form is an invariant form. -/
theorem isInvariantForm_smul {B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ} (hB : IsInvariantForm G B) (c : ℝ) :
    IsInvariantForm G (c • B) :=
  ⟨fun X hX Y hY => congrArg (c • ·) (hB.1 X hX Y hY),
    fun g hg h hh h1 h2 X hX Y hY => congrArg (c • ·) (hB.2 g hg h hh h1 h2 X hX Y hY)⟩

/-- **The invariant quadratic form.**  For an invariant form `B` the quadratic form
`Tr X = B (X, X)` on the Lie algebra is invariant under the adjoint action of `G`, and `B` is
its polarisation: `2 B (X, Y) = Tr (X + Y) - Tr X - Tr Y` for `X`, `Y` in the Lie algebra. -/
theorem isInvariantForm_quadratic {B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ} (hB : IsInvariantForm G B) :
    (∀ g ∈ G, ∀ h ∈ G, g * h = 1 → h * g = 1 → ∀ X ∈ lieAlgebra G,
      B (g * X * h) (g * X * h) = B X X) ∧
    ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G,
      2 * B X Y = B (X + Y) (X + Y) - B X X - B Y Y := by
  refine ⟨fun g hg h hh h1 h2 X hX => hB.2 g hg h hh h1 h2 X hX X hX, fun X hX Y hY => ?_⟩
  have hs := hB.1 X hX Y hY
  simp only [map_add, _root_.add_apply]
  linarith

/-- **A form that is not symmetric.**  On the algebra `ℝ × ℝ`, for the group of all its
elements, the bilinear form `B ((a, b), (c, d)) = a d` is not an invariant form: it is not
symmetric, although conjugation, which is trivial in a commutative algebra, preserves it. -/
theorem exists_not_isInvariantForm_of_not_symm :
    ∃ B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ, (∀ X Y : ℝ × ℝ, B X Y = X.1 * Y.2) ∧
      (∀ g h X Y : ℝ × ℝ, g * h = 1 → B (g * X * h) (g * Y * h) = B X Y) ∧
      ¬ IsInvariantForm (⊤ : Submonoid (ℝ × ℝ)) B := by
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ),
    fun X Y => rfl, fun g h X Y hgh => ?_, fun hB => ?_⟩
  · have e : ∀ Z : ℝ × ℝ, g * Z * h = Z := fun Z => by
      rw [mul_comm g Z, mul_assoc, hgh, mul_one]
    rw [e, e]
  · have h := hB.1 (1, 0) (mem_lieAlgebra_top _) (0, 1) (mem_lieAlgebra_top _)
    norm_num at h

/-- **A symmetric form that is not invariant.**  For `SU(2)` the bilinear form
`B (X, Y) = Re X₀₁ Im Y₀₀ + Im X₀₀ Re Y₀₁` on complex `2 × 2` matrices is symmetric and is not
an invariant form: conjugation by the diagonal matrix with entries `i`, `-i` of `SU(2)` fixes
the matrix with rows `(i, 0), (0, -i)` of the Lie algebra and changes the sign of the matrix
with rows `(0, 1), (-1, 0)`, so it changes the sign of `B` on the two. -/
theorem exists_symm_not_isInvariantForm_specialUnitaryGroup :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ,
      (∀ X Y, B X Y = (X 0 1).re * (Y 0 0).im + (X 0 0).im * (Y 0 1).re) ∧
      (∀ X Y, B X Y = B Y X) ∧
      ¬ IsInvariantForm (Matrix.specialUnitaryGroup (Fin 2) ℂ) B := by
  let a : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ 0 1)
  let b : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ 0 0)
  have hval : ∀ X Y, (a.smulRight b + b.smulRight a) X Y =
      (X 0 1).re * (Y 0 0).im + (X 0 0).im * (Y 0 1).re := fun X Y => rfl
  refine ⟨a.smulRight b + b.smulRight a, hval, fun X Y => ?_, fun hB => ?_⟩
  · rw [hval, hval]
    ring
  · have hg : SU2Rep.su2Mat 1 0 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, by simp [SU2Rep.su2Mat, Matrix.det_fin_two]⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    have hh : SU2Rep.su2Mat (-1) 0 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, by simp [SU2Rep.su2Mat, Matrix.det_fin_two]⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : SU2Rep.su2Mat 1 0 0 * SU2Rep.su2Mat (-1) 0 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : SU2Rep.su2Mat (-1) 0 0 * SU2Rep.su2Mat 1 0 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    have h := hB.2 _ hg _ hh h1 h2 (SU2Rep.su2Mat 0 1 0) (su2Mat_mem_lieAlgebra 0 1 0)
      (SU2Rep.su2Mat 1 0 0) (su2Mat_mem_lieAlgebra 1 0 0)
    rw [hval, hval] at h
    simp [SU2Rep.su2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h
    norm_num at h

end InvariantForm

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The three-form on tangent vectors.**  On `u`, `v`, `w` the integrand is the sum of
`B (A u, dA (v, w)) - B (A v, dA (u, w)) + B (A w, dA (u, v))`, the term `A ∧ dA`, and of `2 / 3`
times the same expression with the commutators `[A v, A w]`, `[A u, A w]`, `[A u, A v]`, the
values of `A ∧ A`, in place of the values of `dA`. -/
theorem chernSimonsFunctional_form_apply (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) (A : Connection I M G) (x : M)
    (u v w : TangentSpace I x) :
    chernSimonsFunctional.form B A x ![u, v, w] =
      B (A x ![u]) (Manifold.extDeriv I A.toFun x ![v, w]) -
          B (A x ![v]) (Manifold.extDeriv I A.toFun x ![u, w]) +
          B (A x ![w]) (Manifold.extDeriv I A.toFun x ![u, v]) +
        2 / 3 * (B (A x ![u]) (A x ![v] * A x ![w] - A x ![w] * A x ![v]) -
          B (A x ![v]) (A x ![u] * A x ![w] - A x ![w] * A x ![u]) +
          B (A x ![w]) (A x ![u] * A x ![v] - A x ![v] * A x ![u])) := by
  show Manifold.wedgeOne I B A.toFun (Manifold.extDeriv I A.toFun) x ![u, v, w] +
    (2 / 3 : ℝ) • Manifold.wedgeOne I B A.toFun
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun) x ![u, v, w] = _
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one]
  rfl

/-- **The functional is homogeneous in the form.**  For the form `c B`, an invariant form as
`B` is, the functional is `c` times the functional for `B`. -/
theorem chernSimonsFunctional_smul (c : ℝ) (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) (hB : IsInvariantForm G B)
    (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimonsFunctional (c • B) (isInvariantForm_smul hB c) o A =
      c * chernSimonsFunctional B hB o A := by
  have h : chernSimonsFunctional.form (c • B) A =
      fun x => c • chernSimonsFunctional.form B A x := by
    funext x
    show Manifold.wedgeOne I (c • B) A.toFun _ x +
        (2 / 3 : ℝ) • Manifold.wedgeOne I (c • B) A.toFun _ x =
      c • (Manifold.wedgeOne I B A.toFun _ x + (2 / 3 : ℝ) • Manifold.wedgeOne I B A.toFun _ x)
    rw [wedgeOne_smul_bilin, wedgeOne_smul_bilin, smul_add, smul_comm c]
  unfold chernSimonsFunctional
  rw [h, Manifold.integral_smul, smul_eq_mul]
  ring

/-- The functional of the trivial connection is zero, for every invariant form. -/
theorem chernSimonsFunctional_trivial (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ) (hB : IsInvariantForm G B)
    (o : Manifold.Orientation I M) :
    chernSimonsFunctional B hB o (Connection.trivial I M G) = 0 := by
  have h : chernSimonsFunctional.form B (Connection.trivial I M G) = fun x => 0 := by
    funext x
    show Manifold.wedgeOne I B (Connection.trivial I M G).toFun _ x +
      (2 / 3 : ℝ) • Manifold.wedgeOne I B (Connection.trivial I M G).toFun _ x = 0
    rw [wedgeOne_eq_zero_of_left B _ _ (x := x) rfl, wedgeOne_eq_zero_of_left B _ _ (x := x) rfl,
      smul_zero, add_zero]
  unfold chernSimonsFunctional
  rw [h, Manifold.integral_zero, mul_zero]

/-- The functional depends on the orientation: reversing the orientation changes its sign. -/
theorem chernSimonsFunctional_neg_orientation (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ)
    (hB : IsInvariantForm G B) (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimonsFunctional B hB (-o) A = -chernSimonsFunctional B hB o A := by
  unfold chernSimonsFunctional
  rw [Manifold.integral_neg_orientation]
  ring

/-- Convention: on a manifold whose dimension is not three the functional is zero. -/
theorem chernSimonsFunctional_of_finrank_ne (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] ℝ)
    (hB : IsInvariantForm G B) (o : Manifold.Orientation I M) (A : Connection I M G)
    (h : Module.finrank ℝ E ≠ 3) : chernSimonsFunctional B hB o A = 0 := by
  unfold chernSimonsFunctional
  rw [Manifold.integral_of_degree_ne I o _ (Ne.symm h), mul_zero]

end General

/-! ### The form `Re trace (X Y)` on complex matrices -/

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] in
/-- **The trace form.**  For the form `B (X, Y) = Re trace (X Y)` on complex matrices the
integrand is the real part of the trace of the matrix of three-forms
`A ∧ dA + (2 / 3) A ∧ A ∧ A`: on `u`, `v`, `w` it is
`Re trace (A u dA (v, w) - A v dA (u, w) + A w dA (u, v)) + 2 Re trace (A u [A v, A w])`, the
three terms of `A ∧ A ∧ A` being equal by the invariance of the trace. -/
theorem chernSimonsFunctional_form_apply_of_trace
    (B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) (A : Connection I M G) (x : M)
    (u v w : TangentSpace I x) :
    chernSimonsFunctional.form B A x ![u, v, w] =
      (A x ![u] * Manifold.extDeriv I A.toFun x ![v, w] -
          A x ![v] * Manifold.extDeriv I A.toFun x ![u, w] +
          A x ![w] * Manifold.extDeriv I A.toFun x ![u, v]).trace.re +
        2 * (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace.re := by
  obtain rfl : B = mulForm (reTrace n) :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => hB X Y
  have h := congrFun (Connection.wedgeOne_mulForm_add_smul (reTrace n) (2 / 3) A) x
  have h2 := Connection.csForm_apply (2 / 3) A x u v w
  rw [reTrace_apply, reTrace_apply] at h2
  refine (congrArg (fun ζ : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ => ζ ![u, v, w]) h).trans
    (h2.trans ?_)
  norm_num

/-- **The link with the functional of matrix groups.**  For a group `G` of unitary matrices,
such as `SU(n)` or `U(1)`, and the form `B (X, Y) = Re trace (X Y)`, the functional is the
functional `Gauge.chernSimons`, a real number there. -/
theorem ofReal_chernSimonsFunctional_of_le_unitaryGroup
    (B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (o : Manifold.Orientation I M) (A : Connection I M G) :
    ((chernSimonsFunctional B (isInvariantForm_of_trace G hB) o A : ℝ) : ℂ) =
      chernSimons o A := by
  obtain rfl : B = mulForm (reTrace n) :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => hB X Y
  rw [chernSimons_of_le_unitaryGroup hG o A]
  unfold chernSimonsFunctional
  refine congrArg (fun α => ((1 / (8 * Real.pi ^ 2) * Manifold.integral I o α : ℝ) : ℂ)) ?_
  refine (Connection.wedgeOne_mulForm_add_smul (reTrace n) (2 / 3) A).trans ?_
  funext x
  exact ContinuousAlternatingMap.ext fun _ => rfl

/-- **The link with the action of `SU(n)`-connections.**  For `SU(n)` and the form
`B (X, Y) = Re trace (X Y)` the functional is the Chern–Simons action
`Gauge.chernSimonsAction`. -/
theorem chernSimonsFunctional_eq_chernSimonsAction
    (B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) (o : Manifold.Orientation I M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    chernSimonsFunctional B (isInvariantForm_of_trace _ hB) o A = chernSimonsAction o A := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_chernSimonsFunctional_of_le_unitaryGroup B hB
    Matrix.specialUnitaryGroup_le_unitaryGroup, ChernSimonsActionSanity.ofReal_chernSimonsAction]

end Trace

/-! ### Values -/

/-- **An `SU(2)`-connection over `ℝ³`.**  For the form `Re trace (X Y)` and
`A = χ (I dx₀ + J dx₁ + K dx₂)`, where `I`, `J`, `K` are the matrices with rows
`(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and `(0, i), (i, 0)` and `χ` is smooth of compact support,
the functional is `-(1 / π²) ∫ χ ^ 3`: only the cubic term contributes. -/
theorem chernSimonsFunctional_su2
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsFunctional B (isInvariantForm_of_trace _ hB) (Manifold.Orientation.euclidean 3) A =
      -(1 / Real.pi ^ 2) * ∫ x, χ x ^ 3 := by
  rw [chernSimonsFunctional_eq_chernSimonsAction B hB]
  exact ChernSimonsActionSanity.chernSimonsAction_su2 χ hχ hc A hA

/-- The connection `χ (I dx₀ + J dx₁ + K dx₂)` of the last test exists, for every smooth
function `χ`: its coefficients lie in the Lie algebra of `SU(2)`. -/
theorem exists_connection_su2 (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ x v : EuclideanSpace ℝ (Fin 3),
        A x ![v] = χ x •
          !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
            -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)] :=
  ⟨Connection.smulLinear su2Linear su2Linear_mem_lieAlgebra χ hχ, fun _ _ => rfl⟩

/-- **The term `A ∧ dA`.**  For the form `Re trace (X Y)` and the `SU(2)`-connection
`A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`, with `I` the matrix with rows `(i, 0), (0, -i)` and `χ`
smooth of compact support, the values of `A` commute, the term `A ∧ A ∧ A` vanishes, and the
functional is `1 / (4 π²) ∫ χ ^ 2`. -/
theorem chernSimonsFunctional_abelian
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v : EuclideanSpace ℝ (Fin 3),
      A x ![v] = χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I])) :
    chernSimonsFunctional B (isInvariantForm_of_trace _ hB) (Manifold.Orientation.euclidean 3) A =
      1 / (4 * Real.pi ^ 2) * ∫ x, χ x ^ 2 := by
  rw [chernSimonsFunctional_eq_chernSimonsAction B hB]
  exact ChernSimonsActionSanity.chernSimonsAction_abelian χ hχ hc A hA

/-- The connection `χ (dx₀ + x₂ dx₁) I` of the last test exists, for every smooth function
`χ`: the matrix `I` lies in the Lie algebra of `SU(2)`. -/
theorem exists_connection_abelian (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ x v : EuclideanSpace ℝ (Fin 3),
        A x ![v] = χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I]) := by
  have hX : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    have h0 := su2Linear_mem_lieAlgebra (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [su2Linear_apply] at h0
    convert h0 using 1
    simp [SU2Rep.su2Mat]
  exact ⟨Connection.smulAbelian hX χ hχ, Connection.smulAbelian_apply hX χ hχ⟩

/-- **A closed three-manifold.**  For the form `Re trace (X Y)` and
`A = t (I dx₀ + J dx₁ + K dx₂)` on the flat torus `ℝ³ / ℤ³`, with `I`, `J`, `K` as above and `t`
a real number, the functional is `-t ^ 3 / π²`. -/
theorem chernSimonsFunctional_flatTorus_su2
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) (t : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
      A q ![v] = t •
        !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
          -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)]) :
    chernSimonsFunctional B (isInvariantForm_of_trace _ hB) (FlatTorus.orientation 3) A =
      -(t ^ 3 / Real.pi ^ 2) := by
  rw [chernSimonsFunctional_eq_chernSimonsAction B hB]
  exact ChernSimonsActionSanity.chernSimonsAction_flatTorus_su2 t A hA

/-- The connection `t (I dx₀ + J dx₁ + K dx₂)` of the last test exists: it is a connection on
the trivial `SU(2)`-bundle over the flat torus, its coefficients lying in the Lie algebra of
`SU(2)`. -/
theorem exists_connection_flatTorus_su2 (t : ℝ) :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)),
        A q ![v] = t •
          !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
            -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)] :=
  ⟨Connection.flatTorusLinear (t • su2Linear)
    (fun v => smul_mem_lieAlgebra (su2Linear_mem_lieAlgebra v) t), fun _ _ => rfl⟩

/-- **An abelian compact group.**  For `U(1)`, the group of unitary `1 × 1` matrices, and the
form `Re trace (X Y)`, there is a connection over `ℝ³` whose functional is `1 / 2`. -/
theorem exists_connection_unitaryGroup_one_chernSimonsFunctional_eq_half
    (B : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) :
    ∃ A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Matrix.unitaryGroup (Fin 1) ℂ),
      chernSimonsFunctional B (isInvariantForm_of_trace _ hB)
        (Manifold.Orientation.euclidean 3) A = 1 / 2 := by
  obtain ⟨A, hA⟩ := exists_connection_unitaryGroup_one_chernSimons_eq_half
  refine ⟨A, Complex.ofReal_injective ?_⟩
  rw [ofReal_chernSimonsFunctional_of_le_unitaryGroup B hB le_rfl, hA]
  norm_num

section ThreeSphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **The three-sphere.**  On the three-sphere of unit quaternions with the standard
orientation, for the form `Re trace (X Y)`, the flat `SU(2)`-connection `x⁻¹ dx` has the
functional `1`, and `-1` for the opposite orientation. -/
theorem chernSimonsFunctional_sphere_eq_one
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re)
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
    chernSimonsFunctional B (isInvariantForm_of_trace _ hB) o A = 1 ∧
      chernSimonsFunctional B (isInvariantForm_of_trace _ hB) (-o) A = -1 := by
  rw [chernSimonsFunctional_eq_chernSimonsAction B hB,
    chernSimonsFunctional_eq_chernSimonsAction B hB]
  exact ChernSimonsActionSanity.chernSimonsAction_sphere_eq_one o ho A hA

/-- The standard orientation of the three-sphere and the connection `x⁻¹ dx` of the last test
exist. -/
theorem exists_connection_sphere :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : Quaternion ℝ) 1))
      (A : Connection (𝓡 3) (Metric.sphere (0 : Quaternion ℝ) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      IsStandardSphereOrientation o ∧
      ∀ (x : Metric.sphere (0 : Quaternion ℝ) 1) (v : TangentSpace (𝓡 3) x),
        A x ![v] = (fun q : Quaternion ℝ =>
            !![(q.re : ℂ) + q.imI * Complex.I, (q.imJ : ℂ) + q.imK * Complex.I;
              -(q.imJ : ℂ) + q.imK * Complex.I, (q.re : ℂ) - q.imI * Complex.I])
          (star (x : Quaternion ℝ) *
            mvfderiv (𝓡 3) (Subtype.val : Metric.sphere (0 : Quaternion ℝ) 1 → Quaternion ℝ) x
              v) :=
  ⟨Quaternion.sphereOrientation, MaurerCartan.form, MaurerCartan.det_pos_of_orientation_eq,
    MaurerCartan.form_apply⟩

/-- **The functional depends on the chosen form.**  On the three-sphere with the standard
orientation, for the form `c Re trace (X Y)`, the connection `x⁻¹ dx` has the functional `c`:
the values are integers for the form `Re trace (X Y)` only up to the factor `c`. -/
theorem chernSimonsFunctional_sphere_eq (c : ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = c * (X * Y).trace.re)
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
    chernSimonsFunctional B (isInvariantForm_of_smul_trace _ hB) o A = c := by
  obtain rfl : B = c • mulForm (reTrace 2) :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => hB X Y
  exact (chernSimonsFunctional_smul c (mulForm (reTrace 2))
    (isInvariantForm_of_trace _ fun _ _ => rfl) o A).trans (by
      rw [(chernSimonsFunctional_sphere_eq_one (mulForm (reTrace 2)) (fun _ _ => rfl) o ho A
        hA).1, mul_one])

/-- **Gauge transformations change the functional by integers.**  On the three-sphere with the
standard orientation, for the form `Re trace (X Y)`, there are two gauge equivalent flat
`SU(2)`-connections whose functionals differ by `1`: the functional is not gauge invariant, and
its class modulo the integers is the same for the two. -/
theorem exists_gaugeEquivalent_chernSimonsFunctional_eq_add_one
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = (X * Y).trace.re)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : Quaternion ℝ) 1))
    (ho : IsStandardSphereOrientation o) :
    ∃ A A' : Connection (𝓡 3) (Metric.sphere (0 : Quaternion ℝ) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A'.IsFlat ∧ GaugeEquivalent A A' ∧
        chernSimonsFunctional B (isInvariantForm_of_trace _ hB) o A' =
          chernSimonsFunctional B (isInvariantForm_of_trace _ hB) o A + 1 := by
  obtain ⟨A, A', hA, hA', hg, h, -, -⟩ := exists_gaugeEquivalent_chernSimons_eq_add_one o ho
  refine ⟨A, A', hA, hA', hg, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_add, ofReal_chernSimonsFunctional_of_le_unitaryGroup B hB
    Matrix.specialUnitaryGroup_le_unitaryGroup, ofReal_chernSimonsFunctional_of_le_unitaryGroup B hB
    Matrix.specialUnitaryGroup_le_unitaryGroup, h]
  norm_num

end ThreeSphere

end Gauge.ChernSimonsFunctionalSanity
