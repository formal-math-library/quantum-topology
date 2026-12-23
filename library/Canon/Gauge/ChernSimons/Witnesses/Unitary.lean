/-
The Chern–Simons functional of a group of unitary matrices is real.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Manifold.DifferentialForm.Sanity

/-!
# The Chern–Simons functional for unitary groups

The Chern–Simons functional `Gauge.chernSimons` is a complex number.  For a group of unitary
matrices, such as `SU(n)`, the trace of the Chern–Simons form is real, and the functional is the
real number

`1 / (8 π²) ∫_M Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`.

## Main results

* `Gauge.isSmoothForm_csFormOf`: the form `τ (A ∧ dA + κ A ∧ A ∧ A)` of a connection is smooth.
* `Gauge.chernSimons_eq_ofReal_of_le_unitaryGroup`: the functional of a group of unitary
  matrices as a real integral.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The form `τ (A ∧ dA + κ A ∧ A ∧ A)` of a connection is a smooth form. -/
theorem isSmoothForm_csFormOf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ) (A : Connection I M G) :
    Manifold.IsSmoothForm I (A.csFormOf τ κ) :=
  Manifold.DifferentialFormSanity.isSmoothForm_compContinuousAlternatingMap _
    (((Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne _ A.smooth'
        (Manifold.IsSmoothForm.extDeriv A.smooth')).add
      ((Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne _ A.smooth'
        (Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne _ A.smooth' A.smooth')).const_smul
          κ)))

/-- The form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of a connection is a smooth form. -/
theorem isSmoothForm_csForm (κ : ℝ) (A : Connection I M G) :
    Manifold.IsSmoothForm I (A.csForm κ) :=
  isSmoothForm_csFormOf (reTrace n) κ A

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M]

/-- **Unitary groups.**  For a group `G` of unitary matrices, such as `SU(n)`, the Chern–Simons
functional is the real number `1 / (8 π²) ∫_M Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`. -/
theorem chernSimons_eq_ofReal_of_le_unitaryGroup (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (o : Manifold.Orientation I M) (A : Connection I M G) :
    chernSimons o A =
      ((1 / (8 * Real.pi ^ 2) * Manifold.integral I o (A.csForm (2 / 3)) : ℝ) : ℂ) := by
  have h := integral_csFormOf_traceCLM_of_le_unitaryGroup hG o (2 / 3) A
  unfold chernSimons
  rw [show chernSimons.form A = A.csFormOf (traceCLM n) (2 / 3) from rfl, h]
  push_cast
  ring

end Gauge
