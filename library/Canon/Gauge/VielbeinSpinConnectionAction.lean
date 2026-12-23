/-
The complex Chern–Simons action in terms of a spin connection and a vielbein.
-/
import Canon.Gauge.ComplexChernSimonsAction
import Canon.Manifold.Integral

/-!
# The action of complex Chern–Simons theory in a spin connection and a vielbein

For a real form `G` of a complex group `G_ℂ` of matrices, a connection with values in `𝔤_ℂ`
splits as `A = w + i e` into two one-forms with values in `𝔤`.  In gravity `w` plays the role of
the spin connection and `e` that of the vielbein.  At an integer level `k` and a real `σ`, with
the couplings `k + σ` and `k - σ`, the Chern–Simons action of `A` becomes a combination of two
real functionals of the pair `(w, e)`; the one that goes with `i σ` is the first-order
Einstein–Hilbert action with cosmological constant `-1`.

## Main definitions

* `Gauge.vielbeinSpinConnectionAction.levelForm T w e`: the three-form that goes with the level.
* `Gauge.vielbeinSpinConnectionAction.gravityForm T w e`: the three-form that goes with `σ`.
* `Gauge.vielbeinSpinConnectionAction o T k σ w e`: the action written in the pair `(w, e)`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {ι : Type*} [Fintype ι]

omit [IsManifold I ∞ M] in
/-- The one-form `∑ w^a T_a` of real components `w^a`, with values in the real span of the
matrices `T_a`. -/
def realComponentForm (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (w : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  componentForm T fun a x => Complex.ofRealCLM.compContinuousAlternatingMap (w a x)

/-- The three-form `trace (w ∧ dw + (2 / 3) w ∧ w ∧ w - e ∧ de - 2 w ∧ e ∧ e)` of the real
one-forms `w` and `e`, the coefficients being multiplied as matrices. -/
def vielbeinSpinConnectionAction.levelForm (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ := fun x =>
  let mul := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)
  let W := realComponentForm T w
  let V := realComponentForm T e
  (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I mul W (Manifold.extDeriv I W) +
      (2 / 3 : ℝ) • Manifold.wedgeOne I mul W (Manifold.wedgeOne I mul W W) -
      Manifold.wedgeOne I mul V (Manifold.extDeriv I V) -
      (2 : ℝ) • Manifold.wedgeOne I mul W (Manifold.wedgeOne I mul V V)) x)

/-- The three-form `trace (w ∧ de + w ∧ w ∧ e - (1 / 3) e ∧ e ∧ e)` of the real one-forms `w`
and `e`: the Lagrangian of gravity in first-order form, with cosmological constant `-1`. -/
def vielbeinSpinConnectionAction.gravityForm (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ := fun x =>
  let mul := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)
  let W := realComponentForm T w
  let V := realComponentForm T e
  (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
    ((Manifold.wedgeOne I mul W (Manifold.extDeriv I V) +
      Manifold.wedgeOne I mul W (Manifold.wedgeOne I mul W V) -
      (1 / 3 : ℝ) • Manifold.wedgeOne I mul V (Manifold.wedgeOne I mul V V)) x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M]

/-- The **vielbein–spin connection form of the complex Chern–Simons action**: for an integer
level `k`, a real `σ` and one-forms `w = ∑ w^a T_a` (the spin connection) and `e = ∑ e^a T_a`
(the vielbein) with values in the Lie algebra of the real form,

`k / (4 π) ∫_M trace (w ∧ dw + (2 / 3) w ∧ w ∧ w - e ∧ de - 2 w ∧ e ∧ e)
  + i σ / (2 π) ∫_M trace (w ∧ de + w ∧ w ∧ e - (1 / 3) e ∧ e ∧ e)`.

On a closed manifold it is the action of `A = w + i e` for the couplings `k + σ` and `k - σ`:
the two Lagrangians differ by a multiple of `d trace (w ∧ e)`.

See more: gukov-a-polynomial p.4
See more: gukov-a-polynomial p.2
Convention: the groups, generators and trace are those of `Gauge.complexChernSimonsAction`; the components need not be smooth, `d` and `∫` have the defaults of `Manifold.extDeriv` and `Manifold.integral`; the value is zero if `dim M ≠ 3`. -/
def vielbeinSpinConnectionAction (o : Manifold.Orientation I M)
    {G_C G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (T : complexChernSimonsAction.Generators G_C G ι) (k : ℤ) (σ : ℝ)
    (w e : ι → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) : ℂ :=
  (k : ℂ) / (4 * Real.pi) *
      Manifold.integral I o (vielbeinSpinConnectionAction.levelForm T.val w e) +
    Complex.I * (σ : ℂ) / (2 * Real.pi) *
      Manifold.integral I o (vielbeinSpinConnectionAction.gravityForm T.val w e)

end Gauge
