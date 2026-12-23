/-
The derivative of the gradient of interpolating data before and after the interpolation.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSliceFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite

/-!
# The derivative of interpolating data at early and late times

The derivative of the gradient of interpolating data is read in the moving frame.  So up to the time
`0` it is that of the first perturbation, and from the time `1` on that of the second one in its own
frame, whatever the two frames are.

## Main results

* `FarTopology.InstantonClosed.homotopyDeriv_of_nonpos`,
  `FarTopology.InstantonClosed.homotopyDeriv_of_one_le`.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- Up to the time `0` the derivative is that of the gradient of the first perturbation. -/
theorem homotopyDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : homotopyDeriv H t A b = P.gradientDeriv π A b := by
  rw [← deriv_homotopyGradient H t hA hb, gradient_of_nonpos H ht]
  exact funext fun a => funext fun x => (hasDerivAt_gradient_zero P π hA hb a x).deriv

/-- From the time `1` on the derivative is that of the gradient of the second perturbation, in its
frame. -/
theorem homotopyDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) : homotopyDeriv H t A b = P'.gradientDeriv π' A b := by
  rw [← deriv_homotopyGradient H t hA hb, gradient_of_one_le H ht]
  exact funext fun a => funext fun x => (hasDerivAt_gradient_zero P' π' hA hb a x).deriv

end FarTopology.InstantonClosed

end
