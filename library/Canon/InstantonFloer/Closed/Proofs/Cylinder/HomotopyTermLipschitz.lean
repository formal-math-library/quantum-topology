/-
The term of interpolating data is Lipschitz in the connection, uniformly in time.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermNear

/-!
# The term of interpolating data at near connections

With no extra coefficient sequence the bound on the terms of nearby data says that the term
beside the moving Hessian is Lipschitz from the supremum of the connection to the operators of
square mean, with one constant for all times.

## Main results

* `FarTopology.InstantonClosed.withPath_zero`: the zero sequence adds nothing.
* `FarTopology.InstantonClosed.Cylinder.exists_norm_homotopyTerm_sub_le`: the bound.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [CompactSpace M] in
/-- The data with the path of the zero sequence added are the data. -/
theorem withPath_zero : withPath H 0 = H := by
  have h : ∀ t i, H.coeff t i + (coefficientPath P 0 t).1 i = H.coeff t i := fun t i => by
    simp [coefficientPath]
    rfl
  have hc : (withPath H 0).coeff = H.coeff := funext fun t => funext (h t)
  cases H
  simp only [withPath, addPath] at hc ⊢
  congr

/-- **The term at near connections is near in square mean**, uniformly in time. -/
theorem Cylinder.exists_norm_homotopyTerm_sub_le [T2Space M] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ), 0 < ρ →
      (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖homotopyTerm H t hA' u - homotopyTerm H t hA u‖ ≤ C * ρ * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_homotopyTerm_withPath_sub_le H 0
  refine ⟨C, hC, fun t A A' hA hA' ρ hρ hd u => ?_⟩
  have h' := h 0 t hA hA' ρ hρ hd u
  rwa [sub_self, norm_zero, add_zero, withPath_zero H] at h'

end FarTopology.InstantonClosed

end
