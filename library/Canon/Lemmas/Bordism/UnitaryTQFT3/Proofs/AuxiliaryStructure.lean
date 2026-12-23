/-
The bound by the Heegaard genus for theories of surfaces with an auxiliary structure.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Lemmas.Bordism.UnitaryTQFT3.AuxiliaryStructure
import Canon.Lemmas.Manifold3.GenusBound.Bound
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.HeegaardGenus

/-!
# The bound by the Heegaard genus, with an auxiliary structure on surfaces

The inequality `|Z(M)| ≤ Z(S³) ^ (1 - g)` holds for unitary theories whose surfaces carry an
auxiliary structure, such as a Lagrangian subspace or a `p₁`-structure: up to phases these are
theories of surfaces alone.

## Main result

* `BordismB.StructuredTQFT3.exists_norm_closedValue_le`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- **The bound by the Heegaard genus, with an auxiliary structure on surfaces.**  The space of the
2-sphere is a line for one of its structures, and the number of the 3-sphere is `s > 0`. -/
theorem StructuredTQFT3.exists_norm_closedValue_le (Z : StructuredTQFT3)
    (a : Z.Str
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) (ha : Module.finrank ℂ (Z.H a) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs : 0 < s)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      ‖Z.closedValue M‖ ≤ s ^ (1 - (g : ℤ)) := by
  obtain ⟨T, hT, hM⟩ := Z.exists_unitaryTQFT3
  obtain ⟨g, hg, H₁, H₂, h⟩ := Bridge.exists_smoothHeegaardGenus_eq M.orientation
  have h3 := (hM
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }).norm_eq
  rw [hS3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at h3
  exact ⟨g, hg, (hM M).norm_eq ▸ Manifold3.GenusBound.norm_closedValue_le_of_splitting
    T.closedGluing ((hT _ a).some.toLinearEquiv.finrank_eq.trans ha) hs h3 h⟩

end BordismB

end
