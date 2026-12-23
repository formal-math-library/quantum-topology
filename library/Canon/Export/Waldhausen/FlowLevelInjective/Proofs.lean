/-
Level sets of equivariant maps to the circle: proof.
-/
import Canon.Export.Waldhausen.FlowLevelInjective.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.FlowLevel
import Canon.Lemmas.Export.Waldhausen.FlowBundle

/-!
# Level sets of flow-equivariant maps to the circle: the proof
-/

namespace Export

/-- A map to the circle that a flow turns at a non-zero rate is a fibre bundle whose fibres are
π₁-injective.

Route: injectivity is the theorem `Canon.FlowLevel.isPi1Injective`, carried over by
`Export.isPi1Injective_preimage_of_flow`; it uses that flowing a level set covers the space by
its product with a line, in place of the exact homotopy sequence of the bundle. The local
trivialisations are built in `Export.exists_trivialization_of_flow` from a branch of the angle
(`Export.exists_angleBranch`). -/
theorem isPi1Injective_flowLevel_proved {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M)
    (h : C(M, Circle)) {c : ℝ} (hc : c ≠ 0)
    (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) (v : Circle) :
    Manifold3.IsPi1Injective (h ⁻¹' {v}) ∧
      ∀ w : Circle, ∃ e : Bundle.Trivialization (h ⁻¹' {v} : Set M) (h : M → Circle),
        w ∈ e.baseSet :=
  ⟨isPi1Injective_preimage_of_flow hc hφ v, exists_trivialization_of_flow hc hφ v⟩

end Export
