/-
Level sets of equivariant maps to the circle: statement.
-/
import Canon.Manifold3.Incompressible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Flow
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Level sets of flow-equivariant maps to the circle
-/

namespace Export

/-- Let `φ` be a continuous flow on a space `M`, let `h : M → S¹` be continuous and `c ≠ 0` real,
with `h (φ t x) = exp (i c t) · h x` for all `t` and `x`. Then for every `v` in `S¹`

1. the inclusion of `h ⁻¹' {v}` in `M` is injective on fundamental groups at every base point of
   the level set;
2. `h` is a fibre bundle over `S¹` with fibre `h ⁻¹' {v}`: each point of `S¹` lies in the base
   set of a local trivialisation of `h` with that fibre.

Catalogue: qt-thm-w-export-ispi1injective -/
theorem isPi1Injective_flowLevel {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M)
    (h : C(M, Circle)) {c : ℝ} (hc : c ≠ 0)
    (hφ : ∀ t x, h (φ t x) = Circle.exp (c * t) * h x) (v : Circle) :
    Manifold3.IsPi1Injective (h ⁻¹' {v}) ∧
      ∀ w : Circle, ∃ e : Bundle.Trivialization (h ⁻¹' {v} : Set M) (h : M → Circle),
        w ∈ e.baseSet :=
  sorry

end Export
