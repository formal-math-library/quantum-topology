/-
Boundary components with one image group cobound a product: statement.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.UnitInterval

/-!
# A product region between two boundary components
-/

open Metric
open scoped unitInterval

namespace Export

/-- Let `M` be a compact connected orientable 3-manifold, identified with the compact region
`{0 ≤ h}` of a continuous function `h` on a space `P`, the boundary corresponding to the zero
set; the region is not all of `P`, and spheres in `{0 < h}` bound balls there. Suppose that
`∂M` is injective on fundamental groups. Let `A ∋ a` and `C ∋ c` be
distinct components of `∂M`, `A` not a 2-sphere, and let `γ` be a path from `a` to `c` along
which the image of `π₁(A, a)` goes exactly onto the image of `π₁(C, c)`. Then `M` is
homeomorphic to `A × [0, 1]`.

Catalogue: qt-thm-w-export-iscompactside-nonempty-homeomorph-prod-of-boundary-groups
Convention: a compact side is read as a compact region `{0 ≤ h}`; spheres and balls are topological, the spheres bicollared; peripheral rigidity of the side and `π₂(M) = 0` are not assumed, as both follow from the other hypotheses (Waldhausen, sphere theorem), so the statement is more general. -/
theorem nonempty_homeomorph_prod_of_boundary_groups {P : Type*} [TopologicalSpace P]
    (h : C(P, ℝ)) (hh : IsCompact {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ Set.univ)
    (hb : Manifold3.IsIrreducible {x | 0 < h x})
    {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hor : Nonempty (TopManifold.Orientation 3 M))
    (e : M ≃ₜ {x // 0 ≤ h x}) (he : ∀ x : M, h (e x) = 0 ↔ x ∈ TopManifold.boundary 3 M)
    (hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 M))
    {a c : TopManifold.boundary 3 M}
    (hns : IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hac : c ∉ connectedComponent a) (γ : Path (a : M) c)
    (hγ : (FundamentalGroup.map (⟨fun z => (z.1 : M), by fun_prop⟩ : C(connectedComponent a, M))
        ⟨a, mem_connectedComponent⟩).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
      (FundamentalGroup.map (⟨fun z => (z.1 : M), by fun_prop⟩ : C(connectedComponent c, M))
        ⟨c, mem_connectedComponent⟩).range) :
    Nonempty (M ≃ₜ connectedComponent a × I) :=
  sorry

end Export
