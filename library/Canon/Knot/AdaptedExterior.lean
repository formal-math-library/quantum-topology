/-
Exteriors of links adapted to surfaces that they bound.
-/
import Canon.Knot.Sphere
import Mathlib.Analysis.Complex.Circle

/-!
# Exteriors adapted to a spanning surface

When a surface `F` of the 3-sphere has the link `L` for boundary, the part of `F` outside a
regular neighbourhood of `L` is a properly embedded surface of the exterior, provided the
neighbourhood is thin enough to meet `F` in a collar of its boundary.

## Main definition

* `Knot.Link.IsExteriorAdaptedTo L F E`: `E` is such an exterior of `L`.
-/

open scoped Manifold
open Metric

namespace Knot.Link

/-- The subset `E` of the 3-sphere is an **exterior of the link `L` adapted to `F`**: there are
disjoint tubular neighbourhoods `N(L_i)` of the components adapted to `F`, with `E = S³ ∖ int N(L)`;
`F` need not be a surface.  Adapted means that `N(L_i)` meets `F` as a closed tubular
neighbourhood meets a spanning surface: in one sheet along `L_i`, that is, with
`ν i : S¹ × ℂ → S³` the neighbourhood, in one radius of the closed unit disc at each point of the
core. So each meridian of the boundary tori meets `F` in exactly one point, and `F ∩ E` is the
part of `F` cut off at those tori, which it meets in one curve parallel to each core.  This is
what lets one pass between a surface of the sphere bounded by the link and the surface properly
embedded in the exterior.

See more: fkp-guts-surfaces-colored p.7
See more: kindred-geometric-flyping p.4
See more: cimasoni-studying-multivariable-alexander p.4
Convention: what is defined is the exterior `E`; `F`, in the sources a spanning surface of `L`, is an argument and this hypothesis is dropped: `F` is any subset, only its trace on the closed neighbourhoods prescribed. A spanning surface gives the sources' exterior back. Neighbourhoods are topological: open embeddings of `S¹ × ℂ` with core the component, the closed unit disc bundle being `N(L_i)`; `F` stands for the closure of the surface, unoriented, with `m_i = ±1`. -/
def IsExteriorAdaptedTo {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ ν : Fin n → Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ i, Topology.IsOpenEmbedding (ν i)) ∧
    (∀ i, ν i '' {p | p.2 = 0} = Set.range (L i)) ∧
    Pairwise (fun i j => Disjoint (Set.range (ν i)) (Set.range (ν j))) ∧
    (∀ i, ∃ σ : C(Circle, Circle), ∀ (z : Circle) (w : ℂ), ‖w‖ ≤ 1 →
      (ν i (z, w) ∈ F ↔ w = (‖w‖ : ℂ) * (σ z : ℂ))) ∧
    E = (⋃ i, ν i '' {p | ‖p.2‖ < 1})ᶜ

end Knot.Link
