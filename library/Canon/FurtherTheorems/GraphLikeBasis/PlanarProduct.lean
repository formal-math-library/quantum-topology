/-
Handlebodies as products of a disc with holes and an interval, round a banded graph.
-/
import Canon.WRT.BandedPoints
import Canon.WRT.LollipopTree

/-!
# Handlebodies round planar graphs

A surface with coloured banded points bounds a handlebody, the product of a disc with `g` holes and
an interval.  The disc with holes is a regular neighbourhood of a banded graph with univalent and
trivalent vertices, and the graph ends in the coloured points, which lie at level zero.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsUniTrivalentGraph g G`: a planar graph with univalent and trivalent
  vertices which has the homotopy type of the handlebody of genus `g`.
* `FurtherTheorems.GraphLikeBasis.IsPlanarProduct g G o point P H κ`: the map `κ` presents the
  handlebody `H` as the product over a regular neighbourhood of the graph `G`, which ends in the
  banded points `P`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}

/-- The planar banded graph `G` is a **uni-trivalent graph with the homotopy type of the handlebody
of genus `g`**: each of its vertices is trivalent or univalent, and its surface is an open disc with
`g` holes which retracts by deformation onto it.  For `g = 0` the graph is a tree.

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the univalent vertices stand for the coloured points; the graph is the banded one in the surface, hence planar; without univalent vertices it is a single vertex for `g = 0` and a single loop for `g = 1`, whose one vertex is bivalent. -/
def IsUniTrivalentGraph (g : ℕ) (G : Skein.StripGraph F nV nE) : Prop :=
  Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧
    Topology.IsDeformationRetract G.support ∧
      (g ≤ 1 ∧ nV = 1 ∧ nE = g ∨ ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1)

variable [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface}

/-- The map `κ` presents the handlebody `H` with boundary `S` as the **product of a disc with `g`
holes and an interval**, where the disc with holes is a regular neighbourhood of the banded graph
`G` and the coloured points lie at level zero.  It embeds `H` in the thickened surface `F × ℝ`,
where `F` is the disc with holes and an open collar; the banded points `P` are the ends of `G` at
its univalent vertices, and the point at the vertex `v` has the colour `point v`.

See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the product has its edges rounded, `{(x, t) | t² ≤ ρ x}` over the disc with holes `ρ ≥ 0`, and level zero stands for the source's one-half; the graph meets the boundary nicely: its bands follow the collar, and the points, which are directed, all run the same way along the rim. -/
structure IsPlanarProduct (g : ℕ) (G : Skein.StripGraph F nV nE) (o : Manifold.Orientation (𝓡 2) F)
    (point : Fin nV → ℕ) (P : BandedPoints S) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) : Prop where
  /-- The whole boundary of `H` is `S`. -/
  isEmpty : IsEmpty E.surface.carrier
  /-- The surface `F` is an open disc with `g` holes and retracts by deformation onto `G`, which has
  univalent and trivalent vertices. -/
  graph : IsUniTrivalentGraph g G
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ
  /-- The map is injective. -/
  injective : Function.Injective κ
  /-- The map is an immersion and preserves the orientations. -/
  preserves : H.toBordismB.orientation.Preserves (Skein.thickenedOrientation o) κ
  /-- The image is the product of the surface `ρ ≥ 0` and an interval with its edges rounded.  This
  surface is a disc with `g` holes and a regular neighbourhood of the graph: it retracts by
  deformation onto the graph, and `F` is the surface with an open collar. -/
  range_eq : ∃ ρ : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧ range κ = {q | q.2 ^ 2 ≤ ρ q.1} ∧
    Nonempty ({x | 0 ≤ ρ x} ≃ₜ Manifold3.discWithHoles g) ∧
    Topology.IsDeformationRetract ((↑) ⁻¹' G.pointSurface : Set {x | 0 ≤ ρ x}) ∧
    (∀ c, IsCompact {x | c ≤ ρ x}) ∧ ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0
  /-- The graph lies in the handlebody and meets the boundary in the banded points only. -/
  inside : ∀ x ∈ G.pointSurface, ∃ y, κ y = (x, 0) ∧
    (y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier → ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1,
      H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t) = y)
  /-- A banded point is an end of the graph at a univalent vertex of its colour. -/
  ends : ∀ i, ∃ h ∈ G.pointEnds, point (G.ends h.1 h.2) = P.colour i ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
        (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0)
  /-- Every end of the graph is a banded point. -/
  points : ∀ h ∈ G.pointEnds, ∃ i,
    κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0)
  /-- Next to the banded points the collar runs at level zero. -/
  level : ∃ δ > 0, ∀ i, ∀ r ∈ Ico (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    (κ (H.toBordismB.outCollar (Manifold.halfLineMk r, P.interval i t))).2 = 0
  /-- The banded points are directed alike: a flat band joins any two of them. -/
  directed : ∀ i j, i ≠ j → ∃ L, κ '' L ⊆ univ ×ˢ {0} ∧
    Skein.IsDirectedRelLink (𝓡∂ (2 + 1)) univ ![fun t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, P.interval i t), fun t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, P.interval j t)] L

end FurtherTheorems.GraphLikeBasis
