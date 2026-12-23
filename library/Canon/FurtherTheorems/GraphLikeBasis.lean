/-
The vectors of the graph-like bases of surfaces with coloured banded points.
-/
import Canon.WRT.BandedPoints
import Canon.WRT.LollipopTree

/-!
# Graph-like vectors of surfaces with coloured points

A handlebody is the product of a disc with holes and an interval.  A banded graph in the disc lies
in it at level zero, and its univalent vertices are the coloured points of the boundary surface.
Each small colouring of a lollipop tree gives a vector of this surface: the coloured graph with
circles round the holes above it, each circle coloured by `(1 - A²)⁻¹ (2 + z)`, times a power of
`1 - A²`.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsUnitrivalentGraph G g`: the uni-trivalent graphs in a disc with
  `g` holes.
* `FurtherTheorems.GraphLikeBasis.IsPlanarHandlebody G o point P H κ`: the map `κ` presents the
  handlebody `H` as the product of a neighbourhood of the graph `G` and an interval, the graph
  ending in the banded points `P`.
* `FurtherTheorems.GraphLikeBasis.IsGraphLikeVector G loop o point H κ σ v`: the vector `v` is the
  graph-like vector of the small colouring `σ`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} (G : Skein.StripGraph F nV nE)

/-- The banded graph `G` is a **uni-trivalent graph of genus `g`**: its surface is an open disc with
`g` holes and retracts by deformation onto it, so that it has the homotopy type of a handlebody of
genus `g`, and its vertices are univalent or trivalent unless it has at most one edge.

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: planar graphs, as on p.9; where no graph has only trivalent vertices, a single vertex (`g = 0`) or a single loop (`g = 1`) stands for the graph without coloured points. -/
def IsUnitrivalentGraph (g : ℕ) : Prop :=
  Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) ∧ Topology.IsDeformationRetract G.support ∧
    (nE ≤ 1 ∨ ∀ v, (G.halfEdges v).card = 3 ∨ (G.halfEdges v).card = 1)

variable [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface} {P : BandedPoints S}

/-- The map `κ` presents the handlebody `H` with boundary `S` as the **product of a disc with holes
and an interval, with the coloured points at level zero**.  The disc with holes is a regular
neighbourhood of the banded graph `G`, the banded points `P` are the ends of `G` at its univalent
vertices, and the point at the vertex `v` has the colour `point v`.

See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the product has its edges rounded, `{(x, t) | t² ≤ ρ x}` over the surface `ρ ≥ 0`, of which `F` is an open neighbourhood, and level zero stands for the source's one-half; the graph meets the boundary nicely: its bands follow the collar, and the points, which are directed, all run the same way along the rim. -/
structure IsPlanarHandlebody (o : Manifold.Orientation (𝓡 2) F) (point : Fin nV → ℕ)
    (P : BandedPoints S) (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ
  /-- The map is injective. -/
  injective : Function.Injective κ
  /-- The map is an immersion and preserves the orientations. -/
  preserves : H.toBordismB.orientation.Preserves (Skein.thickenedOrientation o) κ
  /-- The image is the product of the surface `ρ ≥ 0` and an interval with its edges rounded, and
  `F` is this compact surface with an open collar. -/
  range_eq : ∃ ρ : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧ range κ = {q | q.2 ^ 2 ≤ ρ q.1} ∧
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
  /-- The surface `S` is the whole boundary of the handlebody. -/
  isEmpty : IsEmpty E.surface.carrier
  /-- The surface `F` is an open disc with holes. -/
  holes : ∃ g, Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g))
  /-- It is a neighbourhood of the graph onto which it retracts by deformation. -/
  retract : Topology.IsDeformationRetract G.support

variable (loop : Fin g → Fin nE) {p : ℕ} {A : ℂˣ} [IsEmpty E.surface.carrier]

/-- The vector `w` is that of the handlebody `H`, presented by `κ`, with a flat tangle: its bands
are horizontal, and its centre lines are a state with the diagrams `D` of the coloured graph `G` at
level zero and, for each `q` in `s`, a circle round the hole of the loop `loop q.1`, at different
positive levels. -/
def IsFlatVector (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ)
    (colour : Fin nE → ℕ) (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {n : Fin g → ℕ}
    (s : Finset (Σ i, Fin (n i))) (w : PointStateSpace p A P) : Prop :=
  ∃ (C : Set F) (Z : (Σ i, Fin (n i)) → Set F) (l : (Σ i, Fin (n i)) → ℝ)
    (T K : Set H.toBordismB.carrier) (hT : P.IsTangle H.toBordismB.outCollar T),
    G.IsTangleState colour D C ∧
    (∀ q ∈ s, 0 < l q ∧ ∃ D', G.IsTangleState (Pi.single (loop q.1) 1) D' (Z q)) ∧ InjOn l s ∧
    Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) T K ∧
    κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q} ∧ κ '' T ⊆ univ ×ˢ insert 0 (l '' s) ∧
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ = w

/-- The combination `h ^ (-∑ b_i - ⌊(-e + ∑ c_i) / 2⌋) (2 + z₁) ^ b₁ ⋯ (2 + z_g) ^ b_g (G, σ')` of
the vectors `w D s`, one for the diagrams `D` on the edges of `G`, in which the Jones–Wenzl
idempotents of the coloured graph are expanded, and the set `s` of those of the `b_i` circles round
the holes that are kept, each of the others counting `2`. -/
def graphLikeSum {M : Type*} [AddCommGroup M] [Module ℂ M] (A : ℂˣ) (σ : Fin nE → ℕ)
    (w : (∀ e, TemperleyLiebB.Diagram (halfStickColouring G loop σ e)
      (halfStickColouring G loop σ e)) → Finset (Σ i, Fin (loopExponent G loop σ i)) → M) : M :=
  relLollipopFactor G loop A σ • ∑ D, ∑ s,
    ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card *
      ∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) _).repr
        (TemperleyLiebB.jonesWenzl ℂ _ (halfStickColouring G loop σ e)) (D e)) • w D s

/-- The vector `v` of the boundary of the handlebody `H` is the **graph-like vector** of the small
colouring `σ` of the lollipop tree `G`, where `κ` presents `H` as the product of a regular
neighbourhood of `G` and an interval.  With `h = 1 - A²`, `2 e` the colour of the trunk, `a_i` that
of the loop `i`, `2 c_i` that of its stick and `z_i` the circle round its hole,

`v = h ^ (-∑ b_i - ⌊(-e + ∑ c_i) / 2⌋) (2 + z₁) ^ b₁ ⋯ (2 + z_g) ^ b_g (G, σ')`, `b_i = a_i - c_i`,

where `σ'` agrees with `σ` except that the loop `i` has colour `c_i`.  The product puts the circles
above the coloured graph: the vectors of which `v` is a combination are those of flat tangles with
circles at different levels above the graph.  Without coloured points `v` is the vector of the
graph-like element of `WRT.IsGraphLikeElement`.

See more: gilmer-masbaum-integral-lattices-tqft p.9
See more: gilmer-masbaum-integral-lattices-tqft p.6
Convention: `σ` stands for the source's `(a, b, c)`: its stick `2 a_i` is `2 c_i` here; `e = 0` without points or loops; `ζ_p = A²`; meant for lollipop trees, their small colourings and `A² ≠ 1`; for `g = 0`, where no lollipop tree has coloured points, `G` is a uni-trivalent tree. -/
structure IsGraphLikeVector (o : Manifold.Orientation (𝓡 2) F) (point : Fin nV → ℕ)
    (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) (σ : Fin nE → ℕ)
    (v : PointStateSpace p A P) : Prop where
  /-- The graph is a lollipop tree. -/
  tree : IsLollipopTree G loop ∨ g = 0 ∧ IsUnitrivalentGraph G g
  /-- The handlebody is the product of a regular neighbourhood of the graph and an interval. -/
  handlebody : IsPlanarHandlebody G o point P H κ
  /-- The colouring is small and extends that of the points. -/
  small : σ ∈ lollipopColourings G loop p point
  /-- The vector is the combination of the vectors of the graph with circles above it. -/
  eq_sum : ∃ w, (∀ D s, IsFlatVector G loop H κ (halfStickColouring G loop σ) D s (w D s)) ∧
    v = graphLikeSum G loop A σ w

end FurtherTheorems.GraphLikeBasis
