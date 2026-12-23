import Canon.GukovManolescu.Plumbing
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.SurgeryMap
import Canon.WRT.LinkTrace

/-!
# Plumbed knots

The surgery link of a plumbing tree has an unknot for every vertex and clasps the unknots of two
neighbouring vertices once.  A fibre over a vertex is a meridian of its unknot, so it is one more
component of such a link, and the knot of a plumbed knot is its image in the surgered 3-sphere.

## Main definitions

* `Plumbing.IsPlumbingLink Γ T`: the link framed by `T` is the plumbing link of the tree `Γ`.
* `Plumbing.Graph.IsPlumbingPresentation`: a surgery presentation of a plumbed manifold.
* `Plumbing.IsPlumbedKnot Γ v₀ K`: `K` is the knot of the distinguished vertex `v₀` of `Γ` in
  the plumbed manifold of the other vertices, which is the 3-sphere.
-/

open scoped Manifold ContDiff

namespace Plumbing

/-- The link `L` in the 3-sphere is a chain of unknots along the tree `G`: after an isotopy and
in some order of the vertices, the first component is an unknot and each later one is a meridian
circle of an earlier component that is joined to it by an edge, in a tube around that component
which is part of a tube around all the earlier ones. -/
def IsChainedLink {n : ℕ} (G : SimpleGraph (Fin n))
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  G.IsTree ∧ ∃ (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)),
    L.IsotopicB L' ∧
      ∀ i : Fin n,
        (i.val = 0 → (L'.component (σ i)).IsotopicB Knot.unknot.toSphere) ∧
        (i.val ≠ 0 → ∃ (T : Knot.Tube
            (L'.sublink ((Fin.castLEEmb i.isLt.le).trans σ.toEmbedding))) (j : Fin i.val),
          G.Adj (σ (Fin.castLE i.isLt.le j)) (σ i) ∧
            (L'.component (σ i)).carrier = (T.meridian j).carrier)

/-- The parallels of the components in the tube `T` have the weights of `Γ` as linking numbers. -/
def Graph.HasFramings {s : ℕ} (Γ : Graph s)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} (T : Knot.Tube L) :
    Prop :=
  ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = Γ.weight i

/-- The link `L` with the framings given by the tube `T` is the **plumbing link** `L(Γ)` of the
weighted tree `Γ`: one unknot for each vertex, chained along the edges, the component of a vertex
framed by its weight.  It is unique: any two plumbing links of `Γ` are isotopic, up to the
orientations of their components, in whatever order and in whatever tubes the meridians were added
(`Checks.Plumbing.isPlumbingLink_iff`).  Every weighted tree has one
(`FurtherNotions.PlumbingWRT.exists_isPlumbingPresentation`).

See more: gukov-manolescu-two-variable-series p.15
Convention: the chain of the source's figure is described by adding one meridian at a time, as the graph is a tree the earlier neighbour is unique; a framing is given by a tube, through the linking number of the parallel; the orientations of the components are free. -/
def IsPlumbingLink {s : ℕ} (Γ : Graph s)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} (T : Knot.Tube L) :
    Prop :=
  IsChainedLink Γ.graph L ∧ Γ.HasFramings T

/-- The map `φ` exhibits `(M, o)` as the surgery along the parallels of the tube `T`, and the link
is oriented so that its linking matrix, with the weights as framings, is that of `Γ`. -/
def Graph.IsSurgeryOf {s : ℕ} (Γ : Graph s)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} (T : Knot.Tube L)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  L.linkingMatrix Γ.weight = Γ.linkingMatrix ∧
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ

/-- The tube `T` of a link and the map `φ` **present the oriented manifold `(M, o)` as the
plumbed manifold of the tree `Γ`**: the link is the chained link of unknots of `Γ`, the linking
number of the parallel of `T` at each vertex with the component of that vertex is the weight of
the vertex (`Graph.HasFramings`; with the chain condition this is `IsPlumbingLink Γ T`), the link
is oriented so that its linking matrix, with the weights as framings, is that of `Γ`, and `φ`
exhibits `M` as the surgery along these parallels. The manifolds with such a presentation are the
boundaries of the 4-ball with 2-handles attached along this link with these framings:
`Plumbing.Graph.exists_isPlumbingPresentation_iff_boundary`. Every tree has a plumbed manifold
(`FurtherNotions.PlumbingWRT.exists_isPlumbingPresentation`), and it is unique up to diffeomorphism
(`Plumbing.Graph.IsPlumbingPresentation.exists_diffeomorph`).

See more: gukov-manolescu-two-variable-series p.15
Convention: `S³` is the unit sphere of `ℝ⁴` with its boundary orientation; the boundary of the plumbing is taken as this surgery, as the source says. -/
def Graph.IsPlumbingPresentation {s : ℕ} (Γ : Graph s)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} (T : Knot.Tube L)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  (IsChainedLink Γ.graph L ∧ Γ.HasFramings T) ∧ Γ.IsSurgeryOf T o φ

/-- The graph `Γ` without the vertex `v₀` and the edges at it; the other vertices keep their order
and their weights. -/
def Graph.deleteVertex {s : ℕ} (Γ : Graph (s + 1)) (v₀ : Fin (s + 1)) : Graph s where
  graph := Γ.graph.comap v₀.succAbove
  weight := Γ.weight ∘ v₀.succAbove

/-- The tube `T` of the plumbing link of `Γ` and the map `φ` **present the knot of the vertex
`v₀`** in the oriented manifold `(M, o)`: every component, that of `v₀` too, is framed by its
weight, and `φ` is the surgery along the components of the other vertices.  The knot is the image
under `φ` of the component of `v₀`; the images of the meridian and of the parallel of `T` at `v₀`
are its meridian and its graph framing. -/
def Graph.IsKnotPresentation {s : ℕ} (Γ : Graph (s + 1)) (v₀ : Fin (s + 1))
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)}
    (T : Knot.Tube L) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  IsPlumbingLink Γ T ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
    (Γ.deleteVertex v₀).IsSurgeryOf (T.sublink (Fin.succAboveEmb v₀)) o φ

/-- The knot `K` of the 3-sphere is the **plumbed knot** of the tree `Γ` with distinguished
vertex `v₀`: for the framed plumbing link of `Γ`, the surgery along the components of the other
vertices gives the 3-sphere with its orientation, and takes the component of `v₀` onto `K`.  For
a leaf `v₀` joined to `v` this is the circle fibre over `v` in the plumbing of the other vertices
(`Plumbing.isPlumbedKnot_iff_exists_meridian`). The knot is unique up to isotopy, and isotopic to
its reverse (`Plumbing.IsPlumbedKnot.iff_isotopicB_oriented`,
`Plumbing.IsPlumbedKnot.isotopicB_reverse`).

See more: gukov-manolescu-two-variable-series p.27; gukov-manolescu-two-variable-series p.15
See more: gukov-manolescu-two-variable-series p.29
Convention: this is the case `Ŷ = S³` of the source's construction, its knots in `S³` that can be obtained from plumbings; `Graph.IsKnotPresentation` is the knot in any plumbed manifold of the other vertices, with the graph framing as image of the parallel of the tube; `K` enters through its image, so either orientation is allowed, and the weight of `v₀` does not change `K`. -/
def IsPlumbedKnot {s : ℕ} (Γ : Graph (s + 1)) (v₀ : Fin (s + 1))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1))
    (T : Knot.Tube L)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    Γ.IsKnotPresentation v₀ T (Manifold.sphereOrientation 3) φ ∧
      K.carrier = φ '' (L.component v₀).carrier

end Plumbing
