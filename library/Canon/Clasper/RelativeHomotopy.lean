/-
Isotopy and homotopy of claspers with respect to a link, after Habiro, Claspers and finite type
invariants of links, §4.
-/
import Canon.Clasper.Boxed

/-!
# Isotopy and homotopy of claspers with respect to a link

Two claspers for a link `γ` are isotopic with respect to `γ` if an isotopy of the ambient manifold
that keeps `γ` invariant carries the first onto the second.  They are homotopic with respect to
`γ` if the first can be moved onto the second through maps of the surface, not necessarily
injective, during which every disk-leaf keeps crossing `γ` transversely in one interior point and
the crossing points of two disk-leaves of one component stay apart.  In a homotopy the edges, the
leaves, the nodes and the boxes may pass through `γ` and through each other.

## Main definitions

* `Clasper.CrossesTransverselyAt S γ p`: the set `S` crosses the set `γ` transversely at `p`, in
  the sense that some smooth coordinates around `p` make `S` the plane of height `0` and `γ` the
  vertical axis.
* `ComplementaryLemmas.Clasper.CrossesOnceAt f S γ x`: the map `f` of the surface `S` crosses `γ`
  transversely at the point `x` of `S`, and `x` is the only point of `S` that `f` maps into `γ`.
* `Clasper.BoxedClasper.diskLeafInterior`: the interior of a disk-leaf as a surface.
* `Clasper.BoxedClasper.IsCarriedOnto G G' f`: the map `f` carries the decomposition of `G` onto
  that of `G'`.
* `Clasper.BoxedClasper.IsHomotopyRel G G' f`: the maps `f t` form a homotopy from `G` to `G'`
  with respect to `γ`.
* `Clasper.BoxedClasper.IsDeformationRel isotopy G G'`: the claspers `G` and `G'` are isotopic
  (for `isotopy = true`), respectively homotopic (for `isotopy = false`), with respect to `γ`.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The set `S` crosses the set `γ` transversely at the point `p`: there are smooth coordinates
around `p`, a smooth injective map `κ` of the open unit ball of `ℝ × ℂ` (the points of height
less than `1` in absolute value over the open unit disc) into the manifold with invertible
differential at every point and with `κ 0 = p`, in which `S` is the plane of height `0` and `γ`
is the vertical axis. -/
def CrossesTransverselyAt (S γ : Set M) (p : M) : Prop :=
  ∃ κ : ℝ × ℂ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ κ (Metric.ball 0 1) ∧
    Set.InjOn κ (Metric.ball 0 1) ∧
    (∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I κ q)) ∧
    κ 0 = p ∧ ∀ q ∈ Metric.ball (0 : ℝ × ℂ) 1, (κ q ∈ S ↔ q.1 = 0) ∧ (κ q ∈ γ ↔ q.2 = 0)

/-- The map `f` of the surface `S` into the manifold crosses the set `γ` transversely in exactly
one point of the surface, the point `x`: it is the only point of `S` that `f` maps into `γ`, and
near `x` the map `f` is a diffeomorphism, undone by a smooth map, from `S` onto a surface that
crosses `γ` transversely at `f x`.  So `f` does not fold the surface over `γ`, and the side from
which `γ` crosses it cannot change in a family of such maps. -/
def _root_.ComplementaryLemmas.Clasper.CrossesOnceAt (f : M → M) (S γ : Set M) (x : M) : Prop :=
  (∀ y ∈ S, f y ∈ γ ↔ y = x) ∧
    ∃ U ∈ nhds x, CrossesTransverselyAt (I := I) (f '' (S ∩ U)) γ (f x) ∧
      ∃ g : M → M, ContMDiffOn I I ∞ g (f '' (S ∩ U)) ∧ ∀ y ∈ S ∩ U, g (f y) = y

namespace BoxedClasper

variable {o : Manifold.Orientation I M} {γ : Set M}

/-- The interior of the disk-leaf number `d` of a clasper, as a surface with boundary: the
points of the disk-leaf around which it is homeomorphic to an open subset of the plane. -/
def diskLeafInterior (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) : Set M :=
  {x | ∃ hx : x ∈ G.diskLeaf d, ∃ e : OpenPartialHomeomorph (G.diskLeaf d) ℂ,
    (⟨x, hx⟩ : G.diskLeaf d) ∈ e.source}

/-- The map `f` carries the clasper `G` onto the clasper `G'`, respecting the decompositions:
the images under `f` of the leaves of `G` are the leaves of `G'`, and likewise for the
disk-leaves, for the nodes, for the edges, and for the boxes together with their output ends. -/
def IsCarriedOnto (G G' : BoxedClasper o γ) (f : M → M) : Prop :=
  Set.image f '' Set.range G.leaf = Set.range G'.leaf ∧
  Set.image f '' Set.range G.diskLeaf = Set.range G'.diskLeaf ∧
  Set.image f '' (G.node '' G.boxesᶜ) = G'.node '' G'.boxesᶜ ∧
  Set.image f '' Set.range G.edge = Set.range G'.edge ∧
  Prod.map (Set.image f) (Set.image f) '' Set.range (fun v : G.boxes => (G.node v, G.outputEnd v)) =
    Set.range fun v : G'.boxes => (G'.node v, G'.outputEnd v)

/-- The claspers `G` and `G'` for `γ` are isotopic with respect to `γ`: an isotopy of the
manifold that keeps the set `γ` invariant carries `G` onto `G'`.  In full: there are
diffeomorphisms `ψ t` of `M`, depending smoothly on the real parameter `t` jointly with the point
of `M`, such that `ψ 0` is the identity, every `ψ t` maps `γ` onto itself, and `ψ 1` carries `G`
onto `G'`, respecting the decompositions. -/
def IsIsotopicRel (G G' : BoxedClasper o γ) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl I M ∞ ∧ (∀ t, ψ t '' γ = γ) ∧ G.IsCarriedOnto G' (ψ 1)

/-- The maps `f t`, for `t` in `[0, 1]`, form a homotopy from the clasper `G` to the clasper `G'`
with respect to `γ`: they are maps of the surface of `G` into `M`, smooth in `t` and the point
jointly, such that

* `f 0` is the identity of `G`;
* `f 1` maps `G` onto `G'`, respecting the decompositions, by a diffeomorphism of the surfaces:
  some map that is smooth on the surface of `G'` undoes `f 1`;
* for every `t` and every disk-leaf `D` of `G`, exactly one point of `D` is mapped into `γ` by
  `f t`, it is a point of the interior of `D`, and the map `f t` of `D` crosses `γ` transversely
  there;
* for every `t` and every two different disk-leaves `D`, `D'` of `G` that lie in one connected
  component of the surface of `G`, the points in which `f t '' D` and `f t '' D'` meet `γ` are
  different. -/
def IsHomotopyRel (G G' : BoxedClasper o γ) (f : ℝ → M → M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => f p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ G.carrier) ∧
    (∀ x ∈ G.carrier, f 0 x = x) ∧
    (G.IsCarriedOnto G' (f 1) ∧
      ∃ g : M → M, ContMDiffOn I I ∞ g G'.carrier ∧ ∀ x ∈ G.carrier, g (f 1 x) = x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ d, ∃ x ∈ G.diskLeafInterior d,
      ComplementaryLemmas.Clasper.CrossesOnceAt (I := I) (f t) (G.diskLeaf d) γ x) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ d d', d ≠ d' →
      (∃ x, G.diskLeaf d ∪ G.diskLeaf d' ⊆ connectedComponentIn G.carrier x) →
        Disjoint (f t '' G.diskLeaf d ∩ γ) (f t '' G.diskLeaf d' ∩ γ)

/-- The claspers `G` and `G'` for `γ` are homotopic with respect to `γ`: there is a homotopy
`f t : G → M`, for `t` in `[0, 1]`, from `G` to `G'` with respect to `γ`. -/
def IsHomotopicRel (G G' : BoxedClasper o γ) : Prop :=
  ∃ f : ℝ → M → M, G.IsHomotopyRel G' f

/-- Isotopy and homotopy of claspers with respect to a link.  For the flag `isotopy = true`: the
claspers `G` and `G'` for the set `γ` (in the source: a link) are isotopic with respect to `γ`,
that is, an isotopy of the manifold `M` which keeps the set `γ` invariant carries `G` onto `G'`.
For `isotopy = false`: `G` and `G'` are homotopic with respect to `γ`, that is, there is a
homotopy `f t : G → M`, `t ∈ [0, 1]`, such that `f 0` is the identity of `G`; `f 1` maps `G`
onto `G'` and is compatible with the decompositions into constituents; for each `t` the map `f t` of every
disk-leaf `D` of `G` crosses `γ` transversely, in exactly one point of `D`, which lies in the
interior of `D`; and for every `t` the points in which the images of two different disk-leaves of
one component of `G` meet `γ` are different.  So the side from which `γ` crosses a disk-leaf does
not change, and a clasper is not homotopic to its half-twist by folding a disk-leaf over `γ`.

An isotopy is a smooth family of diffeomorphisms of `M` over the real line, the identity at time
`0`, and it is compared at time `1`.  In both cases leaves go onto leaves, disk-leaves onto
disk-leaves, nodes onto nodes, edges onto edges, and boxes onto boxes with their output ends.  The
interior of a disk-leaf is that of a surface with boundary, and a transverse crossing, of the map
`f t` of the disk-leaf with `γ`, looks in smooth coordinates like a plane crossed by a line.

See more: standard; habiro-claspers p.32
Convention: the flag `true` is isotopy, `false` homotopy; isotopies are smooth families of diffeomorphisms from the identity; homotopies are jointly smooth and end in a diffeomorphism of the surfaces; a transverse crossing looks like a plane crossed by a line, and its point is counted on `D`, not on the image.
Convention: an isotopy runs over the real line, is the identity at time `0` and is compared at time `1`; a smooth map undoes `f 1`; edges and output ends of boxes are constituents too: leaves go onto leaves, disk-leaves onto disk-leaves, nodes onto nodes, edges onto edges and boxes onto boxes with their output ends; a disk-leaf's interior is that of a surface with boundary; transversality is that of the map `f t` of the disk-leaf. -/
def IsDeformationRel (isotopy : Bool) (G G' : BoxedClasper o γ) : Prop :=
  if isotopy then G.IsIsotopicRel G' else G.IsHomotopicRel G'

end BoxedClasper

end Clasper
