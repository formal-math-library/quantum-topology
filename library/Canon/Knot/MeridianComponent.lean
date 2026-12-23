import Canon.Knot.Tube

/-!
# A component of a link that is a meridian of another

A meridian of a knot bounds a small disc across the knot. A component of a link is a meridian of
another component when, after an isotopy of the whole link, it is the boundary of such a disc and
the solid torus of that disc holds no other component.

## Main definitions

* `Knot.Link.IsMeridianComponent L i j`: the component `i` of `L` is a meridian of the
  component `j`.
-/

open scoped Manifold

noncomputable section

namespace Knot.Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The component `i` of the link `L` is a **meridian** of the component `j`: the link is
isotopic, with the names and directions of the components kept, to a link `L₀` whose component
`i` is the boundary circle of a disc fibre of a tubular neighbourhood of its component `j`, this
neighbourhood missing every third component. So it bounds a small disc that the component `j`
crosses once and no other component meets.

See more: cdm-vassiliev-book p.264
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.363.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §8.10, Definition p.389–390, Lemma 8.49
Convention: either direction of the meridian is allowed, so the linking number with the component is `1` or `-1`; the whole link is moved by isotopy, the meridian of a knot being defined up to isotopy; the ambient space is any 3-manifold. -/
def IsMeridianComponent (L : Link (𝓡 3) M n) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ (L₀ : Link (𝓡 3) M n) (T : Tube (L₀.component j)),
    L.IsotopicB L₀ ∧ (∀ t, L₀ i t = T.meridian 0 0 t) ∧
      ∀ k, k ≠ i → k ≠ j → Disjoint T.closedTube (Set.range (L₀ k))

end Knot.Link
