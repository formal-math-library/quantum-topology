/-
Ideal triangulations whose triangles have three different edges.
-/
import Canon.FareySet.SignedAdjacency

/-!
# Triangles with three different edges

Douglas, 2.1, excludes self-folded triangles and takes from this that every triangle has three
different edges.  In the library a triangulation without self-folded triangle is one in which no
corner lies between an edge and itself (`FareySet.IdealTriangulation.IsNondegenerate`).  Here the
two are shown to be the same.

## Main statement

* `Checks.ThreeEdges.isNondegenerate_iff`
-/

namespace Checks.ThreeEdges

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- An ideal triangulation has no self-folded triangle exactly when the three sides of each triangle
are lifts of three different edges. -/
theorem isNondegenerate_iff (T : FareySet.IdealTriangulation G p cusp ι) :
    T.IsNondegenerate ↔ ∀ v x y : C, sbtw v x y →
      T.IsEdge s(v, x) → T.IsEdge s(x, y) → T.IsEdge s(y, v) →
        T.label s(v, x) ≠ T.label s(x, y) ∧ T.label s(x, y) ≠ T.label s(y, v) ∧
          T.label s(y, v) ≠ T.label s(v, x) := by
  have corner : T.IsNondegenerate → ∀ v x y : C, sbtw v x y → T.IsEdge s(v, x) →
      T.IsEdge s(x, y) → T.label s(v, x) ≠ T.label s(v, y) := fun h v x y hs hvx hxy he => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hvx
    exact h i ⟨(v, x, y), hs, hi, he ▸ hi, hxy⟩
  refine ⟨fun h v x y hs hvx hxy hyv => ⟨?_, ?_, ?_⟩, fun h i ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩ => ?_⟩
  · have := corner h x y v hs.cyclic_left hxy hyv
    rw [Sym2.eq_swap (a := x) (b := v)] at this
    exact this.symm
  · have := corner h y v x hs.cyclic_left.cyclic_left hyv hvx
    rw [Sym2.eq_swap (a := y) (b := x)] at this
    exact this.symm
  · have := corner h v x y hs hvx hxy
    rw [Sym2.eq_swap (a := v) (b := y)] at this
    exact this.symm
  · rw [Sym2.eq_swap] at h2
    exact (h v x y hs (Option.isSome_iff_exists.2 ⟨i, h1⟩) h3
      (Option.isSome_iff_exists.2 ⟨i, h2⟩)).2.2 (h2.trans h1.symm)

end Checks.ThreeEdges
