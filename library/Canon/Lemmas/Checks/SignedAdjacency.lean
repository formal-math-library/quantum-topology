/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SurfaceMatrix
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.MarkedSurface.TaggedArc.Realisation

/-!
# The signed adjacency matrix as a sum over triangles

Fomin, Shapiro and Thurston (Definition 4.1) add up one matrix for every triangle that is not
self-folded.  The signed adjacency matrices of the library, that of a triangulated surface with
marked points, that of arcs on a marked surface and that of an ideal triangulation on a Farey set,
are this sum.

## Main definitions and results

* `Checks.triangleMatrix side e e'`: the entry of the matrix of one triangle, formula (4.1).
* `Checks.markedSignedAdjacency_eq_sum`: the matrix of a triangulated surface with marked points.
* `Checks.matrix_eq_sum`: the matrix of arcs on a marked surface.
* `Checks.signedAdjacency_eq_sum`: the matrix of an ideal triangulation on a Farey set.
* `Checks.isFoldedEdge_iff_isFolded`: the inner edges of self-folded triangles agree.
-/

open Surface
open scoped Manifold

namespace Checks

variable {F E : Type*} [DecidableEq E]

/-- The entry at the edges `e`, `e'` of the matrix of a triangle with the sides `side 0`, `side 1`,
`side 2` counterclockwise: `1` if `e'` follows `e` in the clockwise order, `-1` if it does so in the
counterclockwise order, and `0` if they are not two sides of the triangle. -/
def triangleMatrix (side : Fin 3 → E) (e e' : E) : ℤ :=
  if ∃ k, side (k + 1) = e ∧ side k = e' then 1
  else if ∃ k, side k = e ∧ side (k + 1) = e' then -1 else 0

/-- The signed count of the corners of one triangle vanishes if two of its sides agree. -/
theorem sum_corners_eq (side : Fin 3 → E) (e e' : E) :
    ∑ k : Fin 3, ((if side k = e ∧ side (k + 1) = e' then (1 : ℤ) else 0) -
      (if side k = e' ∧ side (k + 1) = e then 1 else 0)) =
      if Function.Injective side then -triangleMatrix side e e' else 0 := by
  have hinj : Function.Injective side ↔ side 0 ≠ side 1 ∧ side 1 ≠ side 2 ∧ side 2 ≠ side 0 :=
    ⟨fun h => ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩, fun h =>
      injective_of_forall_ne_add_one fun k => by
        fin_cases k
        exacts [h.1, h.2.1, h.2.2]⟩
  have hex : ∀ P : Fin 3 → Prop, (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
    ⟨fun ⟨k, hk⟩ => by
      fin_cases k
      exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)], by
      rintro (h | h | h) <;> exact ⟨_, h⟩⟩
  have h1 : (0 : Fin 3) + 1 = 1 := rfl
  have h2 : (1 : Fin 3) + 1 = 2 := rfl
  have h3 : (2 : Fin 3) + 1 = 0 := rfl
  simp only [triangleMatrix, Fin.sum_univ_three, hinj, hex, h1, h2, h3]
  generalize side 0 = a
  generalize side 1 = b
  generalize side 2 = c
  grind

variable [Fintype F]

/-- **Formula (4.1).**  The signed count of corners, read at the edges that stand for `i` and `j`,
is the sum of the matrices of the triangles that are not self-folded. -/
theorem signedCount_eq_sum {side : F → Fin 3 → E} {i j e e' : E}
    (hi : enclosingEdges side i = {e}) (hj : enclosingEdges side j = {e'}) :
    signedCount side i j = ∑ f with Function.Injective (side f), triangleMatrix (side f) e e' := by
  rw [signedCount, Matrix.of_apply, hi, hj, Finset.sum_singleton, Finset.sum_singleton,
    Surface.skewAdjacency, Matrix.of_apply, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_corners_eq]
  split_ifs <;> simp

/-- **The matrix of a triangulated surface with marked points.**  For an arc `i` let `π i` be the
third side of the self-folded triangle folded along `i`, if there is one, and `i` if not.  The
matrix of a triangle has the entry `1` at the arcs `i`, `j` if `π i` and `π j` are two of its sides
and `π j` follows `π i` clockwise, `-1` if it does so counterclockwise, and `0` otherwise.  The
signed adjacency matrix of the triangulation is the sum of these matrices over the triangles that
are not self-folded; the sides `0`, `1`, `2` of a triangle are listed counterclockwise. -/
theorem markedSignedAdjacency_eq_sum {S : Type*} [TopologicalSpace S] {P : Set S}
    (T : PuncturedIdealTriangulation S P F E) (π : T.Arc → E)
    (hfold : ∀ (i : T.Arc) f k, T.side f k = i.1 → T.side f (k + 1) = i.1 → π i = T.side f (k + 2))
    (hself : ∀ i : T.Arc, (∀ f k, T.side f k = i.1 → T.side f (k + 1) ≠ i.1) → π i = i.1)
    (i j : T.Arc) :
    T.signedAdjacency i j = ∑ f with Function.Injective (T.side f),
      if ∃ k, T.side f (k + 1) = π i ∧ T.side f k = π j then 1
      else if ∃ k, T.side f k = π i ∧ T.side f (k + 1) = π j then -1 else 0 := by
  have key : ∀ i : T.Arc, enclosingEdges T.toIdealTriangulation.side i.1 = {π i} := fun i => by
    rw [PuncturedIdealTriangulation.toIdealTriangulation_side]
    by_cases h : ∃ f k, T.side f k = i.1 ∧ T.side f (k + 1) = i.1
    · obtain ⟨f, k, h1, h2⟩ := h
      have := T.toIdealTriangulation.enclosingEdges_of_side_eq (f := f) (k := k) (h1.trans h2.symm)
      rw [PuncturedIdealTriangulation.toIdealTriangulation_side, h1] at this
      rw [this, hfold i f k h1 h2]
    · push Not at h
      rw [hself i h]
      exact enclosingEdges_eq_singleton h
  exact (T.toIdealTriangulation.signedAdjacency_eq_signedCount _ _).trans
    (signedCount_eq_sum (key i) (key j))

/-- **The matrix of arcs on a marked surface.**  If the edges `e`, `e'` stand for the arcs `i`, `j`,
the entry at `i`, `j` is the sum of the matrices of the triangles that are not self-folded. -/
theorem matrix_eq_sum {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [DecidableEq ι] {T : ι → MarkedSurface.Arc (𝓡∂ 2) M} (R : MarkedSurface.Realisation o T)
    {i j : ι} {e e' : ι ⊕ Fin R.segmentCount}
    (hi : enclosingEdges R.triangulation.side (Sum.inl i) = {e})
    (hj : enclosingEdges R.triangulation.side (Sum.inl j) = {e'}) :
    R.matrix i j = ∑ f with Function.Injective (R.triangulation.side f),
      triangleMatrix (R.triangulation.side f) e e' :=
  (R.triangulation.signedAdjacency_eq_signedCount _ _).trans (signedCount_eq_sum hi hj)

open FareySet.IdealTriangulation in
/-- **The matrix of an ideal triangulation on a Farey set.**  The entry at the edges `i`, `j` is the
sum of the matrices of the triangles of the surface that are not self-folded, at the edges that
stand for `i` and `j`. -/
theorem signedAdjacency_eq_sum {S : Type*} [TopologicalSpace S] {G C : Type*} [Group G]
    [CircularOrder C] [MulAction G C] {U : Type*} [TopologicalSpace U] [MulAction G U]
    [SimplyConnectedSpace U] {p : U → S} {cusp : C → Filter U}
    (T : FareySet.IdealTriangulation G p cusp E) {side : F → Fin 3 → E}
    (h : LiesOver G T.label side) (i j : E) :
    T.signedAdjacency i j = ∑ f with Function.Injective (side f),
      triangleMatrix (side f) (T.enclosingEdge i) (T.enclosingEdge j) := by
  have key : ∀ i, enclosingEdges side i = {T.enclosingEdge i} := fun i => by
    by_cases hi : T.IsFoldedEdge i
    · obtain ⟨⟨v, x, y⟩, hp⟩ := hi
      obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp hp).2.2.2
      rw [T.enclosingEdge_eq hp hl, h.enclosingEdges_eq_of_mem_cornerSet_self hp hl]
    · rw [T.enclosingEdge_of_not_isFoldedEdge hi, h.enclosingEdges_eq]
      simpa [isFoldedEdge_iff] using hi
  rw [T.signedAdjacency_eq_signedCount h, signedCount_eq_sum (key i) (key j)]

open FareySet.IdealTriangulation in
/-- **Self-folded triangles.**  An ideal triangulation on a Farey set that lies over a triangulation
of a marked surface by arcs has the same inner edges of self-folded triangles. -/
theorem isFoldedEdge_iff_isFolded {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [DecidableEq ι]
    {A : ι → MarkedSurface.Arc (𝓡∂ 2) M} (R : MarkedSurface.Realisation o A) {G C : Type*} [Group G]
    [CircularOrder C] [MulAction G C] {U : Type*} [TopologicalSpace U] [MulAction G U]
    [SimplyConnectedSpace U] {p : U → S} {cusp : C → Filter U}
    (T : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount))
    (h : LiesOver G T.label R.triangulation.side) (i : ι) :
    T.IsFoldedEdge (Sum.inl i) ↔ R.IsFolded i := by
  rw [isFoldedEdge_iff, ← not_iff_not, not_not, h.cornerCount_self_eq_zero_iff]
  simp [MarkedSurface.Realisation.IsFolded, foldedCorners,
    Finset.Nonempty]

end Checks
