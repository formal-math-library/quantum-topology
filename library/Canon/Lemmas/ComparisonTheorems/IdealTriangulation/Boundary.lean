/-
Charts and boundary of a space glued from truncated tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EdgeChart
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.FacePoints
import Canon.Lemmas.TopManifold.Basic

/-!
# The boundary of a space glued from truncated tetrahedra

Let all vertices of glued tetrahedra be cut off.  If no edge is glued to itself with its ends
exchanged, every point of the space has a chart with values in the closed half-space, which sends it
to the bounding plane exactly when it lies on a truncation triangle.  So the space is a manifold,
and the truncation triangles make up its boundary.  Whatever the gluings, the middle of a truncation
triangle is a boundary point.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_chart_of_forall_not_eqvGen`: the charts.
* `ComparisonTheorems.IdealTriangulation.isTopologicalManifold_of_forall_not_eqvGen`: the manifold.
* `ComparisonTheorems.IdealTriangulation.nonempty_boundary`: there are boundary points.
-/

open Equiv Set Topology TuraevViro TopManifold

namespace ComparisonTheorems.IdealTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (hI : ∀ t a, T.ideal t a)
include hI

/-- **Charts off the edges of a triangulation.**  If all vertices are truncated, a point with at
most one vanishing coordinate has a chart with values in the closed half-space.  It is sent to the
bounding plane exactly when it lies on a truncation triangle. -/
theorem exists_chart_of_forall_ne_zero {t : T.Tet} (p : truncatedTetrahedron (T.ideal t))
    {a : Fin 4} (h : ∀ i, i ≠ a → p.1 i ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), T.homeo (Quot.mk _ ⟨t, p⟩) ∈ Φ.source ∧
      ((Φ (T.homeo (Quot.mk _ ⟨t, p⟩))).1 0 = 0 ↔ ∃ a, p.1 a = 2 / 3) := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_forall_ideal T hI
  have hp : p.1 ∈ Piece := ⟨p.2.1, fun i _ => p.2.2 i (hI t i)⟩
  obtain ⟨Φ, hΦ, h0⟩ := exists_chart_of_forall_ne T.perm_apex (z := ⟨t, p.1, hp⟩) h
  have h7 : e.symm (T.homeo (Quot.mk _ ⟨t, p⟩)) = toGluedSpace T.side T.perm ⟨t, p.1, hp⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact (he t p.1 hp p.2).symm
  refine ⟨e.symm.toOpenPartialHomeomorph.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨Set.mem_univ _, ?_⟩
    change e.symm _ ∈ Φ.source
    rwa [h7]
  · change (Φ (e.symm _)).1 0 = 0 ↔ _
    rwa [h7]

/-- With at least one tetrahedron there are boundary points, whatever the gluings of the faces. -/
theorem nonempty_boundary [Nonempty T.Tet] : (boundary 3 M).Nonempty := by
  obtain ⟨t⟩ := ‹Nonempty T.Tet›
  let x : Fin 4 → ℝ := fun i => if i = 0 then 2 / 3 else 1 / 9
  have hx : ∀ i, 0 < x i := fun i => by
    simp only [x]
    split_ifs <;> norm_num
  have hx' : x ∈ truncatedTetrahedron (T.ideal t) := by
    refine ⟨⟨fun i => (hx i).le, ?_⟩, fun i _ => ?_⟩
    · rw [Fin.sum_univ_four]
      simp only [x, Fin.isValue, reduceIte, one_ne_zero, Fin.reduceEq]
      norm_num
    · simp only [x]
      split_ifs <;> norm_num
  obtain ⟨Φ, hΦ, h0⟩ := exists_chart_of_forall_ne_zero T hI ⟨x, hx'⟩ (a := 0) fun i _ => (hx i).ne'
  exact ⟨_, Φ, hΦ, h0.2 ⟨0, rfl⟩⟩

section NotReversed

variable (hT : ∀ (t : T.Tet) (b c : Fin 4), b ≠ c →
  ¬Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b))
include hT

/-- **Charts of a triangulation without reversed edges.**  If all vertices are truncated and no edge
is glued to itself with its ends exchanged, every point has a chart with values in the closed
half-space.  It is sent to the bounding plane exactly when it lies on a truncation triangle. -/
theorem exists_chart_of_forall_not_eqvGen {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), T.homeo (Quot.mk _ ⟨t, p⟩) ∈ Φ.source ∧
      ((Φ (T.homeo (Quot.mk _ ⟨t, p⟩))).1 0 = 0 ↔ ∃ a, p.1 a = 2 / 3) := by
  by_cases h : ∃ a, ∀ i, i ≠ a → p.1 i ≠ 0
  · obtain ⟨a, h⟩ := h
    exact exists_chart_of_forall_ne_zero T hI p h
  · push Not at h
    obtain ⟨i, -, hi⟩ := h 0
    obtain ⟨j, hji, hj⟩ := h i
    have hσ : ∀ i j : Fin 4, j ≠ i → ∃ σ : Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by decide
    obtain ⟨σ, rfl, rfl⟩ := hσ i j hji
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    refine exists_chart_of_not_eqvGen T hI hne (hT t _ _ hne) p ?_
    have hs := p.2.1.2
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four, hi, hj, add_zero, add_zero] at hs
    exact hs

/-- **A triangulation without reversed edges triangulates a manifold.** -/
theorem isTopologicalManifold_of_forall_not_eqvGen : IsTopologicalManifold 3 M := by
  obtain ⟨_, _, _⟩ := compactSpace_t2Space_secondCountableTopology T hI
  refine isTopologicalManifold_of_compactSpace fun p => ?_
  obtain ⟨q, rfl⟩ := T.homeo.surjective p
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep q
  obtain ⟨Φ, hΦ, -⟩ := exists_chart_of_forall_not_eqvGen T hI hT x
  exact ⟨Φ, hΦ⟩

/-- **The truncation triangles make up the boundary.** -/
theorem mem_boundary_iff_of_forall_not_eqvGen {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) :
    T.homeo (Quot.mk _ ⟨t, p⟩) ∈ boundary 3 M ↔ ∃ a, p.1 a = 2 / 3 := by
  obtain ⟨Φ, hΦ, h0⟩ := exists_chart_of_forall_not_eqvGen T hI hT p
  exact (mem_boundary_iff_of_mem_source Φ hΦ).trans h0

end NotReversed

end ComparisonTheorems.IdealTriangulation
