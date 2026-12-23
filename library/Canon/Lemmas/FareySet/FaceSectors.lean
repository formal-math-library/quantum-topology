/-
The adjacency matrix of an ideal triangulation as a count of corners of the faces of the surface.
-/
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.QuantumTrace.FareyHiatt.GeometricLift

/-!
# The adjacency matrix and the faces of the surface

`FareySet.IdealTriangulation.adjacency` counts corners of the lifted triangulation up to the action
of the fundamental group.  These are the corners of the faces of the triangulation of the surface.

* `FareySet.IdealTriangulation.adjacency_eq_sub_of_isCornerMap`: the numbers of corners are those of
  the faces between two edges, and the adjacency matrix counts these with signs.
* `FareySet.IdealTriangulation.exists_surface_adjacency_eq_sub`: every ideal triangulation of a
  Farey set is the lift of one of the surface, and counts its corners.
-/

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {ι : Type*}

/-- **The adjacency matrix of a lifted triangulation.** Let `T` be a lift of the ideal triangulation
`mu` of a surface, with the corners of its triangles over those of the faces of `mu`.  Then
`cornerCount i j` is the number of corners of faces of `mu` at which the edge `i` comes first
counterclockwise and the edge `j` second, and the entry `(i, j)` of the adjacency matrix is this
number minus that of the corners at which `j` comes first and `i` second. -/
theorem adjacency_eq_sub_of_isCornerMap (T : IdealTriangulation G p cusp ι) {n : ℕ}
    (mu : Surface.IdealTriangulation S (Fin n) ι) {π : C × C × C → Fin n × Fin 3}
    (h : IsCornerMap G T.label mu.side π) (i j : ι) :
    T.cornerCount i j =
        {c : Fin n × Fin 3 | mu.side c.1 c.2 = i ∧ mu.side c.1 (c.2 + 2) = j}.ncard ∧
      T.adjacency i j =
        ({c : Fin n × Fin 3 | mu.side c.1 c.2 = i ∧ mu.side c.1 (c.2 + 2) = j}.ncard : ℤ) -
          {c : Fin n × Fin 3 | mu.side c.1 c.2 = j ∧ mu.side c.1 (c.2 + 2) = i}.ncard := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h := T.cornerCount_eq_ncard_of_corner_map mu π h1 h2 h3 h4
  exact ⟨h i j, by rw [adjacency, h, h]⟩

/-- **The adjacency matrix counts corners of the faces of the surface.**  Every ideal triangulation
`T` on the Farey set is the lift of an ideal triangulation `mu` of the surface, whose faces have
their sides `0, 1, 2` in counterclockwise order.  At the corner `k` of a face `f` its side `k` comes
first counterclockwise and its side `k + 2` second.  The number `cornerCount i j` is that of the
corners at which the edge `i` comes first and the edge `j` second, and the entry `(i, j)` of the
matrix is this number minus that of the corners at which `j` comes first and `i` second. -/
theorem exists_surface_adjacency_eq_sub (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (mu : Surface.IdealTriangulation S (Fin n) ι), T.IsGeometricLift mu ∧ ∀ i j,
      T.cornerCount i j =
        {c : Fin n × Fin 3 | mu.side c.1 c.2 = i ∧ mu.side c.1 (c.2 + 2) = j}.ncard ∧
      T.adjacency i j =
        ({c : Fin n × Fin 3 | mu.side c.1 c.2 = i ∧ mu.side c.1 (c.2 + 2) = j}.ncard : ℤ) -
          {c : Fin n × Fin 3 | mu.side c.1 c.2 = j ∧ mu.side c.1 (c.2 + 2) = i}.ncard := by
  obtain ⟨n, mu, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  exact ⟨n, mu, ⟨n, mu, π, ⟨h1, h2, h3, h4⟩, hL, fun _ => rfl⟩,
    T.adjacency_eq_sub_of_isCornerMap mu ⟨h1, h2, h3, h4⟩⟩

end FareySet.IdealTriangulation
