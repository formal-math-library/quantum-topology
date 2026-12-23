import Canon.CombinatorialMap.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for combinatorial maps

The examples are the smallest cell decompositions: a single edge on the sphere, with its two end
points as vertices, its dual, which is a loop that cuts the sphere into two discs, a path of two
edges on the sphere, the torus made from a square by gluing opposite sides, which has one vertex,
two edges and one face, and two disjoint edges, which lie on two spheres. Three trivalent maps are
given by their tables: the theta graph on the sphere and on the torus, and the tetrahedron. Two
disjoint tori and the empty map have the Euler characteristic of a torus and no genus. The tests
compute the genus of each, show that the numbers of cells of a map are restricted (a map with two
darts cannot have two vertices and two faces, and there are twice as many darts as edges), and
check the basic relations between darts, cells, duals and paths: the walk around a face is a
closed edge path, it is the rotation of the dual map, and a map with a genus is one whose graph
is connected. A straight-line drawing of the tetrahedron in the plane fixes the sense of the
orientation: when the rotation is anticlockwise in the drawing, each of the inner faces lies to
the left of its darts and the dual map turns anticlockwise around the centre of each of them.
-/

namespace CombinatorialMapB

namespace BasicTest

/-! ### The axioms on small sets of darts -/

/-- There is no map with a single dart: the other end of an edge is a different dart. -/
theorem isEmpty_one_dart : IsEmpty (CombinatorialMapB Unit Unit Unit Unit) :=
  ⟨fun M => M.flip_ne () (Subsingleton.elim _ _)⟩

/-- There is no map with three darts and a single edge: an edge has two ends. -/
theorem isEmpty_three_darts : IsEmpty (CombinatorialMapB (Fin 3) Unit Unit Unit) := by
  have h : ∀ f : Equiv.Perm (Fin 3), (∀ d, f (f d) = d) → (∀ d, f d ≠ d) → False := by decide
  exact ⟨fun M => h M.flip M.flip_flip M.flip_ne⟩

/-- The other end of the edge of a dart, when there are only two darts. -/
theorem flip_zero {V E F : Type} (M : CombinatorialMapB (Fin 2) V E F) : M.flip 0 = 1 := by
  have h := M.flip_ne 0
  omega

/-- There is no map with two darts, two vertices and two faces: with two vertices the edge is a
segment on a sphere, and its complement is one disc. -/
theorem isEmpty_two_vertices_two_faces :
    IsEmpty (CombinatorialMapB (Fin 2) (Fin 2) Unit (Fin 2)) := by
  refine ⟨fun M => ?_⟩
  have hv : Function.Injective M.vert := Finite.injective_iff_surjective.mpr M.vert_surjective
  have hf : Function.Injective M.face := Finite.injective_iff_surjective.mpr M.face_surjective
  have h0 : M.rot 0 = 0 := by
    by_contra h
    have h1 : M.rot 0 = 1 := by omega
    have : M.vert 0 = M.vert 1 := by
      rw [M.vert_eq_iff]
      exact ⟨1, by rw [zpow_one, h1]⟩
    exact absurd (hv this) (by decide)
  have h2 : M.face 0 = M.face 1 := by
    rw [M.face_eq_iff]
    refine ⟨1, ?_⟩
    rw [zpow_one, Equiv.Perm.mul_apply, flip_zero, Equiv.Perm.inv_eq_iff_eq]
    by_contra h
    have h3 : M.rot 1 = 0 := by omega
    exact absurd (M.rot.injective (h3.trans h0.symm)) (by decide)
  exact absurd (hf h2) (by decide)

/-- There is no map with two darts and two edges: the two darts are the ends of one edge. -/
theorem isEmpty_two_darts_two_edges :
    IsEmpty (CombinatorialMapB (Fin 2) (Fin 2) (Fin 2) Unit) := by
  refine ⟨fun M => ?_⟩
  have he : Function.Injective M.edge := Finite.injective_iff_surjective.mpr M.edge_surjective
  have h : M.edge 0 = M.edge 1 := by
    rw [M.edge_eq_iff]
    exact Or.inr (flip_zero M).symm
  exact absurd (he h) (by decide)

/-! ### Examples -/

/-- A single edge on the sphere: two darts, its two ends, at two different vertices. -/
def segment : CombinatorialMapB (ZMod 2) (ZMod 2) Unit Unit where
  rot := 1
  flip := Equiv.addRight 1
  vert := id
  edge := fun _ => ()
  face := fun _ => ()
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := Function.surjective_id
  edge_surjective := fun _ => ⟨0, rfl⟩
  face_surjective := fun _ => ⟨0, rfl⟩
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The torus obtained from a square by gluing opposite sides: one vertex with the four darts
`0, 1, 2, 3` in this cyclic order, the darts `d` and `d + 2` forming an edge, and one face. -/
def torus : CombinatorialMapB (ZMod 4) Unit (ZMod 2) Unit where
  rot := Equiv.addRight 1
  flip := Equiv.addRight 2
  vert := fun _ => ()
  edge := fun d => ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d
  face := fun _ => ()
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := fun _ => ⟨0, rfl⟩
  edge_surjective := by decide
  face_surjective := fun _ => ⟨0, rfl⟩
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- Two disjoint edges, each on its own sphere: the darts `(a, b)` with `b` naming the edge. -/
def twoSegments : CombinatorialMapB (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) (ZMod 2) where
  rot := 1
  flip := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)
  vert := id
  edge := Prod.snd
  face := Prod.snd
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := Function.surjective_id
  edge_surjective := Prod.snd_surjective
  face_surjective := Prod.snd_surjective
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- A path of two edges on the sphere, with the vertices `0`, `1`, `2`: the first edge has the
dart `0` at the vertex `0` and the dart `1` at the vertex `1`, the second edge has the dart `2` at
the vertex `1` and the dart `3` at the vertex `2`. There is one face. -/
def twoEdges : CombinatorialMapB (Fin 4) (Fin 3) (Fin 2) Unit where
  rot := Equiv.swap 1 2
  flip := Equiv.swap 0 1 * Equiv.swap 2 3
  vert := ![0, 1, 1, 2]
  edge := ![0, 0, 1, 1]
  face := fun _ => ()
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := fun _ => ⟨0, rfl⟩
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The theta graph on the sphere: two vertices joined by three edges, which cut the sphere into
three faces of two sides each. The darts `0, 1, 2` leave the vertex `0` in this cyclic order, the
darts `3, 5, 4` leave the vertex `1` in this cyclic order, and the darts `d` and `d + 3` are the
two ends of an edge. Every vertex has three darts. -/
def theta : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 3) where
  rot := ⟨![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3], by decide, by decide⟩
  flip := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
  vert := ![0, 0, 0, 1, 1, 1]
  edge := ![0, 1, 2, 0, 1, 2]
  face := ![0, 1, 2, 2, 0, 1]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The theta graph on the torus: two vertices joined by three edges, with a single face of six
sides. It differs from `theta` only in the cyclic order at the vertex `1`, where the darts
`3, 4, 5` now leave in this order. -/
def thetaOnTorus : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 1) where
  rot := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
  flip := ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩
  vert := ![0, 0, 0, 1, 1, 1]
  edge := ![0, 1, 2, 0, 1, 2]
  face := ![0, 0, 0, 0, 0, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The tetrahedron: four vertices, six edges and four triangular faces on the sphere. The darts
`3 v, 3 v + 1, 3 v + 2` leave the vertex `v` in this cyclic order; the faces have the darts
`{0, 5, 6}`, `{1, 8, 9}`, `{2, 11, 3}` and `{4, 10, 7}`. -/
def tetra : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4) where
  rot := ⟨![1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9], ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10],
    by decide, by decide⟩
  flip := ⟨![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4], ![3, 6, 9, 0, 11, 7, 1, 5, 10, 2, 8, 4],
    by decide, by decide⟩
  vert := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]
  edge := ![0, 1, 2, 0, 3, 4, 1, 4, 5, 2, 5, 3]
  face := ![0, 1, 2, 2, 3, 0, 0, 3, 1, 1, 3, 2]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- A loop on the sphere: one vertex with the two darts `0` and `1`, which are the two ends of
the single edge, and two faces, one on each side of the loop. -/
def loop : CombinatorialMapB (Fin 2) (Fin 1) (Fin 1) (Fin 2) where
  rot := ⟨![1, 0], ![1, 0], by decide, by decide⟩
  flip := ⟨![1, 0], ![1, 0], by decide, by decide⟩
  vert := ![0, 0]
  edge := ![0, 0]
  face := ![0, 1]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- Two disjoint tori: two copies of the square with opposite sides glued, the dart `(i, a)` being
the dart `a` of the copy `i`. There are two vertices, four edges and two faces. -/
def twoTori : CombinatorialMapB (ZMod 2 × ZMod 4) (ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) where
  rot := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  flip := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 2)
  vert := Prod.fst
  edge := fun d => (d.1, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d.2)
  face := Prod.fst
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := Prod.fst_surjective
  edge_surjective := by decide
  face_surjective := Prod.fst_surjective
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The map without darts, and so without cells: a cell decomposition of the empty surface. -/
def emptyMap : CombinatorialMapB (Fin 0) (Fin 0) (Fin 0) (Fin 0) where
  rot := 1
  flip := 1
  vert := id
  edge := id
  face := id
  flip_flip := fun d => d.elim0
  flip_ne := fun d => d.elim0
  vert_surjective := Function.surjective_id
  edge_surjective := Function.surjective_id
  face_surjective := Function.surjective_id
  vert_eq_iff := fun d => d.elim0
  edge_eq_iff := fun d => d.elim0
  face_eq_iff := fun d => d.elim0

/-! ### Genus -/

/-- The segment is a cell decomposition of the sphere: `2 - 1 + 1 = 2`. -/
theorem segment_hasGenus : segment.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · by_cases h : d = d'
    · exact ⟨1, Subgroup.one_mem _, h⟩
    · refine ⟨segment.flip, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), ?_⟩
      revert d d'
      decide
  · simp [Nat.card_eq_fintype_card]

/-- Some map with two vertices, one edge and one face is a sphere. -/
theorem exists_hasGenus_zero : ∃ M : CombinatorialMapB (ZMod 2) (ZMod 2) Unit Unit, M.HasGenus 0 :=
  ⟨segment, segment_hasGenus⟩

/-- The square with opposite sides glued is a torus: `1 - 2 + 1 = 0`. -/
theorem torus_hasGenus : torus.HasGenus 1 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · refine ⟨torus.rot ^ (d' - d).val, Subgroup.pow_mem _
      (Subgroup.subset_closure (Set.mem_insert _ _)) _, ?_⟩
    revert d d'
    decide
  · simp [Nat.card_eq_fintype_card]

/-- The theta graph is a cell decomposition of the sphere: `2 - 3 + 3 = 2`. -/
theorem theta_hasGenus : theta.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · have h : ∀ d d' : Fin 6, ∃ i : Fin 3, ∃ j : Fin 2,
        theta.rot^[(i : ℕ)] (theta.flip^[(j : ℕ)] d) = d' := by decide
    obtain ⟨i, j, hij⟩ := h d d'
    have hr : theta.rot ∈ Subgroup.closure {theta.rot, theta.flip} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hf : theta.flip ∈ Subgroup.closure {theta.rot, theta.flip} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨theta.rot ^ (i : ℕ) * theta.flip ^ (j : ℕ),
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hr _) (Subgroup.pow_mem _ hf _), ?_⟩
    rw [Equiv.Perm.mul_apply, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact hij
  · simp [Nat.card_eq_fintype_card]

/-- The theta graph is trivalent, and each of its faces has two sides: turning a dart three times
around its vertex, or walking twice along the boundary of its face, returns to it, and no
shorter turn or walk does. -/
theorem theta_trivalent (d : Fin 6) :
    theta.rot d ≠ d ∧ theta.rot (theta.rot (theta.rot d)) = d ∧
      theta.dual.rot d ≠ d ∧ theta.dual.rot (theta.dual.rot d) = d := by
  revert d
  decide

/-- The theta graph on the torus is a cell decomposition of the torus: `2 - 3 + 1 = 0`. -/
theorem thetaOnTorus_hasGenus : thetaOnTorus.HasGenus 1 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · have h : ∀ d d' : Fin 6, ∃ i : Fin 3, ∃ j : Fin 2,
        thetaOnTorus.rot^[(i : ℕ)] (thetaOnTorus.flip^[(j : ℕ)] d) = d' := by decide
    obtain ⟨i, j, hij⟩ := h d d'
    have hr : thetaOnTorus.rot ∈ Subgroup.closure {thetaOnTorus.rot, thetaOnTorus.flip} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hf : thetaOnTorus.flip ∈ Subgroup.closure {thetaOnTorus.rot, thetaOnTorus.flip} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨thetaOnTorus.rot ^ (i : ℕ) * thetaOnTorus.flip ^ (j : ℕ),
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hr _) (Subgroup.pow_mem _ hf _), ?_⟩
    rw [Equiv.Perm.mul_apply, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact hij
  · simp [Nat.card_eq_fintype_card]

/-- The tetrahedron is a cell decomposition of the sphere: `4 - 6 + 4 = 2`. -/
theorem tetra_hasGenus : tetra.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · have h : ∀ d d' : Fin 12, ∃ i : Fin 3, ∃ j : Fin 2, ∃ k : Fin 3,
        tetra.rot^[(i : ℕ)] (tetra.flip^[(j : ℕ)] (tetra.rot^[(k : ℕ)] d)) = d' := by decide
    obtain ⟨i, j, k, hijk⟩ := h d d'
    have hr : tetra.rot ∈ Subgroup.closure {tetra.rot, tetra.flip} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hf : tetra.flip ∈ Subgroup.closure {tetra.rot, tetra.flip} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨tetra.rot ^ (i : ℕ) * tetra.flip ^ (j : ℕ) * tetra.rot ^ (k : ℕ),
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hr _) (Subgroup.pow_mem _ hf _))
        (Subgroup.pow_mem _ hr _), ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.iterate_eq_pow,
      ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact hijk
  · simp [Nat.card_eq_fintype_card]

/-- The loop is a cell decomposition of the sphere: `1 - 1 + 2 = 2`. -/
theorem loop_hasGenus : loop.HasGenus 0 := by
  refine ⟨⟨0⟩, fun d d' => ?_, ?_⟩
  · have h : ∀ d d' : Fin 2, ∃ j : Fin 2, loop.flip^[(j : ℕ)] d = d' := by decide
    obtain ⟨j, hj⟩ := h d d'
    refine ⟨loop.flip ^ (j : ℕ), Subgroup.pow_mem _
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _, ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow]
    exact hj
  · simp [Nat.card_eq_fintype_card]

/-- The torus is not a sphere. -/
theorem not_torus_hasGenus_zero : ¬ torus.HasGenus 0 := by
  rintro ⟨-, -, h⟩
  simp [Nat.card_eq_fintype_card] at h

/-- Two disjoint segments have no genus: the surface is not connected. -/
theorem not_twoSegments_hasGenus (g : ℕ) : ¬ twoSegments.HasGenus g := by
  rintro ⟨-, -, h⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] at h
  omega

/-- In two disjoint segments no element of the group generated by `rot` and `flip` carries a dart
of the first segment to a dart of the second. -/
theorem twoSegments_not_transitive :
    ¬ ∃ s ∈ Subgroup.closure {twoSegments.rot, twoSegments.flip}, s (0, 0) = (0, 1) := by
  rintro ⟨s, hs, h⟩
  have key : ∀ s ∈ Subgroup.closure {twoSegments.rot, twoSegments.flip},
      ∀ d : ZMod 2 × ZMod 2, (s d).2 = d.2 := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · intro d; rfl
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        intro d; rfl
    | one => intro d; rfl
    | mul x y _ _ hx hy => intro d; rw [Equiv.Perm.mul_apply, hx, hy]
    | inv x _ hx =>
      intro d
      have := hx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
      exact this.symm
  have := key s hs (0, 0)
  rw [h] at this
  exact absurd this (by decide)

/-- Two disjoint tori have no genus, though their Euler characteristic `2 - 4 + 2 = 0` is that of
a torus: the surface is not connected. -/
theorem not_twoTori_hasGenus (g : ℕ) : ¬ twoTori.HasGenus g := by
  rintro ⟨-, h, -⟩
  obtain ⟨s, hs, h⟩ := h (0, 0) (1, 0)
  have key : ∀ s ∈ Subgroup.closure {twoTori.rot, twoTori.flip},
      ∀ d : ZMod 2 × ZMod 4, (s d).1 = d.1 := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · intro d; rfl
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        intro d; rfl
    | one => intro d; rfl
    | mul x y _ _ hx hy => intro d; rw [Equiv.Perm.mul_apply, hx, hy]
    | inv x _ hx =>
      intro d
      have := hx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
      exact this.symm
  have := key s hs (0, 0)
  rw [h] at this
  exact absurd this (by decide)

/-- The empty map has no genus, though its Euler characteristic `0 - 0 + 0 = 0` is that of a
torus: a surface of genus `g` is not empty. -/
theorem not_emptyMap_hasGenus (g : ℕ) : ¬ emptyMap.HasGenus g := by
  rintro ⟨⟨d⟩, -, -⟩
  exact d.elim0

section General

variable {D V E F : Type*} [Finite D]

/-- A combinatorial map has at most one genus. -/
theorem hasGenus_unique (M : CombinatorialMapB D V E F) {g g' : ℕ} (h : M.HasGenus g)
    (h' : M.HasGenus g') : g = g' := by
  have h1 := h.2.2
  have h2 := h'.2.2
  omega

/-- The Euler characteristic of a map of genus `g`. -/
theorem euler_of_hasGenus (M : CombinatorialMapB D V E F) {g : ℕ} (h : M.HasGenus g) :
    (Nat.card V : ℤ) + Nat.card F = Nat.card E + 2 - 2 * g := by
  have h1 := h.2.2
  omega

/-! ### Darts and cells -/

/-- Turning a dart around its vertex does not change the vertex. -/
theorem vert_rot (M : CombinatorialMapB D V E F) (d : D) : M.vert (M.rot d) = M.vert d := by
  rw [eq_comm, M.vert_eq_iff, Equiv.Perm.sameCycle_apply_right]

/-- The two ends of an edge lie on the same edge. -/
theorem edge_flip (M : CombinatorialMapB D V E F) (d : D) : M.edge (M.flip d) = M.edge d := by
  rw [eq_comm, M.edge_eq_iff]
  exact Or.inr rfl

/-- Running along the edge of a dart and turning left keeps the face on the left: the face of
`rot⁻¹ (flip d)` is the face of `d`. -/
theorem face_inv_rot_flip (M : CombinatorialMapB D V E F) (d : D) :
    M.face (M.rot⁻¹ (M.flip d)) = M.face d := by
  rw [eq_comm, M.face_eq_iff]
  exact ⟨1, by rw [zpow_one, Equiv.Perm.mul_apply]⟩

/-- Two different darts on the same edge are the two ends of the edge. -/
theorem eq_flip_of_edge_eq (M : CombinatorialMapB D V E F) {d d' : D} (h : M.edge d = M.edge d')
    (hne : d' ≠ d) : d' = M.flip d := by
  rcases (M.edge_eq_iff d d').mp h with h | h
  · exact absurd h hne
  · exact h

/-- An edge has exactly two darts. -/
theorem card_darts_of_edge (M : CombinatorialMapB D V E F) (e : E) :
    Nat.card {d // M.edge d = e} = 2 := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  let g : Bool → {d' // M.edge d' = M.edge d} :=
    fun b => if b then ⟨M.flip d, edge_flip M d⟩ else ⟨d, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      cases i <;> cases j <;> simp [g, M.flip_ne, (M.flip_ne d).symm] at hij ⊢
    · rintro ⟨d', hd'⟩
      rcases (M.edge_eq_iff d d').1 hd'.symm with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- There are twice as many darts as edges. -/
theorem card_darts_eq_two_mul_card_edges (M : CombinatorialMapB D V E F) :
    Nat.card D = 2 * Nat.card E := by
  have : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have : Fintype E := Fintype.ofFinite E
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv M.edge), Nat.card_sigma,
    Finset.sum_congr rfl fun e _ => card_darts_of_edge M e]
  simp [mul_comm]

/-- The other end of the other end of an edge is the dart itself, and it is a different dart:
the darts come in pairs. -/
theorem flip_involutive (M : CombinatorialMapB D V E F) :
    Function.Involutive M.flip ∧ ∀ d, M.flip d ≠ d :=
  ⟨M.flip_flip, M.flip_ne⟩

/-! ### Duality -/

/-- The vertices of the dual map are the faces: the rotation of the dual map keeps the face. -/
theorem face_dual_rot (M : CombinatorialMapB D V E F) (d : D) :
    M.face (M.dual.rot d) = M.face d :=
  vert_rot M.dual d

/-- An edge of the dual map joins the faces on the two sides of the edge: the dart `d` of the
dual map lies on the same edge, it leaves the face on the left of `d`, and the other end of its
edge leaves the face on the left of the other end of `d`, which is on the right of `d`. -/
theorem dual_vert_flip (M : CombinatorialMapB D V E F) (d : D) :
    M.dual.edge d = M.edge d ∧ M.dual.vert d = M.face d ∧
      M.dual.vert (M.dual.flip d) = M.face (M.flip d) :=
  ⟨rfl, rfl, rfl⟩

/-- The dart that follows `d` around its face starts at the vertex where the edge of `d` ends. -/
theorem vert_dual_rot (M : CombinatorialMapB D V E F) (d : D) :
    M.vert (M.dual.rot d) = M.vert (M.flip d) := by
  change M.vert (M.rot⁻¹ (M.flip d)) = _
  have h : M.rot (M.rot⁻¹ (M.flip d)) = M.flip d := M.rot.apply_symm_apply _
  rw [M.vert_eq_iff, ← Equiv.Perm.sameCycle_apply_left, h]

/-- The dual of the dual map is the map with each dart renamed to the other end of its edge: two
quarter turns reverse a dart. The rotation, the vertex, the edge and the face of the dart
`flip d` in the dual of the dual map are those of `d` in the map. -/
theorem dual_dual_flip (M : CombinatorialMapB D V E F) (d : D) :
    M.dual.dual.rot (M.flip d) = M.flip (M.rot d) ∧ M.dual.dual.vert (M.flip d) = M.vert d ∧
      M.dual.dual.edge (M.flip d) = M.edge d ∧ M.dual.dual.face (M.flip d) = M.face d := by
  refine ⟨?_, congrArg M.vert (M.flip_flip d), edge_flip M d, congrArg M.face (M.flip_flip d)⟩
  change M.flip⁻¹ (M.rot (M.flip (M.flip d))) = M.flip (M.rot d)
  rw [M.flip_flip, Equiv.Perm.inv_eq_iff_eq, M.flip_flip]

/-- The dual of a map of genus `g` has genus `g`. -/
theorem hasGenus_dual (M : CombinatorialMapB D V E F) {g : ℕ} (h : M.HasGenus g) :
    M.dual.HasGenus g := by
  obtain ⟨hne, hconn, heuler⟩ := h
  refine ⟨hne, fun d d' => ?_, by omega⟩
  obtain ⟨s, hs, hsd⟩ := hconn d d'
  refine ⟨s, ?_, hsd⟩
  have hle : Subgroup.closure {M.rot, M.flip} ≤ Subgroup.closure {M.dual.rot, M.dual.flip} := by
    rw [Subgroup.closure_le]
    rintro x (rfl | hx)
    · have h1 : M.rot⁻¹ * M.flip ∈ Subgroup.closure {M.dual.rot, M.dual.flip} :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have h2 : M.flip ∈ Subgroup.closure {M.dual.rot, M.dual.flip} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      have h3 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
      rw [mul_inv_cancel_right] at h3
      exact (Subgroup.inv_mem_iff _).mp h3
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  exact hle hs

/-! ### Paths -/

/-- The path of length zero joins a vertex to itself only. -/
theorem isPath_nil_iff (M : CombinatorialMapB D V E F) (u w : V) : M.IsPath [] u w ↔ u = w :=
  Iff.rfl

/-- A single dart is a path from its vertex to the vertex at the other end of its edge. -/
theorem isPath_singleton (M : CombinatorialMapB D V E F) (d : D) :
    M.IsPath [d] (M.vert d) (M.vert (M.flip d)) :=
  ⟨rfl, rfl⟩

/-- A path from `u` to `w` followed by a path from `w` to `z` is a path from `u` to `z`. -/
theorem isPath_append (M : CombinatorialMapB D V E F) :
    ∀ (γ γ' : List D) (u w z : V), M.IsPath γ u w → M.IsPath γ' w z → M.IsPath (γ ++ γ') u z
  | [], γ', u, w, z, h, h' => by
    have : u = w := h
    subst this
    exact h'
  | d :: γ, γ', u, w, z, h, h' => by
    obtain ⟨h1, h2⟩ : M.vert d = u ∧ M.IsPath γ (M.vert (M.flip d)) w := h
    exact ⟨h1, isPath_append M γ γ' _ w z h2 h'⟩

/-- A path run backwards, each dart replaced by the other end of its edge, is a path from the end
to the start. -/
theorem isPath_reverse (M : CombinatorialMapB D V E F) :
    ∀ (γ : List D) (u w : V), M.IsPath γ u w → M.IsPath (γ.reverse.map M.flip) w u
  | [], u, w, h => by
    have : u = w := h
    subst this
    exact rfl
  | d :: γ, u, w, h => by
    obtain ⟨h1, h2⟩ : M.vert d = u ∧ M.IsPath γ (M.vert (M.flip d)) w := h
    rw [List.reverse_cons, List.map_append]
    refine isPath_append M _ _ w (M.vert (M.flip d)) u (isPath_reverse M γ _ w h2) ?_
    refine ⟨rfl, ?_⟩
    rw [M.flip_flip, h1]
    exact rfl

/-- The transitivity in the definition of the genus says that the graph is connected: a map has
genus `g` exactly when it has a dart, any two vertices are joined by an edge path, and the Euler
characteristic is `2 - 2 g`. -/
theorem hasGenus_iff_exists_isPath (M : CombinatorialMapB D V E F) (g : ℕ) :
    M.HasGenus g ↔ Nonempty D ∧ (∀ u w : V, ∃ γ, M.IsPath γ u w) ∧
      (Nat.card V : ℤ) - Nat.card E + Nat.card F = 2 - 2 * g := by
  have hrot : M.rot ∈ Subgroup.closure {M.rot, M.flip} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hflip : M.flip ∈ Subgroup.closure {M.rot, M.flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h u w => ?_, fun h d d' => ?_⟩
  · obtain ⟨d, rfl⟩ := M.vert_surjective u
    obtain ⟨d', rfl⟩ := M.vert_surjective w
    obtain ⟨s, hs, rfl⟩ := h d d'
    clear h
    induction hs using Subgroup.closure_induction generalizing d with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨[], (vert_rot M d).symm⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨[d], (isPath_singleton M d)⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨γ₁, h₁⟩ := hy d
      obtain ⟨γ₂, h₂⟩ := hx (y d)
      exact ⟨γ₁ ++ γ₂, isPath_append M γ₁ γ₂ _ _ _ h₁ h₂⟩
    | inv x _ hx =>
      obtain ⟨γ, hγ⟩ := hx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hγ
      exact ⟨_, isPath_reverse M γ _ _ hγ⟩
  · obtain ⟨γ, hγ⟩ := h (M.vert d) (M.vert d')
    clear h
    induction γ generalizing d with
    | nil =>
      obtain ⟨i, hi⟩ := (M.vert_eq_iff d d').mp hγ
      exact ⟨M.rot ^ i, Subgroup.zpow_mem _ hrot i, hi⟩
    | cons e γ ih =>
      obtain ⟨he, hγ⟩ := hγ
      obtain ⟨i, hi⟩ := (M.vert_eq_iff d e).mp he.symm
      obtain ⟨s, hs, hsd⟩ := ih (M.flip e) hγ
      refine ⟨s * M.flip * M.rot ^ i, Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hflip)
        (Subgroup.zpow_mem _ hrot i), ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hsd]

/-- Turning around a vertex of the dual map walks along the boundary of a face of the map, head
to tail: for `r` the rotation of the dual map, the darts `d, r d, …, r ^ (n - 1) d` form an edge
path of the map from the vertex of `d` to the vertex of `r ^ n d`. -/
theorem isPath_dual_rot (M : CombinatorialMapB D V E F) (d : D) (n : ℕ) :
    M.IsPath ((List.range n).map fun i => (M.dual.rot ^ i) d) (M.vert d)
      (M.vert ((M.dual.rot ^ n) d)) := by
  induction n generalizing d with
  | zero => exact rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨rfl, ?_⟩
    have h := ih (M.dual.rot d)
    rw [vert_dual_rot] at h
    exact h

/-- The boundary of a face is a closed path: the walk around the face of a dart `d`, which takes
the sharpest turn to the left at each vertex, comes back to `d` after a positive number of steps,
and its darts then form an edge path from the vertex of `d` to itself. -/
theorem exists_isPath_face (M : CombinatorialMapB D V E F) (d : D) :
    ∃ n, 0 < n ∧ ((M.rot⁻¹ * M.flip) ^ n) d = d ∧
      M.IsPath ((List.range n).map fun i => ((M.rot⁻¹ * M.flip) ^ i) d) (M.vert d) (M.vert d) := by
  have h := isPath_dual_rot M d (orderOf M.dual.rot)
  have h1 : M.dual.rot ^ orderOf M.dual.rot = 1 := pow_orderOf_eq_one _
  rw [h1] at h
  exact ⟨orderOf M.dual.rot, orderOf_pos _, congrArg (fun f : Equiv.Perm D => f d) h1, h⟩

/-- The walk around the face of a dart meets exactly the darts of that face. -/
theorem face_eq_iff_exists_pow (M : CombinatorialMapB D V E F) (d d' : D) :
    M.face d = M.face d' ↔ ∃ n : ℕ, ((M.rot⁻¹ * M.flip) ^ n) d = d' := by
  rw [M.face_eq_iff]
  exact ⟨fun h => h.exists_nat_pow_eq, fun ⟨n, hn⟩ => ⟨n, by rw [zpow_natCast, hn]⟩⟩

end General

/-! ### The side of a face in a drawing in the plane -/

/-- A straight-line drawing of the tetrahedron in the plane: the vertex `0` inside the triangle
with the corners `1`, `2`, `3`, which go around it anticlockwise. -/
def tetraPoint : Fin 4 → ℤ × ℤ := ![(0, 0), (2, 0), (-1, 2), (-1, -2)]

/-- The determinant of two vectors in the plane: it is positive exactly when the second one points
to the left of the first. -/
def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The vertex at which each of the twelve darts of the drawn tetrahedron starts. -/
def tetraTail : Fin 12 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3]

/-- The vertex to which each of the twelve darts of the drawn tetrahedron points. -/
def tetraHead : Fin 12 → Fin 4 := ![1, 2, 3, 0, 3, 2, 0, 1, 3, 0, 2, 1]

/-- The vector of a dart in the drawing. -/
def tetraArrow (d : Fin 12) : ℤ × ℤ := tetraPoint (tetraHead d) - tetraPoint (tetraTail d)

/-- A map whose darts are those of the drawn tetrahedron, with an anticlockwise rotation at each
vertex (of three directions in anticlockwise order no two consecutive turns are both clockwise),
has the rotation and the flip of the table `tetra`. -/
theorem rot_flip_of_drawing (M : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4))
    (htail : ∀ d, M.vert d = tetraTail d) (hhead : ∀ d, M.vert (M.flip d) = tetraHead d)
    (hanti : ∀ d, 0 < det (tetraArrow d) (tetraArrow (M.rot d)) ∨
      0 < det (tetraArrow (M.rot d)) (tetraArrow (M.rot (M.rot d)))) :
    (∀ d, M.rot d = tetra.rot d) ∧ ∀ d, M.flip d = tetra.flip d := by
  have hF : ∀ d e : Fin 12, tetraTail e = tetraHead d → tetraHead e = tetraTail d →
      e = tetra.flip d := by decide
  have hR : ∀ d e f : Fin 12, tetraTail e = tetraTail d → tetraTail f = tetraTail d → e ≠ d →
      f ≠ e → f ≠ d → (0 < det (tetraArrow d) (tetraArrow e) ∨
        0 < det (tetraArrow e) (tetraArrow f)) → (0 < det (tetraArrow e) (tetraArrow f) ∨
        0 < det (tetraArrow f) (tetraArrow d)) → (0 < det (tetraArrow f) (tetraArrow d) ∨
        0 < det (tetraArrow d) (tetraArrow e)) → e = tetra.rot d := by decide
  have hlast : ∀ d e f g : Fin 12, tetraTail e = tetraTail d → tetraTail f = tetraTail d →
      tetraTail g = tetraTail d → e ≠ d → f ≠ e → f ≠ d → g ≠ e → g ≠ f → g = d := by decide
  have hthree : ∀ d e f : Fin 12, ∃ g, tetraTail g = tetraTail d ∧ g ≠ e ∧ g ≠ f := by decide
  have hsame : ∀ d, tetraTail (M.rot d) = tetraTail d := fun d => by
    rw [← htail, ← htail, vert_rot]
  have horbit : ∀ d, M.rot (M.rot d) ≠ d := by
    intro d h
    have hpow : ∀ n : ℕ, (M.rot ^ n) d = d ∨ (M.rot ^ n) d = M.rot d := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih
        · exact Or.inr (congrArg M.rot ih)
        · exact Or.inl ((congrArg M.rot ih).trans h)
    obtain ⟨g, hg, hgd, hgr⟩ := hthree d d (M.rot d)
    rw [← htail g, ← htail d, eq_comm, M.vert_eq_iff] at hg
    obtain ⟨n, hn⟩ := hg.exists_nat_pow_eq
    rcases hpow n with h' | h'
    · exact hgd (hn.symm.trans h')
    · exact hgr (hn.symm.trans h')
  have hne : ∀ d, M.rot d ≠ d := fun d h => horbit d ((congrArg M.rot h).trans h)
  have hcube : ∀ d, M.rot (M.rot (M.rot d)) = d := fun d =>
    hlast d _ _ _ (hsame d) ((hsame _).trans (hsame d))
      (((hsame _).trans (hsame _)).trans (hsame d)) (hne d) (hne _) (horbit d) (horbit _) (hne _)
  refine ⟨fun d => hR d _ _ (hsame d) ((hsame _).trans (hsame d)) (hne d) (hne _) (horbit d)
    (hanti d) ?_ ?_, fun d => hF d _ ?_ ?_⟩
  · have h := hanti (M.rot d)
    rwa [hcube] at h
  · have h := hanti (M.rot (M.rot d))
    rwa [hcube] at h
  · rw [← htail]
    exact hhead d
  · rw [← hhead (M.flip d), M.flip_flip, htail]

/-- The table `tetra` is this drawing, with an anticlockwise rotation at every vertex. -/
theorem tetra_is_drawing :
    (∀ d, tetra.vert d = tetraTail d) ∧ (∀ d, tetra.vert (tetra.flip d) = tetraHead d) ∧
      ∀ d, 0 < det (tetraArrow d) (tetraArrow (tetra.rot d)) ∨
        0 < det (tetraArrow (tetra.rot d)) (tetraArrow (tetra.rot (tetra.rot d))) := by
  decide

/-- Faces lie to the left of their darts: in the drawing of the tetrahedron with anticlockwise
rotation, a dart that leaves the inner vertex `0` has all the corners of its face on its line or
to the left of it. The face on the right of such a dart has a corner strictly to the right. -/
theorem face_left_in_drawing :
    ∀ M : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4),
      (∀ d, M.vert d = tetraTail d) → (∀ d, M.vert (M.flip d) = tetraHead d) →
      (∀ d, 0 < det (tetraArrow d) (tetraArrow (M.rot d)) ∨
        0 < det (tetraArrow (M.rot d)) (tetraArrow (M.rot (M.rot d)))) →
      ∀ d e, tetraTail d = 0 → M.face e = M.face d →
        0 ≤ det (tetraArrow d) (tetraPoint (tetraTail e) - tetraPoint (tetraTail d)) := by
  intro M htail hhead hanti d e h0 hface
  obtain ⟨hr, hf⟩ := rot_flip_of_drawing M htail hhead hanti
  rw [M.face_eq_iff, Equiv.ext hr, Equiv.ext hf, ← tetra.face_eq_iff] at hface
  have key : ∀ d e, tetraTail d = 0 → tetra.face e = tetra.face d →
      0 ≤ det (tetraArrow d) (tetraPoint (tetraTail e) - tetraPoint (tetraTail d)) := by decide
  exact key d e h0 hface

/-- Six times the vector from the centre of the triangular face on the left of the dart `d` to
the midpoint of the dart `e`, the centre being the mean of the starts of the three darts at the
vertex of the dual map from which `d` leaves. -/
def dualArrow (M : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4)) (d e : Fin 12) : ℤ × ℤ :=
  3 • (tetraPoint (tetraTail e) + tetraPoint (tetraHead e)) -
    2 • ∑ f ∈ Finset.univ.filter (fun f => M.dual.vert f = M.dual.vert d), tetraPoint (tetraTail f)

/-- The dual map is drawn on the same oriented plane: with the vertex of an inner face put at its
centre and each dual dart pointed at the midpoint of the edge that it crosses, the rotation of the
dual map turns anticlockwise around the centre, and the face of a dual dart, a vertex of the
drawing, lies strictly to the left of it. -/
theorem dual_anticlockwise_in_drawing :
    ∀ M : CombinatorialMapB (Fin 12) (Fin 4) (Fin 6) (Fin 4),
      (∀ d, M.vert d = tetraTail d) → (∀ d, M.vert (M.flip d) = tetraHead d) →
      (∀ d, 0 < det (tetraArrow d) (tetraArrow (M.rot d)) ∨
        0 < det (tetraArrow (M.rot d)) (tetraArrow (M.rot (M.rot d)))) →
      ∀ d e, tetraTail d = 0 → M.dual.vert e = M.dual.vert d →
        0 < det (dualArrow M d e) (dualArrow M d (M.dual.rot e)) ∧
          0 < det (dualArrow M d e)
            (6 • tetraPoint (M.dual.face e) - 2 • ∑ f ∈ Finset.univ.filter
              (fun f => M.dual.vert f = M.dual.vert d), tetraPoint (tetraTail f)) := by
  intro M htail hhead hanti d e h0 hface
  obtain ⟨hr, hf⟩ := rot_flip_of_drawing M htail hhead hanti
  have hF : ∀ a b, M.face a = M.face b ↔ tetra.face a = tetra.face b := fun a b => by
    rw [M.face_eq_iff, Equiv.ext hr, Equiv.ext hf, ← tetra.face_eq_iff]
  have hset : Finset.univ.filter (fun f => M.dual.vert f = M.dual.vert d) =
      Finset.univ.filter (fun f => tetra.face f = tetra.face d) :=
    Finset.filter_congr fun f _ => hF f d
  have hrot : M.dual.rot e = tetra.dual.rot e := by
    change (M.rot⁻¹ * M.flip) e = _
    rw [Equiv.ext hr, Equiv.ext hf]
    rfl
  have hdf : M.dual.face e = tetraHead e := hhead e
  have key : ∀ d e, tetraTail d = 0 → tetra.face e = tetra.face d →
      let c := 2 • ∑ f ∈ Finset.univ.filter (fun f => tetra.face f = tetra.face d),
        tetraPoint (tetraTail f)
      let u := fun a => 3 • (tetraPoint (tetraTail a) + tetraPoint (tetraHead a)) - c
      0 < det (u e) (u (tetra.dual.rot e)) ∧
        0 < det (u e) (6 • tetraPoint (tetraHead e) - c) := by decide
  simp only [dualArrow, hset, hrot, hdf]
  exact key d e h0 ((hF e d).1 hface)

/-- The edge of the segment, run from the vertex `0`, is a path to the vertex `1`, and run there
and back it is a closed path. -/
theorem segment_isPath : segment.IsPath [0] 0 1 ∧ segment.IsPath [0, 1] 0 0 := by
  decide

/-- The edge of the segment is not a closed path. -/
theorem not_segment_isPath_closed : ¬ segment.IsPath [0] 0 0 := by
  decide

/-- A path must start at the vertex of its first dart, and each further dart at the vertex where
the previous edge ends. -/
theorem not_segment_isPath_start : ¬ segment.IsPath [1] 0 1 ∧ ¬ segment.IsPath [0, 0] 0 0 := by
  decide

/-- On the torus with one vertex every list of darts is a closed path. -/
theorem torus_isPath (γ : List (ZMod 4)) : torus.IsPath γ () () := by
  induction γ with
  | nil => exact rfl
  | cons d γ ih => exact ⟨rfl, ih⟩

/-- In the dual of the torus with one vertex the rotation at the one face sends the dart `0` to
the dart `1` and the dart `1` to the dart `2`: it follows the boundary walk `0, 1, 2, 3` of the
face. -/
theorem torus_dual_rot : torus.dual.rot 0 = 1 ∧ torus.dual.rot 1 = 2 := by
  decide

/-- The dual of the segment is a loop on the sphere: both darts are at the one vertex, and they
have different faces on their left. -/
theorem segment_dual_rot :
    segment.dual.rot = Equiv.addRight 1 ∧ segment.dual.face 0 ≠ segment.dual.face 1 := by
  refine ⟨?_, by decide⟩
  ext d
  revert d
  decide

/-- On the path of two edges the walk around the one face runs along the first edge, along the
second, and back along both: the darts `0, 2, 3, 1`. -/
theorem twoEdges_dual_rot :
    (List.range 4).map (fun i => (twoEdges.dual.rot ^ i) 0) = [0, 2, 3, 1] := by
  decide

/-- On the path of two edges the four darts met in turning once around the vertex of the dual
map form a closed path from the vertex `0`: out along both edges and back. -/
theorem twoEdges_isPath_dual_rot :
    twoEdges.IsPath ((List.range 4).map fun i => (twoEdges.dual.rot ^ i) 0) 0 0 := by
  decide

/-- Paths on the path of two edges: along both edges from the vertex `0` to the vertex `2`, and
not from the first edge straight to the far end of the second. -/
theorem twoEdges_isPath : twoEdges.IsPath [0, 2] 0 2 ∧ ¬ twoEdges.IsPath [0, 3] 0 1 := by
  decide

/-- The loop on the sphere is a cell decomposition of the sphere: `1 - 1 + 2 = 2`. -/
theorem segment_dual_hasGenus : segment.dual.HasGenus 0 :=
  hasGenus_dual segment segment_hasGenus

end BasicTest

end CombinatorialMapB
