import Canon.CombinatorialMap.Chain
import Canon.CombinatorialMap.Basic.Sanity
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.CharP.Two

/-!
# Tests for chains modulo 2 on a combinatorial map

The tests compute stars and chains of paths on small maps. On the segment the star of an end point
is the edge, and the boundary of the face, its star in the dual map, vanishes, because the face is
on both sides of the edge. On the torus with one vertex and one face all stars and boundaries
vanish. On the theta graph on the sphere each vertex meets the three edges and each face has two
of them as its boundary.

The general tests say that an edge lies in the stars of its two end points, that the stars of all
the vertices add up to zero, that the boundary of a face meets every star evenly, and that the
chain of a path meets the star of a vertex oddly exactly at the two ends of the path.
-/

namespace CombinatorialMapB

namespace ChainTest

open BasicTest

/-! ### Values on small maps -/

/-- The star of an end point of the segment is the edge. -/
theorem segment_star : ∀ v, segment.star v () = 1 := by
  decide

/-- The star of the vertex of a loop vanishes: both ends of the loop are at the vertex. Read in
the segment, of which the loop is the dual: the boundary of the face of the segment vanishes,
because the face is on both sides of the edge. -/
theorem segment_dual_star : segment.dual.star () () = 0 := by
  decide

/-- The same on the loop on the sphere given by its tables: the star of the vertex vanishes. -/
theorem loop_star : loop.star 0 0 = 0 := by
  decide

/-- The boundary of each of the two faces of a loop on the sphere is the loop. -/
theorem segment_dual_dual_star : ∀ p, segment.dual.dual.star p () = 1 := by
  decide

/-- On the torus with one vertex the star of the vertex vanishes. -/
theorem torus_star : ∀ e, torus.star () e = 0 := by
  decide

/-- On the torus with one face the boundary of the face vanishes. -/
theorem torus_dual_star : ∀ e, torus.dual.star () e = 0 := by
  decide

/-- On two disjoint segments the star of a vertex is its own edge only. -/
theorem twoSegments_star : ∀ v e, twoSegments.star v e = if v.2 = e then 1 else 0 := by
  decide

/-- On the theta graph on the sphere each of the two vertices meets each of the three edges
once. -/
theorem theta_star : ∀ v e, theta.star v e = 1 := by
  decide

/-- On the theta graph on the sphere the boundary of the face `p` consists of the edges `p` and
`p + 1`. -/
theorem theta_dual_star :
    ∀ p e, theta.dual.star p e = if e = p ∨ e = p + 1 then 1 else 0 := by
  decide

/-- On the tetrahedron the star of the vertex `0` consists of the edges `0`, `1` and `2`. -/
theorem tetra_star : ∀ e, tetra.star 0 e = if e.val < 3 then 1 else 0 := by
  decide

/-- On the tetrahedron the boundary of the face `0` consists of the edges `0`, `1` and `4`. -/
theorem tetra_dual_star :
    ∀ e, tetra.dual.star 0 e = if e = 0 ∨ e = 1 ∨ e = 4 then 1 else 0 := by
  decide

/-- The chain of the empty list is zero. -/
theorem torus_pathChain_nil : ∀ e, torus.pathChain [] e = 0 := by
  decide

/-- On the theta graph on the sphere the path out along an edge and back has the zero chain. -/
theorem theta_pathChain_twice : ∀ e, theta.pathChain [0, 3] e = 0 := by
  decide

/-- A path that runs along an edge of the torus twice has the zero chain. -/
theorem torus_pathChain_twice : ∀ e, torus.pathChain [0, 2] e = 0 := by
  decide

/-- A path that runs once along each edge of the torus has the chain of both edges, and a third
step along the first edge cancels it. -/
theorem torus_pathChain_values :
    (∀ e, torus.pathChain [0, 1] e = 1) ∧ torus.pathChain [0, 1, 2] 0 = 0 ∧
      torus.pathChain [0, 1, 2] 1 = 1 := by
  decide

/-- The closed path of the theta graph on the sphere that goes out along the edge `0` and comes
back along the edge `1` has the chain of these two edges, which is the boundary of the face
`0`. -/
theorem theta_pathChain :
    theta.IsPath [0, 4] 0 0 ∧
      ∀ e, theta.pathChain [0, 4] e = theta.dual.star 0 e := by
  decide

/-! ### Stars and boundaries -/

section General

variable {D V E F : Type*} [Fintype D]

/-- Turning a dart around its vertex does not change the vertex. -/
theorem vert_rot (M : CombinatorialMapB D V E F) (d : D) : M.vert (M.rot d) = M.vert d := by
  rw [eq_comm, M.vert_eq_iff, Equiv.Perm.sameCycle_apply_right]

/-- The face to the left of the other end of the next dart around a vertex is the face to the left
of the dart. -/
theorem face_flip_rot (M : CombinatorialMapB D V E F) (d : D) :
    M.face (M.flip (M.rot d)) = M.face d := by
  rw [M.face_eq_iff]
  refine ⟨1, ?_⟩
  rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip]
  exact M.rot.symm_apply_apply d

/-- The darts on the edge of a dart `d` are `d` and the other end of its edge. -/
theorem filter_edge_eq [DecidableEq D] [DecidableEq E] (M : CombinatorialMapB D V E F) (d : D) :
    (Finset.univ.filter fun d' => M.edge d' = M.edge d) = {d, M.flip d} := by
  ext d'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [eq_comm, M.edge_eq_iff]

/-- An edge lies in the stars of its end points: the value of the star of a vertex `v` at the edge
of a dart `d` counts the ends of the edge at `v`, so a loop at `v` cancels. -/
theorem star_edge [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F) (v : V)
    (d : D) : M.star v (M.edge d) =
      (if M.vert d = v then 1 else 0) + (if M.vert (M.flip d) = v then 1 else 0) := by
  classical
  have h : (Finset.univ.filter fun d' => M.vert d' = v ∧ M.edge d' = M.edge d) =
      ({d, M.flip d} : Finset D).filter fun d' => M.vert d' = v := by
    rw [← filter_edge_eq, Finset.filter_filter]
    exact Finset.filter_congr fun d' _ => and_comm
  rw [star, h, Finset.filter_insert, Finset.filter_singleton]
  have hne : d ≠ M.flip d := fun h => M.flip_ne d h.symm
  by_cases h1 : M.vert d = v <;> by_cases h2 : M.vert (M.flip d) = v <;>
    simp [h1, h2, hne, one_add_one_eq_two]

/-- The value of the boundary of a face `p`, the star of `p` in the dual map, at the edge of a
dart `d` counts the sides of the edge on `p`, so an edge with `p` on both sides cancels. -/
theorem dual_star_edge [DecidableEq E] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (d : D) : M.dual.star p (M.edge d) =
      (if M.face d = p then 1 else 0) + (if M.face (M.flip d) = p then 1 else 0) :=
  star_edge M.dual p d

/-- The star of a vertex in the dual of the dual map is its star in the map: the dual of the dual
map is the map with each dart renamed to the other end of its edge, and an edge has the same ends
whichever of them is named first. -/
theorem dual_dual_star [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F) (v : V) :
    M.dual.dual.star v = M.star v := by
  funext e
  refine congrArg (Nat.cast : ℕ → ZMod 2) (Finset.card_equiv M.flip fun d => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BasicTest.edge_flip M]
  exact Iff.rfl

/-- The stars of all the vertices add up to zero: every edge has two ends. -/
theorem sum_star [Fintype V] [DecidableEq V] [DecidableEq E] (M : CombinatorialMapB D V E F) :
    ∑ v, M.star v = 0 := by
  funext e
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  rw [Finset.sum_apply]
  simp only [star_edge, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact CharTwo.add_self_eq_zero _

/-- The dot product of the star of a vertex with a chain is the sum of the values of the chain
over the ends of edges at the vertex. -/
theorem star_dotProduct [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (v : V) (x : E → ZMod 2) :
    M.star v ⬝ᵥ x = ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), x (M.edge d) := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun d => M.vert d = v) M.edge]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.filter_filter, star, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_filter] at hd
  rw [Nat.cast_one, one_mul, hd.2.2]

/-- The boundary of a face is a cycle: it meets the star of every vertex in an even number of
edges. -/
theorem star_dotProduct_dual_star [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (v : V) (p : F) : M.star v ⬝ᵥ M.dual.star p = 0 := by
  rw [star_dotProduct]
  simp only [dual_star_edge]
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp M.rot (fun d => if M.vert d = v then
      (if M.face (M.flip d) = p then (1 : ZMod 2) else 0) else 0)]
  simp only [vert_rot, face_flip_rot]
  exact CharTwo.add_self_eq_zero _

/-! ### Chains of paths -/

/-- The chain of a list of darts with one more dart in front gains the edge of that dart. -/
theorem pathChain_cons [DecidableEq E] (M : CombinatorialMapB D V E F) (d : D) (γ : List D) :
    M.pathChain (d :: γ) = Pi.single (M.edge d) 1 + M.pathChain γ := by
  funext e
  simp only [pathChain, List.map_cons, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : M.edge d = e
  · simp [h, add_comm]
  · simp [h, Ne.symm h]

/-- The chain of the empty list of darts is zero. -/
theorem pathChain_nil [DecidableEq E] (M : CombinatorialMapB D V E F) : M.pathChain [] = 0 := by
  funext e
  simp [pathChain]

/-- The chain of a single dart is its edge. -/
theorem pathChain_singleton [DecidableEq E] (M : CombinatorialMapB D V E F) (d : D) :
    M.pathChain [d] = Pi.single (M.edge d) 1 := by
  rw [pathChain_cons, pathChain_nil, add_zero]

/-- The chain of a list followed by another is the sum of their chains. -/
theorem pathChain_append [DecidableEq E] (M : CombinatorialMapB D V E F) (γ γ' : List D) :
    M.pathChain (γ ++ γ') = M.pathChain γ + M.pathChain γ' := by
  induction γ with
  | nil => rw [List.nil_append, pathChain_nil, zero_add]
  | cons d γ ih => rw [List.cons_append, pathChain_cons, pathChain_cons, ih, add_assoc]

/-- A dart and the other end of its edge have the same chain: the chain of a path does not
depend on the direction in which the edges are run. -/
theorem pathChain_flip [DecidableEq E] (M : CombinatorialMapB D V E F) (d : D) :
    M.pathChain [M.flip d] = M.pathChain [d] := by
  have h : M.edge (M.flip d) = M.edge d := by
    rw [eq_comm, M.edge_eq_iff]
    exact Or.inr rfl
  rw [pathChain_singleton, pathChain_singleton, h]

/-- The boundary of an edge path: the chain of a path from `u` to `w` meets the star of a vertex
`v` in an odd number of edges exactly when `v` is one, and only one, of `u` and `w`. -/
theorem star_dotProduct_pathChain [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (v : V) :
    ∀ (γ : List D) (u w : V), M.IsPath γ u w →
      M.star v ⬝ᵥ M.pathChain γ = (if v = u then 1 else 0) + (if v = w then 1 else 0)
  | [], u, w, h => by
    have h' : u = w := h
    subst h'
    rw [pathChain_nil, dotProduct_zero]
    exact (CharTwo.add_self_eq_zero _).symm
  | d :: γ, u, w, h => by
    obtain ⟨h1, h2⟩ : M.vert d = u ∧ M.IsPath γ (M.vert (M.flip d)) w := h
    rw [pathChain_cons, dotProduct_add, dotProduct_single_one, star_edge,
      star_dotProduct_pathChain M v γ _ w h2, h1]
    have e1 : (if u = v then (1 : ZMod 2) else 0) = if v = u then 1 else 0 := by
      simp only [eq_comm]
    have e2 : (if M.vert (M.flip d) = v then (1 : ZMod 2) else 0) =
        if v = M.vert (M.flip d) then 1 else 0 := by
      simp only [eq_comm]
    rw [e1, e2, add_assoc, ← add_assoc (if v = M.vert (M.flip d) then (1 : ZMod 2) else 0),
      CharTwo.add_self_eq_zero, zero_add]

/-- The chain of a closed path is a cycle: it meets the star of every vertex evenly. -/
theorem star_dotProduct_pathChain_closed [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (v u : V) (γ : List D) (h : M.IsPath γ u u) :
    M.star v ⬝ᵥ M.pathChain γ = 0 := by
  rw [star_dotProduct_pathChain M v γ u u h]
  exact CharTwo.add_self_eq_zero _

/-- The chain of a path in the dual map, which goes from face to face across edges, meets the
boundary of a face oddly exactly when the face is one, and only one, of the two ends. -/
theorem dual_star_dotProduct_pathChain [Fintype E] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (γ : List D) (q r : F) (h : M.dual.IsPath γ q r) :
    M.dual.star p ⬝ᵥ M.dual.pathChain γ = (if p = q then 1 else 0) + (if p = r then 1 else 0) :=
  star_dotProduct_pathChain M.dual p γ q r h

end General

end ChainTest

end CombinatorialMapB
