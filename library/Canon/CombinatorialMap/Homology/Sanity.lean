import Canon.CombinatorialMap.Homology
import Canon.CombinatorialMap.Chain.Sanity
import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.Checks.CombinatorialMapHomology
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.CombinatorialMap.Homology

/-!
# Tests for boundaries of chains modulo 2

On the segment the boundary of the edge is its two end points, and the boundary of a loop
vanishes. On the theta graph on the sphere an edge has both vertices as boundary and every cycle
is a boundary, whereas on the torus with one vertex and one face all chains are cycles and only
zero bounds. Boundaries are cycles, and the dual map gives the coboundaries.

The boundary of a link is the sum of its two ends, and no other linear map has these values. A chain
bounds exactly when its links separate a set of faces from the others. On a surface of genus `g` the
cycles fall into `4 ^ g` classes modulo boundaries, so into four on the square lattice on the torus,
where the boundary of a plaquette is the sum of its four links.
-/

namespace CombinatorialMapB

namespace HomologyTest

open BasicTest

/-- Value: the boundary of the edge of the segment is its two end points. -/
theorem segment_boundary : ∀ v, segment.boundary (fun _ => 1) v = 1 := by
  intro v
  rw [boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  simp [ChainTest.segment_star]

/-- Value: the boundary of a loop vanishes, its two ends being the same point. -/
theorem loop_boundary : ∀ v, loopSphere.boundary (fun _ => 1) v = 0 := by
  intro v
  rw [boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  revert v
  decide

/-- Every edge of the theta graph joins its two vertices. -/
theorem thetaSphere_star : ∀ v e, thetaSphere.star v e = 1 := by
  decide

/-- Value: every single edge of the theta graph has both vertices as its boundary. -/
theorem theta_boundary_single (e : Fin 3) (v : Fin 2) :
    thetaSphere.boundary (Pi.single e 1) v = 1 := by
  rw [boundary, Matrix.mulVecLin_apply]
  simp [Matrix.mulVec, dotProduct_single, thetaSphere_star]

/-- Non-example and value: on the torus with one vertex and one face only zero bounds, although
every chain is a cycle, so there are cycles that do not bound. -/
theorem torus_boundaries :
    torus.boundaries = ⊥ ∧ LinearMap.ker torus.boundary = ⊤ := by
  constructor
  · rw [boundaries, Submodule.span_eq_bot]
    rintro _ ⟨p, rfl⟩
    exact funext ChainTest.torus_dual_star
  · rw [LinearMap.ker_eq_top]
    refine LinearMap.ext fun z => funext fun v => ?_
    rw [boundary, Matrix.mulVecLin_apply]
    show ∑ i, torus.star v i * z i = 0
    exact Finset.sum_eq_zero fun i _ => by
      cases v
      rw [ChainTest.torus_star i, zero_mul]

/-- Non-example: the first edge of the torus with one vertex and one face is a cycle that does not
bound. -/
theorem torus_edge_not_mem :
    torus.boundary (Pi.single 0 1) = 0 ∧
      (Pi.single 0 1 : ZMod 2 → ZMod 2) ∉ torus.boundaries := by
  obtain ⟨h1, h2⟩ := torus_boundaries
  refine ⟨LinearMap.mem_ker.1 (h2 ▸ Submodule.mem_top), fun h => ?_⟩
  rw [h1, Submodule.mem_bot] at h
  exact absurd (congrFun h 0) (by decide)

/-- Example: on the sphere, seen as the theta graph, every cycle bounds. -/
theorem theta_mem_boundaries (z : Fin 3 → ZMod 2) (hz : thetaSphere.boundary z = 0) :
    z ∈ thetaSphere.boundaries := by
  have h : z 0 + z 1 + z 2 = 0 := by
    have := congrFun hz 0
    rw [boundary, Matrix.mulVecLin_apply] at this
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thetaSphere_star] using this
  have key : ∀ w : Fin 3 → ZMod 2, w 0 + w 1 + w 2 = 0 →
      ∃ c : Fin 3 → ZMod 2, w = ∑ p, c p • thetaSphere.dual.star p := by
    decide
  obtain ⟨c, rfl⟩ := key z h
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

section General

variable {D V E F : Type*} [Fintype D]

/-- Property: the value of the boundary at a vertex is the sum of the chain over the ends of
edges at the vertex. -/
theorem boundary_apply [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (z : E → ZMod 2) (v : V) :
    M.boundary z v = ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z (M.edge d) := by
  rw [boundary, Matrix.mulVecLin_apply]
  exact ChainTest.star_dotProduct M v z

/-- Property: boundaries are cycles. -/
theorem boundaries_le_ker [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) : M.boundaries ≤ LinearMap.ker M.boundary := by
  rw [boundaries, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  refine LinearMap.mem_ker.2 (funext fun v => ?_)
  rw [boundary, Matrix.mulVecLin_apply]
  exact ChainTest.star_dotProduct_dual_star M v p

/-- Link: the boundary map of the dual map is the coboundary, whose value at a face is the sum of
the chain over the edges around the face. -/
theorem dual_boundary_apply [Fintype E] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (z : E → ZMod 2) (p : F) :
    M.dual.boundary z p = ∑ d ∈ Finset.univ.filter (fun d => M.face d = p), z (M.edge d) :=
  boundary_apply M.dual z p

/-- Link: the boundaries of the dual map are the coboundaries of chains of vertices. -/
theorem dual_boundaries [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) :
    M.dual.boundaries = Submodule.span (ZMod 2) (Set.range M.star) := by
  rw [boundaries]
  exact congrArg (fun f => Submodule.span (ZMod 2) (Set.range f))
    (funext (ChainTest.dual_dual_star M))

/-- Property: a chain bounds exactly when it is the image of a chain of faces. -/
theorem mem_boundaries_iff [Fintype F] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (z : E → ZMod 2) :
    z ∈ M.boundaries ↔ ∃ c : F → ZMod 2, ∑ p, c p • M.dual.star p = z :=
  Submodule.mem_span_range_iff_exists_fun (ZMod 2)

/-- Value: the boundary of a link is the sum of its two ends. -/
theorem boundary_link [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) (d : D) :
    M.boundary (Pi.single (M.edge d) 1) =
      Pi.single (M.vert d) 1 + Pi.single (M.vert (M.flip d)) 1 :=
  Checks.CombinatorialMaps.boundary_single_edge M d

/-- Property: the boundary map is the only linear map that sends every link to the sum of its two
ends. -/
theorem eq_boundary_of_link [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : CombinatorialMapB D V E F) {f : (E → ZMod 2) →ₗ[ZMod 2] V → ZMod 2}
    (hf : ∀ d, f (Pi.single (M.edge d) 1) =
      Pi.single (M.vert d) 1 + Pi.single (M.vert (M.flip d)) 1) : f = M.boundary :=
  Checks.CombinatorialMaps.eq_boundary M hf

/-- Property: a chain bounds exactly when plaquettes tile its inside, that is, when it consists of
the links that have a given set of faces on one side only. -/
theorem mem_boundaries_iff_tiled [Fintype F] [DecidableEq E] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (z : E → ZMod 2) :
    z ∈ M.boundaries ↔
      ∃ c : F → ZMod 2, ∀ d, z (M.edge d) = c (M.face d) + c (M.face (M.flip d)) :=
  Checks.CombinatorialMaps.mem_boundaries_iff M z

/-- Value: on a surface of genus `g` the cycles fall into `4 ^ g` classes modulo boundaries. -/
theorem card_cycles_modulo_boundaries [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
    [DecidableEq E] [DecidableEq F] (M : CombinatorialMapB D V E F) {g : ℕ} (hg : M.HasGenus g) :
    Nat.card (LinearMap.ker M.boundary ⧸
      M.boundaries.comap (LinearMap.ker M.boundary).subtype) = 4 ^ g :=
  Checks.CombinatorialMaps.card_cycles_modulo_boundaries M hg

end General

section SquareLattice

variable (L : ℕ) [NeZero L]

/-- Value: on the square lattice on the torus the sum of the four links of a plaquette bounds. -/
theorem squareTorus_plaquette_mem_boundaries (x y : ZMod L) :
    (Pi.single (x, y, 0) 1 + Pi.single (x, y + 1, 0) 1 + Pi.single (x, y, 1) 1 +
      Pi.single (x + 1, y, 1) 1 : ZMod L × ZMod L × Fin 2 → ZMod 2) ∈
        (squareTorus L).boundaries :=
  Submodule.subset_span ⟨(x, y), squareTorus_dual_star L (x, y)⟩

/-- Value: on the square lattice on the torus there are four classes of cycles modulo boundaries. -/
theorem squareTorus_card_cycles_modulo_boundaries :
    Nat.card (LinearMap.ker (squareTorus L).boundary ⧸
      (squareTorus L).boundaries.comap (LinearMap.ker (squareTorus L).boundary).subtype) = 4 :=
  card_cycles_modulo_boundaries _ (squareTorus_hasGenus L)

end SquareLattice

end HomologyTest

end CombinatorialMapB
