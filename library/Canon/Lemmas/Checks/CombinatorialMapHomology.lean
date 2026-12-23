import Canon.CombinatorialMap.Homology
import Canon.Lemmas.CombinatorialMap.Homology

/-!
# Boundaries of links, trivial cycles and homology classes on a surface

Dennis, Kitaev, Landahl and Preskill (*Topological quantum memory*, Section 2) send a link to its
two end points, extend this linearly to all chains, and call a cycle trivial when plaquettes tile
the region inside it. On the torus two fundamental cycles are left. Here the boundary map and the
space of boundaries of a combinatorial map are shown to be these notions.

* `Checks.CombinatorialMaps.boundary_single_edge`, `Checks.CombinatorialMaps.eq_boundary`: the
  boundary of a link, which determines the boundary map.
* `Checks.CombinatorialMaps.mem_boundaries_iff`: a chain bounds exactly when its edges are those
  that separate a set of faces from the others.
* `Checks.CombinatorialMaps.card_cycles_modulo_boundaries`: on a surface of genus `g` the cycles
  fall into `4 ^ g` classes.
-/

namespace Checks.CombinatorialMaps

open CombinatorialMapB

variable {D V E F : Type*} [Fintype D] [DecidableEq E]

/-- The boundary map sends a link to its two end points. -/
theorem boundary_single_edge [Fintype E] [DecidableEq V] (M : CombinatorialMapB D V E F) (d : D) :
    M.boundary (Pi.single (M.edge d) 1) =
      Pi.single (M.vert d) 1 + Pi.single (M.vert (M.flip d)) 1 := by
  funext v
  rw [boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct_single, mul_one, Matrix.of_apply,
    M.star_edge, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm]

/-- The boundary map is the only linear map that sends every link to its two end points. -/
theorem eq_boundary [Fintype E] [DecidableEq V] (M : CombinatorialMapB D V E F)
    {f : (E → ZMod 2) →ₗ[ZMod 2] V → ZMod 2}
    (hf : ∀ d, f (Pi.single (M.edge d) 1) =
      Pi.single (M.vert d) 1 + Pi.single (M.vert (M.flip d)) 1) :
    f = M.boundary := by
  refine LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  exact (hf d).trans (boundary_single_edge M d).symm

/-- A chain of links bounds exactly when it consists of the links with a set of plaquettes on one
side only: the plaquettes tile its inside. -/
theorem mem_boundaries_iff [Fintype F] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (z : E → ZMod 2) :
    z ∈ M.boundaries ↔
      ∃ c : F → ZMod 2, ∀ d, z (M.edge d) = c (M.face d) + c (M.face (M.flip d)) := by
  rw [boundaries, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  have key (d : D) : (∑ p, c p • M.dual.star p) (M.edge d) =
      c (M.face d) + c (M.face (M.flip d)) := by
    simp [dual_star_edge, mul_add, Finset.sum_add_distrib]
  constructor
  · rintro rfl d
    exact key d
  · refine fun h => funext fun e => ?_
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [key, h]

/-- On a surface of genus `g` the cycles modulo the boundaries form a group with `4 ^ g` elements:
two fundamental cycles for each handle. -/
theorem card_cycles_modulo_boundaries [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
    [DecidableEq F] (M : CombinatorialMapB D V E F) {g : ℕ} (hg : M.HasGenus g) :
    Nat.card (LinearMap.ker M.boundary ⧸
      M.boundaries.comap (LinearMap.ker M.boundary).subtype) = 4 ^ g := by
  have h₁ : LinearMap.ker M.boundary = M.cycleSpace := by
    ext z
    rw [LinearMap.mem_ker, mem_cycleSpace]
    exact funext_iff
  have h₂ : M.boundaries = M.boundarySpan := (Fintype.range_linearCombination _ _).symm
  rw [h₁, h₂]
  exact M.card_homology g hg

end Checks.CombinatorialMaps
