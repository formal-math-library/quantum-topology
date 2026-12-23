/-
The incidence system of a lifted piece has what the torus theorem uses.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Exact
import Canon.Bridge.Proofs.TorusTheorem.Homology.Potential
import Canon.Bridge.Proofs.TorusTheorem.Homology.TrivialCut

/-!
# The incidence system of a lifted piece is good

The fields of `TorusTheorem.Incidence.IsGood` for the incidence system of a lifted piece, put
together.

## Main results

* `TorusTheorem.IsLiftedPiece.exists_isGood`: there is a good incidence system.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [Canon.IsPLManifold (𝓡∂ 3) M] [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

/-- The incidence system of a lifted piece is good. -/
theorem isGood_incidence (h : IsLiftedPiece p K ρ coord) (w₀ : T) :
    (h.incidence w₀).IsGood := by
  have : T2Space M := Canon.IsPLManifold.toT2Space (𝓡∂ 3)
  refine ⟨h.finite_orbits w₀, fun q => cellWeight_ne_zero _ q, ?_, h.plane_cycle w₀,
    h.connected w₀, h.exists_potential w₀, h.exact_zero w₀, h.exact_one w₀, h.trivial_cut w₀,
    nonempty_piece h w₀, ?_⟩
  · intro (t : LiftedCell p K ρ 2) (q : LiftedCell p K ρ 3) hq (q' : LiftedCell p K ρ 3) hq' hne
    rcases h.rim_cases w₀ t with ⟨a, ha, -⟩ | ⟨a, b, -, ha, h0⟩
    · change q ∈ cellCofaces h.covered 2 t at hq
      change q' ∈ cellCofaces h.covered 2 t at hq'
      rw [ha, Finset.mem_singleton] at hq hq'
      exact absurd (hq.trans hq'.symm) hne
    · change q ∈ cellCofaces h.covered 2 t at hq
      change q' ∈ cellCofaces h.covered 2 t at hq'
      refine ⟨h0, fun (x : LiftedCell p K ρ 3) hx => ?_⟩
      change x ∈ cellCofaces h.covered 2 t at hx
      rw [ha, Finset.mem_insert, Finset.mem_singleton] at hq hq' hx
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;>
        first
        | exact absurd rfl hne
        | exact hx
        | exact hx.symm
  · obtain ⟨w⟩ := nonempty_piece h w₀
    obtain ⟨t, -, v, hv, -⟩ := exists_vertex_pieceAt h w₀ w
    exact ⟨(⟨{v}, Canon.SphereTheorem.IsCoveredPolyhedron.down_closed t.2.1
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
      Finset.card_singleton v⟩ : LiftedCell p K ρ 0)⟩

/-- A lifted piece gives a good incidence system of its planes. -/
theorem exists_isGood (h : IsLiftedPiece p K ρ coord) (w₀ : T) :
    ∃ C : Incidence (FundamentalGroup M (p w₀))
      (Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M)), C.IsGood :=
  ⟨h.incidence w₀, h.isGood_incidence w₀⟩

end IsLiftedPiece

end TorusTheorem
