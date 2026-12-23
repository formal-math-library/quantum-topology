/-
The four ground states of the toric code on the torus, on triangulations of any size.
-/
import Canon.Lemmas.ComplementaryLemmas.Quantum.ToricCodeGroundSpace
import Canon.Lemmas.SingularHomology.TorusBetti
import Canon.Lemmas.Triangulation.TorusGrid
import Canon.Published3.Triangulation.StellarSubdivision

/-!
# The ground states of the toric code on the torus

The toric code has four ground states on every triangulation of the torus `ℝ² / ℤ²`, and the
torus has triangulations with arbitrarily many vertices.

## Main results

* `ComplementaryLemmas.exists_triangulation_le_numVertices`: a space with a triangulation that has an
  edge has triangulations with arbitrarily many vertices.
* `ComplementaryLemmas.ToricCode.finrank_groundSpace_torus`: the four ground states on the torus.
* `ComplementaryLemmas.ToricCode.exists_triangulation_torus`: triangulations of the torus with
  arbitrarily many vertices.
-/

open Module Quantum Quantum.HamiltonianSchema Published3

namespace ComplementaryLemmas

/-- Stellar subdivisions of a triangulation with a simplex of positive dimension give
triangulations of the same space with arbitrarily many vertices. -/
theorem exists_triangulation_le_numVertices {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (h : 1 < s.card) (N : ℕ) :
    ∃ T' : TriangulationB X, N ≤ T'.numVertices := by
  suffices H : ∃ T' : TriangulationB X, N ≤ T'.numVertices ∧
      ∃ s : Finset (Fin T'.numVertices), s ∈ T'.faces ∧ 1 < s.card from
    H.imp fun _ h => h.1
  induction N with
  | zero => exact ⟨T, Nat.zero_le _, s, hs, h⟩
  | succ N ih =>
    obtain ⟨T', hT, t, ht, hc⟩ := ih
    obtain ⟨v, hv⟩ : t.Nonempty := Finset.card_pos.1 (by omega)
    have key : ∃ u : Finset (Fin (T'.numVertices + 1)),
        u ∈ (stellarComplex T'.complex t ht hc).faces ∧ 1 < u.card := by
      refine ⟨{Fin.last _, v.castSucc},
        (AbstractSimplicialComplex.mem_stellarSubdivision_iff _).2 (.inr ⟨{v}, ?_, ?_, ?_⟩), ?_⟩
      · rwa [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hv)]
      · exact fun htv => absurd (Finset.card_le_card htv) (by simpa using hc)
      · simp
      · rw [Finset.card_pair (Fin.castSucc_lt_last v).ne']
        exact one_lt_two
    exact ⟨stellarTriangulation T' t ht hc, Nat.succ_le_succ hT, key⟩

namespace ToricCode

open Manifold

/-- The torus has triangulations with arbitrarily many vertices. -/
theorem exists_triangulation_torus (N : ℕ) :
    ∃ T : TriangulationB (FlatTorus 2), N ≤ T.numVertices :=
  exists_triangulation_le_numVertices
    (.ofHomeomorph _ AbstractSimplicialComplex.torusGridHomeomorph)
    (s := AbstractSimplicialComplex.gridLower 0 0)
    ⟨by decide, 0, 0, Or.inl subset_rfl⟩ (by decide) N

/-- **The toric code has four ground states on every triangulation of the torus.** -/
theorem finrank_groundSpace_torus (T : TriangulationB (FlatTorus 2)) {Je Jm : ℝ} (hJe : 0 < Je)
    (hJm : 0 < Jm) : finrank ℂ (groundSpace (toricCode.hamiltonian T.complex Je Jm)) = 4 := by
  rw [finrank_groundSpace_hamiltonian T hJe hJm,
    (FlatTorus.finite_and_finrank_homology (ZMod 2) 2 1).2]
  rfl

end ToricCode

end ComplementaryLemmas
