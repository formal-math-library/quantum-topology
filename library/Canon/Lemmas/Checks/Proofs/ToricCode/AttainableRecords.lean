/-
The records of a noisy toric code that some history leaves.
-/
import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.Checks.CombinatorialMapHomology
import Canon.ToricCode.NoisyMemory

/-!
# The records that can occur

The outcomes of faulty measurements mark the vertical links of a cubic lattice, and every set of
marks can occur: any check may be read wrongly in any round.  Only the final round, which is read
without error, is constrained.  Its violated star operators are the ends of a chain of links, so
their number is even, and likewise for the plaquette operators.

## Main results

* `Checks.AttainableRecords.exists_boundary_eq_iff`: the boundaries of the chains of edges of a
  connected combinatorial map are the even sets of vertices.
* `Checks.AttainableRecords.exists_syndromeHistory_eq_iff`: the records that can occur.
-/

open CombinatorialMapB ToricCode

namespace Checks.AttainableRecords

section Map

variable {D V E F : Type*} [Fintype D] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- In a connected combinatorial map a set of vertices bounds exactly when it is even. -/
theorem exists_boundary_eq_iff (M : CombinatorialMapB D V E F)
    (hM : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') (s : V → ZMod 2) :
    (∃ z, M.boundary z = s) ↔ ∑ v, s v = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    have h0 : (∑ v, LinearMap.proj v) ∘ₗ M.boundary = 0 := by
      refine LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      simp [CombinatorialMaps.boundary_single_edge, Finset.sum_add_distrib,
        CharTwo.add_self_eq_zero]
    simpa using LinearMap.congr_fun h0 z
  · intro h
    let q := (LinearMap.range M.boundary).mkQ
    have hq : ∀ u w, q (Pi.single u 1) = q (Pi.single w 1) :=
      M.eq_of_forall_vert_flip hM (fun v => q (Pi.single v 1)) fun d => by
        refine (Submodule.Quotient.eq _).2 ⟨Pi.single (M.edge d) 1, ?_⟩
        rw [CombinatorialMaps.boundary_single_edge, add_comm, sub_eq_add_neg,
          ZModModule.neg_eq_self]
    refine (Submodule.Quotient.mk_eq_zero _).1 (show q s = 0 from ?_)
    rcases isEmpty_or_nonempty V with hV | ⟨⟨w⟩⟩
    · rw [Subsingleton.elim s 0, map_zero]
    · rw [pi_eq_sum_univ' s, map_sum]
      simp only [map_smul, hq _ w, ← Finset.sum_smul, h, zero_smul]

end Map

variable {L : ℕ} [NeZero L] {T : ℕ} [NeZero T]

/-- Some history leaves the record `r` exactly when, in the final round of `r`, an even number of
star operators and an even number of plaquette operators is violated. -/
theorem exists_syndromeHistory_eq_iff (r : SyndromeRecord L T) :
    (∃ ω, syndromeHistory L ω = r) ↔ ∑ v, r.2 (Sum.inl v) = 0 ∧ ∑ f, r.2 (Sum.inr f) = 0 := by
  have hM := squareTorus_connected L
  rw [← exists_boundary_eq_iff (squareTorus L) hM,
    ← exists_boundary_eq_iff (squareTorus L).dual ((squareTorus L).dual_transitive hM)]
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩
  · rintro ⟨⟨z, hz⟩, x, hx⟩
    refine ⟨(Pi.single 0 (x, z), fun t => r.1 t + syndrome L (x, z)), Prod.ext ?_ ?_⟩
    · funext t
      simp only [syndromeHistory, Finset.sum_pi_single', Finset.mem_Iic, Fin.zero_le, if_true]
      rw [add_left_comm, ZModModule.add_self, add_zero]
    · funext c
      rcases c with v | f
      · simpa [syndromeHistory, syndrome, Finset.sum_pi_single'] using congrFun hz v
      · simpa [syndromeHistory, syndrome, Finset.sum_pi_single'] using congrFun hx f

end Checks.AttainableRecords
