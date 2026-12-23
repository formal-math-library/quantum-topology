/-
Chains of two steps over the complex numbers, given by two vectors.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Chains of two steps in `ℂ⁴`

Two independent vectors `u`, `v` of `ℂ⁴` with `z u = 0` and `z v ∈ ⟨u⟩` give the chain
`0 ⊂ ⟨u⟩ ⊂ ⟨u, v⟩` of `Y_2`.

## Main results

* `CautisKamnitzer.exists_chain_pair`: the chain exists.
* `CautisKamnitzer.exists_chain_zero`: the chain of length zero.
* `CautisKamnitzer.linearIndependent_pair_of_coord`: independence read from two coordinates.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Module

/-- A chain of length zero. -/
theorem exists_chain_zero (N : ℕ) : Nonempty (Chain ℂ N 0) :=
  ⟨{ space := fun _ => ⊥
     space_zero := rfl
     le_succ := fun i => i.elim0
     map_shift_le := fun i => i.elim0
     finite_quotient := fun _ => inferInstance
     projective_quotient := fun _ => inferInstance
     rankAtStalk_quotient := fun i q => by
      obtain rfl := Fin.fin_one_eq_zero i
      rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
        (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, finrank_pi, card_index, Fin.val_zero,
        add_zero] }⟩

/-- Two vectors with coordinates `1, 0` and `0, 1` at two places are independent. -/
theorem linearIndependent_pair_of_coord {ι : Type} {u v : ι → ℂ} {p q : ι} (hu : u p ≠ 0)
    (hu' : u q = 0) (hv : v q ≠ 0) : LinearIndependent ℂ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by
    have := congrFun h q
    simpa [hu', hv] using this
  have := congrFun h p
  exact ⟨by simpa [ht, hu] using this, ht⟩

/-- Two independent vectors, `z` killing the first and sending the second into its line, give a
chain of length two. -/
theorem exists_chain_pair {u v : Fin 2 × Fin 2 → ℂ} (hli : LinearIndependent ℂ ![u, v])
    (hu : shift ℂ 2 u = 0) (hv : shift ℂ 2 v ∈ span ℂ {u}) :
    ∃ L : Chain ℂ 2 2, L.member 1 = span ℂ {u} ∧ L.member 2 = span ℂ {u, v} := by
  have h2 : finrank ℂ (span ℂ ({u, v} : Set (Fin 2 × Fin 2 → ℂ))) = 2 := by
    have h := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at h
  have h1 : finrank ℂ (span ℂ ({u} : Set (Fin 2 × Fin 2 → ℂ))) = 1 :=
    finrank_span_singleton (hli.ne_zero 0)
  let S : Fin 3 → Submodule ℂ (Fin 2 × Fin 2 → ℂ) := ![⊥, span ℂ {u}, span ℂ {u, v}]
  refine ⟨{
    space := S
    space_zero := rfl
    le_succ := fun i => by
      fin_cases i
      · exact bot_le
      · exact span_mono (Set.singleton_subset_iff.2 (Set.mem_insert u {v}))
    map_shift_le := fun i => by
      fin_cases i
      · exact map_le_iff_le_comap.2 (span_le.2 (Set.singleton_subset_iff.2 (by
          show shift ℂ 2 u ∈ S 0
          rw [hu]; exact zero_mem _)))
      · exact map_le_iff_le_comap.2 (span_le.2 (Set.insert_subset_iff.2
          ⟨by show shift ℂ 2 u ∈ S 1; rw [hu]; exact zero_mem _,
            Set.singleton_subset_iff.2 hv⟩))
    finite_quotient := fun _ => inferInstance
    projective_quotient := fun _ => inferInstance
    rankAtStalk_quotient := fun i q => by
      have hi : finrank ℂ (S i) = (i : ℕ) := by
        fin_cases i
        · exact finrank_bot ℂ _
        · exact h1
        · exact h2
      rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, ← hi,
        finrank_quotient_add_finrank, finrank_pi, card_index] }, rfl, rfl⟩

/-- The preimage of zero is spanned by the first vectors of the two blocks. -/
theorem comap_shift_bot_two :
    (⊥ : Submodule ℂ (Fin 2 × Fin 2 → ℂ)).comap (shift ℂ 2) =
      span ℂ {Pi.single (0, 0) 1, Pi.single (1, 0) 1} := by
  rw [comap_bot, ← pow_one (shift ℂ 2), ker_shift_pow_eq_span]
  congr 1
  ext v
  constructor
  · rintro ⟨b, j, hj, rfl⟩
    obtain rfl : j = 0 := Fin.ext (by omega)
    fin_cases b <;> simp
  · rintro (rfl | rfl)
    exacts [⟨0, 0, by omega, rfl⟩, ⟨1, 0, by omega, rfl⟩]

/-- `z e₁ = 0`, `z f₁ = 0`. -/
theorem shift_two_single_zero (b : Fin 2) :
    shift ℂ 2 (Pi.single (b, 0) 1) = 0 := by
  funext ⟨c, j⟩
  fin_cases c <;> fin_cases j <;> simp [shift]

/-- `z e₂ = e₁`, `z f₂ = f₁`. -/
theorem shift_two_single_one (b : Fin 2) :
    shift ℂ 2 (Pi.single (b, 1) 1) = Pi.single (b, 0) 1 := by
  funext ⟨c, j⟩
  fin_cases b <;> fin_cases c <;> fin_cases j <;> simp [shift]

/-- `z` on the coordinates of `ℂ⁴`. -/
theorem shift_two_apply (v : Fin 2 × Fin 2 → ℂ) (b : Fin 2) :
    shift ℂ 2 v (b, 0) = v (b, 1) ∧ shift ℂ 2 v (b, 1) = 0 := by
  simp [shift]

end CautisKamnitzer

end
