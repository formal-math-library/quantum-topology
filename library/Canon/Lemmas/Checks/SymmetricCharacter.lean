/-
The characters of the symmetric groups by the formula of Frobenius.
-/
import Canon.Lemmas.Checks.SymmetricCharacter.Parts
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.QuantumSchurWeyl.LabellingGeneric

/-!
# The formula of Frobenius

Liu and Peng expand the Schur function `s_λ` in power sums by the values `χ_λ(C_μ)` of the
character of the irreducible representation of the symmetric group that belongs to `λ`.  The
library defines the numbers `χ_λ(C_μ)` by this expansion.  Here they are shown to be traces: the
value at the cycle type of a permutation is its trace on the Specht module of `λ`, which is
irreducible by `YoungDiagram.spechtSubrep_eq_bot_or_eq_top`.

## Main results

* `Checks.SymmetricCharacter.cycleWeight_eq_prod`: the product of the power sums belonging to the
  cycles of a permutation.
* `Checks.SymmetricCharacter.symmetricCharacter_eq_character`: the formula of Frobenius.
-/

open Equiv Finset Function InvariantTheory SymmetricFunction

namespace Checks.SymmetricCharacter

section CycleWeight

variable {A α : Type*} [CommMonoid A] [Fintype α] [DecidableEq α]
variable {σ : Perm α} {μ : ℕ →₀ ℕ} (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1))
include hμ

/-- The lengths of the cycles from their multiplicities. -/
theorem toFinset_parts : σ.partition.parts.toFinset = μ.support.map (addRightEmbedding 1) := by
  ext k
  rw [Multiset.mem_toFinset, mem_map]
  constructor
  · intro hk
    have := σ.partition.parts_pos hk
    refine ⟨k - 1, ?_, Nat.sub_add_cancel this⟩
    rw [Finsupp.mem_support_iff, hμ, Nat.sub_add_cancel this]
    exact (Multiset.count_pos.2 hk).ne'
  · rintro ⟨m, hm, rfl⟩
    rw [Finsupp.mem_support_iff, hμ] at hm
    exact Multiset.count_ne_zero.1 hm

/-- The weight of a permutation with `μ m` cycles of length `m + 1`. -/
theorem cycleWeight_eq_prod (p : ℕ → A) :
    σ.cycleWeight p = μ.prod fun m e => p (m + 1) ^ e := by
  rw [cycleWeight_eq_prod_parts, prod_multiset_map_count, toFinset_parts hμ, prod_map]
  exact prod_congr rfl fun m _ => by rw [hμ]; rfl

/-- The lengths of the cycles add up to the number of points. -/
theorem weight_eq_card : Finsupp.weight partWeight μ = Fintype.card α := by
  rw [← σ.partition.parts_sum, sum_multiset_count, toFinset_parts hμ, sum_map,
    Finsupp.weight_apply]
  exact sum_congr rfl fun m _ => by rw [hμ]; rfl

end CycleWeight

open HeckeAlgebraB HeckeAlgebraB.ContentRep HeckeAlgebraB.Seminormal

/-- The product of the power sums belonging to the cycles of a permutation is the combination of
the Schur functions with its traces on the seminormal modules. -/
theorem cycleWeight_powerSum [DecidableEq YoungDiagram] {n : ℕ} (w : List (Fin (n - 1))) :
    (w.map (finSwap n)).prod.cycleWeight (powerSum ℚ) =
      ∑ Y ∈ LMOV.diagramsOfSize n, Matrix.blockTrace (seminormalRep (admissible_one (k := ℚ)) n
        (w.map (T _ _)).prod) YoungDiagram.Std.shape Y • schur ℚ Y := by
  have hrow : rowValue (cycleTraceFamily (K := ℚ) (powerSum ℚ)) admissible_one =
      fun j : ℕ => complete ℚ (j : ℤ) :=
    rowValue_cycleTraceFamily_eq_of_newton _ _ (complete_zero ℚ) (succ_mul_complete ℚ)
  have h := (isTraceFamily_cycleTraceFamily (K := ℚ) (powerSum ℚ)).apply_eq_sum_blockTrace
    admissible_one (w.map (T _ _)).prod
  rw [LMOV.Congruence.image_shape_eq_diagramsOfSize, hrow] at h
  refine Eq.trans ?_ (h.trans (sum_congr rfl fun Y _ => congrArg _ ?_))
  · rw [cycleTraceFamily_apply, map_list_prod, List.map_map,
      show permAlgHom ℚ n ∘ T _ _ = MonoidAlgebra.of ℚ _ ∘ finSwap n from
        funext (permAlgHom_T ℚ), ← List.map_map, ← map_list_prod]
    simp [MonoidAlgebra.coeff_single]
  · exact (JacobiTrudi.map_schur (RingHom.id _) (complete_zero ℚ)
      (fun j => (complete_succ ℚ j).symm) Y le_rfl).symm

/-- **The formula of Frobenius.** The coefficient `χ_Y(C_μ)` in the expansion of the Schur function
of `Y` in power sums is the trace on the Specht module of `Y` of a permutation with `μ m` cycles of
length `m + 1` for every `m`, fixed points being cycles of length one. -/
theorem symmetricCharacter_eq_character (Y : YoungDiagram) (σ : Perm (Fin Y.cells.card))
    {μ : ℕ →₀ ℕ} (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1)) :
    symmetricCharacter Y μ = (Y.spechtSubrep ℚ).toRepresentation.character σ := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w, (List.map (finSwap Y.cells.card) w).prod = σ := by
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure
      (show σ ∈ Submonoid.closure (Set.range (finSwap Y.cells.card)) by
        rw [closure_range_finSwap]; trivial)
    obtain ⟨w, rfl⟩ := (Set.range_list_map (finSwap Y.cells.card)).ge hl
    exact ⟨w, rfl⟩
  have h := cycleWeight_powerSum w
  rw [cycleWeight_eq_prod hμ, LMOV.prod_powerSum_eq_sum_schur
    ((weight_eq_card hμ).trans (Fintype.card_fin _))] at h
  have h := congrArg (fun f => (schurBasis ℚ).repr f Y) h
  simp only [map_sum, map_smul, ← schurBasis_apply, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, sum_ite_eq', LMOV.mem_diagramsOfSize.2 (rfl : Y.card = _), if_true] at h
  rw [h, ← trace_yrep_eq_character_aux 1 rfl ((isGeneric_iff_admissible 1).2 admissible_one) w,
    trace_yrep admissible_one, Matrix.blockTrace, sum_subtype _ fun U => mem_filter_univ U]
  exact (Fintype.sum_equiv (stdEquiv Y _) _ _ fun _ => rfl).symm

end Checks.SymmetricCharacter
