import Canon.Lemmas.Cluster.ToricSeedMutation

/-!
# A quantum seed with two exchangeable indices

Everything here is a helper; no notion of the library is defined in this file.

The sum of the entries of the exchange matrix of a pair depends only on its quantum seed, so it
tells quantum seeds apart.  For the pair below, with two exchangeable indices that do not
interact, it takes four different values on the four seeds reached by the mutations.

## Main definitions and results

* `Cluster.ToricSeed.Labelling.sum_B_eq_of_toSeed_eq`: the invariant.
* `Cluster.ToricSeed.Labelling.twoColumns`: the pair with the columns `e₂` and `2 • e₃`.
-/

namespace Cluster.ToricSeed.Labelling

open Skein Matrix

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The sum of the entries of the exchange matrix of a pair depends only on its quantum seed. -/
theorem sum_B_eq_of_toSeed_eq {S T : Labelling ω ι} (h : S.toSeed = T.toSeed) :
    ∑ i, ∑ j, S.B i j = ∑ i, ∑ j, T.B i j := by
  obtain ⟨σ, -, hex, hB⟩ := toSeed_eq_iff.1 h
  exact Fintype.sum_equiv σ _ _ fun i =>
    Fintype.sum_equiv (σ.subtypeEquiv fun j => (hex j).symm) _ _ fun j => (hB i j _ rfl).symm

/-- The skew-symmetric matrix that pairs the index `0` with `2` and the index `1` with `3`. -/
def twoColumnsForm : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The matrix `twoColumnsForm` is skew-symmetric. -/
theorem twoColumnsForm_skew (i j : Fin 4) : twoColumnsForm i j = -twoColumnsForm j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The pair of the standard frame of `twoColumnsForm`, the exchangeable indices `0` and `1` and
the columns `e₂` and `2 • e₃`. -/
noncomputable def twoColumns : Labelling (TorusModel.form twoColumnsForm) (Fin 4) :=
  standard _ twoColumnsForm_skew {0, 1}
    (Matrix.of fun i j => (!![0, 0; 0, 0; 1, 0; 0, 2] : Matrix (Fin 4) (Fin 2) ℤ) i
      (if (j : Fin 4) = 0 then 0 else 1))
    (fun j => if (j : Fin 4) = 0 then 1 else 2) (by decide) (by decide)

/-- The index `0` is exchangeable in `twoColumns`. -/
theorem zero_mem_ex_twoColumns : (0 : Fin 4) ∈ twoColumns.ex := Finset.mem_insert_self 0 _

/-- The index `1` is exchangeable in `twoColumns`. -/
theorem one_mem_ex_twoColumns : (1 : Fin 4) ∈ twoColumns.ex :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)

/-- The entries of the exchange matrix of `twoColumns` sum to `3`. -/
theorem sum_B_twoColumns : ∑ i, ∑ j, twoColumns.B i j = 3 := by decide

/-- After one mutation of `twoColumns` the entries sum to `1` or to `-1`. -/
theorem sum_B_mutate_twoColumns (k : twoColumns.ex) :
    ∑ i, ∑ j, (twoColumns.mutate k).B i j = 1 ∨ ∑ i, ∑ j, (twoColumns.mutate k).B i j = -1 := by
  change ∑ i, ∑ j : twoColumns.ex, matrixMutation (fun l : twoColumns.ex => (l : Fin 4))
    twoColumns.B k i j = 1 ∨ ∑ i, ∑ j : twoColumns.ex,
      matrixMutation (fun l : twoColumns.ex => (l : Fin 4)) twoColumns.B k i j = -1
  revert k
  decide

/-- After the mutations of `twoColumns` at `0` and then at `1` the entries sum to `-3`. -/
theorem sum_B_mutate_mutate_twoColumns :
    ∑ i, ∑ j, ((twoColumns.mutate ⟨0, zero_mem_ex_twoColumns⟩).mutate
      (⟨1, one_mem_ex_twoColumns⟩ : twoColumns.ex)).B i j = -3 := by
  change ∑ i, ∑ j : twoColumns.ex, matrixMutation (fun l : twoColumns.ex => (l : Fin 4))
    (matrixMutation (fun l : twoColumns.ex => (l : Fin 4)) twoColumns.B
      ⟨0, zero_mem_ex_twoColumns⟩) ⟨1, one_mem_ex_twoColumns⟩ i j = _
  decide

end Cluster.ToricSeed.Labelling
