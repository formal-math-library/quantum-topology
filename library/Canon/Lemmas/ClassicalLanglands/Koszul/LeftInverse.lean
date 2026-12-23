import Canon.Lemmas.ClassicalLanglands.Koszul.Peel

/-!
# Koszul complexes of operators with left inverses

Let commuting operators have left inverses, each of which commutes with the other operators, like
multiplications with the variables of a polynomial ring.  Then their Koszul complex has cohomology
in the top degree only.

## Main results

* `Koszul.exists_deriv_eq_of_leftInverse`: cocycles without top component are coboundaries.
-/

open CochainComplex

namespace Koszul

variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : Fin n → Module.End R M}

/-- If an operator has a left inverse that commutes with the others, cocycles are cohomologous to
cocycles on the sets which contain its index. -/
theorem sub_deriv_contract {i : Fin n} {q : M →+ M} (hq : ∀ x, q (f i x) = x)
    (hqf : ∀ j ≠ i, ∀ x, q (f j x) = f j (q x)) {a : Finset (Fin n) → M} (ha : deriv f a = 0)
    (t : Finset (Fin n)) : a t - deriv f (fun u => q (contract (R := R) i a u)) t =
      if i ∈ t then a t - f i (q (a t)) else 0 := by
  have h1 := congrArg q (deriv_contract_add f i a t)
  rw [ha, map_zero, Pi.zero_apply, add_zero, hq] at h1
  have h2 (j : Fin n) (hj : j ≠ i) : q (koszulSign t j • f j (contract (R := R) i a (t.erase j))) =
      koszulSign t j • f j (q (contract (R := R) i a (t.erase j))) := by
    rw [map_zsmul, hqf j hj]
  have h3 : a t - deriv f (fun u => q (contract (R := R) i a u)) t =
      ∑ j ∈ t, (q (koszulSign t j • f j (contract (R := R) i a (t.erase j))) -
        koszulSign t j • f j (q (contract (R := R) i a (t.erase j)))) := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← deriv_apply, h1, deriv_apply]
  rw [h3]
  split_ifs with hi
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => sub_eq_zero.2 (h2 j hj),
      contract_of_notMem (Finset.notMem_erase i t), Finset.insert_erase hi]
    simp only [map_zsmul, hq, smul_smul, koszulSign_mul_self, one_smul]
  · exact Finset.sum_eq_zero fun j hj => sub_eq_zero.2 (h2 j fun h => hi (h ▸ hj))

/-- **The Koszul complex of commuting operators with left inverses**, each of which commutes with
the other operators, has cohomology in the top degree only. -/
theorem exists_deriv_eq_of_leftInverse (hf : ∀ i j, Commute (f i) (f j)) {q : Fin n → M →+ M}
    (hq : ∀ i x, q i (f i x) = x) (hqf : ∀ i, ∀ j ≠ i, ∀ x, q i (f j x) = f j (q i x))
    {a : Finset (Fin n) → M} (ha : deriv f a = 0) (hu : a Finset.univ = 0) :
    ∃ b, deriv f b = a := by
  suffices h : ∀ s : Finset (Fin n), ∃ b, ∀ t, ¬ s ⊆ t ∨ t = .univ → a t - deriv f b t = 0 by
    obtain ⟨b, hb⟩ := h .univ
    exact ⟨b, funext fun t => (sub_eq_zero.1 (hb t (by
      rw [Finset.univ_subset_iff]; exact ne_or_eq t .univ))).symm⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun t ht => by
      rw [map_zero, Pi.zero_apply, sub_zero, ht.resolve_left fun h => h t.empty_subset, hu]⟩
  | insert i s hi ih =>
    obtain ⟨b, hb⟩ := ih
    have h0 : deriv f (a - deriv f b) = 0 := by
      rw [map_sub, ha, deriv_deriv hf, sub_zero]
    refine ⟨b + fun u => q i (contract (R := R) i (a - deriv f b) u), fun t ht => ?_⟩
    rw [map_add, Pi.add_apply, ← sub_sub]
    refine (sub_deriv_contract (hq i) (hqf i) h0 t).trans ?_
    split_ifs with hit
    · rw [Pi.sub_apply, hb t (by
        rw [Finset.insert_subset_iff] at ht; tauto), map_zero, map_zero, sub_zero]
    · rfl

/-- The values of the operators are those of coboundaries in the top degree. -/
theorem exists_deriv_univ_eq (f : Fin n → Module.End R M) (b : Fin n → M) :
    ∃ c, deriv f c .univ = ∑ i, f i (b i) := by
  have h : Function.Injective fun i : Fin n => Finset.univ.erase i := fun i j h =>
    Finset.erase_injOn _ (Finset.mem_univ i) (Finset.mem_univ j) h
  refine ⟨Function.extend (fun i => Finset.univ.erase i) (fun i => koszulSign .univ i • b i) 0, ?_⟩
  rw [deriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.extend_apply, map_zsmul, smul_smul, koszulSign_mul_self, one_smul]

end Koszul
