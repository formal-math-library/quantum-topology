import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Basic

/-!
# Generators of good filtrations

A filtration of a module over a polynomial ring is good if the sums of homogeneous multiples of
finitely many elements exhaust it, up to lower degrees.

## Main definitions

* `Koszul.combinations`: these sums.

## Main results

* `Koszul.isGood_of_le_combinations`
-/

open MvPolynomial

namespace Koszul

/-- The sums of homogeneous multiples of elements of given degrees. -/
def combinations (A : Type*) [CommRing A] {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin n) A) M] (β : Fin n → ℤ) (E : Finset (M × ℤ)) (m : ℤ) :
    AddSubgroup M :=
  AddSubgroup.closure {z | ∃ e ∈ E, ∃ P : MvPolynomial (Fin n) A,
    IsWeightedHomogeneous β P (m - e.2) ∧ P • e.1 = z}

variable {n : ℕ} {A M : Type*} [CommRing A] [AddCommGroup M] [Module (MvPolynomial (Fin n) A) M]
  {β : Fin n → ℤ} {K : ℤ → AddSubgroup M} {E : Finset (M × ℤ)}

/-- Such a sum has one summand for each element. -/
theorem exists_of_mem_combinations {m : ℤ} {z : M} (hz : z ∈ combinations A β E m) :
    ∃ P : E → MvPolynomial (Fin n) A, (∀ e, IsWeightedHomogeneous β (P e) (m - e.1.2)) ∧
      ∑ e, P e • e.1.1 = z := by
  classical
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨e, he, P, hP, rfl⟩ := hz
    refine ⟨Pi.single ⟨e, he⟩ P, fun e' => ?_, ?_⟩
    · obtain rfl | h := eq_or_ne e' ⟨e, he⟩
      · simpa using hP
      · simpa [h] using isWeightedHomogeneous_zero _ _ _
    · rw [Finset.sum_eq_single ⟨e, he⟩ (fun e' _ h => by simp [h]) (by simp), Pi.single_eq_same]
  | zero => exact ⟨0, fun _ => isWeightedHomogeneous_zero _ _ _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨P, hP, rfl⟩ := hy
    obtain ⟨Q, hQ, rfl⟩ := hz
    exact ⟨P + Q, fun e => (hP e).add (hQ e), by simp [add_smul, Finset.sum_add_distrib]⟩
  | neg z _ hz =>
    obtain ⟨P, hP, rfl⟩ := hz
    exact ⟨-P, fun e => (weightedHomogeneousSubmodule A β _).neg_mem (hP e), by simp⟩

/-- Homogeneous multiples of such sums. -/
theorem smul_mem_combinations {m d : ℤ} {z : M} {P : MvPolynomial (Fin n) A}
    (hP : IsWeightedHomogeneous β P d) (hz : z ∈ combinations A β E m) :
    P • z ∈ combinations A β E (m + d) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨e, he, Q, hQ, rfl⟩ := hz
    exact AddSubgroup.subset_closure ⟨e, he, P * Q, by convert hP.mul hQ using 1; ring,
      mul_smul _ _ _⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg z _ hz => rw [smul_neg]; exact neg_mem hz

/-- **Generators of a filtration**: it is good if sums of homogeneous multiples of finitely many
elements exhaust it, up to lower degrees. -/
theorem isGood_of_le_combinations (hK : Monotone K) (hK' : ∀ x, ∃ m, x ∈ K m)
    (hC : ∀ m (a : A), ∀ x ∈ K m, (C a : MvPolynomial (Fin n) A) • x ∈ K m)
    (hX : ∀ m i, ∀ x ∈ K m, (X i : MvPolynomial (Fin n) A) • x ∈ K (m + β i))
    (hE : ∀ e ∈ E, e.1 ∈ K e.2) (h : ∀ m, K m ≤ combinations A β E m ⊔ K (m - 1)) :
    IsGood A β K := by
  refine ⟨hK, hK', fun a hx => hC _ a _ hx, fun i hx => hX _ i _ hx, E.card,
    fun l => (E.equivFin.symm l).1.1, fun l => (E.equivFin.symm l).1.2, fun l => hE _ (by simp),
    fun m x hx => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (h m hx)
  obtain ⟨P, hP, rfl⟩ := exists_of_mem_combinations hy
  refine ⟨fun l => P (E.equivFin.symm l), fun l => hP _, ?_⟩
  rw [Equiv.sum_comp E.equivFin.symm fun e => P e • e.1.1, add_sub_cancel_left]
  exact hz

end Koszul
