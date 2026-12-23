/-
The fibres of the slice and the order of the eigenvalues.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.BlockPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fibres of the slice over unordered eigenvalues

Every tuple of `2 n` complex numbers is the tuple of eigenvalues of a matrix of the slice, up to a
shift, repeated numbers included.  So the fibre over a tuple determines the numbers of the tuple,
less their mean, as a multiset, and is determined by it: two fibres are equal if these multisets
are, and disjoint otherwise.
-/

open Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith

namespace Checks.SliceFibres

variable {n : ℕ}

/-- The numbers of a tuple less their mean, without an order. -/
noncomputable def normalised (μ : Fin (2 * n) → ℂ) : Multiset ℂ :=
  Finset.univ.val.map fun k => μ k - (∑ j, μ j) / (2 * n)

/-- A point lies in the fibre when its eigenvalues, with multiplicities, are the numbers of the
tuple less their mean. -/
theorem mem_fibre_iff_roots (μ : Fin (2 * n) → ℂ) (y : Slice n) :
    y ∈ fibre n μ ↔ (sliceMatrix y).charpoly.roots = normalised μ := by
  have h : (∏ k, (X - C (μ k - (∑ j, μ j) / (2 * n)))).roots = normalised μ := by
    refine Eq.trans ?_ (roots_multiset_prod_X_sub_C (normalised μ))
    rw [normalised, Multiset.map_map]
    rfl
  refine ⟨fun hy => (congrArg roots hy).trans h, fun hy => ?_⟩
  change _ = _
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _), hy, normalised,
    Multiset.map_map]
  rfl

/-- A complex polynomial of degree at most `2 m` is the product of two of degree at most `m`. -/
theorem exists_mul_eq (m : ℕ) {Q : ℂ[X]} (hQ : Q.natDegree ≤ 2 * m) :
    ∃ A B : ℂ[X], A * B = Q ∧ A.natDegree ≤ m ∧ B.natDegree ≤ m := by
  have hd : ∀ l : List ℂ, (l.map fun a => X - C a).prod.natDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact natDegree_mul_le.trans (add_le_add (natDegree_X_sub_C a).le ih)
  refine ⟨C Q.leadingCoeff * ((Q.roots.toList.take m).map fun a => X - C a).prod,
    ((Q.roots.toList.drop m).map fun a => X - C a).prod, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← List.prod_append, ← List.map_append, List.take_append_drop]
    conv_rhs => rw [(IsAlgClosed.splits Q).eq_prod_roots, ← Q.roots.coe_toList]
    rfl
  · exact (natDegree_C_mul_le _ _).trans ((hd _).trans (List.length_take_le _ _))
  · refine (hd _).trans ?_
    have := Q.card_roots'
    rw [List.length_drop, Multiset.length_toList]
    omega

/-- **Every fibre has a point**, also when eigenvalues are repeated. -/
theorem nonempty_fibre (μ : Fin (2 * n) → ℂ) : (fibre n μ).Nonempty := by
  rcases n with _ | n
  · exact ⟨0, by simp [fibre]⟩
  set P : ℂ[X] := ∏ k, (X - C (μ k - (∑ j, μ j) / (2 * (n + 1 : ℕ)))) with hP
  have hm : P.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hdeg : P.natDegree = 2 * (n + 1) := by
    rw [hP, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun k _ => natDegree_X_sub_C _]
    simp
  have h1 : P.coeff (2 * n + 1) = 0 := by
    have h := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (2 * (n + 1))))
      (fun k => μ k - (∑ j, μ j) / (2 * (n + 1 : ℕ))) (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine h.trans ?_
    rw [neg_eq_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    field_simp
    ring
  have h2 : (X ^ (2 * (n + 1)) - P).natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [coeff_sub, coeff_X_pow]
    rcases (show k = 2 * n + 1 ∨ k = 2 * (n + 1) ∨ 2 * (n + 1) < k by omega) with h | h | h
    · rw [h, h1, if_neg (by omega), sub_zero]
    · have h3 : P.coeff (2 * (n + 1)) = 1 := hdeg ▸ hm
      rw [h, h3, if_pos rfl, sub_self]
    · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ h), sub_zero]
  obtain ⟨A, B, hAB, hA, hB⟩ := exists_mul_eq n h2
  have h3 : ∀ {D : ℂ[X]}, D.natDegree ≤ n → D.degree < (n + 1 : ℕ) := fun h =>
    (degree_le_of_natDegree_le h).trans_lt (Nat.cast_lt.2 n.lt_succ_self)
  obtain ⟨y, hy⟩ := exists_tail_eq (n := n + 1) (T := !![0, A; B, 0]) (fun a b => by
    fin_cases a <;> fin_cases b
    exacts [h3 (by simp), h3 hA, h3 hB, h3 (by simp)]) (by simp)
  refine ⟨y, (charpoly_sliceMatrix y).trans ?_⟩
  rw [blockPolynomial, hy, Matrix.det_fin_two]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.diagonal_apply_ne _ zero_ne_one, Matrix.diagonal_apply_ne _ one_ne_zero]
  rw [sub_zero, ← pow_add, ← two_mul, zero_sub, zero_sub, neg_mul_neg, hAB, sub_sub_cancel]

/-- **The fibre depends on the eigenvalues as an unordered tuple**, and on nothing less: two tuples
have one fibre exactly when they have the same numbers less their means, with multiplicities. -/
theorem fibre_eq_fibre_iff (μ ν : Fin (2 * n) → ℂ) :
    fibre n μ = fibre n ν ↔ normalised μ = normalised ν := by
  refine ⟨fun h => ?_, fun h => Set.ext fun y => ?_⟩
  · obtain ⟨y, hy⟩ := nonempty_fibre μ
    exact ((mem_fibre_iff_roots μ y).1 hy).symm.trans ((mem_fibre_iff_roots ν y).1 (h ▸ hy))
  · rw [mem_fibre_iff_roots, mem_fibre_iff_roots, h]

/-- The order of the eigenvalues plays no part. -/
theorem fibre_comp_perm (μ : Fin (2 * n) → ℂ) (σ : Equiv.Perm (Fin (2 * n))) :
    fibre n (μ ∘ σ) = fibre n μ := by
  refine (fibre_eq_fibre_iff _ _).2 ?_
  have h : ∑ j, (μ ∘ σ) j = ∑ j, μ j := Equiv.sum_comp σ μ
  have h' := congrArg (Multiset.map fun k => μ k - (∑ j, μ j) / (2 * n))
    (Multiset.map_univ_val_equiv σ)
  rw [Multiset.map_map] at h'
  rw [normalised, h]
  exact h'

/-- Fibres that are not equal are disjoint. -/
theorem disjoint_fibre (μ ν : Fin (2 * n) → ℂ) (h : normalised μ ≠ normalised ν) :
    Disjoint (fibre n μ) (fibre n ν) :=
  Set.disjoint_left.2 fun y hy hy' =>
    h (((mem_fibre_iff_roots μ y).1 hy).symm.trans ((mem_fibre_iff_roots ν y).1 hy'))

/-- Without eigenvalues the fibre is the slice, which has one point. -/
theorem fibre_zero_eq (μ : Fin (2 * 0) → ℂ) : fibre 0 μ = {0} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨by simp [fibre], fun _ _ =>
    Subtype.ext (PiLp.ext fun p => p.1.elim0)⟩

end Checks.SliceFibres
