/-
Independent classes of orders four and two in the algebraic concordance group.
-/
import Canon.Lemmas.AlgebraicConcordance.GroupMaps
import Canon.Lemmas.AlgebraicConcordance.WitnessFour
import Canon.Lemmas.AlgebraicConcordance.WitnessTwo

/-!
# Torsion families in the algebraic concordance group

The matrix families with metabolic multiples give classes of order four with independent doubles
and classes of order two independent modulo doubles.

## Main results

* `Knot.AlgebraicConcordanceGroup.exists_orderFour_classes`.
* `Knot.AlgebraicConcordanceGroup.exists_orderTwo_classes`.
-/

open Module AlgConc LinearMap.BilinForm Matrix AbstractSeifertForm

namespace Knot.AlgebraicConcordanceGroup

/-- Classes of order four whose doubles are independent. -/
theorem exists_orderFour_classes : ∃ g : ℕ → AlgebraicConcordanceGroup,
    (∀ k, (4 : ℕ) • g k = 0) ∧ ∀ s : Finset ℕ, s.Nonempty → (2 : ℕ) • ∑ k ∈ s, g k ≠ 0 := by
  classical
  obtain ⟨n, h4, h2⟩ := Witness.exists_orderFour_family
  refine ⟨fun k => mk (twistForm 1 (-(n k : ℤ))), fun k => ?_, fun s hs h => h2 s hs ?_⟩
  · have := (sum_twist_eq_zero_iff (fun _ : Fin 4 => (1 : ℤ)) fun _ => -(n k : ℤ)).2 (h4 k)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
  · refine (sum_twist_eq_zero_iff (fun _ : s × Fin 2 => (1 : ℤ)) fun i => -(n i.1 : ℤ)).1 ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rwa [Finset.sum_coe_sort s fun k => (2 : ℕ) • mk (twistForm 1 (-(n k : ℤ))), ← Finset.smul_sum]

/-- Classes of order two, no finite sum of which is a double. -/
theorem exists_orderTwo_classes : ∃ h : ℕ → AlgebraicConcordanceGroup,
    (∀ k, (2 : ℕ) • h k = 0) ∧
      ∀ s : Finset ℕ, s.Nonempty → ∀ y, (2 : ℕ) • y ≠ ∑ k ∈ s, h k := by
  classical
  obtain ⟨a, h2, hno⟩ := Witness.exists_orderTwo_family
  refine ⟨fun k => mk (twistForm (a k) (-a k)), fun k => ?_, fun s hs y hy => ?_⟩
  · have := (sum_twist_eq_zero_iff (fun _ : Fin 2 => a k) fun _ => -a k).2 (h2 k)
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
  obtain ⟨U, rfl⟩ : ∃ U, mk U = y := Quotient.mk_surjective y
  let F : s ⊕ Fin 2 → AbstractSeifertForm :=
    Sum.elim (fun i => twistForm (a i) (-a i)) fun _ => neg U
  have hF : ∑ i, mk (F i) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [F, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_coe_sort s fun k => mk (twistForm (a k) (-a k)), ← hy,
      show mk (neg U) = -mk U from rfl, ← smul_add, add_neg_cancel, smul_zero]
  set X : Matrix (Fin U.rank) (Fin U.rank) ℚ := LinearMap.BilinForm.toMatrix' (ratForm U.form)
    with hX
  have hval : ∀ x y, ratForm U.form x y = x ⬝ᵥ X *ᵥ y := fun x y => by
    rw [hX, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  have hdet : (X + Xᵀ).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (U.isAdmissible_ratForm.symm v fun w => ?_)
    have := congrArg (w ⬝ᵥ ·) hv0
    rw [dotProduct_zero, add_mulVec, dotProduct_add, ← hval, mulVec_transpose,
      dotProduct_comm w (v ᵥ* X), ← dotProduct_mulVec, ← hval] at this
    linarith
  refine hno s hs X hdet ?_
  let e : (∀ i, Fin (F i).rank → ℚ) ≃ₗ[ℚ] (((Σ _ : s, Fin 2) ⊕ (Fin U.rank ⊕ Fin U.rank)) → ℚ) :=
    { toFun := fun x => Sum.elim (fun p => x (Sum.inl p.1) p.2)
        (Sum.elim (x (Sum.inr 0)) (x (Sum.inr 1)))
      map_add' := fun x y => funext fun p => by rcases p with p | p | p <;> rfl
      map_smul' := fun r x => funext fun p => by rcases p with p | p | p <;> rfl
      invFun := fun z i => match i with
        | Sum.inl i => fun j => z (Sum.inl ⟨i, j⟩)
        | Sum.inr 0 => fun j => z (Sum.inr (Sum.inl j))
        | Sum.inr 1 => fun j => z (Sum.inr (Sum.inr j))
      left_inv := fun x => funext fun i => by
        rcases i with i | i
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun z => funext fun p => by rcases p with p | p | p <;> rfl }
  refine ((sum_eq_zero_iff F).1 hF).of_equiv e fun x y => ?_
  rw [piForm_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  show Matrix.toBilin' _ (Sum.elim _ (Sum.elim _ _)) (Sum.elim _ (Sum.elim _ _)) = _
  simp only [Matrix.toBilin'_apply', fromBlocks_mulVec, fromBlocks_neg, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sumElim_dotProduct_sumElim, neg_zero, zero_mulVec, zero_add, add_zero,
    blockDiagonal'_map _ _ Int.cast_zero, Witness.dotProduct_blockDiagonal'_mulVec, neg_mulVec]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    show _ = ratForm (twistForm (a i) (-a i)).form (x (Sum.inl i)) (y (Sum.inl i))
    rw [ratForm_twistForm]
    exact (Matrix.toBilin'_apply' _ _ _).symm
  · show _ = ratForm (neg U).form (x (Sum.inr 0)) (y (Sum.inr 0)) +
      ratForm (neg U).form (x (Sum.inr 1)) (y (Sum.inr 1))
    let u : Fin U.rank → ℚ := x (Sum.inr 0)
    let u' : Fin U.rank → ℚ := x (Sum.inr 1)
    let v : Fin U.rank → ℚ := y (Sum.inr 0)
    let v' : Fin U.rank → ℚ := y (Sum.inr 1)
    rw [ratForm_neg]
    change Sum.elim u u' ⬝ᵥ Sum.elim (-(X *ᵥ v)) (-(X *ᵥ v')) = _
    rw [sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_neg]
    exact congrArg₂ (· + ·) (congrArg Neg.neg (hval _ _).symm) (congrArg Neg.neg (hval _ _).symm)

end Knot.AlgebraicConcordanceGroup
