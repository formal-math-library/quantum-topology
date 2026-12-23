/-
Independent classes of infinite order in the algebraic concordance group.
-/
import Canon.Knot.AlgebraicConcordanceGroup.Proofs.WitnessInfinite
import Canon.Lemmas.AlgebraicConcordance.GroupMaps

/-!
# Classes of infinite order

The genus one matrices with rows `1, 1` and `0, k + 1` give linearly independent classes.
-/

open Module AlgConc LinearMap.BilinForm Matrix AbstractSeifertForm

namespace Knot.AlgebraicConcordanceGroup

/-- Linearly independent classes. -/
theorem exists_infiniteOrder_classes :
    ∃ f : ℕ → AlgebraicConcordanceGroup, LinearIndependent ℤ f := by
  classical
  refine ⟨fun k => mk (twistForm 1 ((k : ℤ) + 1)), linearIndependent_iff'.2 fun s c hc => ?_⟩
  refine Witness.eq_zero_of_hasMetaboliser_combination s c ?_
  let F : (Σ k : s, Fin (c k).natAbs) → AbstractSeifertForm := fun p =>
    if 0 ≤ c p.1 then twistForm 1 ((p.1 : ℕ) + 1) else neg (twistForm 1 ((p.1 : ℕ) + 1))
  have hF : ∑ p, mk (F p) = 0 := by
    rw [← hc, Fintype.sum_sigma, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 0 ≤ c k
    · simp only [F, if_pos hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg hk]
    · simp only [F, if_neg hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← natCast_zsmul, show mk (neg (twistForm 1 ((k : ℕ) + 1))) =
        -mk (twistForm 1 ((k : ℕ) + 1)) from rfl, zsmul_neg, ← neg_zsmul]
      congr 1
      omega
  have hr : ∀ p, (F p).rank = 2 := fun p => by
    by_cases hk : 0 ≤ c p.1
    · simp only [F, if_pos hk]; rfl
    · simp only [F, if_neg hk]; rfl
  let e : (∀ p, Fin (F p).rank → ℚ) ≃ₗ[ℚ]
      ((Σ _ : (Σ k : s, Fin (c k).natAbs), Fin 2) → ℚ) :=
    { toFun := fun x q => x q.1 (finCongr (hr q.1).symm q.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z p j => z ⟨p, finCongr (hr p) j⟩
      left_inv := fun x => funext fun p => funext fun j => rfl
      right_inv := fun z => funext fun q => rfl }
  refine ((sum_eq_zero_iff F).1 hF).of_equiv e fun x y => ?_
  rw [piForm_apply, Matrix.toBilin'_apply', blockDiagonal'_map _ _ Int.cast_zero,
    Witness.dotProduct_blockDiagonal'_mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  have key : ∀ (W : AbstractSeifertForm) (hW : W.rank = 2),
      (W = twistForm 1 ((p.1 : ℕ) + 1) ∧ (c p.1).sign • Witness.twist 1 ((p.1 : ℕ) + 1) =
          Witness.twist 1 ((p.1 : ℕ) + 1) ∨
        W = neg (twistForm 1 ((p.1 : ℕ) + 1)) ∧
          (c p.1).sign • Witness.twist 1 ((p.1 : ℕ) + 1) = -Witness.twist 1 ((p.1 : ℕ) + 1)) →
      ∀ u v : Fin W.rank → ℚ, (fun j => u (finCongr hW.symm j)) ⬝ᵥ
          (((c p.1).sign • Witness.twist 1 ((p.1 : ℕ) + 1)).map (Int.cast : ℤ → ℚ)) *ᵥ
            (fun j => v (finCongr hW.symm j)) = ratForm W.form u v := by
    rintro W hW (⟨rfl, hs⟩ | ⟨rfl, hs⟩) u v
    · rw [hs, ratForm_twistForm]
      exact (Matrix.toBilin'_apply' _ _ _).symm
    · rw [hs, ratForm_neg, ratForm_twistForm,
        show (-Witness.twist 1 ((p.1 : ℕ) + 1)).map (Int.cast : ℤ → ℚ) =
          -(Witness.twist 1 ((p.1 : ℕ) + 1)).map Int.cast by ext i j; simp,
        neg_mulVec, dotProduct_neg]
      exact congrArg Neg.neg (Matrix.toBilin'_apply' _ _ _).symm
  refine key (F p) (hr p) ?_ (x p) (y p)
  have hpos : c p.1 ≠ 0 := fun h0 => by
    have := p.2.2
    simp [h0] at this
  by_cases hk : 0 ≤ c p.1
  · exact Or.inl ⟨if_pos hk, by rw [Int.sign_eq_one_of_pos (by omega), one_smul]⟩
  · exact Or.inr ⟨if_neg hk, by rw [Int.sign_eq_neg_one_of_neg (by omega), neg_one_smul]⟩

end Knot.AlgebraicConcordanceGroup
