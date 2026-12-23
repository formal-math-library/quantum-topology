import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.Cluster.XMutationModel

/-!
# The coordinates `B` and `X` of the variety with principal coefficients

Goncharov and Shen mutate pairs of dual coordinates `B i` and `X i` and pass to `A i = 1 / B i`
and to the coefficients `X i * ∏ j, B j ^ ε i j`.  In these the mutations of the pairs become those
of `Cluster.principalARun`.

* `Checks.PrincipalMutation.principalAMutation_eq`: one mutation.
* `Checks.PrincipalMutation.principalARun_eq`: a sequence of mutations.
-/

open Cluster

namespace Checks.PrincipalMutation

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- The new `B k`: the product of the `B j ^ [-ε k j]₊` over `B k * (1 + X k)`.  The other `B i`
are kept. -/
def mutateB (ε : Matrix I I ℤ) (k : I) (B X : I → K) : I → K :=
  Function.update B k ((∏ j, B j ^ (-ε k j).toNat) / (B k * (1 + X k)))

/-- The coordinates `A i = 1 / B i` and the coefficients `X i * ∏ j, B j ^ ε i j`. -/
def principalCoordinates (ε : Matrix I I ℤ) (B X : I → K) : I ⊕ I → K :=
  Sum.elim (fun i => (B i)⁻¹) fun i => X i * ∏ j, B j ^ ε i j

/-- A monomial after a change of the variable `k`. -/
theorem prod_update_zpow {B : I → K} {k : I} (hk : B k ≠ 0) (b : K) (e : I → ℤ) :
    ∏ j, Function.update B k b j ^ e j = (b / B k) ^ e k * ∏ j, B j ^ e j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => B j ^ e j) (Finset.mem_univ k), ← mul_assoc, ← mul_zpow,
    div_mul_cancel₀ _ hk, Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- **One mutation**: in the coordinates `A` and the coefficients, the mutation of the `B i` with
the cluster Poisson mutation of the `X i` is the mutation of `A_prin`. -/
theorem principalAMutation_eq {ε : Matrix I I ℤ} {k : I} (hk : ε k k = 0) {B X : I → K}
    (hB : ∀ i, B i ≠ 0) (hX : X k ≠ 0) (h1 : 1 + X k ≠ 0) :
    principalAMutation ε k (principalCoordinates ε B X) =
      principalCoordinates (matrixMutation id ε k) (mutateB ε k B X) (xMutationValue ε k X) := by
  set P := ∏ j, B j ^ (ε k j).toNat with hP
  set N := ∏ j, B j ^ (-ε k j).toNat with hN
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hB j)
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hB j)
  have hPN : ∏ j, B j ^ ε k j = P / N := by
    rw [hP, hN, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hB j), Int.toNat_sub_toNat_neg]
  have hBk := hB k
  ext (i | i)
  · by_cases hi : i = k
    · subst hi
      simp only [principalAMutation, principalCoordinates, Sum.elim_inl, Sum.elim_inr, mutateB,
        Function.update_self, inv_pow, Finset.prod_inv_distrib, hPN, ← hP, ← hN, inv_inv]
      field_simp
      ring
    · simp [principalAMutation, principalCoordinates, mutateB, hi]
  · simp only [principalAMutation, principalCoordinates, Sum.elim_inr, mutateB, ← hN]
    rw [prod_update_zpow hBk]
    by_cases hi : i = k
    · subst hi
      simp [xMutationValue, matrixMutation, hk, mul_comm]
    · have hek : matrixMutation id ε k i k = -ε i k := by simp [matrixMutation]
      rw [if_neg hi, hPN, hek]
      have hm : ∀ j, matrixMutation id ε k i j = ε i j + (if j = k then -2 * ε i k else 0) +
          ((if 0 ≤ ε i k then ε k j else -ε k j).toNat : ℤ) * ε i k := by
        intro j
        by_cases hj : j = k
        · subst hj
          simp [matrixMutation, hk]
          ring
        simp only [matrixMutation, Matrix.of_apply, id_eq, hi, hj, or_self, if_false, add_zero]
        congr 1
        refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
        split_ifs with ha
        · rw [abs_of_nonneg ha]
          rcases le_total 0 (ε k j) with hb | hb
          · rw [abs_of_nonneg hb, Int.toNat_of_nonneg hb]
            ring
          · rw [abs_of_nonpos hb, Int.toNat_of_nonpos hb]
            simp
        · rw [abs_of_neg (not_le.1 ha)]
          rcases le_total 0 (ε k j) with hb | hb
          · rw [abs_of_nonneg hb, Int.toNat_of_nonpos (neg_nonpos.2 hb)]
            simp
          · rw [abs_of_nonpos hb, Int.toNat_of_nonneg (neg_nonneg.2 hb)]
            ring
      have hprod : ∏ j, B j ^ matrixMutation id ε k i j = (∏ j, B j ^ ε i j) *
          B k ^ (-2 * ε i k) * (if 0 ≤ ε i k then P else N) ^ ε i k := by
        simp only [hm, zpow_add₀ (hB _), Finset.prod_mul_distrib]
        congr 1
        · congr 1
          rw [Finset.prod_eq_single k (fun j _ hj => by simp [hj]) (by simp), if_pos rfl]
        · simp only [zpow_mul, Finset.prod_zpow, zpow_natCast]
          split_ifs <;> rfl
      rw [hprod, xMutationValue, if_neg hi]
      have key : ∀ (n : ℤ) (u c D Q : K), u ^ (-n) * (c ^ (-n) * (Q * B k ^ (-2 * n) * D ^ n)) =
          Q * (u⁻¹ * c⁻¹ * (B k ^ (-2 : ℤ)) * D) ^ n := fun n u c D Q => by
        rw [mul_zpow, mul_zpow, mul_zpow, inv_zpow', inv_zpow', ← zpow_mul]
        ring
      rw [mul_assoc (X i), mul_assoc (X i), key]
      rcases lt_trichotomy (ε i k) 0 with ha | ha | ha
      · rw [if_neg ha.not_ge, Int.sign_eq_neg_one_of_neg ha, Int.toNat_of_nonpos ha.le, neg_neg,
          zpow_one, pow_zero, show (1 + X k)⁻¹ * (N / (B k * (1 + X k)) / B k)⁻¹ *
            B k ^ (-2 : ℤ) * N = 1 by field_simp, one_zpow]
      · simp [ha]
      · have h2 : X k + 1 ≠ 0 := by rwa [add_comm]
        rw [if_pos ha.le, Int.sign_eq_one_of_pos ha, ← zpow_natCast, Int.toNat_of_nonneg ha.le,
          show (1 + X k ^ (-1 : ℤ))⁻¹ * (N / (B k * (1 + X k)) / B k)⁻¹ * B k ^ (-2 : ℤ) * P =
            X k * (P / N) by field_simp; ring]

/-- **A sequence of mutations**: for the dual coordinates `B l`, `X l` of seeds with the matrices
`E l`, each mutated from the one before at `ks l`, the cluster transformation of `A_prin` carries
the first variables and coefficients to the last ones. -/
theorem principalARun_eq (n : ℕ) {ks : ℕ → I} {E : ℕ → Matrix I I ℤ} {B X : ℕ → I → K}
    (h0 : ∀ i j, E 0 i j = -E 0 j i) (hE : ∀ l < n, E (l + 1) = matrixMutation id (E l) (ks l))
    (hB : ∀ l < n, B (l + 1) = mutateB (E l) (ks l) (B l) (X l))
    (hX : ∀ l < n, X (l + 1) = xMutationValue (E l) (ks l) (X l))
    (hne : ∀ l < n, (∀ i, B l i ≠ 0) ∧ X l (ks l) ≠ 0 ∧ 1 + X l (ks l) ≠ 0) :
    principalARun (E 0) ((List.range n).map ks) (principalCoordinates (E 0) (B 0) (X 0)) =
      principalCoordinates (E n) (B n) (X n) := by
  induction n generalizing ks E B X with
  | zero => rfl
  | succ n ih =>
    have hk : E 0 (ks 0) (ks 0) = 0 := by have := h0 (ks 0) (ks 0); omega
    obtain ⟨h1, h2, h3⟩ := hne 0 n.succ_pos
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, principalARun,
      principalAMutation_eq hk h1 h2 h3, ← hE 0 n.succ_pos, ← hB 0 n.succ_pos, ← hX 0 n.succ_pos]
    exact ih (ks := fun l => ks (l + 1)) (E := fun l => E (l + 1)) (B := fun l => B (l + 1))
      (X := fun l => X (l + 1))
      (fun i j => by rw [hE 0 n.succ_pos, XMutationModel.matrixMutation_skew h0])
      (fun l hl => hE _ (Nat.succ_lt_succ hl)) (fun l hl => hB _ (Nat.succ_lt_succ hl))
      (fun l hl => hX _ (Nat.succ_lt_succ hl)) fun l hl => hne _ (Nat.succ_lt_succ hl)

end Checks.PrincipalMutation
