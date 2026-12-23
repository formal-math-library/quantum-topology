import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.FoamCategories.Webster.Proofs.StandardCount
import Canon.Lemmas.FloerLinks.Webster.MinusculePath

/-!
# Graded dimensions of the algebra of one minuscule red strand

For one red strand with a minuscule label the diagrams between two blocks of black strands form a
line in degree zero when both blocks are paths of the label with the same labels, and vanish
otherwise.

## Main statements

* `FloerLinks.Webster.blockDim_minuscule`: these dimensions.
* `FloerLinks.Webster.blockDim_self_eq_zero`: a block that is no path has no diagrams to
  itself.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (gdim corner)
open LaurentPolynomial (T)
open scoped Classical

universe u v

variable {I : Type u} {C : _root_.QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (P : KLRParameters C.toOther k) {μ : I → ℕ}

/-- A line in degree zero between paths, nothing otherwise. -/
def minusculeDim (C : _root_.QuantumGroup.CartanDatum I) (μ : I → ℕ) (B B' : List I) :
    LaurentPolynomial ℤ :=
  if IsPath C (fun i => (μ i : ℤ)) B ∧ IsPath C (fun i => (μ i : ℤ)) B' ∧ B'.Perm B then 1 else 0

/-- The diagrams with a vanishing idempotent at an end vanish. -/
theorem gdim_eq_zero_of_e_eq_zero {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}
    {w z : Triple ν ℓ}
    (h : TensorProductAlgebra.e P lam w = 0 ∨ TensorProductAlgebra.e P lam z = 0) :
    gdim P lam w z = 0 := by
  refine LaurentPolynomial.ext fun n => ?_
  rw [TensorProductAlgebra.coeff_gdim,
    show corner P lam w z n = ⊥ from eq_bot_iff.2 fun y hy => by
      rcases h with h | h
      · rw [Submodule.mem_bot, ← hy.2.1, h, zero_mul]
      · rw [Submodule.mem_bot, ← hy.2.2, h, mul_zero],
    finrank_bot]
  rfl

/-- An idempotent without diagrams to itself vanishes. -/
theorem e_eq_zero_of_gdim_eq_zero {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ} {w : Triple ν ℓ}
    (h : gdim P lam w w = 0) : TensorProductAlgebra.e P lam w = 0 := by
  have h0 : Module.finrank k (corner P lam w w 0) = 0 := by
    have := congrArg (fun p => p.coeff 0) h
    simpa [TensorProductAlgebra.coeff_gdim] using this
  have hb : corner P lam w w 0 = ⊥ := Submodule.finrank_eq_zero.1 h0
  exact (Submodule.mem_bot k).1 (hb ▸ (⟨TensorProductAlgebra.e_mem_degreePiece P lam w,
    TensorProductAlgebra.e_mul_self P lam w, TensorProductAlgebra.e_mul_self P lam w⟩ :
      TensorProductAlgebra.e P lam w ∈ corner P lam w w 0))

/-- A block without diagrams to itself has none to or from any block. -/
theorem blockDim_eq_zero_of_self {B B' : List I}
    (h : blockDim P μ B B = 0 ∨ blockDim P μ B' B' = 0) : blockDim P μ B B' = 0 := by
  by_cases hp : (B' : Multiset I) = B
  · rw [blockDim, dif_pos hp]
    refine gdim_eq_zero_of_e_eq_zero P (h.imp (fun h => e_eq_zero_of_gdim_eq_zero P ?_)
      fun h => e_eq_zero_of_gdim_eq_zero P ?_)
    · rwa [blockDim, dif_pos rfl] at h
    · rwa [← blockDim_eq (B := B') (B' := B') _ _ rfl rfl]
  · exact blockDim_eq_zero hp

/-- A power of `q` other than the unit is not one. -/
theorem one_sub_T_ne_zero {n : ℤ} (hn : n ≠ 0) : (1 : LaurentPolynomial ℤ) - T n ≠ 0 := fun h => by
  have h1 := congrArg (fun p => p.coeff 0) (sub_eq_zero.1 h)
  simp [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, hn] at h1

/-- The coefficients of the dimension between two blocks are natural numbers. -/
theorem coeff_blockDim_nonneg (B B' : List I) (n : ℤ) : 0 ≤ (blockDim P μ B B').coeff n := by
  unfold blockDim
  split
  · rw [TensorProductAlgebra.coeff_gdim]
    exact Int.natCast_nonneg _
  · simp

variable (hμ : IsMinusculeWeight C fun i => (μ i : ℤ))
include hμ

/-- The recursion at the last strand of a path: the sum over the strands of its label on the
other side that leave a path of the values of the weights in front of them. -/
theorem blockDim_append_eq (B B' : List I) (j : I) (hp : B'.Perm (B ++ [j]))
    (ih : ∀ V, blockDim P μ B V = minusculeDim C μ B V) (hB : IsPath C (fun i => (μ i : ℤ)) B) :
    blockDim P μ (B ++ [j]) B' =
      (∑ p ∈ Finset.range B'.length, if B'[p]? = some j ∧ IsPath C (fun i => (μ i : ℤ))
          (B'.eraseIdx p)
          then pathWeight C (fun i => (μ i : ℤ)) (B'.take p) j else 0) •
        T ((C.d j : ℤ) * (pathWeight C (fun i => (μ i : ℤ)) B j - 1)) := by
  have hrec := one_sub_mul_blockDim (P := P) μ j B B'
  simp only [QuantumGroup.CartanDatum.toOther_d] at hrec
  refine mul_left_cancel₀ (one_sub_T_ne_zero (n := 2 * (C.d j : ℤ))
    (by have := C.d_pos j; omega)) (hrec.trans ?_)
  rw [removeFromBlock, Finset.sum_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hj : B'[p]? = some j
  swap
  · rw [if_neg hj, if_neg fun h => hj h.1, zero_smul, mul_zero]
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
  have hperm : (B'.eraseIdx p).Perm B := by
    have h1 := (List.getElem_cons_eraseIdx_perm hlt).trans (hp.trans
      (List.perm_append_singleton j B))
    rw [he] at h1
    exact h1.cons_inv
  rw [if_pos hj, ih, minusculeDim]
  by_cases hV : IsPath C (fun i => (μ i : ℤ)) (B'.eraseIdx p)
  swap
  · rw [if_neg fun h => hV h.2.1, if_neg fun h => hV h.2, zero_smul, mul_zero, mul_zero]
  rw [if_pos ⟨hB, hV, hperm⟩, if_pos ⟨hj, hV⟩, mul_one]
  have hc : IsMinusculeWeight C (pathWeight C (fun i => (μ i : ℤ)) (B'.take p)) := by
    have hV' := hV
    rw [List.eraseIdx_eq_take_drop_succ] at hV'
    exact IsPath.minuscule hμ fun A i R e =>
      hV' A i (R ++ B'.drop (p + 1)) (by rw [e]; simp)
  have hW : pathWeight C (fun i => (μ i : ℤ)) B j = pathWeight C (fun i => (μ i : ℤ)) (B'.take p)
      j - ((B'.drop (p + 1)).map (C.cartan j)).sum := by
    rw [← pathWeight_perm hperm, List.eraseIdx_eq_take_drop_succ, pathWeight_append]
  simp only [symmetriser, QuantumGroup.CartanDatum.toOther_a,
    QuantumGroup.CartanDatum.toOther_d]
  set c := pathWeight C (fun i => (μ i : ℤ)) (B'.take p) j with hcdef
  set S := ((B'.drop (p + 1)).map (C.cartan j)).sum with hS
  rw [show 2 * (μ j : ℤ) - 2 * ((B'.take p).map (C.cartan j)).sum = 2 * c by
    simp only [hcdef, pathWeight]; ring, hW]
  obtain h | h | h : c = -1 ∨ c = 0 ∨ c = 1 := by have := hc.bounds j; omega
  · rw [h, neg_one_zsmul]
    rw [show -((C.d j : ℤ) * S) = 2 * (C.d j : ℤ) + (C.d j : ℤ) * (-1 - S - 1) by ring,
      show (C.d j : ℤ) * (2 * -1 - S) = (C.d j : ℤ) * (-1 - S - 1) by ring, LaurentPolynomial.T_add]
    ring
  · rw [h, zero_smul, mul_zero]
    rw [show (C.d j : ℤ) * (0 - S) = -((C.d j : ℤ) * S) by ring, sub_self, mul_zero]
  · rw [h, one_smul, show -((C.d j : ℤ) * S) = (C.d j : ℤ) * (1 - S - 1) by ring,
      show (C.d j : ℤ) * (2 * 1 - S) = 2 * (C.d j : ℤ) + (C.d j : ℤ) * (1 - S - 1) by ring,
      LaurentPolynomial.T_add]
    ring

/-- A list with a last label that is no path has no diagrams to itself, if the shorter lists
are known. -/
theorem blockDim_self_eq_zero (B : List I) (j : I) (hB : ¬IsPath C (fun i => (μ i : ℤ)) (B ++ [j]))
    (ih : ∀ V, blockDim P μ B V = minusculeDim C μ B V) :
    blockDim P μ (B ++ [j]) (B ++ [j]) = 0 := by
  by_cases hB0 : IsPath C (fun i => (μ i : ℤ)) B
  swap
  · have hrec := one_sub_mul_blockDim (P := P) μ j B (B ++ [j])
    simp only [QuantumGroup.CartanDatum.toOther_d] at hrec
    refine mul_left_cancel₀ (one_sub_T_ne_zero (n := 2 * (C.d j : ℤ))
      (by have := C.d_pos j; omega)) (hrec.trans ?_)
    rw [mul_zero, removeFromBlock]
    exact Finset.sum_eq_zero fun p _ => by
      split_ifs
      · rw [ih, minusculeDim, if_neg fun h => hB0 h.1, mul_zero]
      · rfl
  have hc1 : pathWeight C (fun i => (μ i : ℤ)) B j ≠ 1 := fun h => hB (isPath_append_singleton.2
      ⟨hB0, h⟩)
  have hc := (IsPath.minuscule hμ hB0).bounds j
  rw [blockDim_append_eq P hμ B _ j (List.Perm.refl _) ih hB0]
  set c := pathWeight C (fun i => (μ i : ℤ)) B j with hcdef
  set n := ∑ p ∈ Finset.range (B ++ [j]).length, if (B ++ [j])[p]? = some j ∧
    IsPath C (fun i => (μ i : ℤ)) ((B ++ [j]).eraseIdx p) then pathWeight C (fun i => (μ i : ℤ))
        ((B ++ [j]).take p) j else 0 with hn
  have hlast : (∑ p ∈ Finset.range B.length, if (B ++ [j])[p]? = some j ∧
      IsPath C (fun i => (μ i : ℤ)) ((B ++ [j]).eraseIdx p) then pathWeight C (fun i => (μ i : ℤ))
          ((B ++ [j]).take p) j else 0) ≤ -c := by
    have key : ∀ p ∈ Finset.range B.length, (B ++ [j])[p]? = some j ∧
        IsPath C (fun i => (μ i : ℤ)) ((B ++ [j]).eraseIdx p) →
          ∃ A R, B = A ++ j :: R ∧ A.length = p ∧ j ∉ R ∧ c = -1 := by
      intro p hp ⟨hj, hV⟩
      rw [Finset.mem_range] at hp
      rw [List.getElem?_append_left hp] at hj
      obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.1 hj
      have hsplit : B = B.take p ++ j :: B.drop (p + 1) := by
        rw [← he, ← List.drop_eq_getElem_cons, List.take_append_drop]
      rw [List.eraseIdx_append_of_lt_length hp, isPath_append_singleton] at hV
      refine ⟨_, _, hsplit, by simp; omega, (hsplit ▸ hB0).not_mem
        (by rw [← List.eraseIdx_eq_take_drop_succ]; exact hV.1), ?_⟩
      have h2 := hV.2
      rw [List.eraseIdx_eq_take_drop_succ] at h2
      rw [hcdef, hsplit, pathWeight_append_cons, h2, C.cartan_diag]
      norm_num
    rw [← Finset.sum_filter]
    by_cases hcm : c = -1
    · refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun p hp => ?_) ?_
      · obtain ⟨hp, hpV⟩ := Finset.mem_filter.1 hp
        obtain ⟨A, R, hAR, hA, -, -⟩ := key p hp hpV
        rw [List.take_append_of_le_length (by rw [hAR]; simp; omega), hAR,
          List.take_left' hA, hB0 A j R hAR]
      · rw [hcm, neg_neg, nsmul_eq_mul, mul_one]
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun p hp q hq => ?_)
        obtain ⟨hp, hpV⟩ := Finset.mem_filter.1 hp
        obtain ⟨hq, hqV⟩ := Finset.mem_filter.1 hq
        obtain ⟨A, R, hAR, hA, hR, -⟩ := key p hp hpV
        obtain ⟨A', R', hAR', hA', hR', -⟩ := key q hq hqV
        have e := hAR.symm.trans hAR'
        rcases List.append_eq_append_iff.1 e with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
        · rcases M with _ | ⟨m, M⟩
          · rw [← hA, ← hA', h1, List.append_nil]
          · rw [List.cons_append, List.cons.injEq] at h2
            exact absurd (by rw [h2.2]; simp) hR
        · rcases M with _ | ⟨m, M⟩
          · rw [← hA, ← hA', h1, List.append_nil]
          · rw [List.cons_append, List.cons.injEq] at h2
            exact absurd (by rw [h2.2]; simp) hR'
    · rw [Finset.sum_eq_zero fun p hp => ?_]
      · omega
      · obtain ⟨hp, hpV⟩ := Finset.mem_filter.1 hp
        obtain ⟨_, _, -, -, -, h⟩ := key p hp hpV
        exact absurd h hcm
  have hle : n ≤ 0 := by
    rw [hn, List.length_append, List.length_singleton, Finset.sum_range_succ,
      if_pos ⟨by simp, by rwa [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self,
        List.eraseIdx_cons_zero, List.append_nil]⟩, List.take_left]
    omega
  have hnn := coeff_blockDim_nonneg P (μ := μ) (B ++ [j]) (B ++ [j]) ((C.d j : ℤ) * (c - 1))
  rw [blockDim_append_eq P hμ B _ j (List.Perm.refl _) ih hB0, ← hcdef, ← hn] at hnn
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply, if_pos rfl,
    smul_eq_mul, mul_one] at hnn
  rw [show n = 0 by omega, zero_smul]

/-- The graded dimensions of the algebra of one minuscule red strand. -/
theorem blockDim_minuscule (B B' : List I) : blockDim P μ B B' = minusculeDim C μ B B' := by
  induction hn : B.length using Nat.strong_induction_on generalizing B B' with
  | _ n ih =>
  rcases List.eq_nil_or_concat B with rfl | ⟨B, j, rfl⟩
  · by_cases hp : (B' : Multiset I) = ([] : List I)
    · obtain rfl : B' = [] := by simpa using hp
      rw [blockDim_nil, minusculeDim,
        if_pos ⟨isPath_nil _, isPath_nil _, List.Perm.refl _⟩]
    · rw [blockDim_eq_zero hp, minusculeDim, if_neg fun h => hp (Multiset.coe_eq_coe.2 h.2.2)]
  · rw [List.concat_eq_append] at hn ⊢
    simp only [List.length_append, List.length_singleton] at hn
    have hself : ∀ V : List I, V.Perm (B ++ [j]) → ¬IsPath C (fun i => (μ i : ℤ)) V → blockDim P μ
        V V = 0 := by
      intro V hV hVn
      rcases List.eq_nil_or_concat V with rfl | ⟨V, i, rfl⟩
      · exact absurd (isPath_nil _) hVn
      rw [List.concat_eq_append] at *
      have := hV.length_eq
      simp only [List.length_append, List.length_singleton] at this
      exact blockDim_self_eq_zero P hμ V i hVn fun W => ih V.length (by omega) V W rfl
    by_cases hp : B'.Perm (B ++ [j])
    swap
    · rw [blockDim_eq_zero fun h => hp (Multiset.coe_eq_coe.1 h), minusculeDim,
        if_neg fun h => hp h.2.2]
    by_cases hB : IsPath C (fun i => (μ i : ℤ)) (B ++ [j])
    swap
    · rw [blockDim_eq_zero_of_self P (.inl (hself _ (List.Perm.refl _) hB)), minusculeDim,
        if_neg fun h => hB h.1]
    by_cases hB' : IsPath C (fun i => (μ i : ℤ)) B'
    swap
    · rw [blockDim_eq_zero_of_self P (.inr (hself _ hp hB')), minusculeDim,
        if_neg fun h => hB' h.2.1]
    rw [minusculeDim, if_pos ⟨hB, hB', hp⟩]
    rw [isPath_append_singleton] at hB
    have hmem : j ∈ B'.reverse := List.mem_reverse.2 (hp.mem_iff.2 (by simp))
    obtain ⟨R, A, hA, hR⟩ := List.eq_append_cons_of_mem hmem
    obtain rfl : B' = A.reverse ++ j :: R.reverse := by
      rw [← List.reverse_reverse B', hA]; simp
    have hend : pathWeight C (fun i => (μ i : ℤ)) (A.reverse ++ j :: R.reverse) j = -1 := by
      rw [pathWeight_perm hp, pathWeight_append_singleton, Pi.sub_apply, hB.2,
        _root_.QuantumGroup.CartanDatum.simpleRoot, C.cartan_diag]
      norm_num
    obtain ⟨-, hAR⟩ := hB'.erase_orthogonal (by simpa using hR) hend
    rw [blockDim_append_eq P hμ B _ j hp (fun W => ih B.length (by omega) B W rfl) hB.1, hB.2,
        sub_self, mul_zero, LaurentPolynomial.T_zero,
      Finset.sum_eq_single A.reverse.length]
    · rw [if_pos ⟨by simp, by rwa [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self,
        List.eraseIdx_cons_zero]⟩, List.take_left, hB' _ j _ rfl, one_smul]
    · intro p hp' hne
      refine if_neg fun ⟨hj, hV⟩ => hne ?_
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
      set V := A.reverse ++ j :: R.reverse with hVdef
      have hsplit : V = V.take p ++ j :: V.drop (p + 1) := by
        rw [← he, ← List.drop_eq_getElem_cons, List.take_append_drop]
      have hnm : j ∉ V.drop (p + 1) := (hsplit ▸ hB').not_mem
        (by rwa [← List.eraseIdx_eq_take_drop_succ])
      have e := hsplit.symm.trans hVdef
      rcases List.append_eq_append_iff.1 e with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
      · rcases M with _ | ⟨m, M⟩
        · rw [h1, List.append_nil, List.length_take, min_eq_left hlt.le]
        · rw [List.cons_append, List.cons.injEq] at h2
          exact absurd (by rw [h2.2]; simp) hnm
      · rcases M with _ | ⟨m, M⟩
        · rw [List.append_nil] at h1
          rw [← h1, List.length_take, min_eq_left hlt.le]
        · rw [List.cons_append, List.cons.injEq] at h2
          exact absurd (by rw [← List.mem_reverse, h2.2]; simp) hR
    · intro h
      simp at h

end FloerLinks.Webster
