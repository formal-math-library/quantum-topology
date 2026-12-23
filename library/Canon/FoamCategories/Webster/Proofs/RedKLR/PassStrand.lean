import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleMove
import Canon.Other.Proofs.DiagramAlgebra.KLR.DividedPower

/-!
# A strand of a colour of its own passing a block

A strand whose colour occurs nowhere else passes a block of strands by a word of crossings, and
the diagrams of the block slide through this word without correction terms.

## Main definitions

* `FloerLinks.Webster.RedKLR.besideStrand`: the diagrams of a block with the strand on their
  left.
* `FloerLinks.Webster.RedKLR.passWord`: the word that brings the strand to the right end.
* `FloerLinks.Webster.RedKLR.passWordBack`: its reflection.

## Main results

* `FloerLinks.Webster.RedKLR.juxtapose_mul_passWord`,
  `FloerLinks.Webster.RedKLR.besideStrand_mul_passWordBack`: the slides.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR MulOpposite
open scoped TensorProduct

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {μ ν ν' β : I →₀ ℕ}

/-- The letters that move a strand past a sum of strands move it past one summand after the
other. -/
theorem passLetters_add : ∀ (T₁ T₂ o : ℕ),
    passLetters o (T₁ + T₂) = passLetters (o + T₁) T₂ ++ passLetters o T₁
  | 0, T₂, o => by simp [passLetters]
  | T₁ + 1, T₂, o => by
    rw [show T₁ + 1 + T₂ = T₁ + T₂ + 1 by omega, passLetters, passLetters_add T₁ T₂ (o + 1),
      passLetters, List.append_assoc, show o + 1 + T₁ = o + (T₁ + 1) by omega]

/-- A dot commutes with crossings away from it. -/
theorem commute_x_crossingWord {a : ℕ} {w : List ℕ} (h : ∀ b ∈ w, a ≠ b ∧ a ≠ b + 1) :
    Commute (x P μ a) (crossingWord P μ w) :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact (tau_mul_x P (h b hb).1 (h b hb).2).symm

/-- A crossing commutes with crossings all above it or all below it. -/
theorem commute_tau_crossingWord_of_far {a : ℕ} {w : List ℕ}
    (h : ∀ b ∈ w, a + 1 < b ∨ b + 1 < a) : Commute (tau P μ a) (crossingWord P μ w) :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    rcases h b hb with h | h
    · exact tau_mul_tau P h
    · exact (tau_mul_tau P h).symm

/-- A strand at the left end moved past `a` others. -/
theorem wordSeq_passLetters_val {c : I} {t : List I} (s : Canon.KLR.Seq μ) (hs : s.1 = c :: t)
    {a : ℕ}
    (ha : a ≤ t.length) :
    (wordSeq (passLetters 0 a) s).1 = t.take a ++ c :: t.drop a := by
  induction a with
  | zero => simpa [passLetters, wordSeq] using hs
  | succ a ih =>
    have h := ih (by omega)
    rw [passLetters_add a 1, wordSeq_append]
    show ((wordSeq (passLetters 0 a) s).swap (0 + a)).1 = _
    rw [Seq.swap_val_append (l₁ := t.take a) (l₂ := t.drop (a + 1)) (i := c)
      (j := t[a]) (by rw [h, List.drop_eq_getElem_cons (by omega : a < t.length)])
      (by simp; omega), List.take_succ_eq_append_getElem (by omega : a < t.length)]
    simp only [List.append_assoc, List.singleton_append]

/-- A dot of a block slides through the word of a strand of another colour. -/
theorem x_mul_passLetters {c : I} {t : List I} (s : Canon.KLR.Seq μ) (hs : s.1 = c :: t)
    (hc : c ∉ t)
    {N a : ℕ} (hN : N ≤ t.length) (ha : a < N) :
    x P μ a * crossingWord P μ (passLetters 0 N) * e P s =
      crossingWord P μ (passLetters 0 N) * x P μ (a + 1) * e P s := by
  set A := crossingWord P μ (passLetters (a + 1) (N - (a + 1)))
  set B := crossingWord P μ (passLetters 0 a)
  have hW : crossingWord P μ (passLetters 0 N) = A * tau P μ a * B := by
    conv_lhs => rw [show N = a + 1 + (N - (a + 1)) by omega, passLetters_add,
      passLetters_add a 1]
    simp [A, B, crossingWord, passLetters, mul_assoc]
  have hA : Commute (x P μ a) A := commute_x_crossingWord fun b hb => by
    have := mem_passLetters hb
    omega
  have hB : Commute (x P μ (a + 1)) B := commute_x_crossingWord fun b hb => by
    have := mem_passLetters hb
    omega
  have hv : (wordSeq (passLetters 0 a) s).1 = t.take a ++ c :: t[a] :: t.drop (a + 1) := by
    rw [wordSeq_passLetters_val s hs (by omega),
      List.drop_eq_getElem_cons (show a < t.length by omega)]
  have hr : x P μ a * tau P μ a * e P (wordSeq (passLetters 0 a) s) =
      tau P μ a * x P μ (a + 1) * e P (wordSeq (passLetters 0 a) s) := by
    have h := x_mul_tau_left P hv (show a = (t.take a).length by simp; omega)
    rw [if_neg fun e => hc (by rw [e]; exact List.getElem_mem (by omega)), sub_mul,
      sub_eq_zero] at h
    exact h
  calc x P μ a * crossingWord P μ (passLetters 0 N) * e P s
      = A * (x P μ a * tau P μ a * e P (wordSeq (passLetters 0 a) s)) * B := by
        rw [hW, ← mul_assoc, ← mul_assoc, hA.eq, mul_assoc _ B, crossingWord_mul_e]
        simp only [mul_assoc]
        rfl
    _ = _ := by
        rw [hr, hW, mul_assoc (A * tau P μ a) B, ← hB.eq]
        simp only [mul_assoc, B, crossingWord_mul_e]

/-- A crossing of a block slides through the word of a strand of another colour. -/
theorem tau_mul_passLetters {c : I} {t : List I} (s : Canon.KLR.Seq μ) (hs : s.1 = c :: t)
    (hc : c ∉ t)
    {N a : ℕ} (hN : N ≤ t.length) (ha : a + 1 < N) :
    tau P μ a * crossingWord P μ (passLetters 0 N) * e P s =
      crossingWord P μ (passLetters 0 N) * tau P μ (a + 1) * e P s := by
  set A := crossingWord P μ (passLetters (a + 2) (N - (a + 2)))
  set B := crossingWord P μ (passLetters 0 a)
  have hW : crossingWord P μ (passLetters 0 N) = A * tau P μ (a + 1) * tau P μ a * B := by
    conv_lhs => rw [show N = a + 2 + (N - (a + 2)) by omega, passLetters_add,
      passLetters_add a 2]
    simp [A, B, crossingWord, passLetters, mul_assoc]
  have hA : Commute (tau P μ a) A := commute_tau_crossingWord_of_far fun b hb => by
    have := mem_passLetters hb
    omega
  have hB : Commute (tau P μ (a + 1)) B := commute_tau_crossingWord_of_far fun b hb => by
    have := mem_passLetters hb
    omega
  have hv : (wordSeq (passLetters 0 a) s).1 =
      t.take a ++ c :: t[a] :: t[a + 1] :: t.drop (a + 2) := by
    rw [wordSeq_passLetters_val s hs (by omega),
      List.drop_eq_getElem_cons (show a < t.length by omega),
      List.drop_eq_getElem_cons (show a + 1 < t.length by omega)]
  have hr : tau P μ a * tau P μ (a + 1) * tau P μ a * e P (wordSeq (passLetters 0 a) s) =
      tau P μ (a + 1) * tau P μ a * tau P μ (a + 1) * e P (wordSeq (passLetters 0 a) s) := by
    have h := braid P hv (show a = (t.take a).length by simp; omega)
    rw [if_neg fun e => hc (by rw [e]; exact List.getElem_mem (by omega)), sub_mul,
      sub_eq_zero] at h
    exact h
  calc tau P μ a * crossingWord P μ (passLetters 0 N) * e P s
      = A * (tau P μ a * tau P μ (a + 1) * tau P μ a * e P (wordSeq (passLetters 0 a) s)) * B := by
        rw [hW, ← mul_assoc, ← mul_assoc, ← mul_assoc, hA.eq, mul_assoc _ B, crossingWord_mul_e]
        simp only [mul_assoc]
        rfl
    _ = _ := by
        rw [hr, hW, mul_assoc (A * tau P μ (a + 1) * tau P μ a) B, ← hB.eq]
        simp only [mul_assoc, B, crossingWord_mul_e]

/-- A dot on a strand of another colour moves along it through the word. -/
theorem x_mul_passLetters_self {c : I} {t : List I} (s : Canon.KLR.Seq μ) (hs : s.1 = c :: t)
    (hc : c ∉ t) {a : ℕ} (ha : a ≤ t.length) :
    x P μ a * crossingWord P μ (passLetters 0 a) * e P s =
      crossingWord P μ (passLetters 0 a) * x P μ 0 * e P s := by
  induction a with
  | zero => simp [passLetters, crossingWord]
  | succ a ih =>
    have hW : crossingWord P μ (passLetters 0 (a + 1)) =
        tau P μ a * crossingWord P μ (passLetters 0 a) := by
      rw [passLetters_add a 1]
      simp [crossingWord, passLetters]
    have hv : (wordSeq (passLetters 0 a) s).1 = t.take a ++ c :: t[a] :: t.drop (a + 1) := by
      rw [wordSeq_passLetters_val s hs (by omega),
        List.drop_eq_getElem_cons (show a < t.length by omega)]
    have h := tau_mul_x_left P hv (show a = (t.take a).length by simp; omega)
    rw [if_neg fun e => hc (by rw [e]; exact List.getElem_mem (by omega)), sub_mul,
      sub_eq_zero] at h
    rw [hW, mul_assoc _ (tau P μ a * _), mul_assoc (tau P μ a), crossingWord_mul_e, ← mul_assoc,
      ← mul_assoc, ← h, mul_assoc, ← crossingWord_mul_e, mul_assoc (tau P μ a) (x P μ a),
      ← mul_assoc (x P μ a), ih (by omega)]
    simp only [mul_assoc]

variable (c : I)

/-- The strand on the left of a block and the block on the left of the strand have one weight. -/
theorem single_add_comm (β : I →₀ ℕ) : Finsupp.single c 1 + β = β + Finsupp.single c 1 :=
  add_comm _ _

/-- The diagrams of a block with the strand of colour `c` on their left. -/
def besideStrand (u : KLRAlgebra P β) : KLRAlgebra P (β + Finsupp.single c 1) :=
  weightCast P (single_add_comm c β) (juxtapose P (Finsupp.single c 1) β (1 ⊗ₜ u))

variable (P β) in
/-- The word that brings the strand of colour `c` from the left end to the right end. -/
def passWord : KLRAlgebra P (β + Finsupp.single c 1) :=
  crossingWord P _ (passLetters 0 (size β)) * besideStrand c 1

variable (P β) in
/-- The word that brings the strand of colour `c` from the right end to the left end. -/
def passWordBack : KLRAlgebra P (β + Finsupp.single c 1) :=
  unop (reflection P _ (passWord P β c))

/-- Placing beside the strand respects products. -/
theorem besideStrand_mul (u u' : KLRAlgebra P β) :
    besideStrand c (u * u') = besideStrand c u * besideStrand c u' := by
  rw [besideStrand, besideStrand, besideStrand, ← map_mul, ← juxtapose_mul_mul, one_mul]

variable {c}

/-- The colours of the block with the strand at their left. -/
theorem besideStrand_e (t : Canon.KLR.Seq β) : besideStrand c (e P t) = e P
    (⟨c :: t.1, by
      have h := ((Seq.const c 1).append t).2
      rw [Seq.append_val, Seq.const_val, single_add_comm] at h
      simpa using h⟩ : Canon.KLR.Seq (β + Finsupp.single c 1)) := by
  rw [besideStrand, show (1 : KLRAlgebra P (Finsupp.single c 1)) = e P (Seq.const c 1) from
    (e_const P).symm, juxtapose_e, weightCast_e]
  congr 1

variable (hc : β c = 0)

include hc

/-- A colour that has no strand in the block is none of its colours. -/
theorem notMem_of_eq_zero (t : Canon.KLR.Seq β) : c ∉ t.1 := fun h => by
  have h' : c ∈ Finsupp.toMultiset β := t.2 ▸ Multiset.mem_coe.2 h
  rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at h'
  exact h' hc

/-- **The diagrams of a block slide through a strand of a colour of its own.** -/
theorem juxtapose_mul_passWord (u : KLRAlgebra P β) :
    juxtapose P β (Finsupp.single c 1) (u ⊗ₜ 1) * passWord P β c =
      passWord P β c * besideStrand c u := by
  set W := crossingWord P (β + Finsupp.single c 1) (passLetters 0 (size β)) with hW
  set L : Canon.KLR.Seq β → Canon.KLR.Seq (β + Finsupp.single c 1) := fun t => ⟨c :: t.1, by
    have h := ((Seq.const c 1).append t).2
    rw [Seq.append_val, Seq.const_val, single_add_comm] at h
    simpa using h⟩
  have hL : ∀ t, W * e P (L t) = e P (t.append (Seq.const c 1)) * W := fun t => by
    rw [crossingWord_mul_e]
    congr 2
    refine Seq.ext ?_
    rw [wordSeq_passLetters_val (L t) rfl t.length_eq.ge, Seq.append_val,
      List.take_of_length_le t.length_eq.le, List.drop_of_length_le t.length_eq.le,
      Seq.const_val, List.replicate_one]
  have h1 : besideStrand c (1 : KLRAlgebra P β) = ∑ t, e P (L t) := by
    rw [← sum_e P, besideStrand, TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => besideStrand_e t
  have hψ : passWord P β c = W * besideStrand c (1 : KLRAlgebra P β) := rfl
  have hU : concatUnit P β (Finsupp.single c 1) * passWord P β c = passWord P β c := by
    rw [hψ, h1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hL, ← mul_assoc, concatUnit_mul_e_append]
  induction u using Canon.KLR.induction with
  | algebraMap a =>
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, juxtapose_one,
      smul_mul_assoc, hU, besideStrand, TensorProduct.tmul_smul, map_smul, map_smul, mul_smul_comm]
    congr 1
    rw [hψ, mul_assoc]
    exact congrArg (W * ·) ((congrArg (besideStrand c) (one_mul 1)).symm.trans
      (besideStrand_mul c 1 1))
  | e t =>
    have he : juxtapose P β (Finsupp.single c 1) (e P t ⊗ₜ 1) = e P (t.append (Seq.const c 1)) := by
      rw [← e_const P, juxtapose_e]
    rw [he, hψ, mul_assoc, ← besideStrand_mul, one_mul, besideStrand_e, hL, h1, ← mul_assoc,
      Finset.mul_sum, Finset.sum_eq_single t]
    · rw [mul_assoc, hL, ← mul_assoc, e_mul_self]
    · intro t' _ ht'
      rw [mul_assoc, hL, ← mul_assoc,
        e_mul_of_ne P fun h => ht' (Seq.append_injective h).1.symm,
        zero_mul]
    · simp
  | x a =>
    rcases lt_or_ge a (size β) with ha | ha
    swap
    · rw [x_out P ha, TensorProduct.zero_tmul, map_zero, zero_mul, besideStrand,
        TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
    rw [juxtapose_x_one P ha, mul_assoc, hU,
      show passWord P β c * besideStrand c (x P β a) =
        W * x P _ (a + 1) * besideStrand c (1 : KLRAlgebra P β) from ?_, hψ, h1, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have h := x_mul_passLetters (P := P) (L t) rfl (notMem_of_eq_zero hc t) le_rfl
        (t.length_eq.symm ▸ ha)
      rwa [t.length_eq] at h
    · rw [hψ, mul_assoc, ← besideStrand_mul, one_mul, mul_assoc]
      congr 1
      rw [besideStrand, juxtapose_one_x, map_mul, weightCast_x, size_single, Nat.add_comm 1 a,
        besideStrand, juxtapose_one]
  | tau a =>
    rcases lt_or_ge (a + 1) (size β) with ha | ha
    swap
    · rw [tau_out P ha, TensorProduct.zero_tmul, map_zero, zero_mul, besideStrand,
        TensorProduct.tmul_zero, map_zero, map_zero, mul_zero]
    rw [juxtapose_tau_one P ha, mul_assoc, hU,
      show passWord P β c * besideStrand c (tau P β a) =
        W * tau P _ (a + 1) * besideStrand c (1 : KLRAlgebra P β) from ?_, hψ, h1, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have h := tau_mul_passLetters (P := P) (L t) rfl (notMem_of_eq_zero hc t) le_rfl
        (t.length_eq.symm ▸ ha)
      rwa [t.length_eq] at h
    · rw [hψ, mul_assoc, ← besideStrand_mul, one_mul, mul_assoc]
      congr 1
      rw [besideStrand, juxtapose_one_tau, map_mul, weightCast_tau, size_single, Nat.add_comm 1 a,
        besideStrand, juxtapose_one]
  | add p q hp hq =>
    simp only [besideStrand] at hp hq ⊢
    rw [TensorProduct.add_tmul, map_add, add_mul, hp, hq, TensorProduct.tmul_add, map_add,
      map_add, mul_add]
  | mul p q hp hq =>
    have h : juxtapose P β (Finsupp.single c 1) ((p * q) ⊗ₜ (1 * 1)) = _ :=
      juxtapose_mul_mul (P := P) p q 1 1
    rw [one_mul] at h
    rw [h, mul_assoc, hq, ← mul_assoc, hp, besideStrand_mul, mul_assoc]

/-- A dot on the strand slides through the word. -/
theorem x_mul_passWord :
    juxtapose P β (Finsupp.single c 1) (1 ⊗ₜ x P (Finsupp.single c 1) 0) * passWord P β c =
      passWord P β c * weightCast P (single_add_comm c β)
        (juxtapose P (Finsupp.single c 1) β (x P (Finsupp.single c 1) 0 ⊗ₜ 1)) := by
  have h1 := juxtapose_mul_passWord (P := P) hc (1 : KLRAlgebra P β)
  rw [juxtapose_one] at h1
  have hU' : besideStrand c (1 : KLRAlgebra P β) * besideStrand c 1 =
      besideStrand c (1 : KLRAlgebra P β) := by rw [← besideStrand_mul, one_mul]
  have hψ : passWord P β c * besideStrand c (1 : KLRAlgebra P β) = passWord P β c := by
    rw [passWord, mul_assoc, hU']
  rw [juxtapose_one_x, mul_assoc, h1, hψ, juxtapose_x_one P (by simp), map_mul, weightCast_x]
  show x P _ (size β + 0) * passWord P β c =
    passWord P β c * (x P _ 0 * weightCast P _ (concatUnit P _ _))
  rw [← juxtapose_one, show weightCast P (single_add_comm c β)
    (juxtapose P (Finsupp.single c 1) β (1 ⊗ₜ 1)) = besideStrand c 1 from rfl]
  have hx : besideStrand c (1 : KLRAlgebra P β) * x P _ 0 =
      x P _ 0 * besideStrand c (1 : KLRAlgebra P β) := by
    rw [besideStrand, juxtapose_one, ← weightCast_x P (single_add_comm c β), ← map_mul, ← map_mul,
      x_mul_concatUnit]
  rw [Nat.add_zero, passWord, mul_assoc _ (besideStrand c 1), ← mul_assoc (besideStrand c 1), hx,
    mul_assoc (x P _ 0), hU', ← mul_assoc, ← mul_assoc]
  have hsum : besideStrand c (1 : KLRAlgebra P β) =
      ∑ t : Canon.KLR.Seq β, besideStrand c (e P t) := by
    rw [← sum_e P]
    simp only [besideStrand, TensorProduct.tmul_sum, map_sum]
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [besideStrand_e, ← t.length_eq]
  exact x_mul_passLetters_self _ rfl (notMem_of_eq_zero hc t) le_rfl

/-- **The strand and the block exchange their diagrams along the word.** -/
theorem juxtapose_comm_mul_passWord
    (m : KLRAlgebra P (Finsupp.single c 1) ⊗[k] KLRAlgebra P β) :
    juxtapose P β (Finsupp.single c 1) (TensorProduct.comm k _ _ m) * passWord P β c =
      passWord P β c * weightCast P (single_add_comm c β)
        (juxtapose P (Finsupp.single c 1) β m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | tmul d u =>
    have hd : juxtapose P β (Finsupp.single c 1) (1 ⊗ₜ d) * passWord P β c =
        passWord P β c * weightCast P (single_add_comm c β)
          (juxtapose P (Finsupp.single c 1) β (d ⊗ₜ 1)) := by
      obtain ⟨p, rfl⟩ := (aeval_x_bijective P (i := c) rfl).2 d
      induction p using Polynomial.induction_on with
      | C a =>
        have h := congrArg (a • ·) (juxtapose_mul_passWord (P := P) hc (1 : KLRAlgebra P β))
        simpa [besideStrand, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul'] using h
      | add p q hp hq =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, add_mul, mul_add, hp,
          hq]
      | monomial n a ih =>
        rw [map_mul] at ih
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X,
          show (1 : KLRAlgebra P β) = 1 * 1 from (one_mul 1).symm, juxtapose_mul_mul,
          juxtapose_mul_mul, map_mul, mul_assoc (juxtapose P β _ _), x_mul_passWord hc,
          ← mul_assoc, ih, mul_assoc, ← map_mul]
    rw [TensorProduct.comm_tmul, show u ⊗ₜ[k] d = (u * 1) ⊗ₜ (1 * d) by rw [mul_one, one_mul],
      show d ⊗ₜ[k] u = (1 * d) ⊗ₜ (u * 1) by rw [mul_one, one_mul], juxtapose_mul_mul,
      juxtapose_mul_mul, map_mul, mul_assoc, hd, ← mul_assoc, juxtapose_mul_passWord hc,
      mul_assoc]
    rfl

omit hc

/-- Reflection respects juxtaposition with unit on the left. -/
theorem reflection_juxtapose_one (u : KLRAlgebra P ν') :
    unop (reflection P (ν + ν') (juxtapose P ν ν' (1 ⊗ₜ u))) =
      juxtapose P ν ν' (1 ⊗ₜ unop (reflection P ν' u)) := by
  have hU : reflection P (ν + ν') (concatUnit P ν ν') = op (concatUnit P ν ν') := by
    simp [concatUnit]
  induction u using Canon.KLR.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      unop_smul, unop_one, TensorProduct.tmul_smul, map_smul, juxtapose_one, map_smul, hU]
    rfl
  | e t =>
    rw [reflection_e, unop_op, ← sum_e P, TensorProduct.sum_tmul, map_sum, map_sum, Finset.unop_sum]
    simp
  | x a =>
    rw [reflection_x, unop_op, juxtapose_one_x, map_mul, reflection_x, hU, unop_mul, unop_op,
      unop_op, x_mul_concatUnit]
  | tau a =>
    rw [reflection_tau, unop_op, juxtapose_one_tau, map_mul, reflection_tau, hU, unop_mul, unop_op,
      unop_op, tau_mul_concatUnit P ν ν' (by omega)]
  | add p q hp hq =>
    rw [TensorProduct.tmul_add, map_add, map_add, unop_add, hp, hq, map_add (reflection P ν'),
      unop_add, TensorProduct.tmul_add, map_add]
  | mul p q hp hq =>
    rw [show (1 : KLRAlgebra P ν) ⊗ₜ[k] (p * q) = (1 * 1) ⊗ₜ (p * q) by rw [one_mul],
      juxtapose_mul_mul, map_mul, unop_mul, hp, hq, ← juxtapose_mul_mul, one_mul, map_mul,
      unop_mul]

/-- Reflection respects juxtaposition with unit on the right. -/
theorem reflection_juxtapose_tmul_one (u : KLRAlgebra P ν) :
    unop (reflection P (ν + ν') (juxtapose P ν ν' (u ⊗ₜ 1))) =
      juxtapose P ν ν' (unop (reflection P ν u) ⊗ₜ 1) := by
  have hU : reflection P (ν + ν') (concatUnit P ν ν') = op (concatUnit P ν ν') := by
    simp [concatUnit]
  induction u using Canon.KLR.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      unop_smul, unop_one, ← TensorProduct.smul_tmul', map_smul, juxtapose_one, map_smul, hU]
    rfl
  | e s =>
    rw [reflection_e, unop_op, ← sum_e P, TensorProduct.tmul_sum, map_sum, map_sum, Finset.unop_sum]
    simp
  | x a =>
    rcases lt_or_ge a (size ν) with h | h
    · rw [reflection_x, unop_op, juxtapose_x_one P h, map_mul, reflection_x, hU, unop_mul,
        unop_op, unop_op, x_mul_concatUnit]
    · simp [x_out P h]
  | tau a =>
    rcases lt_or_ge (a + 1) (size ν) with h | h
    · rw [reflection_tau, unop_op, juxtapose_tau_one P h, map_mul, reflection_tau, hU, unop_mul,
        unop_op, unop_op, tau_mul_concatUnit P ν ν' h.ne]
    · simp [tau_out P h]
  | add p q hp hq =>
    rw [TensorProduct.add_tmul, map_add, map_add, unop_add, hp, hq, map_add (reflection P ν),
      unop_add, TensorProduct.add_tmul, map_add]
  | mul p q hp hq =>
    rw [show (p * q) ⊗ₜ[k] (1 : KLRAlgebra P ν') = (p * q) ⊗ₜ (1 * 1) by rw [one_mul],
      juxtapose_mul_mul, map_mul, unop_mul, hp, hq, ← juxtapose_mul_mul, one_mul, map_mul,
      unop_mul]

/-- Reflection is an involution. -/
theorem reflection_reflection (r : KLRAlgebra P μ) :
    unop (reflection P μ (unop (reflection P μ r))) = r := by
  induction r using Canon.KLR.induction with
  | algebraMap a => simp
  | e s => simp
  | x a => simp
  | tau a => simp
  | add p q hp hq => rw [map_add, unop_add, map_add, unop_add, hp, hq]
  | mul p q hp hq => rw [map_mul, unop_mul, map_mul, unop_mul, hp, hq]

include hc

/-- **The diagrams of a block slide back through a strand of a colour of its own.** -/
theorem besideStrand_mul_passWordBack (u : KLRAlgebra P β) :
    besideStrand c u * passWordBack P β c =
      passWordBack P β c * juxtapose P β (Finsupp.single c 1) (u ⊗ₜ 1) := by
  have hcast : ∀ {μ μ' : I →₀ ℕ} (h : μ = μ') (r : KLRAlgebra P μ),
      unop (reflection P μ' (weightCast P h r)) = weightCast P h (unop (reflection P μ r)) := by
    intro μ μ' h r
    subst h
    rfl
  have h := congrArg (fun r => unop (reflection P _ r))
    (juxtapose_mul_passWord (P := P) hc (unop (reflection P β u)))
  simp only [map_mul, unop_mul, reflection_juxtapose_tmul_one, reflection_reflection, besideStrand,
    hcast, reflection_juxtapose_one] at h
  exact h.symm

/-- **The strand and the block exchange their diagrams along the word back.** -/
theorem weightCast_juxtapose_mul_passWordBack
    (m : KLRAlgebra P (Finsupp.single c 1) ⊗[k] KLRAlgebra P β) :
    weightCast P (single_add_comm c β) (juxtapose P (Finsupp.single c 1) β m) *
        passWordBack P β c =
      passWordBack P β c * juxtapose P β (Finsupp.single c 1) (TensorProduct.comm k _ _ m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | tmul d u =>
    have hcast : ∀ {μ μ' : I →₀ ℕ} (h : μ = μ') (r : KLRAlgebra P μ),
        unop (reflection P μ' (weightCast P h r)) = weightCast P h (unop (reflection P μ r)) := by
      intro μ μ' h r
      subst h
      rfl
    have hd : weightCast P (single_add_comm c β)
          (juxtapose P (Finsupp.single c 1) β (d ⊗ₜ 1)) * passWordBack P β c =
        passWordBack P β c * juxtapose P β (Finsupp.single c 1) (1 ⊗ₜ d) := by
      have h := congrArg (fun r => unop (reflection P _ r)) (juxtapose_comm_mul_passWord (P := P) hc
        (unop (reflection P _ d) ⊗ₜ[k] (1 : KLRAlgebra P β)))
      simp only [TensorProduct.comm_tmul, map_mul, unop_mul, reflection_juxtapose_one,
        reflection_reflection, hcast, reflection_juxtapose_tmul_one] at h
      exact h.symm
    rw [TensorProduct.comm_tmul, show u ⊗ₜ[k] d = (u * 1) ⊗ₜ (1 * d) by rw [mul_one, one_mul],
      show d ⊗ₜ[k] u = (1 * d) ⊗ₜ (u * 1) by rw [mul_one, one_mul],
      juxtapose_mul_mul (P := P) 1 d u 1, juxtapose_mul_mul (P := P) u 1 1 d, map_mul, mul_assoc,
      hd, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) (besideStrand_mul_passWordBack hc u)

end FloerLinks.Webster.RedKLR

end
