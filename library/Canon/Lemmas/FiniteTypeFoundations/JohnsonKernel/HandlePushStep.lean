/-
The push of the first handle over one more handle.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Identities
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Window

/-!
# The push over one more handle

The push of the first handle over all the others is, up to twists of blocks and `alpha 0`, the
push over the second handle times the push over the remaining ones.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.handlePush_zero`: the push over no handle.
* `FiniteTypeFoundations.JohnsonKernel.handlePush_step`: the recursion.
-/

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut blockWord blockImages blockTwist blockTwistAut handle)

variable {g m n : ℕ}

/-- The push over no handle. -/
theorem handlePush_zero : handlePush 0 = (alpha 0)⁻¹ := by
  refine eq_inv_iff_mul_eq_one.2 ?_
  have h := prod_eq_prod (l := [handlePush 0, alpha 0]) (r := []) (by decide +kernel)
  simpa using h

/-- The value of the inverse of an exchange. -/
theorem exchange_inv_gen (k : Fin n) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    MulEquiv.symm (exchange k : Aut (n + 1)) (FreeGroup.of x) = exchangeImages k false x := by
  rw [MulEquiv.symm_apply_eq]
  exact (lift_exchangeImages k true x).symm

/-- The words of the handles behind a new first one. -/
theorem map_behind_blockWord {p h : ℕ} (hp : p + h ≤ n) :
    FreeGroup.map (behind n) (blockWord n p h) = blockWord (n + 1) (p + 1) h := by
  have e : behind n = place (p := 1) (by omega : 1 + n ≤ n + 1) := by
    funext a
    rcases a with i | i <;> simp [behind, place, placeHandle, Fin.ext_iff, Nat.add_comm]
  rw [e, map_place_blockWord _ hp, Nat.add_comm 1 p]

/-- The value of the push of the handle one over those behind it. -/
theorem tail_handlePush_gen (m : ℕ) (i : Fin (m + 1)) :
    let Y := genB (1 : Fin (m + 2)) * (genA 1)⁻¹ * (genB 1)⁻¹ * blockWord (m + 2) 2 m
    (tail (m + 1) (handlePush m) : Aut (m + 2)) (genA i.succ) =
        (if i = 0 then genA i.succ else Y * genA i.succ * Y⁻¹) ∧
      (tail (m + 1) (handlePush m) : Aut (m + 2)) (genB i.succ) =
        if i = 0 then Y * genB i.succ else Y * genB i.succ * Y⁻¹ := by
  have hW : FreeGroup.map (behind (m + 1))
      (FreeGroup.map (behind m) (Surface.surfaceRelator m)) = blockWord (m + 2) 2 m := by
    rw [← MoritaCore.blockWord_self, map_behind_blockWord (zero_add m).le,
      map_behind_blockWord (by omega)]
  simp only [tail_gen_succ, genA, genB, handlePush, Surface.Johnson.autOfImages_of, pushImages,
    if_true, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;>
    simp_all [map_mul, map_inv, behind, Fin.succ_zero_eq_one]

/-- The value of the push. -/
theorem handlePush_gen (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    (handlePush n : Aut (n + 1)) (FreeGroup.of x) = pushImages n true x := by
  simp [handlePush]

/-- The value of the push over the handle one in any genus. -/
theorem window_handlePush_gen (a : Fin (m + 2) ⊕ Fin (m + 2)) :
    let Y := genB (0 : Fin (m + 2)) * (genA 0)⁻¹ * (genB 0)⁻¹ *
      ⁅genA (1 : Fin (m + 2)), genB (1 : Fin (m + 2))⁆
    (window (p := 0) (by omega : 0 + 2 ≤ m + 2) (handlePush 1) : Aut (m + 2)) (FreeGroup.of a) =
      if a = .inr 0 then Y * FreeGroup.of a
      else if handle a = 1 then Y * FreeGroup.of a * Y⁻¹ else FreeGroup.of a := by
  intro Y
  have h2 : 0 + 2 ≤ m + 2 := by omega
  by_cases ha : ∃ b, place h2 b = a
  · obtain ⟨b, rfl⟩ := ha
    rw [window_gen_place]
    rcases b with i | i <;> fin_cases i <;>
      simp [handlePush_gen, pushImages, place, placeHandle, Y, handle, genA, genB, behind,
        Surface.surfaceRelator, commutatorElement_def, mul_assoc]
  · have hh : ¬(0 ≤ handle a ∧ handle a < 0 + 2) := fun h => ha ((exists_place_iff h2 a).2 h)
    rw [if_neg (fun h => hh (by simp [h, handle])), if_neg (fun h => hh (by omega))]
    exact (windowAut_of h2 _ _).trans (windowImages_of_ne h2 _ fun b hb => ha ⟨b, hb⟩)

/-- **The push over one more handle.** -/
theorem handlePush_step (m : ℕ) :
    blockTwist 2 m (by omega) * blockTwist 1 1 (by omega) * handlePush (m + 1) *
        (exchange (0 : Fin (m + 1)))⁻¹ =
      alpha 0 * blockTwist 1 (m + 1) (by omega) *
        window (p := 0) (by omega : 0 + 2 ≤ m + 2) (handlePush 1) *
        (exchange (0 : Fin (m + 1)))⁻¹ * tail (m + 1) (handlePush m) := by
  set W := blockWord (m + 2) 2 m
  have hM : blockWord (m + 2) 1 (m + 1) = ⁅genA (1 : Fin (m + 2)), genB 1⁆ * W := by
    rw [Nat.add_comm m 1, MoritaCore.blockWord_add, MoritaCore.blockWord_one]
    simp [MoritaCore.handleWord, W]
  have hC : blockWord (m + 2) 1 1 = ⁅genA (1 : Fin (m + 2)), genB 1⁆ := by
    simp [MoritaCore.handleWord]
  have htw : ∀ p h hp a, ((blockTwist p h hp : wordStabilizer (m + 2)) : Aut (m + 2))
      (FreeGroup.of a) = blockImages p h (blockWord (m + 2) p h) a := fun p h hp a =>
    MoritaCore.blockTwistAut_of p h a
  have hR : FreeGroup.map (behind (m + 1)) (Surface.surfaceRelator (m + 1)) =
      ⁅genA (1 : Fin (m + 2)), genB 1⁆ * W := by
    rw [← MoritaCore.blockWord_self, map_behind_blockWord (by omega), zero_add, hM]
  have hEW : MulEquiv.symm (exchange (0 : Fin (m + 1)) : Aut (m + 2)) W = W :=
    MoritaCore.map_blockWord_eq_self fun a h₁ h₂ => by
      rw [exchange_inv_gen]
      rcases a with j | j <;> simp only [handle, Sum.elim_inl, Sum.elim_inr] at h₁ h₂ <;>
        simp only [exchangeImages, Bool.false_eq_true, if_false, Sum.elim_inl, Sum.elim_inr] <;>
        rw [if_neg, if_neg] <;> first | rfl | (intro h; rw [h] at h₁; simp at h₁)
  have hPW : (window (p := 0) (by omega : 0 + 2 ≤ m + 2) (handlePush 1) : Aut (m + 2)) W = W :=
    MoritaCore.map_blockWord_eq_self fun a h₁ h₂ => by
      rw [window_handlePush_gen]
      rw [if_neg (fun h => by simp [h, handle] at h₁), if_neg (by omega)]
  have ht1W : (blockTwist 1 1 (by omega : 1 + 1 ≤ m + 2) : Aut (m + 2)) W = W :=
    MoritaCore.blockTwistAut_blockWord_eq_self (Or.inr le_rfl)
  have ht2W : (blockTwist 2 m (by omega : 2 + m ≤ m + 2) : Aut (m + 2)) W = W := by
    refine (MoritaCore.blockTwistAut_blockWord le_rfl le_rfl).trans ?_
    simp [W]
  have htMW : (blockTwist 1 (m + 1) (by omega : 1 + (m + 1) ≤ m + 2) : Aut (m + 2)) W =
      ⁅genA (1 : Fin (m + 2)), genB 1⁆ * W * (⁅genA (1 : Fin (m + 2)), genB 1⁆)⁻¹ := by
    refine (MoritaCore.blockTwistAut_blockWord (by omega) (by omega)).trans ?_
    simp only [hM, W]
    group
  have hxW : (alpha (0 : Fin (m + 2)) : Aut (m + 2)) W = W :=
    MoritaCore.map_blockWord_eq_self fun a h₁ h₂ => by
      rcases a with j | j
      · exact (alpha_beta_gen 0 j).1
      · exact ((alpha_beta_gen 0 j).2.1).trans (if_neg fun h => by simp [h, handle] at h₁)
  set c := ⁅genA (1 : Fin (m + 2)), genB (1 : Fin (m + 2))⁆ with hc
  set D := genB (0 : Fin (m + 2)) * (genA 0)⁻¹ * (genB 0)⁻¹ with hD
  set Ei := MulEquiv.symm (exchange (0 : Fin (m + 1)) : Aut (m + 2))
  set P : Aut (m + 2) := (handlePush (m + 1) : Aut (m + 2))
  set P₂ : Aut (m + 2) :=
    (window (p := 0) (by omega : 0 + 2 ≤ m + 2) (handlePush 1) : Aut (m + 2))
  set t₁ : Aut (m + 2) := (blockTwist 1 1 (by omega : 1 + 1 ≤ m + 2) : Aut (m + 2))
  set t₂ : Aut (m + 2) := (blockTwist 2 m (by omega : 2 + m ≤ m + 2) : Aut (m + 2))
  set t : Aut (m + 2) := (blockTwist 1 (m + 1) (by omega : 1 + (m + 1) ≤ m + 2) : Aut (m + 2))
  set T : Aut (m + 2) := (tail (m + 1) (handlePush m) : Aut (m + 2))
  set x : Aut (m + 2) := (alpha (0 : Fin (m + 2)) : Aut (m + 2))
  have e0 : Ei (genA 0) = genA 1 ∧ Ei (genB 0) = genB 1 := by
    simp [Ei, genA, genB, exchange_inv_gen, exchangeImages]
  have e1 : Ei (genA 1) = c⁻¹ * genA 0 * c ∧ Ei (genB 1) = c⁻¹ * genB 0 * c := by
    simp [Ei, c, genA, genB, exchange_inv_gen, exchangeImages]
  have p0 : P (genA 0) = genA 0 ∧ P (genB 0) = D * (c * W) * genB 0 := by
    simp [P, D, c, genA, genB, handlePush_gen, pushImages] at hR ⊢
    simp [hR]
  have p1 : ∀ j : Fin (m + 1), P (genA j.succ) = D * (c * W) * genA j.succ * (D * (c * W))⁻¹ ∧
      P (genB j.succ) = D * (c * W) * genB j.succ * (D * (c * W))⁻¹ := fun j => by
    simp [P, D, c, genA, genB, handlePush_gen, pushImages] at hR ⊢
    simp [hR, mul_assoc]
  have q0 : P₂ (genA 0) = genA 0 ∧ P₂ (genB 0) = D * c * genB 0 := by
    simp [P₂, D, c, genA, genB, window_handlePush_gen, handle, mul_assoc]
  have q1 : P₂ (genA 1) = D * c * genA 1 * (D * c)⁻¹ ∧
      P₂ (genB 1) = D * c * genB 1 * (D * c)⁻¹ := by
    simp [P₂, D, c, genA, genB, window_handlePush_gen, handle, mul_assoc]
  have r0 : t₁ (genA 0) = genA 0 ∧ t₁ (genB 0) = genB 0 ∧ t₂ (genA 0) = genA 0 ∧
      t₂ (genB 0) = genB 0 ∧ t (genA 0) = genA 0 ∧ t (genB 0) = genB 0 := by
    simp [t₁, t₂, t, genA, genB, htw, blockImages, handle]
  have r1 : t₁ (genA 1) = c * genA 1 * c⁻¹ ∧ t₁ (genB 1) = c * genB 1 * c⁻¹ ∧
      t₂ (genA 1) = genA 1 ∧ t₂ (genB 1) = genB 1 ∧ t (genA 1) = c * W * genA 1 * (c * W)⁻¹ ∧
      t (genB 1) = c * W * genB 1 * (c * W)⁻¹ := by
    simp [t₁, t₂, t, c, genA, genB, htw, blockImages, handle, hC, hM]
  have s1 : T (genA 1) = genA 1 ∧
      T (genB 1) = genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * W * genB 1 := by
    have h := tail_handlePush_gen m 0
    dsimp only at h
    rw [Fin.succ_zero_eq_one, if_pos rfl, if_pos rfl] at h
    exact h
  have sd : T (genA 0) = genA 0 ∧ T (genB 0) = genB 0 := tail_gen_zero _
  have x1 : x (genA 0) = genA 0 ∧ x (genB 0) = genB 0 * genA 0 ∧ x (genA 1) = genA 1 ∧
      x (genB 1) = genB 1 := by
    simp [x, alpha_beta_gen]
  have hz : ∀ j : Fin m, Ei (genA j.succ.succ) = genA j.succ.succ ∧
      Ei (genB j.succ.succ) = genB j.succ.succ ∧
      P₂ (genA j.succ.succ) = genA j.succ.succ ∧ P₂ (genB j.succ.succ) = genB j.succ.succ ∧
      t₁ (genA j.succ.succ) = genA j.succ.succ ∧ t₁ (genB j.succ.succ) = genB j.succ.succ ∧
      t₂ (genA j.succ.succ) = W * genA j.succ.succ * W⁻¹ ∧
      t₂ (genB j.succ.succ) = W * genB j.succ.succ * W⁻¹ ∧
      t (genA j.succ.succ) = c * W * genA j.succ.succ * (c * W)⁻¹ ∧
      t (genB j.succ.succ) = c * W * genB j.succ.succ * (c * W)⁻¹ ∧
      x (genA j.succ.succ) = genA j.succ.succ ∧
      x (genB j.succ.succ) = genB j.succ.succ := fun j => by
    have h1 : j.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have h2 : j.succ.succ ≠ (1 : Fin (m + 2)) := fun h => by simp [Fin.ext_iff] at h
    have h3 : (j : ℕ) + 1 + 1 < 2 + m := by omega
    have h4 : (j : ℕ) + 1 + 1 < 1 + (m + 1) := by omega
    simp [Ei, P₂, t₁, t₂, t, x, c, W, genA, genB, exchange_inv_gen, exchangeImages,
      window_handlePush_gen, htw, blockImages, handle, hM, alpha_beta_gen, h1, h2, h3, h4]
  suffices key : ∀ i, t₂ (t₁ (P (Ei (genA i)))) = x (t (P₂ (Ei (T (genA i))))) ∧
      t₂ (t₁ (P (Ei (genB i)))) = x (t (P₂ (Ei (T (genB i))))) from
    ext_gen (fun i => (key i).1) fun i => (key i).2
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [sd, e0, ← Fin.succ_zero_eq_one, p1 0]
    simp only [Fin.succ_zero_eq_one, hc, hD, commutatorElement_def, map_mul, map_inv, q1, r0, r1,
      x1, ht1W, ht2W, hxW]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      inv_mul_cancel, mul_inv_cancel, mul_one, and_self]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.succ_zero_eq_one, s1, map_mul, map_inv, e1, hEW, p0, hc, hD,
        commutatorElement_def]
      simp only [← Fin.succ_zero_eq_one, p1]
      simp only [Fin.succ_zero_eq_one, hc, hD, commutatorElement_def, map_mul, map_inv,
        q0, q1, r0, r1, x1, hPW, ht1W, ht2W, htMW, hxW]
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_mul_cancel, mul_inv_cancel, mul_one, and_self]
    | succ j =>
      have h := tail_handlePush_gen m j.succ
      dsimp only at h
      rw [if_neg (Fin.succ_ne_zero j), if_neg (Fin.succ_ne_zero j),
        show blockWord (m + 2) 2 m = W from rfl] at h
      simp only [T, h.1, h.2, map_mul, map_inv]
      simp only [hz, e1, hEW, p1, map_mul, map_inv]
      simp only [hc, commutatorElement_def, map_mul, map_inv, q0, q1, hPW]
      simp only [hc, hD, commutatorElement_def, map_mul, map_inv, r0, r1, ht1W, ht2W, htMW]
      simp only [x1, hxW]
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
        inv_mul_cancel, mul_inv_cancel, mul_one, and_self]

end FiniteTypeFoundations.JohnsonKernel
