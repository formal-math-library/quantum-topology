import Canon.Lemmas.ComplementaryLemmas.NStepFlag.CrossingDegree
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The grading shifts of two equal steps in both orders
-/

noncomputable section

namespace ComplementaryLemmas.NStepFlag

open _root_.NStepFlag

variable {r : ℕ}

/-- The shift of the image of `E_i E_j`, where `E_j` can be applied. -/
theorem wordShift_up {k : DimSeq r} {i j : Fin r} (h : (signedStep (1, j) (some k)).isSome) :
    wordShift k [(1, i), (1, j)] =
      letterShift (1, i) k + letterShift (1, j) k + (if i = j then 1 else 0) -
        if (i : ℕ) + 1 = j then 1 else 0 := by
  change 0 + letterShift (1, j) k + letterShift (1, i) ((signedStep (1, j) (some k)).getD _) = _
  rw [(signedStep_up h).2, Option.getD_some]
  simp only [letterShift, if_pos, Function.update_apply]
  have h₁ : i.succ.castSucc = j.succ.castSucc ↔ i = j := by simp
  have h₂ : i.succ.succ = j.succ.castSucc ↔ (i : ℕ) + 1 = j := by simp [Fin.ext_iff]
  simp only [← h₁, ← h₂]
  split_ifs with h₃ h₄ h₄
  · rw [Fin.ext_iff] at h₃ h₄
    simp only [Fin.val_castSucc, Fin.val_succ] at h₃ h₄
    omega
  · rw [h₃]
    push_cast
    ring
  · rw [h₄]
    push_cast
    ring
  · ring

/-- The shift of the image of `F_i F_j`, where `F_j` can be applied. -/
theorem wordShift_down {k : DimSeq r} {i j : Fin r} (h : (signedStep (-1, j) (some k)).isSome) :
    wordShift k [(-1, i), (-1, j)] =
      letterShift (-1, i) k + letterShift (-1, j) k + (if i = j then 1 else 0) -
        if (j : ℕ) + 1 = i then 1 else 0 := by
  have h₀ : ¬(-1 : ℤˣ) = 1 := by decide
  change 0 + letterShift (-1, j) k + letterShift (-1, i) ((signedStep (-1, j) (some k)).getD _) = _
  obtain ⟨n, hn⟩ : ∃ n, k j.succ.castSucc = n + 1 :=
    Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (signedStep_down h).1)
  rw [(signedStep_down h).2, Option.getD_some, hn, Nat.add_sub_cancel]
  simp only [letterShift, if_neg h₀, Function.update_apply]
  have h₁ : i.succ.castSucc = j.succ.castSucc ↔ i = j := by simp
  have h₂ : i.castSucc.castSucc = j.succ.castSucc ↔ (j : ℕ) + 1 = i := by
    simp [Fin.ext_iff, eq_comm]
  simp only [← h₁, ← h₂]
  split_ifs with h₃ h₄ h₄
  · rw [Fin.ext_iff] at h₃ h₄
    simp only [Fin.val_castSucc, Fin.val_succ] at h₃ h₄
    omega
  · rw [h₃, hn]
    push_cast
    ring
  · rw [h₄, hn]
    push_cast
    ring
  · ring

/-- The shifts of `E_i E_j` and `E_j E_i` differ by `i·j` and the degree that the crossing has
without shifts. -/
theorem wordShift_up_swap {k : DimSeq r} {i j : Fin r} (h : (signedAction [(1, i), (1, j)] k).isSome)
    (h' : (signedAction [(1, j), (1, i)] k).isSome) :
    wordShift k [(1, i), (1, j)] = CartanMatrix.A r i j + wordShift k [(1, j), (1, i)] +
      if i = j then -2 else if (j : ℕ) + 1 = i then 2 else 0 := by
  rw [wordShift_up (isSome_signedStep h), wordShift_up (isSome_signedStep h'), CartanMatrix.A,
    Matrix.of_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- The shifts of `F_i F_j` and `F_j F_i` differ by `i·j` and the degree that the crossing has
without shifts. -/
theorem wordShift_down_swap {k : DimSeq r} {i j : Fin r}
    (h : (signedAction [(-1, i), (-1, j)] k).isSome)
    (h' : (signedAction [(-1, j), (-1, i)] k).isSome) :
    wordShift k [(-1, i), (-1, j)] = CartanMatrix.A r i j + wordShift k [(-1, j), (-1, i)] +
      if i = j then -2 else if (i : ℕ) + 1 = j then 2 else 0 := by
  rw [wordShift_down (isSome_signedStep h), wordShift_down (isSome_signedStep h'), CartanMatrix.A,
    Matrix.of_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- A bimodule map of words of two letters that changes the degree by `δ` is a 2-morphism between
the shifted bimodules, if the shifts differ by `δ` where both words can be applied. -/
theorem mem_twoMorphisms_of {k : DimSeq r} {s s' : ℤˣ × Fin r}
    {f : (iterated k [s, s']).1 →+ (iterated k [s', s]).1} (hf : IsBimodHom k f) {δ t t' : ℤ}
    (hd : ∀ d, ∀ x ∈ iteratedDeg k [s, s'] d, f x ∈ iteratedDeg k [s', s] (d + δ))
    (ht : (signedAction [s, s'] k).isSome → (signedAction [s', s] k).isSome → t = t' + δ) :
    f ∈ twoMorphisms k [s, s'] [s', s] t t' := by
  refine ⟨hf, fun e x hx => ?_⟩
  by_cases h₁ : (signedAction [s, s'] k).isSome
  · by_cases h₂ : (signedAction [s', s] k).isSome
    · rw [show e - t' = e - t + δ by rw [ht h₁ h₂]; ring]
      exact hd _ x hx
    · have := subsingleton_iterated (k := k) (.inr h₂)
      rw [Subsingleton.elim (f x) 0]
      exact zero_mem _
  · have := subsingleton_iterated (k := k) (.inr h₁)
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _

end ComplementaryLemmas.NStepFlag
