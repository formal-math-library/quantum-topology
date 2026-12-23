import Canon.Lemmas.DefectTQFT.AGS.SeparatingTwist

/-!
# Values of the framing exponent

On the standard graph the exponent changes sign with the orientation of a loop; the loop around
the first `m` handles has exponent `2 m`.

## Main results

* `DefectTQFT.framingExponent_inv`, `DefectTQFT.framingExponent_initialBoundary`.
-/

open FreeGroup

namespace DefectTQFT

variable {g : ℕ}

/-- The exponent of an inverse. -/
theorem framingExponent_inv (w : FreeGroup (Fin (2 * g))) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w⁻¹ =
      -AGS.framingExponent (GluingPattern.puncturedTorus.rep g) w := by
  simp only [framingExponent_standard]
  have e₁ := two_mul_turnFraming (pos := handlePosition g) handlePosition_injective w
  have e₂ := two_mul_turnFraming (pos := handlePosition g) handlePosition_injective w⁻¹
  have hr : ∀ z : FreeGroup (Fin (2 * g)),
      rotation (handlePosition g) z⁻¹ = -rotation (handlePosition g) z := fun z => by
    rw [rotation, rotation, toWord_inv, turnSum_invRev]
  have hs : exponentSum w⁻¹ = -exponentSum w := by simp [exponentSum]
  rw [← mul_inv_rev, hr, hr, hs] at e₂
  omega

/-- A word all of whose turns are positive. -/
theorem turnSum_of_isChain {α : Type*} {pos : α × Bool → ℤ} : ∀ L : List (α × Bool), L ≠ [] →
    L.IsChain (fun x y => turn pos x y = 1) → turnSum pos L = L.length - 1
  | [], h, _ => absurd rfl h
  | [_], _, _ => by simp [turnSum]
  | x :: y :: L, _, h => by
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 h
    rw [turnSum, turnSum_of_isChain (y :: L) (by simp) h₂, h₁]
    simp only [List.length_cons]
    push_cast
    ring

/-- The exponent of the word around the cilium. -/
theorem framingExponent_boundaryWord (hg : 1 ≤ g) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) (AGS.boundaryWord g) = 2 * g := by
  obtain ⟨-, -, hred, -⟩ := isBoundaryWord_handleBoundary hg
  have hlen : (handleBoundary g).length = 4 * g := by simp [handleBoundary]
  have hchain : (handleBoundary g).IsChain (fun x y => turn (handlePosition g) x y = 1) := by
    refine List.isChain_iff_getElem.2 fun j hj => ?_
    rw [hlen] at hj
    simp only [handleBoundary, List.getElem_ofFn]
    have hn := handlePosition_next (g := g) (j := (⟨j, by omega⟩ : Fin (4 * g)))
      (k := (⟨j + 1, hj⟩ : Fin (4 * g))) (Nat.mod_eq_of_lt hj).symm
    rw [turn, hn, Int.sign_eq_one_iff_pos.2]
    rw [handlePosition_letterInv_handleLetter]
    simp only
    rw [Int.emod_eq_of_lt (by split_ifs <;> omega) (by split_ifs <;> omega)]
    omega
  have hne : handleBoundary g ≠ [] := by rw [← List.length_pos_iff, hlen]; omega
  obtain ⟨B, z, hz⟩ : ∃ B z, handleBoundary g = B ++ [z] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  obtain ⟨y, A, hy⟩ : ∃ y A, handleBoundary g = y :: A := List.exists_cons_of_ne_nil hne
  have hz' : z = handleLetter g ⟨4 * g - 1, by omega⟩ := by
    have e : (handleBoundary g).getLast hne = z := by simp [hz]
    rw [← e, List.getLast_eq_getElem]
    simp [handleBoundary]
  have hy' : y = handleLetter g ⟨0, by omega⟩ := by
    have e : (handleBoundary g)[0]'(by omega) = y := by simp [hy]
    rw [← e]
    simp [handleBoundary]
  have hturn : turn (handlePosition g) z y = -1 := by
    rw [turn, hz', hy', handlePosition_letterInv_handleLetter, handlePosition_handleLetter,
      Int.sign_eq_neg_one_iff_neg.2]
    simp only
    split_ifs <;> omega
  have h₁ : turnSum (handlePosition g) (handleBoundary g) = 4 * g - 1 := by
    rw [turnSum_of_isChain _ hne hchain, hlen]
    push_cast
    ring
  have h₂ : turnSum (handlePosition g) (handleBoundary g ++ handleBoundary g) = 8 * g - 3 := by
    conv_lhs => arg 2; arg 1; rw [hz]
    conv_lhs => arg 2; arg 2; rw [hy]
    rw [turnSum_append, ← hz, ← hy, h₁, hturn]
    ring
  have hsum : exponentSum (FreeGroup.mk (handleBoundary g)) = 0 := by
    rw [← boundaryWord_eq_handleBoundary, AGS.boundaryWord]
    induction List.finRange g with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, exponentSum_mul, ih]
      simp [exponentSum]
  rw [framingExponent_standard, boundaryWord_eq_handleBoundary, turnFraming, rotation, rotation,
    mul_mk, toWord_mk, toWord_mk, IsReduced.reduce_eq
      (hred.infix (List.prefix_append (handleBoundary g) (handleBoundary g)).isInfix),
    IsReduced.reduce_eq hred, h₁, h₂, hsum]
  omega

/-- **The exponent of the loop around the first handles.** -/
theorem framingExponent_initialBoundary {m : ℕ} (h : m ≤ g) :
    AGS.framingExponent (GluingPattern.puncturedTorus.rep g) (initialBoundary h) = 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [initialBoundary_zero]
    rfl
  rw [initialBoundary, framingExponent_handleInclusion, framingExponent_boundaryWord hm]

end DefectTQFT
