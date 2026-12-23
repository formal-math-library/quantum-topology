/-
Diagrams that end in an exchange of two neighbouring strands.
-/
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Orders

/-!
# Two neighbours exchanged

Where two colours that occur once each stand next to each other at the top and in the other order
at the bottom, a diagram is the crossing of the two strands over another diagram: the other strands
are taken off at the ends, and of two strands the diagrams are the crossing times dots.

## Main results

* `FloerLinks.Webster.mul_mul_mem_range_T`: such a diagram begins with the crossing.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster

variable {I : Type u} {a b d : I}

/-- A pair of other entries survives when one entry is erased. -/
theorem pair_sublist_eraseIdx {t : List I} {p : ℕ} (hp : t[p]? = some d) (hb : b ≠ d) (ha : a ≠ d)
    (h : [b, a].Sublist t) : [b, a].Sublist (t.eraseIdx p) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  rw [← List.take_append_drop p t, List.drop_eq_getElem_cons hlt, List.sublist_append_iff] at h
  obtain ⟨m₁, m₂, e, h₁, h₂⟩ := h
  rw [List.eraseIdx_eq_take_drop_succ, e]
  refine h₁.append ((List.sublist_cons_iff.1 h₂).resolve_right ?_)
  rintro ⟨r, rfl, -⟩
  have hm : t[p] ∈ [b, a] := e ▸ List.mem_append_right m₁ List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.elim (Ne.symm hb) (Ne.symm ha)

variable [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k}

/-- **Two neighbours that a diagram exchanges are crossed at its top.** -/
theorem mul_mul_mem_range_T (hab : a ≠ b) : ∀ {n : ℕ} {u₁ u₂ t : List I},
    (u₁ ++ a :: b :: u₂).length = n → t.length = n → a ∉ u₁ → a ∉ u₂ → b ∉ u₁ → b ∉ u₂ →
    [b, a].Sublist t → ∀ x : SizeAlgebra P n,
      E P (u₁ ++ a :: b :: u₂) * x * E P t ∈ (AddMonoidHom.mulLeft (T P u₁.length)).range
  | 0, u₁, u₂, t, hzl, _, _, _, _, _, _, _ => by simp at hzl
  | n + 1, u₁, u₂, t, hzl, htl, ha₁, ha₂, hb₁, hb₂, hsub, x => by
    set z := u₁ ++ a :: b :: u₂ with hz
    set y := E P z * x * E P t with hy
    have hEz : E P z * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, (isIdempotentElem_E z).eq]
    have hEt : y * E P t = y := by rw [hy, mul_assoc, (isIdempotentElem_E t).eq]
    rcases u₂.eq_nil_or_concat' with hu₂ | ⟨u₂', d, rfl⟩
    swap
    · -- the strand at the right end
      have hz' : z = (u₁ ++ a :: b :: u₂') ++ [d] := by simp [hz]
      have hl : (u₁ ++ a :: b :: u₂').length = n := by
        rw [hz', List.length_append] at hzl; simpa using hzl
      have hda : a ≠ d := fun e => ha₂ (by simp [e])
      have hdb : b ≠ d := fun e => hb₂ (by simp [e])
      obtain ⟨g, -, hg⟩ := (isLeftFree_addLast (P := P) d htl).exists_coeff y
        (by rw [addLast_one, ← hEz, ← mul_assoc, colour_mul_E, if_pos (by simp [hz', ← hl])]) hEt
      rw [← hEz, ← hg, Finsupp.mul_sum]
      refine sum_mem fun m _ => ?_
      obtain ⟨x', hx'⟩ := mul_mul_mem_range_T hab hl
        (show (t.eraseIdx m.1.1).length = n by
          rw [List.length_eraseIdx_of_lt (by omega), htl, Nat.add_sub_cancel])
        ha₁ (fun h => ha₂ (by simp [h])) hb₁ (fun h => hb₂ (by simp [h]))
        (pair_sublist_eraseIdx m.1.2 hdb hda hsub) (g m)
      refine ⟨colour P n d * (addLast P n d x' * lastWord P t n d m), ?_⟩
      have hT : addLast P n d (T P u₁.length) = T P u₁.length * colour P n d := by
        rw [addLast_apply, addStrand_T (by simp [← hl])]
      have h := congrArg (addLast P n d · * lastWord P t n d m) hx'
      simp only [AddMonoidHom.coe_mulLeft, map_mul, hT, addLast_E d hl, ← hz', mul_assoc,
        (isLeftFree_addLast (P := P) d htl).left_mul m] at h ⊢
      exact h
    subst hu₂
    rcases u₁ with _ | ⟨d, u₁⟩
    swap
    · -- the strand at the left end
      have hl : (u₁ ++ [a, b]).length = n := by simpa [hz] using hzl
      have hda : a ≠ d := fun e => ha₁ (by simp [e])
      have hdb : b ≠ d := fun e => hb₁ (by simp [e])
      obtain ⟨g, -, hg⟩ := (isLeftFree_addFirst (P := P) d htl).exists_coeff y
        (by rw [addFirst_one, ← hEz, ← mul_assoc, colour_mul_E, if_pos (by simp [hz])]) hEt
      rw [← hEz, ← hg, Finsupp.mul_sum]
      refine sum_mem fun m _ => ?_
      obtain ⟨x', hx'⟩ := mul_mul_mem_range_T hab hl
        (show (t.eraseIdx m.1.1).length = n by
          rw [List.length_eraseIdx_of_lt (by omega), htl, Nat.add_sub_cancel])
        (fun h => ha₁ (by simp [h])) ha₂ (fun h => hb₁ (by simp [h])) hb₂
        (pair_sublist_eraseIdx m.1.2 hdb hda hsub) (g m)
      refine ⟨colour P 0 d * (addFirst P n d x' * firstWord P t n d m), ?_⟩
      have hT : addFirst P n d (T P u₁.length) = T P (u₁.length + 1) * colour P 0 d :=
        addFirst_T d (by simp [← hl])
      have h := congrArg (addFirst P n d · * firstWord P t n d m) hx'
      simp only [AddMonoidHom.coe_mulLeft, map_mul, hT, addFirst_E d hl, mul_assoc,
        (isLeftFree_addFirst (P := P) d htl).left_mul m] at h ⊢
      simpa [hz] using h
    -- two strands
    obtain rfl : n = 1 := by simpa [hz] using hzl.symm
    obtain rfl : t = [b, a] := (hsub.eq_of_length (by simpa using htl.symm)).symm
    obtain ⟨g, -, hg⟩ := (isRightFree_addLast (P := P) a hzl).exists_coeff y hEz
      (by rw [addLast_one, ← hEt, mul_assoc, E_mul_colour, if_pos (by simp)])
    rw [← hg]
    refine sum_mem fun m _ => ?_
    obtain ⟨⟨⟨p, hp⟩, hq⟩, j⟩ := m
    obtain rfl : p = 0 := by
      rcases p with _ | _ | p
      · rfl
      · exact absurd (by simpa [hz] using hq) hab.symm
      · omega
    refine ⟨E P [b, a] * (X P 1 ^ j * addLast P 1 a (g (⟨⟨0, hp⟩, hq⟩, j))), ?_⟩
    have hword : (reflect P 2 ∘ lastWord P z 1 a) (⟨⟨0, hp⟩, hq⟩, j) =
        T P 0 * (E P [b, a] * X P 1 ^ j) := by
      rw [← mul_assoc, T_mul_E, show swapAt [b, a] 0 = z from swapAt_append [] [] b a,
        Function.comp_apply, lastWord, reflect_mul, reflect_mul, reflect_E, reflect_pow, reflect_X,
        Nat.sub_zero, cycle, cycle, one_mul, reflect_T]
    rw [AddMonoidHom.coe_mulLeft]
    dsimp only
    rw [hword]
    simp only [mul_assoc, List.length_nil]

end FloerLinks.Webster

end
