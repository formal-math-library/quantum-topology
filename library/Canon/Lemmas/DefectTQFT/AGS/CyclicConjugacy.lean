/-
Conjugate cyclically reduced words are rotations of each other.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CyclicLength
import Canon.Lemmas.GroupTheory.FreeGroup.Letter

/-!
# Conjugacy of cyclically reduced words

Two cyclically reduced words with conjugate values are rotations of each other, and the
conjugating element is a power of the value times the part of the word that is moved. In
particular the cyclic word of the value of a cyclically reduced word is the word itself.

## Main results

* `FreeGroup.exists_rotation_of_conj`: the rotation and the conjugating element.
* `FreeGroup.cyclicWord_mk`: the cyclic word of a cyclically reduced word.
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- The value of a word with a letter at its front. -/
theorem mk_cons (l : α × Bool) (L : List (α × Bool)) : mk (l :: L) = letterVal l * mk L := by
  rw [letterVal, mul_mk]
  rfl

omit [DecidableEq α] in
/-- The value of a word with a letter at its end. -/
theorem mk_concat (L : List (α × Bool)) (l : α × Bool) : mk (L ++ [l]) = mk L * letterVal l := by
  rw [letterVal, mul_mk]

/-- The cyclic word of a cyclically reduced word is the word. -/
theorem cyclicWord_mk {w : List (α × Bool)} (hw : IsCyclicallyReduced w) :
    cyclicWord (mk w) = w := by
  rw [cyclicWord, toWord_mk, hw.isReduced.reduce_eq]
  induction w using List.bidirectionalRec with
  | nil => simp
  | singleton a => simp
  | cons_append a l b _ =>
    rw [reduceCyclically.cons_append, if_neg]
    · rfl
    · have := (isCyclicallyReduced_cons_append_iff.1 hw).2
      rintro ⟨h₁, h₂⟩
      have h₃ := this h₁
      rw [← h₃] at h₂
      simp at h₂

omit [DecidableEq α] in
theorem isCyclicallyReduced_rotate {u v : List (α × Bool)}
    (h : IsCyclicallyReduced (u ++ v)) : IsCyclicallyReduced (v ++ u) := by
  have h2 := (h.flatten_replicate 3).isReduced
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h2
  have hred : IsReduced ((v ++ u) ++ (v ++ u)) := h2.infix ⟨u, v, by simp⟩
  refine ⟨hred.infix ⟨[], v ++ u, by simp⟩, fun a ha b hb => ?_⟩
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 ha
  obtain ⟨B, hB⟩ := List.head?_eq_some_iff.1 hb
  have e : v ++ u ++ (v ++ u) = A ++ [a] ++ (b :: B) := congrArg₂ (· ++ ·) hA hB
  have : IsReduced [a, b] := hred.infix ⟨A, B, by simp [e]⟩
  exact fun e => (isReduced_cons_cons.1 this).1 e

/-- **Conjugate cyclically reduced words are rotations of each other.** The conjugating element
is a power of the value times the part that is moved. -/
theorem exists_rotation_of_conj {w₀ : List (α × Bool)} (h₀ : IsCyclicallyReduced w₀) (hne : w₀ ≠ [])
    {w : List (α × Bool)} (hw : IsCyclicallyReduced w) {c : FreeGroup α}
    (h : c * mk w * c⁻¹ = mk w₀) :
    ∃ (A B : List (α × Bool)) (k : ℤ), w₀ = A ++ B ∧ w = B ++ A ∧ c = mk w₀ ^ k * mk A := by
  induction hn : c.toWord.length using Nat.strong_induction_on generalizing c w with
  | _ n ih =>
    subst hn
    rcases List.eq_nil_or_concat' c.toWord with hc | ⟨u, l, hc⟩
    · obtain rfl : c = 1 := toWord_eq_nil_iff.1 hc
      simp only [one_mul, inv_one, mul_one] at h
      have := congrArg toWord h
      rw [toWord_mk, toWord_mk, hw.isReduced.reduce_eq, h₀.isReduced.reduce_eq] at this
      exact ⟨[], w₀, 0, rfl, by simpa using this, by simp [← one_eq_mk]⟩
    have hu : IsReduced (u ++ [l]) := hc ▸ isReduced_toWord
    have hu' : IsReduced u := hu.infix ⟨[], [l], by simp⟩
    have hcmul : c = mk u * letterVal l := by rw [← mk_concat, ← hc, mk_toWord]
    have hlen : (mk u).toWord.length < c.toWord.length := by
      rw [toWord_mk, hu'.reduce_eq, hc, List.length_append, List.length_singleton]
      exact Nat.lt_succ_self _
    rcases w with _ | ⟨v, w'⟩
    · have h1 : mk w₀ = 1 := by rw [← h, ← one_eq_mk]; simp
      have := congrArg toWord h1
      rw [toWord_mk, h₀.isReduced.reduce_eq, toWord_one] at this
      exact absurd this hne
    rcases List.eq_nil_or_concat' (v :: w') with e | ⟨w'', x, e⟩
    · simp at e
    by_cases hlv : l = flipLetter v
    · -- the end of `c` cancels the first letter
      subst hlv
      have hrot : IsCyclicallyReduced (w' ++ [v]) := isCyclicallyReduced_rotate (u := [v]) hw
      have h' : mk u * mk (w' ++ [v]) * (mk u)⁻¹ = mk w₀ := by
        rw [← h, hcmul, mk_concat, mk_cons, letterVal_flipLetter]
        group
      obtain ⟨A, B, k, e₁, e₂, ec⟩ := ih _ hlen hrot h' rfl
      rcases List.eq_nil_or_concat' A with rfl | ⟨A', a, rfl⟩
      · simp only [List.nil_append, List.append_nil] at e₁ e₂
        refine ⟨w', [v], k - 1, by rw [e₂, e₁], rfl, ?_⟩
        rw [hcmul, ec, e₁, ← e₂, mk_concat, letterVal_flipLetter, ← one_eq_mk, zpow_sub_one]
        group
      · rw [← List.append_assoc, List.append_singleton_inj] at e₂
        obtain ⟨rfl, rfl⟩ := e₂
        refine ⟨A', v :: B, k, by simp [e₁], by simp, ?_⟩
        rw [hcmul, ec, mk_concat, letterVal_flipLetter]
        group
    by_cases hlx : l = x
    · -- the end of `c` cancels the last letter of the conjugate word
      subst hlx
      rw [e] at hw h ⊢
      have hrot : IsCyclicallyReduced (l :: w'') := isCyclicallyReduced_rotate (v := [l]) hw
      have h' : mk u * mk (l :: w'') * (mk u)⁻¹ = mk w₀ := by
        rw [← h, hcmul, mk_concat, mk_cons]
        group
      obtain ⟨A, B, k, e₁, e₂, ec⟩ := ih _ hlen hrot h' rfl
      rcases B with _ | ⟨b, B⟩
      · simp only [List.nil_append, List.append_nil] at e₁ e₂
        refine ⟨[l], w'', k + 1, by simp [e₁, e₂], rfl, ?_⟩
        rw [hcmul, ec, e₁, zpow_add_one, show mk [l] = letterVal l from rfl]
      · rw [List.cons_append, List.cons.injEq] at e₂
        obtain ⟨rfl, rfl⟩ := e₂
        refine ⟨A ++ [l], B, k, by simp [e₁], by simp, ?_⟩
        rw [hcmul, ec, mk_concat]
        group
    -- no cancellation: the word would not be cyclically reduced
    exfalso
    have hinv : c⁻¹ = mk (invRev c.toWord) := by rw [← inv_mk, mk_toWord]
    have hword : mk (c.toWord ++ (v :: w') ++ invRev c.toWord) = mk w₀ := by
      rw [← h, ← mul_mk, ← mul_mk, ← hinv, mk_toWord]
    have hred : IsReduced (c.toWord ++ (v :: w') ++ invRev c.toWord) := by
      have h₁ : IsReduced (c.toWord ++ v :: w') := by
        rw [IsReduced, List.isChain_append]
        refine ⟨isReduced_toWord, hw.isReduced, fun a ha b hb => ?_⟩
        rw [hc] at ha
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_some_iff]
          at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        intro e1
        rcases fst_eq_fst_iff.1 e1 with rfl | rfl
        · rfl
        · exact absurd rfl hlv
      rw [IsReduced, List.isChain_append]
      refine ⟨h₁, ?_, fun a ha b hb => ?_⟩
      · rw [← toWord_inv]
        exact isReduced_toWord
      · rw [e, ← List.append_assoc] at ha
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_some_iff]
          at ha
        rw [hc] at hb
        simp only [invRev, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
          List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        intro e1
        rcases fst_eq_fst_iff.1 e1 with e2 | e2
        · rw [e2]
        · exact absurd (by simpa [flipLetter] using e2.symm) hlx
    have heq : c.toWord ++ (v :: w') ++ invRev c.toWord = w₀ := by
      have := congrArg toWord hword
      rwa [toWord_mk, toWord_mk, hred.reduce_eq, h₀.isReduced.reduce_eq] at this
    obtain ⟨u₀, U, hU⟩ := List.exists_cons_of_ne_nil (l := c.toWord) (by simp [hc])
    rw [hU] at heq
    have h₁ : w₀.head? = some u₀ := by simp [← heq]
    have h₂ : w₀.getLast? = some (flipLetter u₀) := by
      rw [← heq, show invRev (u₀ :: U) = invRev U ++ [flipLetter u₀] by simp [invRev, flipLetter],
        ← List.append_assoc, List.getLast?_append]
      simp
    have := h₀.2 (flipLetter u₀) h₂ u₀ h₁ rfl
    simp [flipLetter] at this

end FreeGroup
