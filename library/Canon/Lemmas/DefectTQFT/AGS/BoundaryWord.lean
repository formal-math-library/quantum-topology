import Canon.Lemmas.DefectTQFT.AGS.TurnSum
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod

/-!
# The boundary word of a ribbon rose

A word runs along the boundary when at each corner its two directions are next to each other,
the base point counting as the position `0`.  The turns change by a constant when an element is
multiplied by such a word, and a function on the group whose value changes along finitely many
edges of the tree only and which the boundary word does not change is constant.

## Main definitions

* `DefectTQFT.IsBoundaryWord`: words along the boundary of a ribbon rose with one boundary circle.

## Main results

* `DefectTQFT.IsBoundaryWord.rotationDefect_eq`: the turns along the boundary.
* `DefectTQFT.IsBoundaryWord.eq_const`: the constancy.
-/

open FreeGroup

namespace DefectTQFT

variable {α : Type*}

/-- Two consecutive letters of the periodic word of `R` give a corner, from the end of the first
to the start of the second. -/
def IsCorner (R : List (α × Bool)) (q r : α × Bool) : Prop :=
  ∃ A B, R ++ R = A ++ letterInv q :: r :: B

/-- `R` runs along the only boundary circle of the rose with letter positions `pos`, starting
and ending at the position `0` of the base point, with all corners on the side `σ`. -/
structure IsBoundaryWord (pos : α × Bool → ℤ) (R : List (α × Bool)) (σ : ℤ) : Prop where
  /-- The positions of the letters are positive. -/
  pos_pos : ∀ x, 0 < pos x
  /-- The word is not empty. -/
  ne_nil : R ≠ []
  /-- The word is cyclically reduced. -/
  isReduced : IsReduced (R ++ R)
  /-- Inside the word no direction lies between the two directions of a corner. -/
  adjacent : ∀ A a b B, R = A ++ a :: b :: B →
    orientationSign (pos (letterInv a)) (pos b) 0 = σ ∧
      ∀ x, x ≠ letterInv a → x ≠ b → orientationSign (pos (letterInv a)) (pos b) (pos x) = σ
  /-- The word starts next to the base point. -/
  first : ∀ b ∈ R.head?, ∀ x, x ≠ b → orientationSign 0 (pos b) (pos x) = σ
  /-- The word ends next to the base point. -/
  last : ∀ a ∈ R.getLast?, ∀ x, x ≠ letterInv a →
    orientationSign (pos (letterInv a)) 0 (pos x) = σ
  /-- The corners join all directions, also those away from one of them. -/
  connected : ∀ z : Option (α × Bool), ∀ x y : α × Bool, (∀ c ∈ z, x ≠ c ∧ y ≠ c) →
    Relation.ReflTransGen (fun q r => (IsCorner R q r ∨ IsCorner R r q) ∧
      ∀ c ∈ z, q ≠ c ∧ r ≠ c) x y

variable [DecidableEq α] (pos : α × Bool → ℤ)

/-- The coboundary of the sum of turns. -/
def rotationDefect (z w : FreeGroup α) : ℤ :=
  rotation pos (z * w) - rotation pos z - rotation pos w

variable {pos}

/-- The coboundary is a cocycle. -/
theorem rotationDefect_mul (u v w : FreeGroup α) :
    rotationDefect pos u (v * w) =
      rotationDefect pos u v + rotationDefect pos (u * v) w - rotationDefect pos v w := by
  simp only [rotationDefect, mul_assoc]
  ring

variable {R : List (α × Bool)} {σ : ℤ} (hR : IsBoundaryWord pos R σ)

include hR

omit [DecidableEq α] in
/-- The word is reduced. -/
theorem IsBoundaryWord.isReduced_self : IsReduced R :=
  hR.isReduced.infix (List.prefix_append R R).isInfix

/-- **The turns along the boundary.** Multiplying by the boundary word changes the turns by a
constant, except at the two elements that end at the base point. -/
theorem IsBoundaryWord.rotationDefect_eq {z : FreeGroup α} (h₁ : z ≠ 1)
    (h₂ : z ≠ (FreeGroup.mk R)⁻¹) :
    rotationDefect pos z (FreeGroup.mk R) = -σ := by
  obtain ⟨A, B, C, hz, hw, hzw⟩ := exists_cancel_toWord z (FreeGroup.mk R)
  have hRw : (FreeGroup.mk R).toWord = R := by rw [toWord_mk, hR.isReduced_self.reduce_eq]
  rw [hRw] at hw
  have hzr : IsReduced (A ++ C) := hz ▸ isReduced_toWord
  have hbr : IsReduced (A ++ B) := hzw ▸ isReduced_toWord
  simp only [rotationDefect, rotation, hz, hzw, hRw]
  have hC := turnSum_invRev pos C
  rcases A.eq_nil_or_concat with rfl | ⟨A', p, rfl⟩
  · rcases C with _ | ⟨c, C'⟩
    · exact absurd (toWord_eq_nil_iff.1 (by simpa using hz)) h₁
    rcases B with _ | ⟨r, B'⟩
    · refine absurd ?_ h₂
      rw [eq_inv_iff_mul_eq_one, ← toWord_eq_nil_iff]
      simpa using hzw
    have e : invRev (c :: C') = invRev C' ++ [letterInv c] := by simp [invRev, letterInv]
    rw [e] at hw hC
    have hadj := (hR.adjacent (invRev C') (letterInv c) r B' (by simpa using hw)).1
    simp only [List.nil_append]
    rw [hw, turnSum_append pos (letterInv c) (invRev C') r B', hC, ← hadj]
    simp only [turn, orientationSign, letterInv, Bool.not_not, Prod.mk.eta, zero_sub, sub_zero,
      Int.sign_neg, Int.sign_eq_one_iff_pos.2 (hR.pos_pos r),
      Int.sign_eq_one_iff_pos.2 (hR.pos_pos c)]
    ring
  rw [List.concat_eq_append] at hzr hbr hzw hz ⊢
  rcases C with _ | ⟨c, C'⟩
  · rcases B with _ | ⟨r, B'⟩
    · exact absurd (by simpa [invRev] using hw) hR.ne_nil
    have hwR : R = r :: B' := by simpa [invRev] using hw
    have hne : letterInv p ≠ r := fun e => by
      have h := (List.isChain_append.1 hbr).2.2 p (by simp) r (by simp)
      exact (isReduced_pair_iff p r).1 h e.symm
    have hf := hR.first r (by simp [hwR]) (letterInv p) hne
    rw [List.append_nil, turnSum_append pos p A' r B', hwR, ← hf]
    simp only [turn, orientationSign, zero_sub, sub_zero, Int.sign_neg,
      Int.sign_eq_one_iff_pos.2 (hR.pos_pos r),
      Int.sign_eq_one_iff_pos.2 (hR.pos_pos (letterInv p))]
    rw [show pos (letterInv p) - pos r = -(pos r - pos (letterInv p)) by simp, Int.sign_neg]
    ring
  have hpc : letterInv p ≠ c := fun e => by
    have h := (List.isChain_append.1 hzr).2.2 p (by simp) c (by simp)
    exact (isReduced_pair_iff p c).1 h e.symm
  rcases B with _ | ⟨r, B'⟩
  · have hwR : R = invRev C' ++ [letterInv c] := by simpa [invRev, letterInv] using hw
    have hl := hR.last (letterInv c) (by simp [hwR]) (letterInv p)
      (by simpa [letterInv] using hpc)
    have hR' : turnSum pos R = -turnSum pos (c :: C') := by
      rw [← hC, hwR]
      simp [invRev, letterInv]
    rw [List.append_nil, turnSum_append pos p A' c C', hR', ← hl]
    simp only [turn, orientationSign, letterInv, Bool.not_not, Prod.mk.eta, zero_sub, sub_zero,
      Int.sign_neg, Int.sign_eq_one_iff_pos.2 (hR.pos_pos c),
      Int.sign_eq_one_iff_pos.2 (hR.pos_pos (p.1, !p.2))]
    ring
  have e : invRev (c :: C') = invRev C' ++ [letterInv c] := by simp [invRev, letterInv]
  rw [e] at hw hC
  have hpr : letterInv p ≠ r := fun h' => by
    have h := (List.isChain_append.1 hbr).2.2 p (by simp) r (by simp)
    exact (isReduced_pair_iff p r).1 h h'.symm
  have hadj := (hR.adjacent (invRev C') (letterInv c) r B' (by simpa using hw)).2 (letterInv p)
    (by simpa [letterInv] using hpc) hpr
  rw [turnSum_append pos p A' r B', turnSum_append pos p A' c C', hw,
    turnSum_append pos (letterInv c) (invRev C') r B', hC, ← hadj]
  simp only [turn, orientationSign, letterInv, Bool.not_not, Prod.mk.eta]
  rw [show pos (p.1, !p.2) - pos r = -(pos r - pos (p.1, !p.2)) by simp, Int.sign_neg]
  ring

omit [DecidableEq α] in
/-- Powers of the boundary word are reduced words. -/
theorem IsBoundaryWord.isReduced_replicate : ∀ n, IsReduced (List.replicate n R).flatten
  | 0 => by simp
  | 1 => by simpa using hR.isReduced_self
  | n + 2 => by
    have e : (List.replicate (n + 2) R).flatten = R ++ R ++ (List.replicate n R).flatten := by
      simp [List.replicate_succ]
    rw [e]
    refine hR.isReduced.append_overlap ?_ hR.ne_nil
    simpa [List.replicate_succ] using IsBoundaryWord.isReduced_replicate (n + 1)

omit hR [DecidableEq α] in
/-- A word repeated is a power. -/
theorem mk_flatten_replicate (R : List (α × Bool)) :
    ∀ n, FreeGroup.mk (List.replicate n R).flatten = (FreeGroup.mk R) ^ n
  | 0 => by simp [one_eq_mk]
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, ← mul_mk, mk_flatten_replicate R n, pow_succ']

/-- From any reduced word `P` a line of right multiples by the boundary word leaves through the
two directions of a corner. -/
theorem IsBoundaryWord.exists_line {q r : α × Bool} (hc : IsCorner R q r) {P : List (α × Bool)}
    (hP : IsReduced P) (hq : ∀ c ∈ P.getLast?, q ≠ letterInv c)
    (hr : ∀ c ∈ P.getLast?, r ≠ letterInv c) :
    ∃ w : FreeGroup α, ∀ n : ℕ, ∃ L L' : List (α × Bool), n ≤ L.length ∧ n ≤ L'.length ∧
      (w * FreeGroup.mk R ^ (n + 2)).toWord = P ++ r :: L ∧
      (w * (FreeGroup.mk R)⁻¹ ^ (n + 2)).toWord = P ++ q :: L' := by
  obtain ⟨A, B, hAB⟩ := hc
  refine ⟨FreeGroup.mk P * (FreeGroup.mk (A ++ [letterInv q]))⁻¹, fun n => ?_⟩
  have hlen : ∀ m, (List.replicate m R).flatten.length = m * R.length := by simp
  have hn : ∀ m, m ≤ m * R.length := fun m =>
    Nat.le_mul_of_pos_right m (List.length_pos_iff.2 hR.ne_nil)
  have hrev : ∀ m, invRev (List.replicate m R).flatten =
      (List.replicate m (invRev R)).flatten := by
    intro m
    induction m with
    | zero => simp [invRev]
    | succ m ih =>
      conv_rhs => rw [List.replicate_succ', List.flatten_append]
      conv_lhs => rw [List.replicate_succ, List.flatten_cons, invRev_append, ih]
      simp
  refine ⟨B ++ (List.replicate n R).flatten,
    invRev A ++ (List.replicate (n + 2) (invRev R)).flatten, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen]
    exact (hn n).trans (Nat.le_add_left _ _)
  · rw [List.length_append, ← hrev, invRev_length, invRev_length, hlen]
    exact le_add_left ((Nat.le_add_right n 2).trans (hn (n + 2)))
  · have e : (List.replicate (n + 2) R).flatten =
        A ++ [letterInv q] ++ (r :: (B ++ (List.replicate n R).flatten)) := by
      simp only [List.replicate_succ, List.flatten_cons, ← List.append_assoc, hAB]
      simp
    have e' : FreeGroup.mk P * (FreeGroup.mk (A ++ [letterInv q]))⁻¹ * FreeGroup.mk R ^ (n + 2) =
        FreeGroup.mk (P ++ r :: (B ++ (List.replicate n R).flatten)) := by
      rw [← mk_flatten_replicate, e, ← mul_mk (L₁ := A ++ [letterInv q]), mul_assoc,
        inv_mul_cancel_left, mul_mk]
    rw [e', toWord_mk]
    refine (isReduced_append hP (IsReduced.infix (hR.isReduced_replicate (n + 2)) ?_)
      fun a ha b hb => ?_).reduce_eq
    · exact e ▸ (List.suffix_append _ _).isInfix
    · obtain rfl : r = b := by simpa using hb
      exact hr a ha
  · have hinv : IsReduced (invRev (A ++ [letterInv q]) ++
        (List.replicate (n + 2) (invRev R)).flatten) := by
      rw [← hrev, ← invRev_append]
      refine IsReduced.of_reduce_eq ?_
      rw [reduce_invRev, IsReduced.reduce_eq]
      refine IsReduced.infix (hR.isReduced_replicate (n + 4)) ⟨[], r :: B, ?_⟩
      conv_rhs => rw [show n + 4 = n + 2 + 2 from rfl, List.replicate_add, List.flatten_append,
        show (List.replicate 2 R).flatten = R ++ R by simp [List.replicate_succ], hAB]
      simp
    have e2 : invRev (A ++ [letterInv q]) = q :: invRev A := by simp [invRev, letterInv]
    have e' :
        FreeGroup.mk P * (FreeGroup.mk (A ++ [letterInv q]))⁻¹ * (FreeGroup.mk R)⁻¹ ^ (n + 2) =
        FreeGroup.mk (P ++ q :: (invRev A ++ (List.replicate (n + 2) (invRev R)).flatten)) := by
      rw [inv_mk, inv_mk, ← mk_flatten_replicate, mul_mk, mul_mk, e2]
      simp
    rw [e', toWord_mk]
    rw [e2] at hinv
    refine (isReduced_append hP hinv fun a ha b hb => ?_).reduce_eq
    obtain rfl : q = b := by simpa using hb
    exact hq a ha

variable {M : Type*}

/-- **Constancy.** A function on the group that changes along finitely many edges only and is
unchanged by the boundary word is constant. -/
theorem IsBoundaryWord.eq_const [Nonempty α] {f : FreeGroup α → M}
    (hedge : ∃ N, ∀ (w : FreeGroup α) (x : α × Bool), N ≤ w.toWord.length →
      f (w * FreeGroup.mk [x]) = f w)
    (hinv : ∀ w, f (w * FreeGroup.mk R) = f w) (w : FreeGroup α) : f w = f 1 := by
  obtain ⟨N, hN⟩ := hedge
  have hpow : ∀ (w : FreeGroup α) (n : ℕ), f (w * FreeGroup.mk R ^ n) = f w := by
    intro w n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, hinv, ih]
  have hipow : ∀ (w : FreeGroup α) (n : ℕ), f (w * (FreeGroup.mk R)⁻¹ ^ n) = f w := fun w n => by
    rw [← hpow (w * (FreeGroup.mk R)⁻¹ ^ n) n, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  -- along a reduced word only the first `max (N, 1)` letters matter
  have hprefix : ∀ (L : List (α × Bool)) (P : List (α × Bool)), N ≤ P.length →
      IsReduced (P ++ L) → f (FreeGroup.mk (P ++ L)) = f (FreeGroup.mk P) := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro P hP hr
      have h := ih (P ++ [x]) (by simp; omega) (by simpa using hr)
      have hPr : IsReduced P := hr.infix (List.prefix_append P (x :: L)).isInfix
      rw [show P ++ x :: L = P ++ [x] ++ L by simp, h, ← mul_mk, hN]
      rwa [toWord_mk, hPr.reduce_eq]
  let Deep (P : List (α × Bool)) (v : M) : Prop :=
    ∀ L, N ≤ P.length + L.length → IsReduced (P ++ L) → f (FreeGroup.mk (P ++ L)) = v
  -- by descending the length of the common beginning
  have hdesc : ∀ d : ℕ, ∀ P : List (α × Bool), IsReduced P → N + 1 ≤ P.length + d →
      ∃ v, Deep P v := by
    intro d
    induction d with
    | zero => exact fun P hP hd => ⟨f (FreeGroup.mk P), fun L _ hr => hprefix L P (by omega) hr⟩
    | succ d ih =>
      intro P hP hd
      rcases le_or_gt N P.length with hle | hlt
      · exact ⟨f (FreeGroup.mk P), fun L _ hr => hprefix L P hle hr⟩
      have hchild : ∀ x, (∀ c ∈ P.getLast?, x ≠ letterInv c) → ∃ v, Deep (P ++ [x]) v := by
        intro x hx
        refine ih _ (isReduced_append hP IsReduced.singleton fun a ha b hb => ?_)
          (by simp; omega)
        obtain rfl : x = b := by simpa using hb
        exact hx a ha
      have hstep : ∀ q r, (∀ c ∈ P.getLast?, q ≠ letterInv c) →
          (∀ c ∈ P.getLast?, r ≠ letterInv c) → IsCorner R q r → ∀ v v',
          Deep (P ++ [q]) v → Deep (P ++ [r]) v' → v = v' := by
        intro q r hq hr hc v v' hv hv'
        obtain ⟨w, hw⟩ := hR.exists_line hc hP hq hr
        obtain ⟨L, L', hL, hL', e, e'⟩ := hw N
        have h1 : f (w * FreeGroup.mk R ^ (N + 2)) = v' := by
          rw [← mk_toWord (x := w * FreeGroup.mk R ^ (N + 2)), e,
            show P ++ r :: L = P ++ [r] ++ L by simp]
          exact hv' L (by simp; omega) (by
            simpa using e ▸ isReduced_toWord (x := w * FreeGroup.mk R ^ (N + 2)))
        have h2 : f (w * (FreeGroup.mk R)⁻¹ ^ (N + 2)) = v := by
          rw [← mk_toWord (x := w * (FreeGroup.mk R)⁻¹ ^ (N + 2)), e',
            show P ++ q :: L' = P ++ [q] ++ L' by simp]
          exact hv L' (by simp; omega) (by
            simpa using e' ▸ isReduced_toWord (x := w * (FreeGroup.mk R)⁻¹ ^ (N + 2)))
        rw [← h1, ← h2, hpow, hipow]
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α × Bool, ∀ c ∈ P.getLast?, x₀ ≠ letterInv c := by
        rcases P.eq_nil_or_concat with rfl | ⟨P', p, rfl⟩
        · exact ⟨(Classical.arbitrary α, true), by simp⟩
        · refine ⟨p, fun c hc e => ?_⟩
          obtain rfl : p = c := by simpa using hc
          simpa [letterInv] using congrArg Prod.snd e
      obtain ⟨v, hv⟩ := hchild x₀ hx₀
      have hall : ∀ x, (∀ c ∈ P.getLast?, x ≠ letterInv c) → Deep (P ++ [x]) v := by
        intro x hx
        have hpath := hR.connected (P.getLast?.map letterInv) x₀ x fun c hc => by
          obtain ⟨d, hd, rfl⟩ := Option.mem_map.1 hc
          exact ⟨hx₀ d hd, hx d hd⟩
        induction hpath with
        | refl => exact hv
        | @tail q r _ hstep' ihp =>
          have hqn : ∀ c ∈ P.getLast?, q ≠ letterInv c ∧ r ≠ letterInv c := fun c hc =>
            hstep'.2 _ (Option.mem_map.2 ⟨c, hc, rfl⟩)
          have hqv := ihp fun c hc => (hqn c hc).1
          obtain ⟨v', hv'⟩ := hchild r hx
          rcases hstep'.1 with hc | hc
          · rwa [hstep q r (fun c hc => (hqn c hc).1) hx hc v v' hqv hv']
          · rwa [← hstep r q hx (fun c hc => (hqn c hc).1) hc v' v hv' hqv]
      refine ⟨v, fun L hL hr => ?_⟩
      rcases L with _ | ⟨x, L⟩
      · simp at hL; omega
      have hx : ∀ c ∈ P.getLast?, x ≠ letterInv c := fun c hc =>
        (isReduced_pair_iff c x).1 ((List.isChain_append.1 hr).2.2 c hc x (by simp))
      simpa using hall x hx L (by simp at hL ⊢; omega) (by simpa using hr)
  obtain ⟨v, hv⟩ := hdesc (N + 1) [] IsReduced.nil (by simp)
  -- every element is moved far out by the boundary word
  have hout : ∀ w : FreeGroup α, f w = v := by
    intro w
    have hlen : ((FreeGroup.mk R) ^ (N + w.toWord.length)).toWord.length =
        (N + w.toWord.length) * R.length := by
      rw [← mk_flatten_replicate, toWord_mk, (hR.isReduced_replicate _).reduce_eq]
      simp
    rw [← hpow w (N + w.toWord.length)]
    have hge : N ≤ (w * FreeGroup.mk R ^ (N + w.toWord.length)).toWord.length := by
      have h := norm_mul_le w⁻¹ (w * FreeGroup.mk R ^ (N + w.toWord.length))
      rw [inv_mul_cancel_left, norm_inv_eq, FreeGroup.norm, FreeGroup.norm, FreeGroup.norm,
        hlen] at h
      have := Nat.le_mul_of_pos_right (N + w.toWord.length) (List.length_pos_iff.2 hR.ne_nil)
      omega
    rw [← mk_toWord (x := w * FreeGroup.mk R ^ (N + w.toWord.length))]
    exact hv (w * FreeGroup.mk R ^ (N + w.toWord.length)).toWord
      (by simpa only [List.length_nil, Nat.zero_add] using hge)
      (by simpa only [List.nil_append] using isReduced_toWord)
  rw [hout w, hout 1]

end DefectTQFT
