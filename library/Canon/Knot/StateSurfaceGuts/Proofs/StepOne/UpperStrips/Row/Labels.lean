/-
The labels at the joins of a closed row of tangles.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Certificate
import Mathlib.Data.Fintype.Card

/-!
# The labels at the joins of a closed row

The positive tangles of a closed row cut it into stretches.  A stretch has one circle, one node
above and one node below.  Between two stretches lies a node for each face that the tangles
separate, a negative tangle with one crossing behind separating none.  With three or more
stretches these labels tell the pairs of nodes at the joins apart, up to joins that one tangle
connects.

## Main definitions

* `SkeinStructure.Guts.UpperTangle.back`, `SkeinStructure.Guts.UpperTangle.next`: the last place
  of a kind up to a given one and the first after it.
* `SkeinStructure.Guts.UpperTangle.RowKinds`: the kinds of the tangles, with the labels they give
  to the joins and the boundary of each tangle.

## Main results

* `SkeinStructure.Guts.UpperTangle.RowKinds.top_eq_bottom`: the two pairs that may agree.
-/

namespace SkeinStructure.Guts.UpperTangle

open Finset

variable {n : ℕ}

/-- How far back from `k` the last place with `p` is. -/
def ago (p : Fin (n + 1) → Bool) (k : Fin (n + 1)) : Fin (n + 1) :=
  if h : (univ.filter fun d => p (k - d)).Nonempty then
    (univ.filter fun d => p (k - d)).min' h
  else 0

/-- The last place with `p` up to `k`, in the cyclic order. -/
def back (p : Fin (n + 1) → Bool) (k : Fin (n + 1)) : Fin (n + 1) :=
  k - ago p k

/-- The first place with `p` after `k`, in the cyclic order. -/
def next (p : Fin (n + 1) → Bool) (k : Fin (n + 1)) : Fin (n + 1) :=
  -back (fun a => p (-a)) (-(k + 1))

variable {p : Fin (n + 1) → Bool} (hp : ∃ a, p a)
include hp

/-- Some place back has `p`, and none nearer. -/
theorem ago_spec (k : Fin (n + 1)) :
    p (k - ago p k) ∧ ∀ d, p (k - d) → ago p k ≤ d := by
  obtain ⟨a, ha⟩ := hp
  have h : (univ.filter fun d => p (k - d)).Nonempty := ⟨k - a, by simpa using ha⟩
  rw [ago, dif_pos h]
  exact ⟨by simpa using min'_mem _ h, fun d hd => min'_le _ _ (by simpa using hd)⟩

/-- The last place has `p`. -/
theorem apply_back (k : Fin (n + 1)) : p (back p k) :=
  (ago_spec hp k).1

/-- A place with `p` is its own last one. -/
theorem back_of_apply {k : Fin (n + 1)} (hk : p k) : back p k = k := by
  have : ago p k = 0 := le_antisymm ((ago_spec hp k).2 0 (by simpa using hk)) (Fin.zero_le _)
  simp [back, this]

/-- Away from `p` one steps back. -/
theorem ago_of_not_apply {k : Fin (n + 1)} (hk : ¬p k) :
    back p k = back p (k - 1) ∧ (ago p (k - 1) : ℕ) + 1 = ago p k := by
  obtain ⟨h₁, h₂⟩ := ago_spec hp k
  obtain ⟨h₁', h₂'⟩ := ago_spec hp (k - 1)
  have hne : ago p k ≠ 0 := fun h => hk (by simpa [h] using h₁)
  have h0 : (ago p k : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
  have hle : (ago p (k - 1) : ℕ) ≤ ((ago p k - 1 : Fin (n + 1)) : ℕ) :=
    h₂' _ (by rwa [show k - 1 - (ago p k - 1) = k - ago p k by abel])
  rw [Fin.coe_sub_one, if_neg hne] at hle
  have hlt := (ago p k).isLt
  have hadd : ((ago p (k - 1) + 1 : Fin (n + 1)) : ℕ) = ago p (k - 1) + 1 :=
    Fin.val_add_one_of_lt' (by omega)
  have hle' := Fin.le_def.1 (h₂ (ago p (k - 1) + 1) (by
    rwa [show k - (ago p (k - 1) + 1) = k - 1 - ago p (k - 1) by abel]))
  rw [hadd] at hle'
  refine ⟨?_, by omega⟩
  rw [back, back, show ago p k = ago p (k - 1) + 1 from Fin.ext (by rw [hadd]; omega)]
  abel

/-- To go through all places one may go on from the places with `p`. -/
theorem back_induction {motive : Fin (n + 1) → Prop} (base : ∀ k, p k → motive k)
    (step : ∀ k, ¬p k → motive (k - 1) → motive k) (k : Fin (n + 1)) : motive k := by
  induction hd : (ago p k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    by_cases hk : p k
    · exact base k hk
    · exact step k hk (ih _ (by have := (ago_of_not_apply hp hk).2; omega) _ rfl)

/-- The first place after `k` has `p`. -/
theorem apply_next (k : Fin (n + 1)) : p (next p k) :=
  apply_back (p := fun a => p (-a)) (by obtain ⟨a, ha⟩ := hp; exact ⟨-a, by simpa using ha⟩) _

omit hp in
/-- The first place after `k` may be the next one. -/
theorem next_of_apply {k : Fin (n + 1)} (hk : p (k + 1)) : next p k = k + 1 := by
  rw [next, back_of_apply (p := fun a => p (-a)) ⟨-(k + 1), by simpa using hk⟩ (by simpa using hk),
    neg_neg]

/-- Otherwise it is the first after the next one. -/
theorem next_of_not_apply {k : Fin (n + 1)} (hk : ¬p (k + 1)) : next p k = next p (k + 1) := by
  rw [next, next, (ago_of_not_apply (p := fun a => p (-a))
    (by obtain ⟨a, ha⟩ := hp; exact ⟨-a, by simpa using ha⟩) (by simpa using hk)).1]
  congr 2
  abel

/-- All places between two with `p` have the first after them in common. -/
theorem next_back (k : Fin (n + 1)) : next p (back p k) = next p k := by
  induction k using back_induction hp with
  | base k hk => rw [back_of_apply hp hk]
  | step k hk ih =>
    rw [(ago_of_not_apply hp hk).1, ih, next_of_not_apply hp (k := k - 1) (by simpa using hk),
      sub_add_cancel]

/-- The last place before the first after `k` is that of `k`. -/
theorem back_next_sub_one (k : Fin (n + 1)) : back p (next p k - 1) = back p k := by
  have hp' : ∃ a, p (-a) := by obtain ⟨a, ha⟩ := hp; exact ⟨-a, by simpa using ha⟩
  have key : ∀ m, back p (next p (-m - 1) - 1) = back p (-m - 1) := by
    intro m
    induction m using back_induction hp' with
    | base m hm => rw [next_of_apply (by simpa using hm), add_sub_cancel_right]
    | step m hm ih =>
      rw [next_of_not_apply hp (by simpa using hm), show -m - 1 + 1 = -(m - 1) - 1 by abel, ih,
        show -(m - 1) - 1 = -m by abel, (ago_of_not_apply hp (k := -m) hm).1]
  have := key (-(k + 1))
  rwa [show -(-(k + 1)) - 1 = k by abel] at this

/-- Places with `p` closed under going to the next one are all. -/
theorem forall_of_next {Q : Fin (n + 1) → Prop} {i : Fin (n + 1)} (hi : p i) (hQ : Q i)
    (hstep : ∀ a, p a → Q a → Q (next p a)) {k : Fin (n + 1)} (hk : p k) : Q k := by
  have key : ∀ d : Fin (n + 1), Q (back p (i + d)) := by
    intro d
    induction d using Fin.induction with
    | zero => rwa [add_zero, back_of_apply hp hi]
    | succ d ih =>
      have e : i + d.succ = i + d.castSucc + 1 := by
        rw [← Fin.coeSucc_eq_succ, add_assoc]
      rw [e]
      by_cases h : p (i + d.castSucc + 1)
      · rw [back_of_apply hp h]
        have := hstep _ (apply_back hp _) ih
        rwa [next_back hp, next_of_apply h] at this
      · rwa [(ago_of_not_apply hp h).1, add_sub_cancel_right]
  have := key (k - i)
  rwa [add_sub_cancel, back_of_apply hp hk] at this

omit hp

/-- The kinds of the tangles of a closed row: positive or not, and whether the pattern, or for a
negative tangle the pattern without the last crossing, is parallel. -/
structure RowKinds (n : ℕ) where
  /-- A positive tangle. -/
  pos : Fin (n + 1) → Bool
  /-- A parallel pattern. -/
  par : Fin (n + 1) → Bool
  /-- There are three positive tangles. -/
  three : 3 ≤ (univ.filter fun k => pos k).card

namespace RowKinds

variable (K : RowKinds n)

/-- A tangle that separates the two faces beside it. -/
def sep (k : Fin (n + 1)) : Bool := K.pos k || !K.par k

/-- The tangle that leads the stretch of a join: the last positive one. -/
def lead (k : Fin (n + 1)) : Fin (n + 1) := back K.pos k

/-- The node of the face at a join. -/
def mid (k : Fin (n + 1)) : ℕ := back K.sep k

/-- The node above a join. -/
def above (k : Fin (n + 1)) : ℕ := K.mid (K.lead k - 1)

/-- The node at the second end of a positive tangle. -/
def second (q : Fin (n + 1)) : ℕ := if K.par q then q else n + 1 + q

/-- The node below a join. -/
def below (k : Fin (n + 1)) : ℕ := K.second (next K.pos k)

/-- The face at a join. -/
def face (k : Fin (n + 1)) : ℕ := k + 2

/-- The boundary of the tangle at `k`, with the face `0` above the row and `1` below. -/
def boundary (k : Fin (n + 1)) : Boundary :=
  if K.pos k then
    { first := K.mid (k - 1), third := K.mid k, firstIn := K.above (k - 1), thirdIn := K.below k,
      secondOut := K.below (k - 1), fourthOut := K.above k, faceN := 0, faceW := face (k - 1),
      faceS := 1, faceE := face k, circleL := K.lead (k - 1), circleR := K.lead k }
  else
    { first := K.below k, third := K.above k, firstIn := K.mid (k - 1), thirdIn := K.mid k,
      secondOut := K.mid k, fourthOut := K.mid (k - 1), faceN := face (k - 1), faceW := 1,
      faceS := face k, faceE := 0, circleL := K.lead k, circleR := K.lead k }

/-- The pair of nodes at the upper join after the tangle at `k`. -/
def top (k : Fin (n + 1)) : Sym2 ℕ := s(K.above k, K.mid k)

/-- The pair of nodes at the lower join after the tangle at `k`. -/
def bottom (k : Fin (n + 1)) : Sym2 ℕ := s(K.below k, K.mid k)

/-- The further pair of nodes of the tangle at `k`. -/
def middle (k : Fin (n + 1)) : Sym2 ℕ :=
  if K.pos k then s(K.mid k, K.below (k - 1)) else s(K.mid k, K.mid (k - 1))

/-- There is a positive tangle. -/
theorem exists_pos : ∃ a, K.pos a := by
  obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) K.three)
  exact ⟨a, (mem_filter.1 ha).2⟩

/-- A positive tangle separates. -/
theorem exists_sep : ∃ a, K.sep a :=
  K.exists_pos.imp fun a ha => by simp [sep, ha]

/-- Stretches are led by positive tangles. -/
theorem pos_lead (k : Fin (n + 1)) : K.pos (K.lead k) := apply_back K.exists_pos k

/-- A positive tangle begins its stretch. -/
theorem lead_of_pos {k : Fin (n + 1)} (hk : K.pos k) : K.lead k = k := back_of_apply K.exists_pos hk

/-- A tangle that is not positive stays in the stretch. -/
theorem lead_of_not_pos {k : Fin (n + 1)} (hk : ¬K.pos k) : K.lead k = K.lead (k - 1) :=
  (ago_of_not_apply K.exists_pos hk).1

/-- The labels above and below go with the stretch. -/
theorem congr_lead {j k : Fin (n + 1)} (h : K.lead j = K.lead k) :
    K.above j = K.above k ∧ K.below j = K.below k := by
  refine ⟨by rw [above, above, h], ?_⟩
  rw [below, below, ← next_back K.exists_pos, ← next_back K.exists_pos k]
  exact congrArg (fun a => K.second (next K.pos a)) h

/-- The separating tangle of a join lies in its stretch. -/
theorem lead_back_sep (k : Fin (n + 1)) : K.lead (back K.sep k) = K.lead k := by
  induction k using back_induction K.exists_sep with
  | base k hk => rw [back_of_apply K.exists_sep hk]
  | step k hk ih =>
    rw [(ago_of_not_apply K.exists_sep hk).1, ih]
    exact (K.lead_of_not_pos fun h => hk (by simp [sep, h])).symm

/-- The next positive tangle of a stretch is another one, and so is the one after. -/
theorem next_lead_ne {i : Fin (n + 1)} (hi : K.pos i) :
    next K.pos i ≠ i ∧ next K.pos (next K.pos i) ≠ i := by
  have key : ∀ j, next K.pos i = j → next K.pos j = i → False := by
    intro j hij hji
    have hsub : (univ.filter fun k => K.pos k) ⊆ {i, j} := fun k hk => by
      refine forall_of_next K.exists_pos (Q := fun a => a ∈ ({i, j} : Finset _)) hi (by simp) ?_
        (mem_filter.1 hk).2
      intro a _ ha
      simp only [mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl <;> simp [hij, hji]
    have := K.three.trans (card_le_card hsub)
    have := this.trans (card_insert_le _ _)
    simp at this
  exact ⟨fun h => key i h h, fun h => key _ rfl h⟩

/-- The stretches before and after a stretch are two others. -/
theorem lead_ne (k : Fin (n + 1)) :
    K.lead (K.lead k - 1) ≠ K.lead k ∧ next K.pos k ≠ K.lead k ∧
      next K.pos k ≠ K.lead (K.lead k - 1) ∧ K.lead (K.lead (K.lead k - 1) - 1) ≠ K.lead k := by
  have hback : ∀ i, K.pos i → next K.pos (K.lead (i - 1)) = i := fun i hi => by
    rw [lead, next_back K.exists_pos, next_of_apply (by simpa using hi),
      sub_add_cancel]
  have hn : next K.pos k = next K.pos (K.lead k) := (next_back K.exists_pos k).symm
  have hi := K.pos_lead k
  have h1 := hback _ hi
  have h2 := hback _ (K.pos_lead (K.lead k - 1))
  obtain ⟨n₁, n₂⟩ := K.next_lead_ne hi
  refine ⟨fun h => n₁ ?_, ?_, fun h => n₂ ?_, fun h => ?_⟩
  · rw [h] at h1
    exact h1
  · rw [hn]
    exact n₁
  · rw [← hn, h]
    exact h1
  · rw [h] at h2
    exact n₂ (by rw [h2, h1])

/-- The node of a face, as a place. -/
theorem lead_mid {a k : Fin (n + 1)} (h : (a : ℕ) = K.mid k) : K.lead a = K.lead k := by
  rw [Fin.ext h, lead_back_sep]

/-- The nodes of two faces agree only in one stretch. -/
theorem lead_eq_of_mid_eq {j k : Fin (n + 1)} (h : K.mid j = K.mid k) : K.lead j = K.lead k := by
  rw [← K.lead_mid (a := back K.sep j) (k := k) h, lead_back_sep]

/-- The node of the face after a positive tangle. -/
theorem mid_of_sep {k : Fin (n + 1)} (hk : K.sep k) : K.mid k = k := by
  rw [mid, back_of_apply K.exists_sep hk]

/-- The node of the face goes on over a tangle that does not separate. -/
theorem mid_of_not_sep {k : Fin (n + 1)} (hk : ¬K.sep k) : K.mid k = K.mid (k - 1) := by
  rw [mid, mid, (ago_of_not_apply K.exists_sep hk).1]

/-- The node below is that of a face or one of its own. -/
theorem below_cases (k : Fin (n + 1)) :
    K.pos (next K.pos k) ∧ ((K.par (next K.pos k) ∧ K.below k = K.mid (next K.pos k)) ∨
      (¬K.par (next K.pos k) ∧ ∀ j, K.below k ≠ K.mid j)) := by
  have hq := apply_next K.exists_pos k
  refine ⟨hq, ?_⟩
  by_cases hpar : K.par (next K.pos k)
  · refine .inl ⟨hpar, ?_⟩
    rw [below, second, if_pos hpar, K.mid_of_sep (by simp [sep, hq])]
  · refine .inr ⟨hpar, fun j => ?_⟩
    rw [below, second, if_neg hpar, mid]
    omega

/-- The node below a join is none of those beside or above it. -/
theorem below_ne (k : Fin (n + 1)) :
    (∀ j, K.lead j = K.lead k → K.below k ≠ K.mid j) ∧ K.below k ≠ K.above k ∧
      K.below k ≠ K.mid (K.lead k - 1) := by
  obtain ⟨hq, ⟨-, h⟩ | ⟨-, h⟩⟩ := K.below_cases k
  · obtain ⟨-, h₂, h₃, -⟩ := K.lead_ne k
    refine ⟨fun j hj e => h₂ ?_, fun e => h₃ ?_, fun e => h₃ ?_⟩
    all_goals
      have := K.lead_eq_of_mid_eq (h.symm.trans e)
      rw [K.lead_of_pos hq] at this
    exacts [this.trans hj, this, this]
  · exact ⟨fun j _ => h j, h _, h _⟩

/-- Two joins with one node below are in one stretch. -/
theorem lead_eq_of_below_eq {j k : Fin (n + 1)} (h : K.below j = K.below k) :
    K.lead j = K.lead k := by
  have hn : next K.pos j = next K.pos k := by
    rw [below, below, second, second] at h
    have := (next K.pos j).isLt
    have := (next K.pos k).isLt
    split at h <;> split at h <;> exact Fin.ext (by omega)
  rw [lead, lead, ← back_next_sub_one K.exists_pos, hn, back_next_sub_one K.exists_pos]

/-- Upper joins with one pair of nodes have one face node. -/
theorem top_eq_top {j k : Fin (n + 1)} (h : K.top j = K.top k) : K.mid j = K.mid k := by
  rcases Sym2.eq_iff.1 h with ⟨-, e⟩ | ⟨e₁, e₂⟩
  · exact e
  · have h₁ := K.lead_eq_of_mid_eq e₁
    have h₂ := K.lead_eq_of_mid_eq e₂
    exact absurd (by rw [h₁, ← h₂]) (K.lead_ne j).2.2.2

/-- Lower joins with one pair of nodes have one face node. -/
theorem bottom_eq_bottom {j k : Fin (n + 1)} (h : K.bottom j = K.bottom k) :
    K.mid j = K.mid k := by
  rcases Sym2.eq_iff.1 h with ⟨-, e⟩ | ⟨e₁, e₂⟩
  · exact e
  · obtain ⟨hq, ⟨-, hj⟩ | ⟨-, hj⟩⟩ := K.below_cases j
    swap
    · exact absurd e₁ (hj k)
    obtain ⟨hq', ⟨-, hk⟩ | ⟨-, hk⟩⟩ := K.below_cases k
    swap
    · exact absurd e₂.symm (hk j)
    have h₁ := K.lead_eq_of_mid_eq (hj.symm.trans e₁)
    have h₂ := K.lead_eq_of_mid_eq (e₂.trans hk)
    rw [K.lead_of_pos hq] at h₁
    rw [K.lead_of_pos hq'] at h₂
    refine absurd ?_ (K.next_lead_ne (K.pos_lead j)).2
    rw [lead, next_back K.exists_pos, h₁, lead, next_back K.exists_pos, ← h₂, lead]

/-- An upper and a lower join have one pair only beside a parallel tangle. -/
theorem top_eq_bottom {j k : Fin (n + 1)} (h : K.top j = K.bottom k) :
    ∃ q, K.pos q ∧ K.par q ∧ K.mid j = K.mid q ∧ K.mid k = K.mid (q - 1) := by
  obtain ⟨hq, ⟨hpar, hb⟩ | ⟨-, hb⟩⟩ := K.below_cases k
  swap
  · rcases Sym2.eq_iff.1 h with ⟨e, -⟩ | ⟨-, e⟩ <;> exact absurd e.symm (hb _)
  rcases Sym2.eq_iff.1 h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · have h₁ := K.lead_eq_of_mid_eq (e₁.trans hb)
    have h₂ := K.lead_eq_of_mid_eq e₂
    rw [K.lead_of_pos hq, ← next_back K.exists_pos k, show back K.pos k = K.lead k from rfl,
      ← h₂] at h₁
    exact absurd h₁.symm (by
      have := (K.lead_ne j).2.2.1
      rwa [← next_back K.exists_pos j] at this)
  · refine ⟨_, hq, hpar, e₂.trans hb, e₁.symm.trans ?_⟩
    have h₂ := K.lead_eq_of_mid_eq (e₂.trans hb)
    rw [K.lead_of_pos hq] at h₂
    rw [above, h₂]

/-- A lower pair beside a parallel tangle is an upper one. -/
theorem top_eq_bottom_of_par {q : Fin (n + 1)} (hq : K.pos q) (hpar : K.par q) :
    K.top q = K.bottom (q - 1) := by
  rw [top, bottom, above, K.lead_of_pos hq, below, next_of_apply (by simpa using hq),
    sub_add_cancel, second, if_pos hpar, K.mid_of_sep (k := q) (by simp [sep, hq]), Sym2.eq_swap]

/-- The node below the join before a positive tangle. -/
theorem below_sub_one {q : Fin (n + 1)} (hq : K.pos q) : K.below (q - 1) = K.second q := by
  rw [below, next_of_apply (by simpa using hq), sub_add_cancel]

/-- The further pair of a tangle is found at no join. -/
theorem middle_ne {k : Fin (n + 1)} (hk : ¬(K.middle k).IsDiag) (j : Fin (n + 1)) :
    K.middle k ≠ K.top j ∧ K.middle k ≠ K.bottom j := by
  rw [middle] at hk ⊢
  by_cases hp : K.pos k
  · rw [if_pos hp, K.below_sub_one hp, second] at hk ⊢
    have hm : K.mid k = k := K.mid_of_sep (by simp [sep, hp])
    have hlt : ∀ i, K.mid i < n + 1 := fun i => (back K.sep i).isLt
    split at hk
    · exact absurd hm (by simpa using hk)
    next hpar =>
    rw [if_neg hpar]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases Sym2.eq_iff.1 e with ⟨-, c⟩ | ⟨-, c⟩
      · have := hlt j; omega
      · have : K.above j < n + 1 := hlt _
        omega
    · rcases Sym2.eq_iff.1 e with ⟨-, c⟩ | ⟨c₁, c₂⟩
      · have := hlt j; omega
      · have hb : K.below (k - 1) = K.below j := by
          rw [K.below_sub_one hp, second, if_neg hpar, c₂]
        have h₁ := K.lead_eq_of_below_eq hb
        have h₂ := K.lead_eq_of_mid_eq c₁
        rw [K.lead_of_pos hp] at h₂
        rw [← h₁] at h₂
        have := (K.lead_ne k).1
        rw [K.lead_of_pos hp] at this
        exact this h₂.symm
  · rw [if_neg hp] at hk ⊢
    have hr := K.lead_of_not_pos hp
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have : K.lead j = K.lead (K.lead j - 1) := by
        rcases Sym2.eq_iff.1 e with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
        · exact ((K.lead_eq_of_mid_eq c₁).symm.trans (hr.trans (K.lead_eq_of_mid_eq c₂))).symm
        · exact ((K.lead_eq_of_mid_eq c₂).symm.trans (hr.symm.trans (K.lead_eq_of_mid_eq c₁))).symm
      exact (K.lead_ne j).1 this.symm
    · rcases Sym2.eq_iff.1 e with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
      · exact (K.below_ne j).1 k (hr.trans (K.lead_eq_of_mid_eq c₂)) c₁.symm
      · exact (K.below_ne j).1 (k - 1) (hr.symm.trans (K.lead_eq_of_mid_eq c₁)) c₂.symm

/-- The node of a face at or before the previous place is nearer to the start of the stretch. -/
theorem ago_mid_lt {k : Fin (n + 1)} (hk : ¬K.pos k) :
    (ago K.pos (back K.sep (k - 1)) : ℕ) < ago K.pos k := by
  have h1 := (ago_of_not_apply K.exists_pos hk).2
  have h2 : ∀ a, (ago K.pos (back K.sep a) : ℕ) ≤ ago K.pos a := by
    intro a
    induction a using back_induction K.exists_sep with
    | base a ha => rw [back_of_apply K.exists_sep ha]
    | step a ha ih =>
      have := (ago_of_not_apply K.exists_pos (k := a) fun h => ha (by simp [sep, h])).2
      rw [(ago_of_not_apply K.exists_sep ha).1]
      omega
  have := h2 (k - 1)
  omega

/-- A negative tangle that separates has two nodes at its two faces. -/
theorem mid_sub_one_ne {k : Fin (n + 1)} (hk : ¬K.pos k) (hs : K.sep k) :
    K.mid (k - 1) ≠ K.mid k := fun e => by
  have h := K.ago_mid_lt hk
  rw [Fin.ext (e.trans (K.mid_of_sep hs)) (a := back K.sep (k - 1))] at h
  omega

/-- Different tangles have different further pairs. -/
theorem eq_of_middle_eq {j k : Fin (n + 1)} (hk : ¬(K.middle k).IsDiag)
    (h : K.middle j = K.middle k) : j = k := by
  have hlt : ∀ i, K.mid i < n + 1 := fun i => (back K.sep i).isLt
  -- the kind of the place and how far it is from the start of its stretch
  have key : ∀ i, ¬(K.middle i).IsDiag → K.sep i ∧
      (K.pos i ∧ K.below (i - 1) = n + 1 + i ∨ ¬K.pos i ∧
        (ago K.pos (back K.sep (i - 1)) : ℕ) < ago K.pos i) := by
    intro i hi
    rw [middle] at hi
    by_cases hp : K.pos i
    · rw [if_pos hp, K.below_sub_one hp, second] at hi
      refine ⟨by simp [sep, hp], .inl ⟨hp, ?_⟩⟩
      split at hi
      · exact absurd (K.mid_of_sep (k := i) (by simp [sep, hp])) (by simpa using hi)
      next hpar => rw [K.below_sub_one hp, second, if_neg hpar]
    · rw [if_neg hp] at hi
      refine ⟨by_contra fun h => hi (by simpa using K.mid_of_not_sep h), .inr ⟨hp, ?_⟩⟩
      exact K.ago_mid_lt hp
  obtain ⟨sk, ck⟩ := key k hk
  obtain ⟨sj, cj⟩ := key j (h.symm ▸ hk)
  have hmj := K.mid_of_sep sj
  have hmk := K.mid_of_sep sk
  rw [middle, middle] at h
  rcases ck with ⟨pk, bk⟩ | ⟨pk, ak⟩ <;> rcases cj with ⟨pj, bj⟩ | ⟨pj, aj⟩
  · rw [if_pos pj, if_pos pk, hmj, hmk, bj, bk, Sym2.eq_iff] at h
    exact Fin.ext (by omega)
  · rw [if_neg pj, if_pos pk, bk, Sym2.eq_iff] at h
    have := hlt j; have := hlt (j - 1)
    omega
  · rw [if_pos pj, if_neg pk, bj, Sym2.eq_iff] at h
    have := hlt k; have := hlt (k - 1)
    omega
  · rw [if_neg pj, if_neg pk, hmj, hmk, Sym2.eq_iff] at h
    rcases h with ⟨c, -⟩ | ⟨c₁, c₂⟩
    · exact Fin.ext c
    · have e₁ : back K.sep (k - 1) = j := (Fin.ext c₁).symm
      have e₂ : back K.sep (j - 1) = k := Fin.ext c₂
      rw [e₁] at ak
      rw [e₂] at aj
      omega

end RowKinds

end SkeinStructure.Guts.UpperTangle
