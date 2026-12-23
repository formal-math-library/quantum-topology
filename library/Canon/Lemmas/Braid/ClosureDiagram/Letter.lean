import Canon.Lemmas.Braid.ClosureDiagram.Relabel
import Canon.Lemmas.Braid.ClosureDiagram.Tail
import Canon.Lemmas.Diagram.ResolveAt

/-!
# A letter of a closed braid: crossing change and smoothing along the strands

Let `W` be a braid word and `c` the place of one of its letters. In the closure diagram of `W`,
changing the crossing `c` gives the closure diagram of the word with the exponent sign of this
letter changed, and smoothing the crossing `c` along the two strands, so that each of them
passes straight down, gives the closure diagram of the word with this letter removed. Both
statements hold up to the relabelling of the crossings that keeps the order of the letters, and
the labels of the darts are not rotated.

## Main results

* `Braid.IsCyclicNext.skip`: cyclic successors after one index is removed.
* `Braid.isIsoVia_crossingChange_of`: the crossing change of a letter.
* `Braid.isIsoVia_resolve_of`: the smoothing of a letter along the strands.
* `Braid.crossingChangeAt_closureDiagram`, `Braid.resolveAt_closureDiagram`: the same two
  statements as equalities of codes, the crossing being named by its place.
* `Braid.arcAt_closureDiagram_tail`, `Braid.overAt_closureDiagram_tail`: the arcs between the
  last letters of a word and the labels of their darts.
-/

namespace Braid

open Diagram

section CyclicNext

variable {N : ℕ}

/-- The index `m` lies strictly between `j` and `k` in the cyclic order that starts after `j`. -/
def CyclicGap (j k m : Fin N) : Prop :=
  (j < k ∧ j < m ∧ m < k) ∨ (k ≤ j ∧ (j < m ∨ m < k))

/-- The index `k` is the cyclic successor of `j` among the indices satisfying `P` exactly if it
satisfies `P` and no index strictly between `j` and `k`, in the cyclic order, does. -/
theorem isCyclicNext_iff_cyclicGap {P : Fin N → Prop} {j k : Fin N} :
    IsCyclicNext P j k ↔ P k ∧ ∀ m, CyclicGap j k m → ¬ P m := by
  constructor
  · rintro ⟨hk, h | h⟩
    · refine ⟨hk, ?_⟩
      rintro m (⟨_, h1, h2⟩ | ⟨h1, _⟩)
      · exact h.2 m h1 h2
      · exact absurd h.1 (not_lt.2 h1)
    · refine ⟨hk, ?_⟩
      rintro m (⟨h1, _, _⟩ | ⟨_, h1 | h1⟩)
      · exact absurd h1 (not_lt.2 h.1)
      · exact h.2.1 m h1
      · exact h.2.2 m h1
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rcases lt_or_ge j k with hjk | hjk
    · exact Or.inl ⟨hjk, fun m h1 h2 => h m (Or.inl ⟨hjk, h1, h2⟩)⟩
    · exact Or.inr ⟨hjk, fun m h1 => h m (Or.inr ⟨hjk, Or.inl h1⟩),
        fun m h1 => h m (Or.inr ⟨hjk, Or.inr h1⟩)⟩

/-- **Cyclic successors after one index is removed.** Let `P'` be the restriction of a predicate
`P` on `Fin N` to the indices other than `c`, listed in increasing order. If `k` is the cyclic
successor of `j` for `P'`, then for `P` either the corresponding index is the cyclic successor
of the corresponding index, or `c` is, and the index corresponding to `k` is the cyclic successor
of `c`. -/
theorem IsCyclicNext.skip {P : Fin N → Prop} {P' : Fin (N - 1) → Prop} (c : Fin N)
    (hP : ∀ m, P' m ↔ P (PD.skip c m)) {j k : Fin (N - 1)} (h : IsCyclicNext P' j k) :
    IsCyclicNext P (PD.skip c j) (PD.skip c k) ∨
      (IsCyclicNext P (PD.skip c j) c ∧ IsCyclicNext P c (PD.skip c k)) := by
  have hsur : ∀ m : Fin N, m ≠ c → ∃ m' : Fin (N - 1), PD.skip c m' = m :=
    fun m hm => ⟨PD.unskip c m hm, PD.skip_unskip c m hm⟩
  have hj := PD.skip_val c j
  have hk := PD.skip_val c k
  rw [isCyclicNext_iff_cyclicGap] at h
  obtain ⟨hPk, hno⟩ := h
  have hno' : ∀ m : Fin N, m ≠ c → CyclicGap (PD.skip c j) (PD.skip c k) m → ¬ P m := by
    intro m hm hg hPm
    obtain ⟨m', rfl⟩ := hsur m hm
    have hm' := PD.skip_val c m'
    refine hno m' ?_ ((hP m').2 hPm)
    unfold CyclicGap at hg ⊢
    simp only [Fin.lt_def, Fin.le_def] at hg ⊢
    split_ifs at hj hk hm' <;> omega
  by_cases hc : CyclicGap (PD.skip c j) (PD.skip c k) c ∧ P c
  · right
    obtain ⟨hg, hPc⟩ := hc
    rw [isCyclicNext_iff_cyclicGap, isCyclicNext_iff_cyclicGap]
    refine ⟨⟨hPc, fun m hm => ?_⟩, ⟨(hP k).1 hPk, fun m hm => ?_⟩⟩
    · have key : CyclicGap (PD.skip c j) (PD.skip c k) m ∧ m ≠ c := by
        unfold CyclicGap at hg hm ⊢
        simp only [Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at hg hm ⊢
        omega
      exact hno' m key.2 key.1
    · have key : CyclicGap (PD.skip c j) (PD.skip c k) m ∧ m ≠ c := by
        unfold CyclicGap at hg hm ⊢
        simp only [Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at hg hm ⊢
        omega
      exact hno' m key.2 key.1
  · left
    rw [isCyclicNext_iff_cyclicGap]
    refine ⟨(hP k).1 hPk, fun m hm => ?_⟩
    by_cases hmc : m = c
    · subst hmc
      exact fun hPc => hc ⟨hm, hPc⟩
    · exact hno' m hmc hm

end CyclicNext

variable {n : ℕ}

/-! ### The crossing change of a letter -/

/-- **The crossing change of a letter.** Let the words `W` and `W'` have the same length and the
same generator indices at every place, and the same exponent signs except at the place `c`,
where they have opposite signs. Then the closure diagram of `W` with the crossing `c` changed is
the closure diagram of `W'`, by the relabelling that keeps the place of every letter and the
labels of all darts. -/
theorem isIsoVia_crossingChange_of {W W' : List (Fin (n - 1) × Bool)} (hlen : W.length = W'.length)
    (c : Fin W.length) (hfst : ∀ m, (W'.get (finCongr hlen m)).1 = (W.get m).1)
    (hsnd : ∀ m, (W'.get (finCongr hlen m)).2 = if m = c then !(W.get m).2 else (W.get m).2) :
    ((closureDiagram W).crossingChange c).IsIsoVia (closureDiagram W') (finCongr hlen)
      fun _ => 0 := by
  have hval : ∀ m : Fin W.length, (W'.get (finCongr hlen m)).1.val = (W.get m).1.val :=
    fun m => by rw [hfst]
  have hedge : ∀ (m : Fin W.length) (t : ZMod 4),
      closureEdge W' (finCongr hlen m, t + 0) =
        (finCongr hlen (closureEdge W (m, t)).1, (closureEdge W (m, t)).2 + 0) := by
    intro m t
    rw [add_zero, add_zero]
    refine closureEdge_relabel (finCongr hlen) hval (fun p j k hj hjk => ?_) m t
    refine hjk.map_of_strictMonoOn (finCongr hlen) (fun m => ?_) (fun a b _ _ hab => hab) hj
    unfold Touches
    rw [hval]
  have hover : ∀ (m : Fin W.length) (t : ZMod 4),
      (decide (t + 0 = 1 ∨ t + 0 = 3) == (W'.get (finCongr hlen m)).2) =
        if m = c then !(decide (t = 1 ∨ t = 3) == (W.get m).2)
        else (decide (t = 1 ∨ t = 3) == (W.get m).2) := by
    intro m t
    rw [add_zero, hsnd]
    by_cases hm : m = c
    · rw [if_pos hm, if_pos hm]
      cases (W.get m).2 <;> cases decide (t = 1 ∨ t = 3) <;> rfl
    · rw [if_neg hm, if_neg hm]
  exact ⟨loops_closureDiagram_relabel (finCongr hlen) hval, hedge, hover⟩

/-- The place of the letter `x` in the word `u ++ x :: t`. -/
def midLetter (u : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool)
    (t : List (Fin (n - 1) × Bool)) : Fin (u ++ x :: t).length :=
  ⟨u.length, by simp⟩

/-- The letter of `u ++ x :: t` at the place of `x` is `x`. -/
theorem get_midLetter (u : List (Fin (n - 1) × Bool)) (x : Fin (n - 1) × Bool)
    (t : List (Fin (n - 1) × Bool)) : (u ++ x :: t).get (midLetter u x t) = x := by
  simp [midLetter]

/-- The crossing change of a letter in the middle of a word: the closure diagram of
`u ++ (i, b) :: t` with the crossing of the letter `(i, b)` changed is the closure diagram of
`u ++ (i, !b) :: t`. -/
theorem isIsoVia_crossingChange_mid (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))
    (b : Bool) :
    ((closureDiagram (u ++ (i, b) :: t)).crossingChange (midLetter u (i, b) t)).IsIsoVia
      (closureDiagram (u ++ (i, !b) :: t))
      (finCongr (show (u ++ (i, b) :: t).length = (u ++ (i, !b) :: t).length by simp))
      fun _ => 0 := by
  refine isIsoVia_crossingChange_of _ (midLetter u (i, b) t) (fun m => ?_) (fun m => ?_)
  · simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    rcases lt_trichotomy m.val u.length with h | h | h
    · rw [List.getElem_append_left h, List.getElem_append_left h]
    · simp [h]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      obtain ⟨s, hs⟩ : ∃ s, m.val - u.length = s + 1 := ⟨m.val - u.length - 1, by omega⟩
      simp only [hs, List.getElem_cons_succ]
  · simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    rcases lt_trichotomy m.val u.length with h | h | h
    · rw [if_neg (fun hm => by rw [hm] at h; exact absurd h (lt_irrefl _)),
        List.getElem_append_left h, List.getElem_append_left h]
    · rw [if_pos (Fin.ext h)]
      simp [h]
    · rw [if_neg (fun hm => by rw [hm] at h; exact absurd h (lt_irrefl _)),
        List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      obtain ⟨s, hs⟩ : ∃ s, m.val - u.length = s + 1 := ⟨m.val - u.length - 1, by omega⟩
      simp only [hs, List.getElem_cons_succ]

/-! ### The smoothing of a letter along the strands -/

/-- The smoothing of the crossing of a letter with the value opposite to its exponent sign joins
the darts `0` and `1`, on the right, and the darts `2` and `3`, on the left: each strand passes
straight down. -/
theorem smooth_along (W : List (Fin (n - 1) × Bool)) (c : Fin W.length) (t : ZMod 4) :
    (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, t) =
      (c, if t = 0 ∨ t = 2 then t + 1 else t - 1) := by
  have key : ∀ (v : Bool) (t : ZMod 4),
      ((decide (t = 1 ∨ t = 3) == v) = !v) ↔ (t = 0 ∨ t = 2) := by decide
  have h1 : (closureDiagram W).isOver (c, t) = (decide (t = 1 ∨ t = 3) == (W.get c).2) := rfl
  by_cases ht : t = 0 ∨ t = 2
  · rw [if_pos ht]
    exact if_pos (h1.trans ((key _ t).2 ht))
  · rw [if_neg ht]
    exact if_neg fun h => ht ((key _ t).1 (h1.symm.trans h))

/-- The smoothing of a crossing along the strands joins the dart above the crossing at a strand
position to the dart below the crossing at the same position. -/
theorem smooth_along_above (W : List (Fin (n - 1) × Bool)) (c : Fin W.length) (p : ℕ) :
    (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, dartAt W c p false) =
      (c, dartAt W c p true) := by
  refine (smooth_along W c _).trans (congrArg (Prod.mk c) ?_)
  unfold dartAt
  by_cases h : p = (W.get c).1.val
  · rw [if_pos h, if_pos h]
    decide
  · rw [if_neg h, if_neg h]
    decide

section Resolve

variable {W W' : List (Fin (n - 1) × Bool)} (c : Fin W.length) (hlen : W.length - 1 = W'.length)
  (hget : ∀ m : Fin (W.length - 1), W'.get (finCongr hlen m) = W.get (PD.skip c m))

include hget

/-- A letter of the shorter word crosses at the same strand positions as the corresponding
letter of the longer word. -/
theorem touches_skip (q : ℕ) (m : Fin (W.length - 1)) :
    Touches W q (PD.skip c m) ↔ Touches W' q (finCongr hlen m) := by
  unfold Touches
  rw [hget]

/-- The darts of a letter of the shorter word are those of the corresponding letter of the
longer word. -/
theorem dartAt_skip (q : ℕ) (m : Fin (W.length - 1)) (below : Bool) :
    dartAt W (PD.skip c m) q below = dartAt W' (finCongr hlen m) q below := by
  unfold dartAt
  rw [hget]

/-- An arc of the closure diagram of the shorter word from below a crossing to above the
cyclically next crossing at a strand position is an arc of the closure diagram of the longer
word with the crossing of the additional letter smoothed along the strands. -/
theorem resolveEdge_skip_below {p : ℕ} {j k : Fin W'.length} (hj : Touches W' p j)
    (hjk : IsCyclicNext (Touches W' p) j k) :
    (closureDiagram W).resolveEdge c (!(W.get c).2)
        (PD.skip c ((finCongr hlen).symm j), dartAt W' j p true) =
      (PD.skip c ((finCongr hlen).symm k), dartAt W' k p false) := by
  have hd : ∀ (m : Fin W'.length) (below : Bool),
      dartAt W (PD.skip c ((finCongr hlen).symm m)) p below = dartAt W' m p below := by
    intro m below
    rw [dartAt_skip c hlen hget, Equiv.apply_symm_apply]
  have ht : ∀ m : Fin W'.length, Touches W p (PD.skip c ((finCongr hlen).symm m)) ↔
      Touches W' p m := by
    intro m
    rw [touches_skip c hlen hget, Equiv.apply_symm_apply]
  have h1 : IsCyclicNext (fun m : Fin (W.length - 1) => Touches W' p (finCongr hlen m))
      ((finCongr hlen).symm j) ((finCongr hlen).symm k) :=
    hjk.map_of_strictMonoOn (finCongr hlen).symm
      (fun m => by rw [Equiv.apply_symm_apply]) (fun a b _ _ hab => hab) hj
  have hjW := (ht j).2 hj
  rcases IsCyclicNext.skip (P := Touches W p) c
    (fun m => (touches_skip c hlen hget p m).symm) h1 with hA | ⟨hB1, hB2⟩
  · have he := closureEdge_below hjW hA
    rw [hd, hd] at he
    refine (PD.resolveEdge_of_ne (closureDiagram W) c (!(W.get c).2) _ (PD.skip_ne c _) ?_).trans he
    exact fun h => PD.skip_ne c _ ((congrArg Prod.fst he).symm.trans h)
  · have e1 := closureEdge_below hjW hB1
    rw [hd] at e1
    have e2 := smooth_along_above W c p
    have e3 := closureEdge_below hB1.1 hB2
    rw [hd] at e3
    have e4 : (closureDiagram W).edge ((closureDiagram W).smooth (fun _ => !(W.get c).2)
        ((closureDiagram W).edge (PD.skip c ((finCongr hlen).symm j), dartAt W' j p true))) =
        (PD.skip c ((finCongr hlen).symm k), dartAt W' k p false) :=
      (congrArg (fun x => (closureDiagram W).edge
        ((closureDiagram W).smooth (fun _ => !(W.get c).2) x)) e1).trans
          ((congrArg (closureDiagram W).edge e2).trans e3)
    refine (PD.resolveEdge_of_edge (closureDiagram W) c (!(W.get c).2) _ (PD.skip_ne c _)
      (congrArg Prod.fst e1) ?_).trans e4
    exact fun h => PD.skip_ne c _ ((congrArg Prod.fst e4).symm.trans h)

/-- **The arcs after the smoothing.** The arcs of the closure diagram of the longer word with
the crossing of the additional letter smoothed along the strands are the arcs of the closure
diagram of the shorter word. -/
theorem resolveEdge_skip (x : Fin W'.length) (t : ZMod 4) :
    (closureDiagram W).resolveEdge c (!(W.get c).2) (PD.skip c ((finCongr hlen).symm x), t) =
      (PD.skip c ((finCongr hlen).symm (closureEdge W' (x, t)).1), (closureEdge W' (x, t)).2) := by
  obtain ⟨p, j, k, hj, hjk, hd | hd⟩ := exists_below_or_above W' (x, t)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
    rw [closureEdge_below hj hjk]
    exact resolveEdge_skip_below c hlen hget hj hjk
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
    rw [closureEdge_above hj hjk]
    exact (congrArg ((closureDiagram W).resolveEdge c (!(W.get c).2))
      (resolveEdge_skip_below c hlen hget hj hjk).symm).trans
        ((closureDiagram W).resolveEdge_involutive c (!(W.get c).2) _)

/-- No letter of the longer word crosses at a strand position exactly if no letter of the
shorter word and not the additional letter crosses there. -/
theorem forall_not_touches_skip_iff (q : ℕ) :
    (∀ m : Fin W.length, ¬ Touches W q m) ↔
      ((∀ j : Fin W'.length, ¬ Touches W' q j) ∧ ¬ Touches W q c) := by
  constructor
  · intro h
    refine ⟨fun j hj => h (PD.skip c ((finCongr hlen).symm j)) ?_, h c⟩
    rw [touches_skip c hlen hget, Equiv.apply_symm_apply]
    exact hj
  · rintro ⟨h1, h2⟩ m hm
    by_cases hmc : m = c
    · exact h2 (hmc ▸ hm)
    · rw [← PD.skip_unskip c m hmc, touches_skip c hlen hget] at hm
      exact h1 _ hm

/-- The arc that leaves the crossing of the additional letter downwards at one of its strand
positions comes back to this crossing from above exactly if no letter of the shorter word
crosses at this position. -/
theorem closureEdge_closed_iff {q : ℕ} (hq : Touches W q c) :
    closureEdge W (c, dartAt W c q true) = (c, dartAt W c q false) ↔
      ∀ j : Fin W'.length, ¬ Touches W' q j := by
  constructor
  · intro h j hj
    have hn := isCyclicNext_nextLetterAt W hq
    have he := closureEdge_below hq hn
    have hcc : nextLetterAt W q c = c := (congrArg Prod.fst he).symm.trans (congrArg Prod.fst h)
    rw [hcc] at hn
    have hjW : Touches W q (PD.skip c ((finCongr hlen).symm j)) := by
      rw [touches_skip c hlen hget, Equiv.apply_symm_apply]
      exact hj
    obtain ⟨-, hlt | ⟨-, h1, h2⟩⟩ := hn
    · exact lt_irrefl _ hlt.1
    · rcases lt_or_gt_of_ne (PD.skip_ne c ((finCongr hlen).symm j)) with h3 | h3
      · exact h2 _ h3 hjW
      · exact h1 _ h3 hjW
  · intro h
    have hno : ∀ m : Fin W.length, m ≠ c → ¬ Touches W q m := by
      intro m hmc hm
      rw [← PD.skip_unskip c m hmc, touches_skip c hlen hget] at hm
      exact h _ hm
    exact closureEdge_below hq (isCyclicNext_of_val_le hq le_rfl
      (fun m hm => hno m (Fin.ne_of_gt hm)) (fun m hm => hno m (Fin.ne_of_lt hm)))

/-- **The circles closed up by the smoothing.** Smoothing the crossing of the additional letter
along the strands closes up one circle for each of its two strand positions at which no letter
of the shorter word crosses. -/
theorem resolveLoops_skip :
    (closureDiagram W).resolveLoops c (!(W.get c).2) =
      (if ∀ j : Fin W'.length, ¬ Touches W' (W.get c).1.val j then 1 else 0) +
        (if ∀ j : Fin W'.length, ¬ Touches W' ((W.get c).1.val + 1) j then 1 else 0) := by
  have hl : Touches W (W.get c).1.val c := Or.inl rfl
  have hr : Touches W ((W.get c).1.val + 1) c := Or.inr rfl
  have d0 : dartAt W c ((W.get c).1.val + 1) true = 0 := dartAt_right_below (Nat.succ_ne_self _)
  have d1 : dartAt W c ((W.get c).1.val + 1) false = 1 := dartAt_right_above (Nat.succ_ne_self _)
  have d2 : dartAt W c (W.get c).1.val false = 2 := dartAt_left_above rfl
  have d3 : dartAt W c (W.get c).1.val true = 3 := dartAt_left_below rfl
  have s0 : (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, 0) = (c, 1) :=
    (smooth_along W c 0).trans (congrArg (Prod.mk c) (by decide))
  have s2 : (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, 2) = (c, 3) :=
    (smooth_along W c 2).trans (congrArg (Prod.mk c) (by decide))
  have c0 : closureEdge W (c, 0) = (c, 1) ↔
      ∀ j : Fin W'.length, ¬ Touches W' ((W.get c).1.val + 1) j := by
    have h := closureEdge_closed_iff c hlen hget hr
    rwa [d0, d1] at h
  have c2 : closureEdge W (c, 2) = (c, 3) ↔
      ∀ j : Fin W'.length, ¬ Touches W' (W.get c).1.val j := by
    have h := closureEdge_closed_iff c hlen hget hl
    rw [d3, d2] at h
    exact ⟨fun h' => h.1 (closureEdge_symm h'), fun h' => closureEdge_symm (h.2 h')⟩
  have q1 : (closureDiagram W).edge (c, 0) =
      (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, 0) ↔
        ∀ j : Fin W'.length, ¬ Touches W' ((W.get c).1.val + 1) j :=
    ⟨fun h => c0.1 (h.trans s0), fun hw => (c0.2 hw).trans s0.symm⟩
  have q2 : (closureDiagram W).edge (c, 2) =
      (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, 2) ↔
        ∀ j : Fin W'.length, ¬ Touches W' (W.get c).1.val j :=
    ⟨fun h => c2.1 (h.trans s2), fun hw => (c2.2 hw).trans s2.symm⟩
  have q3 : ¬ (((closureDiagram W).edge (c, 0)).1 = c ∧
      ((closureDiagram W).edge ((closureDiagram W).smooth (fun _ => !(W.get c).2) (c, 0))).1 = c ∧
      (closureDiagram W).edge (c, 0) ≠
        (closureDiagram W).smooth (fun _ => !(W.get c).2) (c, 0)) := by
    rintro ⟨h1, -, h3⟩
    refine h3 (q1.2 fun j hj => ?_)
    have hn := isCyclicNext_nextLetterAt W hr
    have he := closureEdge_below hr hn
    rw [d0] at he
    have hcc : nextLetterAt W ((W.get c).1.val + 1) c = c :=
      (congrArg Prod.fst he).symm.trans h1
    rw [hcc, d1] at he
    exact c0.1 he j hj
  have key : ∀ (A B C A' B' : Prop) {dA : Decidable A} {dB : Decidable B} {dC : Decidable C}
      {dA' : Decidable A'} {dB' : Decidable B'}, (A ↔ A') → (B ↔ B') → ¬ C →
      (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) =
        (if B' then 1 else 0) + (if A' then 1 else 0) := by
    intro A B C A' B' _ _ _ _ _ hA hB hC
    rw [if_neg hC, if_congr hA rfl rfl, if_congr hB rfl rfl, Nat.add_zero, Nat.add_comm]
  exact key _ _ _ _ _ q1 q2 q3

/-- The components without crossings of the closure diagram of the shorter word are those of
the closure diagram of the longer word and the circles closed up by the smoothing of the
crossing of the additional letter along the strands. -/
theorem loops_resolve_skip :
    (closureDiagram W).loops + (closureDiagram W).resolveLoops c (!(W.get c).2) =
      (closureDiagram W').loops := by
  have hi : (W.get c).1.val + 1 < n := by
    have := (W.get c).1.isLt
    omega
  rw [resolveLoops_skip c hlen hget, loops_closureDiagram_eq_card_filter,
    loops_closureDiagram_eq_card_filter,
    ← card_filter_and_eq_or (fun q => ∀ j : Fin W'.length, ¬ Touches W' q j) hi,
    ← card_filter_and_not_add (fun q => ∀ j : Fin W'.length, ¬ Touches W' q j)
      (fun q => q = (W.get c).1.val ∨ q = (W.get c).1.val + 1)]
  congr 2
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_not_touches_skip_iff c hlen hget q.val

/-- **The smoothing of a letter along the strands.** Let the word `W'` be the word `W` with the
letter at the place `c` removed. Then the closure diagram of `W` with the crossing `c` replaced
by the smoothing in which each of the two strands passes straight down is the closure diagram
of `W'`, by the relabelling that keeps the order of the letters and the labels of all darts. For
a generator this is the `A`-smoothing and for the inverse of a generator the `B`-smoothing. -/
theorem isIsoVia_resolve_of :
    ((closureDiagram W).resolve c (!(W.get c).2)).IsIsoVia (closureDiagram W') (finCongr hlen)
      fun _ => 0 := by
  have aux : ∀ (X : Fin W.length × ZMod 4) (hX : X.1 ≠ c) (y : Fin (W.length - 1))
      (t' : ZMod 4), X = (PD.skip c y, t') → (PD.unskip c X.1 hX, X.2) = (y, t') := by
    rintro X hX y t' rfl
    exact Prod.ext (PD.unskip_skip c y) rfl
  have hedge : ∀ (x : Fin (W.length - 1)) (t : ZMod 4),
      closureEdge W' (finCongr hlen x, t + 0) =
        (finCongr hlen (((closureDiagram W).resolve c (!(W.get c).2)).edge (x, t)).1,
          (((closureDiagram W).resolve c (!(W.get c).2)).edge (x, t)).2 + 0) := by
    intro x t
    rw [add_zero, add_zero]
    have hX := resolveEdge_skip c hlen hget (finCongr hlen x) t
    rw [Equiv.symm_apply_apply] at hX
    have h2 := aux _ ((closureDiagram W).resolveEdge_fst_ne c (!(W.get c).2) _ (PD.skip_ne c x))
      _ _ hX
    have h3 : ((closureDiagram W).resolve c (!(W.get c).2)).edge (x, t) =
        ((finCongr hlen).symm (closureEdge W' (finCongr hlen x, t)).1,
          (closureEdge W' (finCongr hlen x, t)).2) := h2
    rw [h3, Equiv.apply_symm_apply]
  have hover : ∀ (x : Fin (W.length - 1)) (t : ZMod 4),
      (decide (t + 0 = 1 ∨ t + 0 = 3) == (W'.get (finCongr hlen x)).2) =
        (decide (t = 1 ∨ t = 3) == (W.get (PD.skip c x)).2) := by
    intro x t
    rw [add_zero, hget]
  exact ⟨loops_resolve_skip c hlen hget, hedge, hover⟩

end Resolve

/-- The smoothing of a letter in the middle of a word along the strands: the closure diagram of
`u ++ (i, b) :: t` with the crossing of the letter `(i, b)` smoothed with the value `!b` is the
closure diagram of `u ++ t`. -/
theorem isIsoVia_resolve_mid (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (b : Bool) :
    ((closureDiagram (u ++ (i, b) :: t)).resolve (midLetter u (i, b) t) (!b)).IsIsoVia
      (closureDiagram (u ++ t))
      (finCongr (show (u ++ (i, b) :: t).length - 1 = (u ++ t).length by simp))
      fun _ => 0 := by
  have key : ∀ (a k : ℕ) (ha : a < (u ++ t).length) (hk : k < (u ++ (i, b) :: t).length),
      k = (if a < u.length then a else a + 1) → (u ++ t)[a] = (u ++ (i, b) :: t)[k] := by
    intro a k ha hk hak
    by_cases h : a < u.length
    · rw [if_pos h] at hak
      subst hak
      rw [List.getElem_append_left h, List.getElem_append_left h]
    · rw [if_neg h] at hak
      subst hak
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have e : a + 1 - u.length = (a - u.length) + 1 := by omega
      simp only [e, List.getElem_cons_succ]
  have h := isIsoVia_resolve_of (W := u ++ (i, b) :: t) (W' := u ++ t) (midLetter u (i, b) t)
    (by simp) (fun m => key _ _ _ _ (PD.skip_val (midLetter u (i, b) t) m))
  rw [get_midLetter] at h
  exact h

/-! ### Equalities of codes -/

/-- Changing the crossing at the place of the letter `(i, b)` of the closure diagram of
`u ++ (i, b) :: t` gives the closure diagram of `u ++ (i, !b) :: t`. -/
theorem crossingChangeAt_closureDiagram (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))
    (b : Bool) :
    (closureDiagram (u ++ (i, b) :: t)).crossingChangeAt u.length =
      closureDiagram (u ++ (i, !b) :: t) :=
  ((closureDiagram (u ++ (i, b) :: t)).crossingChangeAt_val (midLetter u (i, b) t)).trans
    (PD.eq_of_isIsoVia_finCongr _ (isIsoVia_crossingChange_mid u t i b))

/-- Smoothing the crossing at the place of the letter `(i, b)` of the closure diagram of
`u ++ (i, b) :: t` with the value `!b`, along the strands, gives the closure diagram of
`u ++ t`. -/
theorem resolveAt_closureDiagram (u t : List (Fin (n - 1) × Bool)) (i : Fin (n - 1))
    (b : Bool) :
    (closureDiagram (u ++ (i, b) :: t)).resolveAt u.length (!b) = closureDiagram (u ++ t) :=
  ((closureDiagram (u ++ (i, b) :: t)).resolveAt_val (midLetter u (i, b) t) (!b)).trans
    (PD.eq_of_isIsoVia_finCongr _ (isIsoVia_resolve_mid u t i b))

/-! ### Arcs and labels at the last letters of a word -/

/-- **The arcs between the last letters of a word.** In the closure diagram of `v ++ t`, the
arc that leaves the crossing of the letter of `t` at the place `k` downwards at the strand
position `p` ends above the crossing of the next letter of `t` that crosses at `p`, at the place
`k'`.  The position `p` is the right one of a letter if the flag is true and the left one if it
is false. -/
theorem arcAt_closureDiagram_tail (v t : List (Fin (n - 1) × Bool)) {k k' : ℕ} (hkk' : k < k')
    (hk' : k' < t.length) {p : ℕ} (r r' : Bool)
    (hp : p = (t[k]'(hkk'.trans hk')).1.val + (if r then 1 else 0))
    (hp' : p = t[k'].1.val + (if r' then 1 else 0))
    (hbetween : ∀ (l : ℕ) (hl : l < t.length), k < l → l < k' →
      p ≠ t[l].1.val ∧ p ≠ t[l].1.val + 1) :
    (closureDiagram (v ++ t)).ArcAt (v.length + k) (if r then 0 else 3) (v.length + k')
      (if r' then 1 else 2) := by
  have hk : k < t.length := hkk'.trans hk'
  have hm : v.length + k < (v ++ t).length := by
    rw [List.length_append]
    omega
  have hm' : v.length + k' < (v ++ t).length := by
    rw [List.length_append]
    omega
  have e : (v ++ t).get ⟨v.length + k, hm⟩ = t[k] := get_append_of_val v t _ k hk rfl
  have e' : (v ++ t).get ⟨v.length + k', hm'⟩ = t[k'] := get_append_of_val v t _ k' hk' rfl
  have h := closureEdge_of_val_lt (W := v ++ t) (p := p) (m := ⟨v.length + k, hm⟩)
    (m' := ⟨v.length + k', hm'⟩)
    (by
      change p = ((v ++ t).get _).1.val ∨ p = ((v ++ t).get _).1.val + 1
      rw [e]
      cases r
      · exact Or.inl (by simpa using hp)
      · exact Or.inr (by simpa using hp))
    (by
      change p = ((v ++ t).get _).1.val ∨ p = ((v ++ t).get _).1.val + 1
      rw [e']
      cases r'
      · exact Or.inl (by simpa using hp')
      · exact Or.inr (by simpa using hp'))
    (by simp only; omega)
    (fun m'' h1 h2 => by
      simp only at h1 h2
      have hl : m''.val - v.length < t.length := by omega
      have e'' : (v ++ t).get m'' = t[m''.val - v.length] :=
        get_append_of_val v t _ _ hl (by omega)
      have hb := hbetween (m''.val - v.length) hl (by omega) (by omega)
      change ¬ (p = ((v ++ t).get m'').1.val ∨ p = ((v ++ t).get m'').1.val + 1)
      rw [e'']
      exact fun hcon => hcon.elim hb.1 hb.2)
  refine ⟨hm, hm', ?_⟩
  have d1 : dartAt (v ++ t) ⟨v.length + k, hm⟩ p true = if r then 0 else 3 := by
    unfold dartAt
    rw [e]
    cases r
    · rw [if_pos (by simpa using hp)]
      rfl
    · rw [if_neg (by simp only [if_true] at hp; omega)]
      rfl
  have d2 : dartAt (v ++ t) ⟨v.length + k', hm'⟩ p false = if r' then 1 else 2 := by
    unfold dartAt
    rw [e']
    cases r'
    · rw [if_pos (by simpa using hp')]
      rfl
    · rw [if_neg (by simp only [if_true] at hp'; omega)]
      rfl
  rw [d1, d2] at h
  exact h

/-- The labels of the darts at the crossing of a letter of `t` in the closure diagram of
`v ++ t`. -/
theorem overAt_closureDiagram_tail (v t : List (Fin (n - 1) × Bool)) {k : ℕ} (hk : k < t.length)
    (s : ZMod 4) {o : Bool} (ho : (decide (s = 1 ∨ s = 3) == t[k].2) = o) :
    (closureDiagram (v ++ t)).OverAt (v.length + k) s o := by
  have hm : v.length + k < (v ++ t).length := by
    rw [List.length_append]
    omega
  refine ⟨hm, ?_⟩
  change (decide (s = 1 ∨ s = 3) == ((v ++ t).get ⟨v.length + k, hm⟩).2) = o
  rw [get_append_of_val v t _ k hk rfl]
  exact ho

end Braid
