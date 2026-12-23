/-
The arcs of a closed braid diagram, named by a position and a height.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Diagram.Circle

/-!
# The arc of a closed braid diagram at a position and a height

The height `t` of a braid word lies just above its letter with index `t`.  The arc of the closure
diagram that passes the position `k` at the height `t` ends above the first letter at the position
`k` from the height `t` on, or, if there is none, above the first letter at that position at
all; a position without letters is a component without crossings.

## Main definitions

* `Braid.arcAt w k t`: the arc at the position `k` and the height `t`.

## Main results

* `Braid.arcAt_succ_of_not_touches`, `Braid.arcAt_length`: the arc goes on through the heights
  without letters at its position and around the closure.
* `Braid.arcAt_eq_edgeOf_above`, `Braid.arcAt_eq_edgeOf_below`: the four arcs at a crossing.
* `Braid.exists_eq_arcAt`: every arc is met at some position and height.
* `Braid.eq_of_arcAt_invariant`: a quantity of positions and heights that does not change where
  no letter is, nor around the closure, depends only on the arc.
-/

namespace Braid

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The first letter at the position `p` from the height `t` on, going around the closure. -/
def nextTouch (p t : ℕ) : Option (Fin w.length) :=
  ((lettersAt w p).filter (fun j => decide (t ≤ j.val)) ++ lettersAt w p).head?

/-- The positions at which no letter crosses. -/
def freePositions : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n => ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1

/-- A position without a letter is free. -/
theorem mem_freePositions_of_nextTouch {p : Fin n} {t : ℕ} (h : nextTouch w p t = none) :
    p ∈ freePositions w := by
  rw [nextTouch, List.head?_eq_none_iff, List.append_eq_nil_iff] at h
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem ha
  have hj : j ∉ lettersAt w p := by simp [h.2]
  exact (not_mem_lettersAt w p j).1 hj

/-- The arc at the position `p` and the height `t`. -/
noncomputable def arcAt (p : Fin n) (t : ℕ) : (closureDiagram w).Edge :=
  match h : nextTouch w p t with
  | some j => (closureDiagram w).edgeOf (j, dartAt w j p false)
  | none => Sum.inr ((freePositions w).equivFin ⟨p, mem_freePositions_of_nextTouch w h⟩)

/-- The arc where the next letter is known. -/
theorem arcAt_of_nextTouch {p : Fin n} {t : ℕ} {j : Fin w.length}
    (h : nextTouch w p t = some j) :
    arcAt w p t = (closureDiagram w).edgeOf (j, dartAt w j p false) := by
  unfold arcAt
  split
  · rename_i i hi
    rw [h] at hi
    obtain rfl := Option.some.inj hi
    rfl
  · rename_i hi
    rw [h] at hi
    exact absurd hi (by simp)

/-- The arc at a free position. -/
theorem arcAt_of_mem_freePositions {p : Fin n} (hp : p ∈ freePositions w) (t : ℕ) :
    arcAt w p t = Sum.inr ((freePositions w).equivFin ⟨p, hp⟩) := by
  unfold arcAt
  split
  · rename_i i hi
    have hi' : i ∈ lettersAt w p := by
      have := List.mem_of_head? hi
      simp only [List.mem_append, List.mem_filter] at this
      tauto
    exact absurd hi' ((not_mem_lettersAt w p i).2
      ((Finset.mem_filter.1 hp).2 _ (List.getElem_mem i.isLt)))
  · rfl

/-- Equal next letters give equal arcs. -/
theorem arcAt_congr {p : Fin n} {t t' : ℕ} (h : nextTouch w p t = nextTouch w p t') :
    arcAt w p t = arcAt w p t' := by
  cases h' : nextTouch w p t with
  | some j => rw [arcAt_of_nextTouch w h', arcAt_of_nextTouch w (h ▸ h')]
  | none =>
    rw [arcAt_of_mem_freePositions w (mem_freePositions_of_nextTouch w h'),
      arcAt_of_mem_freePositions w (mem_freePositions_of_nextTouch w h')]

/-- The arc goes on through a height without a letter at its position. -/
theorem arcAt_succ_of_not_touches {p : Fin n} {t : Fin w.length} (h : t ∉ lettersAt w p) :
    arcAt w p t.val = arcAt w p (t.val + 1) := by
  refine arcAt_congr w ?_
  unfold nextTouch
  congr 2
  refine List.filter_congr fun j hj => ?_
  have : j.val ≠ t.val := fun e => h (Fin.ext e ▸ hj)
  simp only [decide_eq_decide]
  omega

/-- The arc goes around the closure. -/
theorem arcAt_length (p : Fin n) : arcAt w p w.length = arcAt w p 0 := by
  refine arcAt_congr w ?_
  have h₁ : (lettersAt w p).filter (fun j => decide (w.length ≤ j.val)) = [] :=
    List.filter_eq_nil_iff.2 fun j _ => by simp
  have h₂ : (lettersAt w p).filter (fun j => decide (0 ≤ j.val)) = lettersAt w p :=
    List.filter_eq_self.2 fun j _ => by simp
  rw [nextTouch, nextTouch, h₁, h₂]
  cases lettersAt w p <;> rfl

/-- The head of an increasing list is its least member. -/
theorem head?_eq_some_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (hl : l.Pairwise (· < ·)) {a : α} (ha : a ∈ l) (hmin : ∀ b ∈ l, a ≤ b) :
    l.head? = some a := by
  cases l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l =>
    rcases List.mem_cons.1 ha with rfl | hm
    · rfl
    · exact absurd ((List.pairwise_cons.1 hl).1 a hm) (not_lt.2 (hmin b List.mem_cons_self))

/-- A letter is the next one at its own height. -/
theorem nextTouch_self {p : ℕ} {t : Fin w.length} (h : t ∈ lettersAt w p) :
    nextTouch w p t.val = some t := by
  have hmem : t ∈ (lettersAt w p).filter (fun j => decide (t.val ≤ j.val)) := by simp [h]
  rw [nextTouch, List.head?_append_of_ne_nil _ (List.ne_nil_of_mem hmem)]
  exact head?_eq_some_of_pairwise ((pairwise_lettersAt w p).filter _) hmem fun b hb =>
    Fin.le_def.2 (by simpa using (List.mem_filter.1 hb).2)

/-- After a letter at a position the next one is its successor at the position. -/
theorem nextTouch_succ {p : ℕ} {t : Fin w.length} (h : t ∈ lettersAt w p) :
    nextTouch w p (t.val + 1) = some (nextLetterAt w p t) := by
  have hmem := nextLetterAt_mem w p h
  rcases nextLetterAt_cases w p h with ⟨hlt, hno⟩ | ⟨-, hno, hfirst⟩
  · have hmem' : nextLetterAt w p t ∈
        (lettersAt w p).filter (fun j => decide (t.val + 1 ≤ j.val)) := by
      rw [List.mem_filter]
      exact ⟨hmem, by simpa [Nat.succ_le_iff] using hlt⟩
    rw [nextTouch, List.head?_append_of_ne_nil _ (List.ne_nil_of_mem hmem')]
    refine head?_eq_some_of_pairwise ((pairwise_lettersAt w p).filter _) hmem' fun b hb => ?_
    rw [List.mem_filter] at hb
    by_contra hc
    exact hno b (by simpa [Nat.succ_le_iff] using hb.2) (not_le.1 hc) hb.1
  · have h₁ : (lettersAt w p).filter (fun j => decide (t.val + 1 ≤ j.val)) = [] :=
      List.filter_eq_nil_iff.2 fun j hj hc =>
        hno j (by simpa [Nat.succ_le_iff] using hc) hj
    rw [nextTouch, h₁, List.nil_append]
    exact head?_eq_some_of_pairwise (pairwise_lettersAt w p) hmem fun b hb =>
      not_lt.1 fun hc => hfirst b hc hb

/-- The arc above a crossing at one of its two positions. -/
theorem arcAt_eq_edgeOf_above {p : Fin n} {t : Fin w.length} (h : t ∈ lettersAt w p) :
    arcAt w p t.val = (closureDiagram w).edgeOf (t, dartAt w t p false) :=
  arcAt_of_nextTouch w (nextTouch_self w h)

/-- The arc below a crossing at one of its two positions. -/
theorem arcAt_eq_edgeOf_below {p : Fin n} {t : Fin w.length} (h : t ∈ lettersAt w p) :
    arcAt w p (t.val + 1) = (closureDiagram w).edgeOf (t, dartAt w t p true) := by
  rw [arcAt_of_nextTouch w (nextTouch_succ w h)]
  refine congrArg Sum.inl (Quotient.sound' ?_)
  refine ((closureDiagram w).edgeSetoid_iff _ _).2 (Or.inr ?_)
  have hT := (mem_lettersAt w p t).1 h
  exact ((closureDiagram w).edge_edge _).symm.trans
    (congrArg (closureEdge w) (closureEdge_below hT (isCyclicNext_nextLetterAt w hT)))

/-- The arc through a dart, by the position and the height of the dart. -/
theorem edgeOf_eq_arcAt (d : Fin w.length × ZMod 4) :
    (closureDiagram w).edgeOf d = arcAt w ⟨dartPosition w d, dartPosition_lt w d⟩
      (d.1.val + if d.2 = 0 ∨ d.2 = 3 then 1 else 0) := by
  have hm := mem_lettersAt_dartPosition w d
  have hd := dartAt_dartPosition w d
  split_ifs with hb
  · rw [decide_eq_true hb] at hd
    rw [arcAt_eq_edgeOf_below w hm, hd]
    rfl
  · rw [decide_eq_false hb] at hd
    rw [Nat.add_zero, arcAt_eq_edgeOf_above w hm, hd]
    rfl

/-- Every arc is met at some position and height. -/
theorem exists_eq_arcAt (e : (closureDiagram w).Edge) :
    ∃ p t, t ≤ w.length ∧ e = arcAt w p t := by
  rcases e with q | l
  · induction q using Quotient.inductionOn with
    | h d =>
      refine ⟨_, _, ?_, edgeOf_eq_arcAt w d⟩
      have : d.1.val < w.length := d.1.isLt
      split_ifs <;> omega
  · obtain ⟨⟨p, hp⟩, rfl⟩ := (freePositions w).equivFin.surjective l
    exact ⟨p, 0, Nat.zero_le _, (arcAt_of_mem_freePositions w hp 0).symm⟩

/-- A quantity of positions and heights that does not change through a height without a letter at
the position is constant between letters. -/
theorem eq_of_no_letters {α : Sort*} (Φ : Fin n → ℕ → α)
    (hs : ∀ p (t : Fin w.length), t ∉ lettersAt w p.val → Φ p t.val = Φ p (t.val + 1))
    (p : Fin n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (hno : ∀ i ∈ lettersAt w p.val, a ≤ i.val → ¬ i.val < b) : Φ p a = Φ p b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [ih (by omega) fun i hi h₁ h₂ => hno i hi h₁ (by omega)]
    exact hs p ⟨b, by omega⟩ fun hi => hno _ hi hab (Nat.lt_succ_self b)

/-- A quantity of positions and heights that does not change where no letter is, nor around the
closure, depends only on the arc. -/
theorem eq_of_arcAt_invariant {α : Sort*} (Φ : Fin n → ℕ → α)
    (hs : ∀ p (t : Fin w.length), t ∉ lettersAt w p.val → Φ p t.val = Φ p (t.val + 1))
    (hc : ∀ p, Φ p w.length = Φ p 0) {p p' : Fin n} {t t' : ℕ} (ht : t ≤ w.length)
    (ht' : t' ≤ w.length) (h : arcAt w p t = arcAt w p' t') : Φ p t = Φ p' t' := by
  have key : ∀ (p : Fin n) (t : ℕ), t ≤ w.length →
      (p ∈ freePositions w ∧ Φ p t = Φ p 0) ∨
        ∃ j, j ∈ lettersAt w p.val ∧ nextTouch w p t = some j ∧ Φ p t = Φ p j.val := by
    intro p t ht
    cases hN : nextTouch w p t with
    | none =>
      have hnil : lettersAt w p = [] := by
        rw [nextTouch, List.head?_eq_none_iff, List.append_eq_nil_iff] at hN
        exact hN.2
      refine Or.inl ⟨mem_freePositions_of_nextTouch w hN, ?_⟩
      exact (eq_of_no_letters w Φ hs p (Nat.zero_le t) ht (by simp [hnil])).symm
    | some j =>
      refine Or.inr ⟨j, ?_, rfl, ?_⟩
      · have := List.mem_of_head? hN
        simp only [List.mem_append, List.mem_filter] at this
        tauto
      · by_cases hne : (lettersAt w p).filter (fun j => decide (t ≤ j.val)) = []
        · rw [nextTouch, hne, List.nil_append] at hN
          have hge : ∀ i ∈ lettersAt w p.val, ¬ t ≤ i.val := fun i hi => by
            simpa using List.filter_eq_nil_iff.1 hne i hi
          rw [eq_of_no_letters w Φ hs p ht le_rfl fun i hi h₁ => absurd h₁ (hge i hi), hc p]
          refine eq_of_no_letters w Φ hs p (Nat.zero_le _) j.isLt.le fun i hi _ h₂ => ?_
          obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hN
          have hs' := pairwise_lettersAt w p.val
          rw [hl] at hs' hi
          rcases List.mem_cons.1 hi with rfl | hi
          · exact lt_irrefl _ h₂
          · exact absurd ((List.pairwise_cons.1 hs').1 i hi) (not_lt.2 (Fin.le_def.2 h₂.le))
        · rw [nextTouch, List.head?_append_of_ne_nil _ hne] at hN
          obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hN
          have hj : t ≤ j.val := by
            have := List.mem_filter.1 (hl ▸ List.mem_cons_self : j ∈ _)
            simpa using this.2
          refine eq_of_no_letters w Φ hs p hj j.isLt.le fun i hi h₁ h₂ => ?_
          have hs' := (pairwise_lettersAt w p.val).filter fun j => decide (t ≤ j.val)
          have hi' : i ∈ (lettersAt w p).filter (fun j => decide (t ≤ j.val)) :=
            List.mem_filter.2 ⟨hi, by simpa using h₁⟩
          rw [hl] at hs' hi'
          rcases List.mem_cons.1 hi' with rfl | hi'
          · exact lt_irrefl _ h₂
          · exact absurd ((List.pairwise_cons.1 hs').1 i hi') (not_lt.2 (Fin.le_def.2 h₂.le))
  rcases key p t ht with ⟨hp, e⟩ | ⟨j, hj, hN, e⟩ <;>
    rcases key p' t' ht' with ⟨hp', e'⟩ | ⟨j', hj', hN', e'⟩ <;> rw [e, e']
  · rw [arcAt_of_mem_freePositions w hp, arcAt_of_mem_freePositions w hp'] at h
    have := Sum.inr.inj h
    rw [EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at this
    rw [this]
  · rw [arcAt_of_mem_freePositions w hp, arcAt_of_nextTouch w hN'] at h
    exact absurd h Sum.inr_ne_inl
  · rw [arcAt_of_nextTouch w hN, arcAt_of_mem_freePositions w hp'] at h
    exact absurd h Sum.inl_ne_inr
  · rw [arcAt_of_nextTouch w hN, arcAt_of_nextTouch w hN'] at h
    rcases ((closureDiagram w).edgeSetoid_iff _ _).1 (Quotient.exact' (Sum.inl.inj h)) with
      hd | hd
    · have hpj : p'.val = p.val := (dartPosition_dartAt w hj' false).symm.trans
        ((congrArg (dartPosition w) hd).trans (dartPosition_dartAt w hj false))
      obtain rfl := Fin.ext hpj
      exact congrArg (fun x => Φ _ (x : Fin w.length).val) (congrArg Prod.fst hd).symm
    · have h₁ := (dartAt_below_iff w j' p' false).1
      have h₂ := (closureEdge_below_iff w (j, dartAt w j p false)).2 fun hc =>
        Bool.false_ne_true ((dartAt_below_iff w j p false).1 hc)
      rw [show closureEdge w (j, dartAt w j p false) = (j', dartAt w j' p' false) from hd.symm]
        at h₂
      exact absurd (h₁ h₂) Bool.false_ne_true

end Braid
