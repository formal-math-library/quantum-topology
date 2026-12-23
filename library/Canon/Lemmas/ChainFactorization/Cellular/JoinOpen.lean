/-
Joining the open boundaries of a list of items.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueDegree
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface
import Canon.Lemmas.ChainFactorization.Cellular.OpenGlue
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface

/-!
# Joining open boundaries keeps lists well formed

`joinOpen` keeps every word and turns the two slots of each glued pair of open boundaries into an
edge, so next slots and branes stay and a well formed list stays well formed when the branes of
each pair fit.

* `ChainFactorization.CellList.nextSlot_joinOpen`, `braneAfter_joinOpen`: kept by joining.
* `ChainFactorization.CellList.isWellFormed_joinOpen`: joining keeps lists well formed.
-/

universe u

namespace ChainFactorization

open List CellItem

variable {L : Type u}

/-- The equality test of a sum is that of equality. -/
theorem lawfulBEq_sum {A B : Type*} [BEq A] [BEq B] [LawfulBEq A] [LawfulBEq B] :
    LawfulBEq (A ⊕ B) where
  eq_of_beq {a b} h := by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (eq_of_beq (α := A) h)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact congrArg Sum.inr (eq_of_beq (α := B) h)
  rfl {a} := by
    rcases a with a | a
    · exact BEq.refl (α := A) a
    · exact BEq.refl (α := B) a

/-- The other end at a slot when no slot has two ends. -/
theorem oppositeEnd_of_mem_ends {W CI OI OO : Type} {g : List (CellItem L W CI OI OO)}
    (hn : (g.map CellItem.ends).flatten.Nodup) {x : CellItem L W CI OI OO} (hx : x ∈ g) {a : ℕ}
    (ha : a ∈ x.ends) : oppositeEnd g a = x.ends.formPerm a := by
  rw [oppositeEnd_eq]
  exact prod_formPerm_apply_of_mem hn (List.mem_map_of_mem hx) ha

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- The index and slot of an incoming open boundary that is glued. -/
def innerOpenIn : PairItem α β γ → Option (Fin β.numOpen × ℕ)
  | .openIn (.inr o) a => some (o, a)
  | _ => none

/-- The index and slot of an outgoing open boundary that is glued. -/
def innerOpenOut : PairItem α β γ → Option (Fin β.numOpen × ℕ)
  | .openOut (.inr o) b => some (o, b)
  | _ => none

variable (g : List (PairItem α β γ))

/-- Joining keeps the words. -/
theorem flatMap_word_joinOpen : (joinOpen g).flatMap CellItem.word = g.flatMap CellItem.word := by
  unfold joinOpen
  generalize g.filterMap CellItem.openInIndex = ins
  induction g with
  | nil => rfl
  | cons x g ih =>
    rw [List.filterMap_cons]
    rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case openOut.inr => cases hl : ins.lookup (Sum.inr o) <;> simp [hl, ih, CellItem.word]
    all_goals simp [ih, CellItem.word]

/-- Joining keeps the slots. -/
theorem itemSlots_joinOpen : itemSlots (joinOpen g) = itemSlots g :=
  congrArg (List.map Prod.fst) (flatMap_word_joinOpen g)

/-- Joining keeps the branes after slots. -/
theorem braneAfter_joinOpen : braneAfter (joinOpen g) = braneAfter g :=
  funext fun a => by rw [braneAfter, braneAfter, flatMap_word_joinOpen]

/-- Joining keeps the next slots. -/
theorem nextSlot_joinOpen : nextSlot (joinOpen g) = nextSlot g := by
  unfold joinOpen nextSlot
  generalize g.filterMap CellItem.openInIndex = ins
  induction g with
  | nil => rfl
  | cons x g ih =>
    rw [List.filterMap_cons]
    rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case openOut.inr => cases hl : ins.lookup (Sum.inr o) <;> simpa [hl, CellItem.word] using ih
    all_goals simpa [CellItem.word] using ih

/-- Joining keeps the branes before slots. -/
theorem braneBefore_joinOpen : braneBefore (joinOpen g) = braneBefore g :=
  funext fun a => by rw [braneBefore, braneBefore, braneAfter_joinOpen, nextSlot_joinOpen]

variable {g}

/-- The items after joining. -/
theorem mem_joinOpen {y : PairItem α β γ} (h : y ∈ joinOpen g) :
    (y ∈ g ∧ (∀ o a, y ≠ .openIn (.inr o) a) ∧ ∀ o b, y = .openOut (.inr o) b →
        (g.filterMap CellItem.openInIndex).lookup (.inr o) = none) ∨
      ∃ o a b, y = .edge a b ∧ (g.filterMap CellItem.openInIndex).lookup (.inr o) = some a ∧
        CellItem.openOut (.inr o) b ∈ g := by
  obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.1 h
  rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case openOut.inr =>
    cases hl : (g.filterMap CellItem.openInIndex).lookup (Sum.inr o) with
    | none =>
      simp only [hl, Option.some.injEq] at hxy
      subst hxy
      exact .inl ⟨hx, fun _ _ e => by simp at e, fun o' b' e => by
        obtain ⟨rfl, rfl⟩ : o = o' ∧ a = b' := by simpa using e
        exact hl⟩
    | some p =>
      simp only [hl, Option.some.injEq] at hxy
      exact .inr ⟨o, p, a, hxy.symm, hl, hx⟩
  case openIn.inr => simp at hxy
  all_goals
    simp only [Option.some.injEq] at hxy
    subst hxy
    exact .inl ⟨hx, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩

/-- An item other than a glued open boundary stays. -/
theorem mem_joinOpen_of_mem {x : PairItem α β γ} (hx : x ∈ g)
    (hi : ∀ o a, x ≠ .openIn (.inr o) a) (ho : ∀ o b, x ≠ .openOut (.inr o) b) :
    x ∈ joinOpen g := by
  refine List.mem_filterMap.2 ⟨x, hx, ?_⟩
  rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case openIn.inr => exact absurd rfl (hi o a)
  case openOut.inr => exact absurd rfl (ho o a)
  all_goals rfl

/-- The ends after joining, when the glued incoming and outgoing boundaries match. -/
theorem flatMap_ends_joinOpen (hn : ((g.filterMap CellItem.openInIndex).map Prod.fst).Nodup)
    (hp : ((g.filterMap innerOpenOut).map Prod.fst).Perm ((g.filterMap innerOpenIn).map Prod.fst)) :
    ((joinOpen g).flatMap CellItem.ends).Perm (g.flatMap CellItem.ends) := by
  let T := g.filterMap CellItem.openInIndex
  have hlook : ∀ p ∈ g.filterMap innerOpenIn, T.lookup (Sum.inr p.1) = some p.2 := by
    intro p hp
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case openIn.inr =>
      obtain rfl : (o, a) = p := by simpa [innerOpenIn] using hxp
      have := lawfulBEq_sum (A := Fin α.numOpen) (B := Fin β.numOpen)
      exact lookup_eq_some_of_mem hn (p := (Sum.inr o, a))
        (List.mem_filterMap.2 ⟨_, hx, rfl⟩)
    all_goals simp [innerOpenIn] at hxp
  have hT : ∀ o b, CellItem.openOut (.inr o) b ∈ g → (T.lookup (Sum.inr o)).isSome :=
      fun o b hb => by
    obtain ⟨p, hpm, rfl⟩ := List.mem_map.1
      (hp.mem_iff.1 (List.mem_map.2 ⟨(o, b), List.mem_filterMap.2 ⟨_, hb, rfl⟩, rfl⟩))
    rw [hlook p hpm]
    rfl
  have key : ∀ h : List (PairItem α β γ), (∀ o b, CellItem.openOut (.inr o) b ∈ h →
      (T.lookup (Sum.inr o)).isSome) →
      ((h.filterMap fun x =>
        match x with
        | .openIn (.inr _) _ => none
        | .openOut (.inr o) b =>
          match T.lookup (.inr o) with
          | some a => some (.edge a b)
          | none => some x
        | x => some x).flatMap CellItem.ends ++ (h.filterMap innerOpenIn).map Prod.snd).Perm
        (h.flatMap CellItem.ends ++
          (h.filterMap innerOpenOut).map fun p => (T.lookup (Sum.inr p.1)).getD 0) := by
    intro h hh
    induction h with
    | nil => simp
    | cons x h ih =>
      have ih := ih fun o b hb => hh o b (List.mem_cons_of_mem _ hb)
      rcases x with l | w | ⟨c, w⟩ | ⟨p, q⟩ | ⟨c, p⟩ | ⟨o | o, p⟩ | ⟨o | o, p⟩
      case openIn.inr =>
        simp only [List.filterMap_cons, innerOpenIn, List.map_cons, List.flatMap_cons,
          CellItem.ends, List.singleton_append]
        exact List.perm_middle.trans (ih.cons _)
      case openOut.inr =>
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hh o p List.mem_cons_self)
        simp only [List.filterMap_cons, innerOpenIn, innerOpenOut, hv, List.map_cons,
          List.flatMap_cons, CellItem.ends, Option.getD_some, List.cons_append, List.nil_append]
        exact (((ih.cons p).cons v).trans (List.Perm.swap _ _ _)).trans
          (List.perm_middle.symm.cons p)
      all_goals
        simp only [List.filterMap_cons, innerOpenIn, innerOpenOut, List.flatMap_cons,
          List.append_assoc]
        exact ih.append_left _
  have hkey := key g hT
  have hmatch : ((g.filterMap innerOpenOut).map fun p => (T.lookup (Sum.inr p.1)).getD 0).Perm
      ((g.filterMap innerOpenIn).map Prod.snd) := by
    have h1 := hp.map fun i => (T.lookup (Sum.inr i)).getD 0
    rw [List.map_map, List.map_map] at h1
    refine h1.trans (List.Perm.of_eq (List.map_congr_left fun p hpm => ?_))
    simp [hlook p hpm]
  exact (List.perm_append_right_iff _).1 (hkey.trans (hmatch.append_left _))

/-- Joining keeps the boundary steps from corners without brane. -/
theorem boundaryStep_joinOpen (hg : IsWellFormed g)
    (hn : ((g.filterMap CellItem.openInIndex).map Prod.fst).Nodup)
    (hp : ((g.filterMap innerOpenOut).map Prod.fst).Perm ((g.filterMap innerOpenIn).map Prod.fst))
    {a : ℕ} (ha : a ∈ itemSlots g) (hna : braneAfter g a = none) :
    boundaryStep (joinOpen g) a = boundaryStep g a := by
  have hnd : ((joinOpen g).map CellItem.ends).flatten.Nodup := by
    rw [← List.flatMap_def]
    exact (flatMap_ends_joinOpen hn hp).nodup_iff.2 (hg.ends_perm.nodup_iff.2 hg.nodup_slots)
  have hkeep : ∀ {x : PairItem α β γ}, x ∈ g → (∀ o a, x ≠ .openIn (.inr o) a) →
      (∀ o b, x ≠ .openOut (.inr o) b) → nextSlot g a ∈ x.ends →
      oppositeEnd (joinOpen g) (nextSlot g a) = oppositeEnd g (nextSlot g a) :=
    fun hx hi ho he => by
      rw [oppositeEnd_of_mem_ends hnd (mem_joinOpen_of_mem hx hi ho) he,
        oppositeEnd_of_mem_ends hg.nodup_ends hx he]
  rw [boundaryStep_apply, boundaryStep_apply, nextSlot_joinOpen]
  rcases (hg.step_of_none ha hna).2 with ⟨p, q, hpq, hs⟩ | ⟨c, hc⟩
  · exact hkeep hpq (fun _ _ e => by simp at e) (fun _ _ e => by simp at e)
      (by simpa [CellItem.ends] using hs)
  · exact hkeep hc (fun _ _ e => by simp at e) (fun _ _ e => by simp at e) List.mem_cons_self

/-- **Joining keeps lists well formed**, the glued boundaries matching with their branes. -/
theorem isWellFormed_joinOpen (hg : IsWellFormed g)
    (hn : ((g.filterMap CellItem.openInIndex).map Prod.fst).Nodup)
    (hp : ((g.filterMap innerOpenOut).map Prod.fst).Perm ((g.filterMap innerOpenIn).map Prod.fst))
    (hlab : ∀ o a b, CellItem.openIn (.inr o) a ∈ g → CellItem.openOut (.inr o) b ∈ g →
      braneAfter g a = braneBefore g b ∧ braneAfter g b = braneBefore g a) :
    IsWellFormed (joinOpen g) := by
  have hends := flatMap_ends_joinOpen hn hp
  have hperm : ((joinOpen g).flatMap CellItem.ends).Perm (itemSlots (joinOpen g)) := by
    rw [itemSlots_joinOpen]
    exact hends.trans hg.ends_perm
  have hnd : ((joinOpen g).map CellItem.ends).flatten.Nodup := by
    rw [← List.flatMap_def]
    exact hends.nodup_iff.2 (hg.ends_perm.nodup_iff.2 hg.nodup_slots)
  have hold : ∀ {y : PairItem α β γ}, y ∈ joinOpen g → (∀ a b, y ≠ .edge a b) → y ∈ g :=
    fun {y} hy he => (mem_joinOpen hy).elim (·.1) fun ⟨_, a, b, e, _⟩ => absurd e (he a b)
  have hclosed : ∀ {c a}, (CellItem.closedIn c a : PairItem α β γ) ∈ g ↔
      CellItem.closedIn c a ∈ joinOpen g := fun {c a} =>
    ⟨fun h => mem_joinOpen_of_mem h (fun _ _ e => by simp at e) fun _ _ e => by simp at e,
      fun h => hold h fun _ _ e => by simp at e⟩
  have hstep : ∀ a ∈ {a | a ∈ itemSlots g ∧ braneAfter g a = none},
      boundaryStep (joinOpen g) (id a) = id (boundaryStep g a) :=
    fun a ha => boundaryStep_joinOpen hg hn hp ha.1 ha.2
  have hcycle : ∀ a b, a ∈ itemSlots g → braneAfter g a = none →
      ((boundaryStep (joinOpen g)).SameCycle a b ↔ (boundaryStep g).SameCycle a b) :=
    fun a b ha hna => sameCycle_map_iff
      ((itemSlots g).finite_toSet.subset fun _ h => h.1) (f := id) Function.injective_id
      (s := {a | a ∈ itemSlots g ∧ braneAfter g a = none})
      (fun x hx => ⟨hg.boundaryStep_mem hx.1, (hg.step_of_none hx.1 hx.2).1⟩) hstep ⟨ha, hna⟩
  constructor
  · rw [itemSlots_joinOpen]
    exact hg.nodup_slots
  · exact hperm
  · exact fun w h => hg.disc_ne_nil w (hold h fun _ _ e => by simp at e)
  · exact fun c w h => hg.annulus_ne_nil c w (hold h fun _ _ e => by simp at e)
  · rw [braneAfter_joinOpen, braneBefore_joinOpen]
    intro a b h
    rcases mem_joinOpen h with ⟨h', -⟩ | ⟨o, p, q, e, hl, hq⟩
    · exact hg.edge_labels a b h'
    · obtain ⟨rfl, rfl⟩ : a = p ∧ b = q := by simpa using e
      obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1
        (show (Sum.inr o, a) ∈ g.filterMap CellItem.openInIndex by
          have := lawfulBEq_sum (A := Fin α.numOpen) (B := Fin β.numOpen)
          obtain ⟨l₁, l₂, hl', -⟩ := List.lookup_eq_some_iff.1 hl
          simp [hl'])
      cases x <;> simp [CellItem.openInIndex] at hxp
      obtain ⟨rfl, rfl⟩ := hxp
      exact hlab o _ b hx hq
  · rw [braneAfter_joinOpen, braneBefore_joinOpen]
    exact fun o a h => hg.openIn_labels o a (hold h fun _ _ e => by simp at e)
  · rw [braneAfter_joinOpen, braneBefore_joinOpen]
    exact fun o a h => hg.openOut_labels o a (hold h fun _ _ e => by simp at e)
  · rw [braneAfter_joinOpen, braneBefore_joinOpen]
    exact fun c a h => hg.closedIn_labels c a (hclosed.2 h)
  · rw [braneAfter_joinOpen, itemSlots_joinOpen]
    intro a ha hna
    obtain ⟨c, b, hb, hab⟩ := hg.closed_face a ha hna
    exact ⟨c, b, hclosed.1 hb, (hcycle a b ha hna).2 hab⟩
  · intro c a ha c' b hb hab
    exact hg.closed_face_unique c a (hclosed.2 ha) c' b (hclosed.2 hb)
      ((hcycle a b (hg.end_mem_slots (hclosed.2 ha) List.mem_cons_self)
        (hg.closedIn_labels c a (hclosed.2 ha)).2).1 hab)

end CellList

end ChainFactorization
