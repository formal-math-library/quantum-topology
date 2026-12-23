/-
The composite of two cells, the two sides apart.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueCorners
import Canon.Lemmas.ChainFactorization.Cellular.GlueSplit
import Canon.Lemmas.ChainFactorization.Cellular.MarkerSign

/-!
# The composite of two cells, the two sides apart

The terms of a composite of `l` followed by `r` depend on `l` only through the words of its
annuli, which are distributed over the circles of `r`, through the degrees of the items in front
of them, which enter one exponent common to all terms, and through its other items, which stand
unchanged behind.

* `ChainFactorization.CellList.glueRight`: the terms on the side of the second cell.
* `ChainFactorization.CellList.leftExponent`: the exponent of taking out the annuli of the first.
* `ChainFactorization.CellList.IsRightState`: what stays true on the side of the second cell.
* `ChainFactorization.CellList.glueTerms_eq`: the terms of a composite.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- A property of items that insertions keep holds for all items after an insertion. -/
theorem forall_insertAfter (d : ℤ) (x : ℕ) (B : List (ℕ × Option L))
    {P : CellItem L W CI OI OO → Prop} (hP : ∀ y f, P y → P (y.modifyWord f))
    {g : List (CellItem L W CI OI OO)} (h : ∀ y ∈ g, P y) :
    ∀ y ∈ (insertAfter d x B g).2, P y := by
  induction g with
  | nil => simp [insertAfter]
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨a, l, c, hw, ha⟩ := exists_split hy
      rw [insertAfter_cons_split d B g hw ha]
      exact List.forall_mem_cons.2 ⟨hP _ _ (h y List.mem_cons_self),
        fun z hz => h z (List.mem_cons_of_mem _ hz)⟩
    · rw [insertAfter_cons_of_notMem d B g hy]
      exact List.forall_mem_cons.2 ⟨h y List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- A property of items that insertions keep holds for all items after several insertions. -/
theorem forall_foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {P : CellItem L W CI OI OO → Prop} (hP : ∀ y f, P y → P (y.modifyWord f))
    {g : List (CellItem L W CI OI OO)} (h : ∀ y ∈ g, P y) :
    ∀ y ∈ (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
      (e, g)).2, P y := by
  induction blocks with
  | nil => exact h
  | cons b blocks ih =>
    rw [List.foldr_cons]
    exact forall_insertAfter d _ _ hP ih

/-- A family of insertions at stable slots adds the slots of its blocks. -/
theorem slots_foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)} (hb : ∀ b ∈ blocks, b.2 = [] ∨ IsStableSlot g b.1) :
    ((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
      (e, g)).2.flatMap fun y => y.word.map Prod.fst).Perm
        ((blocks.flatMap Prod.snd).map Prod.fst ++ g.flatMap fun y => y.word.map Prod.fst) := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    have hb' := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    rw [List.foldr_cons, List.flatMap_cons, List.map_append, List.append_assoc]
    rcases hb b List.mem_cons_self with h₀ | h₀
    · simpa [h₀, insertAfter_nil] using ih hb'
    · exact (slots_insertAfter d b.2 ((degree_foldr_insertAfter d blocks e hb').2 _ h₀)).trans
        ((ih hb').append_left _)

/-- An item is determined by one of its slots when no slot occurs twice. -/
theorem eq_of_mem_word {g : List (CellItem L W CI OI OO)}
    (hg : (g.flatMap fun x => x.word.map Prod.fst).Nodup) {y z : CellItem L W CI OI OO}
    (hy : y ∈ g) (hz : z ∈ g) {a : ℕ} (hay : a ∈ y.word.map Prod.fst)
    (haz : a ∈ z.word.map Prod.fst) : y = z := by
  induction g with
  | nil => cases hy
  | cons x g ih =>
    rw [List.flatMap_cons, List.nodup_append] at hg
    rcases List.mem_cons.1 hy with rfl | hy' <;> rcases List.mem_cons.1 hz with rfl | hz'
    · rfl
    · exact absurd rfl (hg.2.2 a hay a (List.mem_flatMap.2 ⟨z, hz', haz⟩))
    · exact absurd rfl (hg.2.2 a haz a (List.mem_flatMap.2 ⟨y, hy', hay⟩))
    · exact ih hg.2.1 hy' hz'

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- An item of the first cell of a pair, its open boundaries joined to the slots `s`. -/
def pairLeftItem (s : Fin β.numOpen → Option ℕ) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      PairItem α β γ
  | .openOut o b => (s o).elim (.openOut (.inr o) (2 * b)) fun a => .edge (2 * a + 1) (2 * b)
  | x => (x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr

theorem degree_pairLeftItem (d : ℤ) (s : Fin β.numOpen → Option ℕ)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    (pairLeftItem (γ := γ) s x).degree d = x.degree d := by
  cases x with
  | openOut o b =>
    cases h : s o <;>
      simp [pairLeftItem, h, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | _ => simp [pairLeftItem]

theorem annulusIndex_pairLeftItem (s : Fin β.numOpen → Option ℕ)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    (pairLeftItem (γ := γ) s x).annulusIndex = x.annulusIndex.map Sum.inr := by
  cases x with
  | openOut o b => cases h : s o <;> simp [pairLeftItem, h, CellItem.annulusIndex]
  | _ => rfl

theorem word_pairLeftItem (s : Fin β.numOpen → Option ℕ)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    (pairLeftItem (γ := γ) s x).word = x.word.map (Prod.map (2 * ·) id) := by
  cases x with
  | openOut o b => cases h : s o <;> simp [pairLeftItem, h, CellItem.word]
  | _ => rfl

theorem lowerItem_pairLeftItem (s : Fin β.numOpen → Option ℕ)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    lowerItem (pairLeftItem (γ := γ) s x) = glueLeftItem s x := by
  cases x with
  | openOut o b => cases h : s o <;> simp [pairLeftItem, glueLeftItem, h, lowerItem]
  | _ => rfl

/-- Joining the open boundaries acts on the two cells apart. -/
theorem joinOpen_pairList (l : CellList α β) (r : CellList β γ) :
    joinOpen (pairList l r) =
      joinOpen (pairList ([] : CellList α β) r) ++ l.map (pairLeftItem (inSlot r)) := by
  have key := lookup_openInIndex_pairList l r
  unfold joinOpen
  generalize (pairList l r).filterMap CellItem.openInIndex = k at key
  generalize (pairList ([] : CellList α β) r).filterMap CellItem.openInIndex = k'
  simp only [pairList, List.map_nil, List.append_nil, List.filterMap_append, List.filterMap_map]
  congr 1
  · refine List.filterMap_congr fun x _ => ?_
    cases x <;> rfl
  · rw [← List.filterMap_eq_map']
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | openOut o b =>
      simp only [Function.comp_apply, CellItem.mapSlots, CellItem.mapIndex, key, pairLeftItem]
      cases inSlot r o <;> rfl
    | _ => rfl

/-- The word of the annulus with index `c`. -/
def annulusWord (l : CellList α β) (c : Fin β.numClosed) : List (ℕ × Option L) :=
  ((l.find? fun x => x.annulusIndex == some c).map CellItem.word).getD []

/-- The word of the annulus with index `c`, as read in a pair. -/
def pairWord (l : CellList α β) (c : Fin β.numClosed) : List (ℕ × Option L) :=
  (annulusWord l c).map (Prod.map (2 * ·) id)

/-- A list split at its annulus with index `c`. -/
theorem exists_split_annulus {l : CellList α β} {c : Fin β.numClosed}
    (hn : (l.filterMap CellItem.annulusIndex).Nodup)
    (h : c ∈ l.filterMap CellItem.annulusIndex) :
    ∃ A w C, l = A ++ .annulus c w :: C ∧ annulusWord l c = w ∧
      (∀ y ∈ A ++ C, y.annulusIndex ≠ some c) ∧
      (l.takeWhile fun x => x.annulusIndex != some c) = A ∧
      (l.filter fun x => x.annulusIndex != some c) = A ++ C := by
  obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 h
  obtain ⟨A, C, rfl⟩ := List.append_of_mem hx
  cases x <;> simp [CellItem.annulusIndex] at hxc
  rename_i c' w
  subst hxc
  have hne : ∀ y ∈ A ++ C, y.annulusIndex ≠ some c' := fun y hy he => by
    simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
      List.nodup_append, List.nodup_cons] at hn
    rcases List.mem_append.1 hy with hy | hy
    · exact hn.2.2 c' (List.mem_filterMap.2 ⟨y, hy, he⟩) c' List.mem_cons_self rfl
    · exact hn.2.1.1 (List.mem_filterMap.2 ⟨y, hy, he⟩)
  refine ⟨A, w, C, rfl, ?_, hne, ?_, ?_⟩
  · rw [annulusWord, List.find?_append, List.find?_eq_none.2 fun y hy => by
      simpa using hne y (List.mem_append_left _ hy)]
    simp [CellItem.annulusIndex, CellItem.word]
  · rw [List.takeWhile_append_of_pos fun y hy => by simpa using hne y (List.mem_append_left _ hy)]
    simp [CellItem.annulusIndex]
  · rw [List.filter_append, List.filter_cons_of_neg (by simp [CellItem.annulusIndex]),
      ← List.filter_append, List.filter_eq_self.2 fun y hy => by simpa using hne y hy]

/-- Taking out the annulus of `c` keeps the words of the others. -/
theorem annulusWord_filter_ne (l : CellList α β) {c c' : Fin β.numClosed} (h : c' ≠ c) :
    annulusWord (l.filter fun x => x.annulusIndex != some c) c' = annulusWord l c' := by
  rw [annulusWord, annulusWord, List.find?_filter]
  congr 2
  refine List.find?_congr fun x _ => ?_
  cases hx : x.annulusIndex with
  | none => simp
  | some a =>
    by_cases ha : a = c' <;> simp [ha, h]

/-- The exponent of taking the annuli `cs` out of a cell, one after the other: the markers of each
pass the items in front of it. -/
def leftExponent (d : ℤ) : List (Fin β.numClosed) → CellList α β → ℤ
  | [], _ => 0
  | c :: cs, l => (((annulusWord l c).length - 1 : ℕ) : ℤ) *
      degree (l.takeWhile fun x => x.annulusIndex != some c : CellList α β) d +
        leftExponent d cs (l.filter fun x => x.annulusIndex != some c)

/-- Gluing the closed boundary `c` on the side of the second cell, the annulus having word
`V c`. -/
def rightStep (d : ℤ) (r : CellList β γ) (V : Fin β.numClosed → List (ℕ × Option L))
    (c : Fin β.numClosed) (t : ℤ × List (PairItem α β γ)) : List (ℤ × List (PairItem α β γ)) :=
  (insertAnnulus d (pairList ([] : CellList α β) r) c (V c) t.2).map fun u =>
    (t.1 + (((V c).length - 1 : ℕ) : ℤ) * (itemsDegree d t.2 + 1) + u.1, u.2)

/-- The terms on the side of the second cell after gluing the boundaries `cs`. -/
def glueRight (d : ℤ) (r : CellList β γ) (V : Fin β.numClosed → List (ℕ × Option L))
    (cs : List (Fin β.numClosed)) : List (ℤ × List (PairItem α β γ)) :=
  cs.foldl (fun ts c => ts.flatMap (rightStep d r V c))
    [(0, joinOpen (pairList ([] : CellList α β) r))]

/-- What is true on the side of the second cell while the boundaries `cs` are still to be glued:
no annulus of the first cell is there, the corners with room along the circles of `cs` are slots
of stable components and occur once, and edges and boundaries sit at slots of the second cell. -/
structure IsRightState (r : CellList β γ) (cs : List (Fin β.numClosed))
    (g : List (PairItem α β γ)) : Prop where
  annulusIndex_ne : ∀ y ∈ g, ∀ c, y.annulusIndex ≠ some (.inr c)
  stable : ∀ c ∈ cs, ∀ s,
    ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ x ∈ circleCorners (pairList ([] : CellList α β) r) s,
        ((pairList ([] : CellList α β) r).any fun y =>
          y.isStable && y.word.any fun z => z.1 = x) = true → IsStableSlot g x
  count_le : ∀ c ∈ cs, ∀ s,
    ((pairList ([] : CellList α β) r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ x ∈ circleCorners (pairList ([] : CellList α β) r) s,
        (g.flatMap fun y => y.word.map Prod.fst).count x ≤ 1
  ends_odd : ∀ y ∈ g, ∀ a ∈ y.ends, Odd a

variable {r : CellList β γ}

/-- The second cell alone is such a state. -/
theorem isRightState_joinOpen (hr : r.IsNodal) (cs : List (Fin β.numClosed)) :
    IsRightState r cs (joinOpen (pairList ([] : CellList α β) r)) := by
  set up : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      PairItem α β γ := fun x =>
    (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl with hup
  have hg : pairList ([] : CellList α β) r = r.map up := by simp [pairList, hup]
  have hmem : ∀ y, y ∈ joinOpen (r.map up) ↔
      y ∈ r.map up ∧ ∀ o a, y ≠ .openIn (.inr o) a := fun y => by
    simp only [joinOpen, List.mem_filterMap]
    constructor
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      cases x <;> simp [hup, CellItem.mapSlots, CellItem.mapIndex] at hzy <;> subst hzy <;>
        exact ⟨hz, by simp⟩
    · rintro ⟨hy, hne⟩
      refine ⟨y, hy, ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      cases x <;> first | rfl | exact absurd rfl (hne _ _)
  rw [hg]
  have hn : ((r.map up).flatMap fun x => x.word.map Prod.fst).Nodup := by
    have e : ((r.map up).flatMap fun x => x.word.map Prod.fst) =
        r.slots.map (2 * · + 1) := by
      rw [slots, List.map_map, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun x _ => by
        cases x <;> simp [hup, CellItem.word, CellItem.mapSlots, CellItem.mapIndex]
    rw [e]
    exact hr.nodup_slots.map fun a b h => by simpa using h
  refine ⟨fun y hy c => ?_, fun c _ s _ x _ hroom => ?_, fun c _ s _ x _ => ?_,
    fun y hy a ha => ?_⟩
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 ((hmem y).1 hy).1
    cases z <;> simp [hup, CellItem.mapSlots, CellItem.mapIndex, CellItem.annulusIndex]
  · rw [hg] at hroom
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hroom
    obtain ⟨y, hy, hys, p, hp, rfl⟩ := hroom
    have hpy : p.1 ∈ y.word.map Prod.fst := List.mem_map_of_mem hp
    refine ⟨⟨y, (hmem y).2 ⟨hy, fun o a e => ?_⟩, hpy⟩, fun z hz hpz => ?_⟩
    · rw [e] at hp
      simp [CellItem.word] at hp
    · rw [eq_of_mem_word hn ((hmem z).1 hz).1 hy hpz hpy]
      exact hys
  · refine List.nodup_iff_count_le_one.1 ?_ x
    rw [joinOpen, List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
    refine (List.flatMap_congr fun y hy => ?_).symm ▸ hn
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    cases z <;> simp [hup, CellItem.mapSlots, CellItem.mapIndex, CellItem.word]
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 ((hmem y).1 hy).1
    cases z <;> simp [hup, CellItem.mapSlots, CellItem.mapIndex, CellItem.ends] at ha <;>
      rcases ha with rfl | rfl <;> exact odd_two_mul_add_one _

/-- **A step keeps the state.** -/
theorem IsRightState.of_mem_insertAnnulus (hr : r.IsNodal) {d : ℤ} {c : Fin β.numClosed}
    {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)} (hst : IsRightState r (c :: cs) g)
    (hc : c ∉ cs) {w : List (ℕ × Option L)} (hw : ∀ z ∈ w, Even z.1)
    {u : ℤ × List (PairItem α β γ)}
    (hu : u ∈ insertAnnulus d (pairList ([] : CellList α β) r) c w g) :
    IsRightState r cs u.2 := by
  unfold insertAnnulus at hu
  split at hu
  case h_2 => cases hu
  rename_i s first rest hl
  obtain ⟨pieces, hp, rfl⟩ := List.mem_map.1 hu
  simp only
  obtain ⟨hfit, -⟩ := mem_distributions.1 hp
  set g₁ := pairList ([] : CellList α β) r
  have hblocks : ∀ b ∈ (circleCorners g₁ s).zip pieces, b.2 = [] ∨ IsStableSlot g b.1 := by
    rintro ⟨x, B⟩ hb
    by_cases hx : (g₁.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true
    · exact .inr (hst.stable c List.mem_cons_self s hl x (List.of_mem_zip hb).1 hx)
    · refine .inl (List.forall₂_zip hfit (a := g₁.any fun y => y.isStable &&
        y.word.any fun z => z.1 = x) ?_ (by simpa using hx))
      rw [List.zip_map_left]
      exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
  obtain ⟨-, hkeep⟩ := degree_foldr_insertAfter d _ 0 hblocks
  have hP := forall_foldr_insertAfter d ((circleCorners g₁ s).zip pieces) 0 (g := g)
    (P := fun y => (∀ c, y.annulusIndex ≠ some (.inr c)) ∧ ∀ a ∈ y.ends, Odd a)
    (fun y f h => by cases y <;> exact h) fun y hy => ⟨hst.annulusIndex_ne y hy, hst.ends_odd y hy⟩
  refine ⟨fun y hy => ?_, fun c' hc' s' hl' x hx hroom => ?_, fun c' hc' s' hl' x hx => ?_,
    fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := (hP z (List.mem_filter.1 hz).1).1
    cases z <;> exact this
  · have hne : c' ≠ c := fun e => hc (e ▸ hc')
    have hxs : x ∉ circleCorners g₁ s := fun h =>
      hne (eq_of_mem_circleCorners _ hr hl' hl hx h)
    obtain ⟨⟨z, hz, hxz⟩, hall⟩ :=
      hkeep x (hst.stable c' (List.mem_cons_of_mem _ hc') s' hl' x hx hroom)
    have hword : ∀ (y : PairItem α β γ) (f : ℕ × Option L → ℕ × Option L),
        (y.modifyWord (List.map f)).word = y.word.map f := fun y f => by
      cases y <;> simp [CellItem.word, CellItem.modifyWord]
    refine ⟨⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hz, ?_⟩), ?_⟩, fun y hy hxy => ?_⟩
    · cases z <;> first | rfl | simp [CellItem.word] at hxz
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hxz
      rw [hword]
      refine List.mem_map.2 ⟨_, List.mem_map_of_mem hp', ?_⟩
      rw [cornerLabels_lookup_eq_none fun h => ?_]
      obtain ⟨b, hb, hbz⟩ := List.mem_map.1 h
      exact hxs (hbz ▸ (List.of_mem_zip hb).1)
    · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
      rw [hword, List.map_map] at hxy
      obtain ⟨p, hp', hpx⟩ := List.mem_map.1 hxy
      have hodd : Odd x := by
        obtain ⟨a, rfl, -⟩ := exists_of_lookup_closedInIndex _ r hl'
        obtain ⟨b, rfl, -⟩ := exists_of_mem_circleCorners _ r hx
        exact odd_two_mul_add_one b
      have hpx' : p.1 = x := by
        simp only [Function.comp_apply] at hpx
        split at hpx
        · split at hpx
          · exact absurd (hpx ▸ hw first List.mem_cons_self) (Nat.not_even_iff_odd.2 hodd)
          · exact hpx
        · exact hpx
      have := hall z' (List.mem_filter.1 hz').1 (List.mem_map.2 ⟨p, hp', hpx'⟩)
      cases z' <;> simp [CellItem.isStable, CellItem.modifyWord] at this ⊢
      exact this
  · obtain ⟨a, rfl, -⟩ := exists_of_lookup_closedInIndex _ r hl'
    obtain ⟨b, rfl, -⟩ := exists_of_mem_circleCorners _ r hx
    have hodd : Odd (2 * b + 1) := odd_two_mul_add_one b
    refine le_trans ?_ (hst.count_le c' (List.mem_cons_of_mem _ hc') _ hl' _ hx)
    have hsnd : ((circleCorners g₁ s).zip pieces).flatMap Prod.snd = rest := by
      have hlen := length_of_mem_distributions hp
      rw [List.length_map] at hlen
      rw [List.flatMap_def, List.map_snd_zip hlen.le, (mem_distributions.1 hp).2]
    have hperm := slots_foldr_insertAfter d ((circleCorners g₁ s).zip pieces) 0 hblocks
    rw [hsnd] at hperm
    have h0 : (rest.map Prod.fst).count (2 * b + 1) = 0 := List.count_eq_zero.2 fun h => by
      obtain ⟨z, hz, hzb⟩ := List.mem_map.1 h
      exact Nat.not_even_iff_odd.2 (hzb ▸ hodd) (hw z (List.mem_cons_of_mem _ hz))
    refine le_trans ?_ (le_of_eq ((hperm.count_eq (2 * b + 1)).trans (by
      rw [List.count_append, h0, Nat.zero_add])))
    refine le_trans ?_ (List.Sublist.count_le _
      (List.Sublist.flatten ((List.filter_sublist (p := fun y : PairItem α β γ =>
        (y.closedInIndex.map Prod.fst) != some (Sum.inr c))).map fun y => y.word.map Prod.fst)))
    rw [List.flatMap_map, ← List.flatMap_def, List.count_flatMap, List.count_flatMap]
    refine List.sum_le_sum fun y _ => ?_
    have hword : ∀ (y : PairItem α β γ) (f : ℕ × Option L → ℕ × Option L),
        (y.modifyWord (List.map f)).word = y.word.map f := fun y f => by
      cases y <;> simp [CellItem.word, CellItem.modifyWord]
    simp only [Function.comp_apply, hword, List.map_map, List.count, List.countP_map]
    refine List.countP_mono_left fun p _ hp => ?_
    simp only [Function.comp_apply, beq_iff_eq] at hp ⊢
    split at hp
    · split at hp
      · exact absurd (hp ▸ hw first List.mem_cons_self) (Nat.not_even_iff_odd.2 hodd)
      · exact hp
    · exact hp
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := (hP z (List.mem_filter.1 hz).1).2
    cases z <;> exact this

/-- The words of the annuli of a first cell have even slots. -/
theorem even_of_mem_pairWord {l : CellList α β} {c : Fin β.numClosed} {z : ℕ × Option L}
    (hz : z ∈ pairWord l c) : Even z.1 := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
  exact even_two_mul _

/-- A step of the side of the second cell keeps the state. -/
theorem IsRightState.of_mem_flatMap (hr : r.IsNodal) {d : ℤ}
    {V : Fin β.numClosed → List (ℕ × Option L)} (hV : ∀ c, ∀ z ∈ V c, Even z.1)
    {c : Fin β.numClosed} {cs : List (Fin β.numClosed)} (hc : c ∉ cs)
    {ts : List (ℤ × List (PairItem α β γ))} (hts : ∀ t ∈ ts, IsRightState r (c :: cs) t.2) :
    ∀ t ∈ ts.flatMap (rightStep d r V c), IsRightState r cs t.2 := by
  intro t ht
  obtain ⟨t₀, ht₀, hu⟩ := List.mem_flatMap.1 ht
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
  exact (hts t₀ ht₀).of_mem_insertAnnulus hr hc (hV c) (u := u') hu'

/-- Every term on the side of the second cell is a state with nothing left to glue. -/
theorem isRightState_of_mem_glueRight (hr : r.IsNodal) {d : ℤ}
    {V : Fin β.numClosed → List (ℕ × Option L)} (hV : ∀ c, ∀ z ∈ V c, Even z.1)
    {cs : List (Fin β.numClosed)} (hcs : cs.Nodup) {t : ℤ × List (PairItem α β γ)}
    (ht : t ∈ glueRight d r V cs) : IsRightState r [] t.2 := by
  have key : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))),
      cs.Nodup → (∀ t ∈ ts, IsRightState r cs t.2) →
        ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts, IsRightState r [] t.2 := by
    intro cs
    induction cs with
    | nil => exact fun ts _ h => h
    | cons c cs ih =>
      intro ts hn hts
      rw [List.nodup_cons] at hn
      exact ih _ hn.2 (IsRightState.of_mem_flatMap hr hV hn.1 hts)
  exact key cs _ hcs (fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    exact isRightState_joinOpen hr cs) t ht

/-- Joining the open boundaries of the second cell alone drops its incoming open boundaries. -/
theorem joinOpen_pairList_nil_eq_map (r : CellList β γ) :
    joinOpen (pairList ([] : CellList α β) r) =
      (r.filter fun x => x.openInIndex.isNone).map
        fun x => (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl := by
  unfold joinOpen
  generalize (pairList ([] : CellList α β) r).filterMap CellItem.openInIndex = k
  simp only [pairList, List.map_nil, List.append_nil, List.filterMap_map,
    ← List.filterMap_eq_filter, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  cases x <;> rfl

/-- The items of a first cell that are left after gluing the boundaries `cs`. -/
def leftRest (cs : List (Fin β.numClosed)) (l : CellList α β) : CellList α β :=
  cs.foldl (fun l c => l.filter fun x => x.annulusIndex != some c) l

/-- A property of items that changes of their words keep, if true of the second cell alone, is true
of every term on its side. -/
theorem forall_mem_glueRight (d : ℤ) {r : CellList β γ}
    {V : Fin β.numClosed → List (ℕ × Option L)} {P : PairItem α β γ → Prop}
    (hP : ∀ y f, P y → P (y.modifyWord f))
    (h₀ : ∀ y ∈ joinOpen (pairList ([] : CellList α β) r), P y) {cs : List (Fin β.numClosed)}
    {t : ℤ × List (PairItem α β γ)} (ht : t ∈ glueRight d r V cs) : ∀ y ∈ t.2, P y := by
  have key : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))),
      (∀ t ∈ ts, ∀ y ∈ t.2, P y) →
        ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts, ∀ y ∈ t.2, P y := by
    intro cs
    induction cs with
    | nil => exact fun ts h => h
    | cons c cs ih =>
      intro ts hts
      refine ih _ fun u hu => ?_
      obtain ⟨t₀, ht₀, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      unfold insertAnnulus at hu'
      split at hu'
      case h_2 => cases hu'
      obtain ⟨pieces, -, rfl⟩ := List.mem_map.1 hu'
      simp only
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hP _ _ (forall_foldr_insertAfter d _ 0 hP (hts t₀ ht₀) z (List.mem_filter.1 hz).1)
  exact key cs _ (fun t ht => by obtain rfl := List.mem_singleton.1 ht; exact h₀) t ht

/-- The items that are left lower to those of the composite. -/
theorem lowerItem_leftRest (cs : List (Fin β.numClosed)) (l : CellList α β)
    (s : Fin β.numOpen → Option ℕ) :
    ((leftRest cs l).map (pairLeftItem (γ := γ) s)).filterMap lowerItem =
      l.filterMap (glueLeftItem s) := by
  induction cs generalizing l with
  | nil =>
    rw [leftRest, List.foldl_nil, List.filterMap_map]
    exact List.filterMap_congr fun x _ => lowerItem_pairLeftItem s x
  | cons c cs ih =>
    rw [leftRest, List.foldl_cons, ← leftRest, ih, List.filterMap_filter]
    refine List.filterMap_congr fun x _ => ?_
    cases x <;> simp [CellItem.annulusIndex, glueLeftItem]

/-- Gluing closed boundaries, the two sides apart. -/
theorem foldl_glueClosed_pair (d : ℤ) (hr : r.IsNodal) (l₀ : CellList α β)
    {V : Fin β.numClosed → List (ℕ × Option L)} (hV : ∀ c, ∀ z ∈ V c, Even z.1) :
    ∀ (cs : List (Fin β.numClosed)) (l : CellList α β) (ts : List (ℤ × List (PairItem α β γ)))
      (e : ℤ), cs.Nodup → (l.filterMap CellItem.annulusIndex).Nodup →
      (∀ c ∈ cs, c ∈ l.filterMap CellItem.annulusIndex ∧ pairWord l c = V c) →
      (∀ t ∈ ts, IsRightState r cs t.2) →
      cs.foldl (fun ts c => ts.flatMap (glueClosed d (pairList l₀ r) c))
          (ts.map fun t => (t.1 + e, t.2 ++ l.map (pairLeftItem (inSlot r)))) =
        (cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts).map fun t =>
          (t.1 + (e + leftExponent d cs l),
            t.2 ++ (leftRest cs l).map (pairLeftItem (inSlot r))) := by
  intro cs
  induction cs with
  | nil => simp [leftExponent, leftRest]
  | cons c cs ih =>
    intro l ts e hn hl hcs hts
    rw [List.nodup_cons] at hn
    obtain ⟨A, w, C, rfl, hw, hne, htake, hfilter⟩ :=
      exists_split_annulus hl (hcs c List.mem_cons_self).1
    have hVc : V c = w.map (Prod.map (2 * ·) id) := by
      rw [← (hcs c List.mem_cons_self).2, pairWord, hw]
    have hstep : ∀ t ∈ ts, glueClosed d (pairList l₀ r) c
        (t.1 + e, t.2 ++ (A ++ .annulus c w :: C).map (pairLeftItem (inSlot r))) =
        (rightStep d r V c t).map fun u =>
          (u.1 + (e + ((w.length - 1 : ℕ) : ℤ) * degree (A : CellList α β) d),
            u.2 ++ (A ++ C).map (pairLeftItem (inSlot r))) := fun t ht => by
      have haway : ∀ y ∈ A ++ C, IsAway (pairList ([] : CellList α β) r) c
          (pairLeftItem (inSlot r) y) := fun y hy => by
        refine ⟨?_, ?_, fun s hs z hz hzs => ?_⟩
        · rw [annulusIndex_pairLeftItem]
          cases h : y.annulusIndex with
          | none => simp
          | some a =>
            have := hne y hy
            rw [h] at this
            simpa using this
        · cases y with
          | openOut o b =>
            cases h : inSlot r o <;> simp [pairLeftItem, h, CellItem.closedInIndex]
          | _ => simp [pairLeftItem, CellItem.mapSlots, CellItem.mapIndex, CellItem.closedInIndex]
        · obtain ⟨a, rfl, -⟩ := exists_of_lookup_closedInIndex _ r hs
          obtain ⟨b, hb, -⟩ := exists_of_mem_circleCorners _ r hzs
          rw [word_pairLeftItem] at hz
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
          simp at hb
          omega
      have hhost : HostsCorners (pairList ([] : CellList α β) r) t.2 c :=
        fun s hs x hx hroom => ((hts t ht).stable c List.mem_cons_self s hs x hx hroom).1
      have hA : itemsDegree d (A.map (pairLeftItem (γ := γ) (inSlot r))) =
          degree (A : CellList α β) d := by
        simp [itemsDegree, degree, Function.comp_def, degree_pairLeftItem]
      rw [glueClosed_pairList l₀ d hr, List.map_append, List.map_cons,
        show pairLeftItem (γ := γ) (inSlot r) (.annulus c w) =
          .annulus (.inr c) (w.map (Prod.map (2 * ·) id)) from rfl,
        glueClosed_split d (fun y hy => (hts t ht).annulusIndex_ne y hy c) hhost
          (List.forall_mem_map.2 fun y hy => haway y (List.mem_append_left _ hy))
          (List.forall_mem_map.2 fun y hy => haway y (List.mem_append_right _ hy)),
        rightStep, List.map_map, hVc, hA, List.length_map]
      refine List.map_congr_left fun u _ => Prod.ext ?_ ?_
      · simp only [Function.comp_apply]
        ring
      · simp only [Function.comp_apply, List.map_append]
    have hsub : ((A ++ C).filterMap CellItem.annulusIndex).Sublist
        ((A ++ .annulus c w :: C : CellList α β).filterMap CellItem.annulusIndex) :=
      ((List.Sublist.refl A).append (List.sublist_cons_self _ C)).filterMap _
    have hrest : ∀ c' ∈ cs, c' ∈ (A ++ C).filterMap CellItem.annulusIndex ∧
        pairWord (A ++ C) c' = V c' := fun c' hc' => by
      have hcc : c' ≠ c := fun h => hn.1 (h ▸ hc')
      obtain ⟨h₁, h₂⟩ := hcs c' (List.mem_cons_of_mem _ hc')
      refine ⟨?_, by rw [← h₂, pairWord, pairWord, ← hfilter, annulusWord_filter_ne _ hcc]⟩
      simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
        List.mem_append, List.mem_cons] at h₁ ⊢
      exact h₁.imp id fun h => h.resolve_left hcc
    rw [List.foldl_cons, List.foldl_cons, List.flatMap_map,
      List.flatMap_congr hstep, ← List.map_flatMap,
      ih (A ++ C) _ _ hn.2 (hsub.nodup hl) hrest (IsRightState.of_mem_flatMap hr hV hn.1 hts)]
    refine List.map_congr_left fun t _ => ?_
    rw [leftExponent, htake, hfilter, hw, leftRest, leftRest, List.foldl_cons, hfilter, add_assoc e]

/-- **The terms of a composite**: those on the side of the second cell, followed by the other
items of the first, with the exponent of taking out its annuli. -/
theorem glueTerms_eq (d : ℤ) {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal) :
    glueTerms d l r = (glueRight d r (pairWord l) (List.finRange β.numClosed)).map fun t =>
      (t.1 + leftExponent d (List.finRange β.numClosed) l,
        t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r))) := by
  have key := foldl_glueClosed_pair d hr l (V := pairWord l) (fun c z hz => even_of_mem_pairWord hz)
    (List.finRange β.numClosed) l [(0, joinOpen (pairList ([] : CellList α β) r))] 0
    (List.nodup_finRange _) (hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _))
    (fun c _ => ⟨hl.annulus_perm.mem_iff.2 (List.mem_finRange c), rfl⟩)
    (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      exact isRightState_joinOpen hr _)
  simp only [List.map_cons, List.map_nil, add_zero, zero_add, ← joinOpen_pairList] at key
  rw [glueTerms, key, glueRight, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, List.filterMap_append, lowerItem_leftRest]

end CellList

end ChainFactorization
