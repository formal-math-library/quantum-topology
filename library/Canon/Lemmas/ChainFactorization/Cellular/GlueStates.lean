/-
Gluing the closed boundaries of a pair inside a larger list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleFold
import Canon.Lemmas.ChainFactorization.Cellular.CircleSign
import Canon.Lemmas.ChainFactorization.Cellular.EmbedItem

/-!
# Closed gluing inside a larger list

Let a list that is gluing the closed boundaries of a pair of cells be, apart from thin annuli
already glued and from items in front and behind, a larger list with the same circles still to be
glued.  Then one step of `glueClosed` matches gluing the circle there, list by list, and its
exponent is the change of the parity of the markers of the larger list, plus one.

* `ChainFactorization.PairEmbedding`: how items of a pair sit in the larger list.
* `ChainFactorization.PairEmbedding.IsMatch`: the relation between the two lists.
* `ChainFactorization.PairEmbedding.IsMatch.foldl`: gluing all circles of the pair.
-/

universe u

namespace ChainFactorization

open CellItem CellList

/-- Related lists have related concatenations of related images. -/
theorem forall₂_flatMap {A B C D : Type*} {R : A → B → Prop} {S : C → D → Prop} {f : A → List C}
    {g : B → List D} {l : List A} {l' : List B} (h : List.Forall₂ R l l')
    (hfg : ∀ a b, R a b → List.Forall₂ S (f a) (g b)) :
    List.Forall₂ S (l.flatMap f) (l'.flatMap g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (hfg _ _ hab) ih

/-- A list splits in one way at an entry that stands at one place. -/
theorem append_cons_inj_of_notMem {A : Type*} {l₁ l₂ r₁ r₂ : List A} {a : A}
    (e : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) (h₁ : a ∉ l₁) (h₂ : a ∉ r₁) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using e
    | cons b l₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact absurd (by rw [e.2]; simp) h₂
  | cons b l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      exact absurd (by simp [e.1]) h₁
    | cons c l₂ =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨h, h'⟩ := ih e.2 fun hm => h₁ (List.mem_cons_of_mem _ hm)
      exact ⟨by rw [e.1, h], h'⟩

variable {L : Type u} {W CI OI OO : Type}

namespace HasCircle

variable [DecidableEq W] [DecidableEq CI] {t : W × CI} {G : List (CellItem L W CI OI OO)}
  (h : HasCircle t G)
include h

/-- The list splits at the annulus of the circle, which occurs once. -/
theorem exists_split : ∃ pre post, G = pre ++ .annulus t.1 (wordAt G t.1) :: post ∧
    ∀ y ∈ pre ++ post, y.annulusIndex ≠ some t.1 := by
  obtain ⟨pre, post, hG⟩ := List.append_of_mem h.annulus_mem
  refine ⟨pre, post, hG, fun y hy hya => ?_⟩
  have hyG : y ∈ G := by
    rw [hG]
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto
  rcases h.cases_mem hyG with rfl | rfl | hy'
  · have hn := h.wellFormed.nodup_slots
    obtain ⟨a, w, hw⟩ := h.exists_word
    rw [itemSlots, hG, ((List.perm_middle.flatMap_right CellItem.word).map Prod.fst).nodup_iff,
      List.flatMap_cons, List.map_append, List.nodup_append] at hn
    have ha : a.1 ∈ (CellItem.annulus t.1 (wordAt G t.1) : CellItem L W CI OI OO).word.map
        Prod.fst := by
      simp [CellItem.word, hw]
    exact hn.2.2 a.1 ha a.1 (by
      obtain ⟨z, hz, hza⟩ := List.mem_map.1 ha
      exact List.mem_map.2 ⟨z, List.mem_flatMap.2 ⟨_, hy, hz⟩, hza⟩) rfl
  · simp [CellItem.annulusIndex] at hya
  · simp [offCircle, hya] at hy'

variable {first : ℕ × Option L} {rest : List (ℕ × Option L)}
  (hw : wordAt G t.1 = first :: rest) (hoff : CornersOff t t G)
  {P : List (ℕ × List (ℕ × Option L))}
  (hP : P ∈ fillings (hasRoom G) (cornersOf G (slotAt G t.2)) rest)
include hw hoff hP

/-- A glued circle stays as a thin annulus. -/
theorem hasCircle_glued_self :
    HasCircle t (G.map (glueItem t.1 (slotAt G t.2) first P)) ∧
      wordAt (G.map (glueItem t.1 (slotAt G t.2) first P)) t.1 = [(slotAt G t.2, none)] ∧
      slotAt (G.map (glueItem t.1 (slotAt G t.2) first P)) t.2 = slotAt G t.2 := by
  have hp : (G.map (glueItem t.1 (slotAt G t.2) first P)).Perm
      (.annulus t.1 [(slotAt G t.2, none)] :: .closedIn t.2 (slotAt G t.2) ::
        (G.map (glueItem t.1 (slotAt G t.2) first P)).filter (offCircle t)) := by
    refine (h.perm_wordAt.map _).trans (List.Perm.of_eq ?_)
    rw [List.filter_map, List.map_cons, List.map_cons,
      show offCircle t ∘ glueItem t.1 (slotAt G t.2) first P =
        (offCircle t : CellItem L W CI OI OO → Bool) from funext fun x => by
        by_cases hx : x.annulusIndex = some t.1 <;>
          cases x <;> simp_all [glueItem, offCircle, CellItem.annulusIndex, CellItem.closedInIndex,
            CellItem.modifyWord]]
    simp [glueItem, CellItem.annulusIndex, CellItem.modifyWord]
  have hc : HasCircle t (G.map (glueItem t.1 (slotAt G t.2) first P)) :=
    ⟨h.isWellFormed_glued hw hoff hP, _, _, hp⟩
  refine ⟨hc, ?_, ?_⟩
  · have h1 := hc.annulus_mem
    rw [hp.mem_iff] at h1
    simpa [List.mem_filter, offCircle, CellItem.annulusIndex] using h1
  · have h1 := hc.closedIn_mem
    rw [hp.mem_iff] at h1
    simpa [List.mem_filter, offCircle, CellItem.closedInIndex] using h1

end HasCircle

/-- How the items of a pair of cells sit in a larger list. -/
structure PairEmbedding (α β γ : OpenClosedBoundary L) (W CI OI OO : Type) where
  /-- The new name of a slot. -/
  slot : ℕ → ℕ
  /-- The new index of an annulus. -/
  annulus : Fin γ.numClosed ⊕ Fin β.numClosed → W
  /-- The new index of a closed incoming boundary. -/
  closed : Fin α.numClosed ⊕ Fin β.numClosed → CI
  /-- The new index of an open incoming boundary, if it is kept. -/
  openIn : Fin α.numOpen ⊕ Fin β.numOpen → Option OI
  /-- The new index of an open outgoing boundary, or the other end of its edge. -/
  openOut : Fin γ.numOpen ⊕ Fin β.numOpen → Option (OO ⊕ ℕ)
  slot_injective : Function.Injective slot
  annulus_injective : Function.Injective annulus
  closed_injective : Function.Injective closed

namespace PairEmbedding

variable {α β γ : OpenClosedBoundary L} (E : PairEmbedding α β γ W CI OI OO)

/-- An item of the pair in the larger list. -/
def item (x : PairItem α β γ) : Option (CellItem L W CI OI OO) :=
  x.embed E.slot E.annulus E.closed E.openIn E.openOut

/-- A glued closed boundary as a circle of the larger list. -/
def tag (c : Fin β.numClosed) : W × CI := (E.annulus (.inr c), E.closed (.inr c))

variable [DecidableEq W] [DecidableEq CI]

/-- Whether an item of the pair is neither the annulus nor the boundary of `c`. -/
def offPair (c : Fin β.numClosed) (x : PairItem α β γ) : Bool :=
  decide (x.annulusIndex ≠ some (.inr c)) && decide (x.closedInIndex.map Prod.fst ≠ some (.inr c))

/-- Being off a circle is kept by embedding. -/
theorem offCircle_item {c : Fin β.numClosed} {x : PairItem α β γ} {y : CellItem L W CI OI OO}
    (h : E.item x = some y) : offCircle (E.tag c) y = offPair c x := by
  have h1 := annulusIndex_embed (φ := E.slot) (fW := E.annulus) (fCI := E.closed)
    (fIn := E.openIn) (fOut := E.openOut) x
  have h2 := closedInIndex_embed (φ := E.slot) (fW := E.annulus) (fCI := E.closed)
    (fIn := E.openIn) (fOut := E.openOut) x
  rw [show x.embed E.slot E.annulus E.closed E.openIn E.openOut = some y from h,
    Option.bind_some] at h1 h2
  have e1 : x.annulusIndex.map E.annulus = some (E.annulus (.inr c)) ↔
      x.annulusIndex = some (.inr c) := by
    cases x.annulusIndex <;> simp [E.annulus_injective.eq_iff]
  have e2 : (x.closedInIndex.map Prod.fst).map E.closed = some (E.closed (.inr c)) ↔
      x.closedInIndex.map Prod.fst = some (.inr c) := by
    cases x.closedInIndex <;> simp [E.closed_injective.eq_iff]
  simp only [offCircle, offPair, tag, h1, h2, ne_eq, Option.map_map] at e2 ⊢
  rw [decide_eq_decide.2 (not_congr e1)]
  refine congrArg _ (decide_eq_decide.2 (not_congr ?_))
  rw [← e2]
  rfl

omit [DecidableEq W] [DecidableEq CI] in
/-- The degree of embedded items. -/
theorem itemsDegree_item (d : ℤ) {g : List (PairItem α β γ)}
    (hg : ∀ y ∈ g, ∀ o b, y = .openOut o b → (E.openOut o).isSome) :
    itemsDegree d (g.filterMap E.item) = itemsDegree d g := by
  induction g with
  | nil => rfl
  | cons y g ih =>
    have hd := degree_embed (φ := E.slot) (fW := E.annulus) (fCI := E.closed) (fIn := E.openIn)
      (fOut := E.openOut) d (hg y List.mem_cons_self)
    have ih := ih fun z hz => hg z (List.mem_cons_of_mem _ hz)
    cases h : E.item y with
    | none =>
      rw [show y.embed E.slot E.annulus E.closed E.openIn E.openOut = none from h] at hd
      simp only [itemsDegree, List.filterMap_cons_none h, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, ← hd]
      simp
    | some z =>
      rw [show y.embed E.slot E.annulus E.closed E.openIn E.openOut = some z from h] at hd
      simp only [itemsDegree, List.filterMap_cons_some h, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      exact congrArg (· + _) hd

/-- Gluing a circle commutes with embedding. -/
theorem filterMap_item_glue (c : Fin β.numClosed) (s : ℕ) (f₀ : ℕ × Option L)
    (blocks : List (ℕ × List (ℕ × Option L))) (g : List (PairItem α β γ)) :
    ((g.filterMap E.item).filter (offCircle (E.tag c))).map
        (glueItem (E.tag c).1 (E.slot s) (Prod.map E.slot id f₀) (renameBlocks E.slot blocks)) =
      ((g.filter (offPair c)).map
        (CellItem.modifyWord fun w => w.flatMap (expandSlot s f₀ blocks))).filterMap E.item := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    cases h : E.item x with
    | none =>
      rw [List.filterMap_cons_none h, ih, List.filter_cons]
      split
      · rw [List.map_cons, List.filterMap_cons_none]
        rw [item, embed_modifyWord (f := fun w => w.flatMap (expandSlot (E.slot s)
          (Prod.map E.slot id f₀) (renameBlocks E.slot blocks))) x
          (flatMap_expandSlot_rename E.slot_injective _ _ _ _)]
        simp [item] at h
        simp [h]
      · rfl
    | some y =>
      rw [List.filterMap_cons_some h, List.filter_cons, List.filter_cons, E.offCircle_item h]
      cases hp : offPair c x
      · simpa using ih
      · have hy : y.annulusIndex ≠ some (E.tag c).1 := fun e => by
          have := E.offCircle_item (c := c) h
          simp [hp, offCircle, e] at this
        simp only [if_true, List.map_cons]
        rw [List.filterMap_cons_some (b := y.modifyWord fun w => w.flatMap (expandSlot (E.slot s)
          (Prod.map E.slot id f₀) (renameBlocks E.slot blocks))), ih, glueItem, if_neg hy]
        rw [item, embed_modifyWord (f := fun w => w.flatMap (expandSlot (E.slot s)
          (Prod.map E.slot id f₀) (renameBlocks E.slot blocks))) x
          (flatMap_expandSlot_rename E.slot_injective _ _ _ _)]
        simp [show x.embed E.slot E.annulus E.closed E.openIn E.openOut = some y from h]

/-- A thin annulus of a glued circle, or its boundary. -/
def IsThin (D : List (W × CI)) (G : List (CellItem L W CI OI OO))
    (y : CellItem L W CI OI OO) : Prop :=
  ∃ t ∈ D, HasCircle t G ∧ wordAt G t.1 = [(slotAt G t.2, none)] ∧
    (y = .annulus t.1 [(slotAt G t.2, none)] ∨ y = .closedIn t.2 (slotAt G t.2))

/-- The state `g` of gluing the pair `g₀`, with the boundaries `cs` to come, sits in `G` between
`front` and `back`, thin annuli of the circles `D` left out. -/
structure IsMatch (g₀ : List (PairItem α β γ)) (cs : List (Fin β.numClosed)) (D : List (W × CI))
    (front back : List (CellItem L W CI OI OO)) (g : List (PairItem α β γ))
    (G : List (CellItem L W CI OI OO)) : Prop where
  stack : IsStack (cs.map E.tag) [] G
  keep : ∃ p : CellItem L W CI OI OO → Bool, (∀ y f, p (y.modifyWord f) = p y) ∧
    G.filter p = front ++ g.filterMap E.item ++ back ∧ ∀ y ∈ G, p y = false → IsThin D G y
  outside : ∀ y ∈ front ++ back, ∀ c ∈ cs, offCircle (E.tag c) y = true ∧
    ∀ z ∈ y.word, z.1 ∉ cornersOf G (slotAt G (E.tag c).2)
  kept : ∀ y ∈ g, ∀ o b, y = CellItem.openOut o b → (E.openOut o).isSome
  data : ∀ c ∈ cs, ∃ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s ∧
    slotAt G (E.tag c).2 = E.slot s ∧
    cornersOf G (E.slot s) = (circleCorners g₀ s).map E.slot ∧
    ∀ x ∈ circleCorners g₀ s, hasRoom G (E.slot x) =
      g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x
  distinct : ∀ t ∈ D, ∀ c ∈ cs, t.1 ≠ (E.tag c).1 ∧ t.2 ≠ (E.tag c).2

namespace IsMatch

variable {E} {g₀ g : List (PairItem α β γ)} {cs : List (Fin β.numClosed)} {D : List (W × CI)}
  {front back G : List (CellItem L W CI OI OO)}

/-- **One closed gluing is the gluing of one circle.** -/
theorem glueClosed {c : Fin β.numClosed} (h : E.IsMatch g₀ (c :: cs) D front back g G) (d e : ℤ) :
    List.Forall₂ (fun t G' => E.IsMatch g₀ cs (E.tag c :: D) front back t.2 G' ∧
        t.2.filterMap CellItem.openInIndex = g.filterMap CellItem.openInIndex ∧
        (t.1 : ZMod 2) = e + (markerParity (itemLetters d G) +
          markerParity (itemLetters d G') + 1))
      (CellList.glueClosed d g₀ c (e, g)) (glueCircle (E.tag c) G) := by
  have htmem : E.tag c ∈ (c :: cs).map E.tag ++ [] := by simp
  have ht : HasCircle (E.tag c) G := h.stack.circle _ htmem
  have htt : CornersOff (E.tag c) (E.tag c) G :=
    h.stack.off_inner _ (by simp) _ (by simp)
  obtain ⟨pre, post, hG, hpp⟩ := ht.exists_split
  obtain ⟨p, hp, hkeep, hthin⟩ := h.keep
  obtain ⟨s, hlook, hslot, hcorners, hroom⟩ := h.data c List.mem_cons_self
  -- thin items avoid every circle still to be glued
  have hthin' : ∀ y ∈ G, p y = false → ∀ u ∈ c :: cs, offCircle (E.tag u) y = true ∧
      (∀ z ∈ y.word, z.1 ∉ cornersOf G (slotAt G (E.tag u).2)) ∧ ∀ k, y.degree k = 0 := by
    intro y hy hpy u hu
    obtain ⟨t', ht', hc', hw', hy'⟩ := hthin y hy hpy
    obtain ⟨hne₁, hne₂⟩ := h.distinct t' ht' u hu
    have hu' : HasCircle (E.tag u) G :=
      h.stack.circle _ (List.mem_append_left _ (List.mem_map_of_mem hu))
    rcases hy' with rfl | rfl
    · refine ⟨by simp [offCircle, CellItem.annulusIndex, CellItem.closedInIndex, hne₁],
        fun z hz => ?_, fun k => ?_⟩
      · simp only [CellItem.word, List.mem_singleton] at hz
        subst hz
        exact hc'.corners_disjoint hu' hne₂ hc'.circle.self_mem
      · simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    · exact ⟨by simp [offCircle, CellItem.annulusIndex, CellItem.closedInIndex, hne₂],
        fun z hz => by simp [CellItem.word] at hz,
        fun k => by simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]⟩
  have hpA : p (.annulus (E.tag c).1 (wordAt G (E.tag c).1)) = true := by
    by_contra hc
    simpa [offCircle, CellItem.annulusIndex] using
      (hthin' _ ht.annulus_mem (by simpa using hc) c List.mem_cons_self).1
  have hA : ∀ y ∈ front ++ back, y ≠ .annulus (E.tag c).1 (wordAt G (E.tag c).1) := by
    rintro y hy rfl
    simpa [offCircle, CellItem.annulusIndex] using (h.outside _ hy c List.mem_cons_self).1
  -- the annulus in the state
  obtain ⟨g₁, x, g₂, hg, hxA⟩ : ∃ g₁ x g₂, g = g₁ ++ x :: g₂ ∧
      E.item x = some (.annulus (E.tag c).1 (wordAt G (E.tag c).1)) := by
    have hm : CellItem.annulus (E.tag c).1 (wordAt G (E.tag c).1) ∈ G.filter p :=
      List.mem_filter.2 ⟨ht.annulus_mem, hpA⟩
    rw [hkeep, List.mem_append, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact absurd rfl (hA _ (List.mem_append_left _ hm))
    · obtain ⟨x, hx, hxA⟩ := List.mem_filterMap.1 hm
      obtain ⟨g₁, g₂, hg⟩ := List.append_of_mem hx
      exact ⟨g₁, x, g₂, hg, hxA⟩
    · exact absurd rfl (hA _ (List.mem_append_right _ hm))
  obtain ⟨hpre, hpost⟩ : pre.filter p = front ++ g₁.filterMap E.item ∧
      post.filter p = g₂.filterMap E.item ++ back := by
    refine append_cons_inj_of_notMem ?_ ?_ ?_
      (a := .annulus (E.tag c).1 (wordAt G (E.tag c).1))
    · have e' : G.filter p = pre.filter p ++
          CellItem.annulus (E.tag c).1 (wordAt G (E.tag c).1) :: post.filter p :=
        (congrArg (List.filter p) hG).trans (by rw [List.filter_append,
          List.filter_cons_of_pos hpA])
      rw [hkeep, hg, List.filterMap_append, List.filterMap_cons_some hxA] at e'
      simpa using e'.symm
    · exact fun hm => hpp _ (List.mem_append_left _ (List.mem_filter.1 hm).1) rfl
    · exact fun hm => hpp _ (List.mem_append_right _ (List.mem_filter.1 hm).1) rfl
  obtain ⟨w₀, hxw, hW⟩ : ∃ w₀, x = CellItem.annulus (.inr c) w₀ ∧
      wordAt G (E.tag c).1 = w₀.map (Prod.map E.slot id) := by
    have h1 := annulusIndex_embed (φ := E.slot) (fW := E.annulus) (fCI := E.closed)
      (fIn := E.openIn) (fOut := E.openOut) x
    rw [show x.embed E.slot E.annulus E.closed E.openIn E.openOut = _ from hxA,
      Option.bind_some] at h1
    cases x <;> simp [CellItem.annulusIndex, tag, E.annulus_injective.eq_iff] at h1
    subst h1
    simp [item, CellItem.embed, tag] at hxA
    exact ⟨_, rfl, hxA.symm⟩
  subst hxw
  obtain ⟨f₀, r₀, rfl⟩ : ∃ f₀ r₀, w₀ = f₀ :: r₀ := by
    obtain ⟨a, w, hw⟩ := ht.exists_word
    cases w₀ with
    | nil => simp [hW] at hw
    | cons f₀ r₀ => exact ⟨f₀, r₀, rfl⟩
  rw [List.map_cons] at hW
  have hg12 : ∀ y ∈ g₁ ++ g₂, y.annulusIndex ≠ some (.inr c) := by
    intro y hy e'
    obtain ⟨z, hz, hzw⟩ : ∃ z, E.item y = some z ∧ z.annulusIndex = some (E.tag c).1 := by
      cases y <;> simp [CellItem.annulusIndex] at e'
      subst e'
      exact ⟨_, rfl, rfl⟩
    have hm : z ∈ pre.filter p ++ post.filter p := by
      rw [hpre, hpost]
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨y, hy, hz⟩))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨y, hy, hz⟩))
    refine hpp z ?_ hzw
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_append_left _ (List.mem_filter.1 hm).1
    · exact List.mem_append_right _ (List.mem_filter.1 hm).1
  have hkeys : ∀ x ∈ circleCorners g₀ s, E.slot x ∈ cornersOf G (slotAt G (E.tag c).2) :=
    fun x hx => by rw [hslot, hcorners]; exact List.mem_map_of_mem hx
  have hCn : (circleCorners g₀ s).Nodup :=
    List.Nodup.of_map E.slot (hcorners ▸ hslot ▸ ht.circle.nodup)
  have hdis : ∀ x ∈ circleCorners g₀ s, x ∉ r₀.map Prod.fst := fun x hx hm => by
    refine htt _ (hkeys x hx) ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
    rw [hW]
    exact List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hz), rfl⟩
  have hn : (itemSlots (g₁ ++ g₂)).Nodup := by
    refine List.Nodup.of_map E.slot ?_
    rw [← itemSlots_embed (φ := E.slot) (fW := E.annulus) (fCI := E.closed) (fIn := E.openIn)
      (fOut := E.openOut)]
    refine List.Nodup.sublist ?_ ht.wellFormed.nodup_slots
    refine List.Sublist.map _ (List.Sublist.flatMap ?_ _)
    rw [List.filterMap_append, hG]
    refine List.Sublist.append ?_ ?_
    · refine (List.sublist_append_right front _).trans ?_
      change (front ++ g₁.filterMap E.item).Sublist pre
      rw [← hpre]
      exact List.filter_sublist
    · refine (List.sublist_append_left _ back).trans ?_
      change (g₂.filterMap E.item ++ back).Sublist _
      rw [← hpost]
      exact List.filter_sublist.trans (List.sublist_cons_self _ _)
  have hcorner_mem : ∀ x ∈ circleCorners g₀ s, ∃ y ∈ g₁ ++ g₂, x ∈ y.word.map Prod.fst := by
    intro x hx
    have hxs : E.slot x ∈ itemSlots G := by
      by_contra hn'
      exact hn' ((ht.circle.sameCycle (hkeys x hx)).eq_of_right
        (ht.wellFormed.boundaryStep_of_notMem hn') ▸ ht.slot_mem)
    obtain ⟨y, hy, hxy⟩ := mem_itemSlots.1 hxs
    obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hxy
    have hpy : p y = true := by
      by_contra hc
      exact (hthin' y hy (by simpa using hc) c List.mem_cons_self).2.1 z hz (hzx ▸ hkeys x hx)
    have hm : y ∈ G.filter p := List.mem_filter.2 ⟨hy, hpy⟩
    rw [hkeep, List.mem_append, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact absurd (hzx ▸ hkeys x hx) ((h.outside y (List.mem_append_left _ hm) c
        List.mem_cons_self).2 z hz)
    · obtain ⟨y₀, hy₀, hy₀'⟩ := List.mem_filterMap.1 hm
      have hw := word_embed (φ := E.slot) (fW := E.annulus) (fCI := E.closed) (fIn := E.openIn)
        (fOut := E.openOut) y₀
      rw [show y₀.embed E.slot E.annulus E.closed E.openIn E.openOut = some y from hy₀',
        Option.elim_some] at hw
      have hx0 : x ∈ y₀.word.map Prod.fst := by
        rw [hw] at hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
        exact List.mem_map.2 ⟨a, ha, E.slot_injective hzx⟩
      refine ⟨y₀, ?_, hx0⟩
      rw [hg, List.mem_append, List.mem_cons] at hy₀
      rcases hy₀ with hy₀ | rfl | hy₀
      · exact List.mem_append_left _ hy₀
      · refine absurd (htt _ (hkeys x hx)) (not_not_intro ?_)
        rw [hW]
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx0
        exact List.mem_map.2 ⟨_, by rw [← List.map_cons]; exact List.mem_map_of_mem ha, rfl⟩
      · exact List.mem_append_right _ hy₀
    · exact absurd (hzx ▸ hkeys x hx) ((h.outside y (List.mem_append_right _ hm) c
        List.mem_cons_self).2 z hz)
  -- both sides are indexed by the same distributions
  have hfill : fillings (hasRoom G) (cornersOf G (slotAt G (E.tag c).2))
        (r₀.map (Prod.map E.slot id)) =
      (distributions ((circleCorners g₀ s).map fun x =>
          g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) r₀).map
        fun pieces => renameBlocks E.slot ((circleCorners g₀ s).zip pieces) := by
    rw [hslot, hcorners, fillings, List.map_map, Function.comp_def,
      List.map_congr_left hroom, distributions_map, List.map_map]
    refine List.map_congr_left fun pieces _ => ?_
    rw [Function.comp_apply, renameBlocks, List.zip_map]
    rfl
  have hterms := map_snd_glueClosed d (e := e) (first := f₀) (rest := r₀) hlook
    (fun y hy => hg12 y (List.mem_append_left g₂ hy)) hCn hdis hn
  have hclosed : CellList.glueClosed d g₀ c (e, g) =
      (distributions ((circleCorners g₀ s).map fun x =>
        g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) r₀).map fun pieces =>
      ((e + (((circleCorners g₀ s).zip pieces).foldr
          (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (((r₀.length : ℤ) * ((g₁.map (CellItem.degree d)).sum + 1)), g₁ ++ g₂)).1),
        insertCircle s f₀ ((circleCorners g₀ s).zip pieces)
          ((g₁ ++ g₂).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c))) := by
    have htake : g.takeWhile (fun x => x.annulusIndex != some (.inr c)) = g₁ := by
      rw [hg, List.takeWhile_append_of_pos fun y hy => (bne_some_inr _ _).2
        (hg12 y (List.mem_append_left _ hy)), List.takeWhile_cons_of_neg, List.append_nil]
      simp [(bne_some_inr_false _ _).2 (rfl : (CellItem.annulus (.inr c) (f₀ :: r₀) :
        PairItem α β γ).annulusIndex = some (.inr c))]
    have hdrop : g.drop g₁.length = CellItem.annulus (.inr c) (f₀ :: r₀) :: g₂ := by
      rw [hg, List.drop_left]
    rw [← hg] at hterms
    unfold CellList.glueClosed at hterms ⊢
    simp only [htake, hdrop, hlook] at hterms ⊢
    rw [List.map_map] at hterms
    refine List.map_congr_left fun pieces hpc => Prod.ext rfl ?_
    exact List.map_inj_left.1 hterms pieces hpc
  rw [hclosed, glueCircle, hW]
  dsimp only
  rw [hfill, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro pieces hpc
  set blocks := (circleCorners g₀ s).zip pieces with hblocks
  have hP : renameBlocks E.slot blocks ∈
      fillings (hasRoom G) (cornersOf G (slotAt G (E.tag c).2)) (r₀.map (Prod.map E.slot id)) := by
    rw [hfill]
    exact List.mem_map_of_mem hpc
  simp only [Function.comp_apply]
  set G' := G.map (glueItem (E.tag c).1 (slotAt G (E.tag c).2) (Prod.map E.slot id f₀)
    (renameBlocks E.slot blocks)) with hG'
  set g' := insertCircle s f₀ blocks
    ((g₁ ++ g₂).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)) with hg'
  have hG'mem : G' ∈ glueCircle (E.tag c) G := by
    rw [glueCircle, hW]
    exact List.mem_map_of_mem hP
  have hdist := h.stack.distinct
  rw [List.map_cons, List.append_nil, List.pairwise_cons] at hdist
  have hfix : ∀ {y : CellItem L W CI OI OO}, y.annulusIndex ≠ some (E.tag c).1 →
      (∀ z ∈ y.word, z.1 ∉ cornersOf G (slotAt G (E.tag c).2)) →
      glueItem (E.tag c).1 (slotAt G (E.tag c).2) (Prod.map E.slot id f₀)
        (renameBlocks E.slot blocks) y = y := by
    intro y hya hyz
    rw [glueItem, if_neg hya]
    refine y.modifyWord_eq_self ?_
    conv_rhs => rw [← List.flatMap_singleton' y.word]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
    refine IsCircleInsertion.expandSlot_of_notMem ?_
    rw [(mem_fillings.1 hP).1]
    exact hyz z hz
  have hgfilter : g.filter (offPair c) =
      (g₁ ++ g₂).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c) := by
    rw [hg, List.filter_append, List.filter_cons_of_neg (by simp [offPair, CellItem.annulusIndex]),
      ← List.filter_append]
    refine List.filter_congr fun y hy => ?_
    simp only [offPair, hg12 y hy, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, bne_some_inr, decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact h.stack.glue_inner (t := E.tag c) hG'mem
  · refine ⟨fun y => p y && offCircle (E.tag c) y, fun y f => ?_, ?_, ?_⟩
    · simp only [hp]
      cases y <;> rfl
    · have hcomp : ∀ y : CellItem L W CI OI OO,
          (p (glueItem (E.tag c).1 (slotAt G (E.tag c).2) (Prod.map E.slot id f₀)
              (renameBlocks E.slot blocks) y) &&
            offCircle (E.tag c) (glueItem (E.tag c).1 (slotAt G (E.tag c).2)
              (Prod.map E.slot id f₀) (renameBlocks E.slot blocks) y)) =
          (p y && offCircle (E.tag c) y) := by
        intro y
        unfold glueItem
        split
        · next hy =>
          rw [show offCircle (E.tag c) y = false from by simp [offCircle, hy],
            show offCircle (E.tag c) (.annulus (E.tag c).1 [(slotAt G (E.tag c).2, none)] :
              CellItem L W CI OI OO) = false from by simp [offCircle, CellItem.annulusIndex],
            Bool.and_false, Bool.and_false]
        · rw [hp]
          cases y <;> rfl
      rw [hG', List.filter_map, Function.comp_def, List.filter_congr fun y _ => hcomp y,
        ← List.filter_filter, List.filter_comm, hkeep, List.filter_append, List.filter_append,
        List.map_append, List.map_append]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
      · rw [List.filter_eq_self.2 fun y hy =>
          (h.outside y (List.mem_append_left _ hy) c List.mem_cons_self).1]
        refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
        obtain ⟨ho, hz⟩ := h.outside y (List.mem_append_left _ hy) c List.mem_cons_self
        exact hfix (fun e' => by simp [offCircle, e'] at ho) hz
      · rw [hslot, E.filterMap_item_glue c, hgfilter]
        rfl
      · rw [List.filter_eq_self.2 fun y hy =>
          (h.outside y (List.mem_append_right _ hy) c List.mem_cons_self).1]
        refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
        obtain ⟨ho, hz⟩ := h.outside y (List.mem_append_right _ hy) c List.mem_cons_self
        exact hfix (fun e' => by simp [offCircle, e'] at ho) hz
    · intro y' hy' hpy'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
      obtain ⟨hself, hselfw, hselfs⟩ := ht.hasCircle_glued_self hW htt hP
      cases hpy : p y with
      | false =>
        obtain ⟨t', ht', hc', hw', hy''⟩ := hthin y hy hpy
        obtain ⟨hne₁, hne₂⟩ := h.distinct t' ht' c List.mem_cons_self
        obtain ⟨hg₁, hg₂, hg₃⟩ := ht.hasCircle_glued hW htt hP hc' hne₁
        obtain ⟨ho, hz, -⟩ := hthin' y hy hpy c List.mem_cons_self
        rw [hfix (fun e' => by simp [offCircle, e'] at ho) hz]
        refine ⟨t', List.mem_cons_of_mem _ ht', hg₁, ?_, ?_⟩
        · rw [hg₂, hg₃, hw', List.flatMap_singleton, IsCircleInsertion.expandSlot_of_notMem]
          rw [(mem_fillings.1 hP).1]
          exact hc'.corners_disjoint ht hne₂ hc'.circle.self_mem
        · rw [hg₃]
          exact hy''
      | true =>
        refine ⟨E.tag c, List.mem_cons_self, hself, by rw [hselfw, hselfs], ?_⟩
        rw [hselfs]
        rcases ht.cases_mem hy with rfl | rfl | hoff
        · left
          simp [glueItem, CellItem.annulusIndex]
        · right
          simp [glueItem, CellItem.annulusIndex, CellItem.modifyWord]
        · exfalso
          unfold glueItem at hpy'
          split at hpy'
          · next e' => simp [offCircle, e'] at hoff
          · simp only [hp, hpy, Bool.true_and] at hpy'
            rw [show offCircle (E.tag c) (y.modifyWord _) = offCircle (E.tag c) y from by
              cases y <;> rfl, hoff] at hpy'
            exact Bool.noConfusion hpy'
  · intro y hy u hu
    obtain ⟨ho, hz⟩ := h.outside y hy u (List.mem_cons_of_mem _ hu)
    refine ⟨ho, ?_⟩
    have hne := hdist.1 _ (List.mem_map_of_mem hu)
    have hu' : HasCircle (E.tag u) G :=
      h.stack.circle _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu)))
    rw [hG', (ht.hasCircle_glued hW htt hP hu' hne.1.symm).2.2,
      ht.cornersOf_glued hW htt hP hu' hne.1.symm hne.2.symm
        (h.stack.off_inner _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu)) _ (by simp))]
    exact hz
  · intro y hy o b e'
    rw [hg', insertCircle, ← hgfilter] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 hy
    refine h.kept y₀ (List.mem_filter.1 hy₀).1 o b ?_
    cases y₀ <;> simp [CellItem.modifyWord] at e' ⊢; exact e'
  · intro u hu
    obtain ⟨su, hlu, hsu, hcu, hru⟩ := h.data u (List.mem_cons_of_mem _ hu)
    have hne := hdist.1 _ (List.mem_map_of_mem hu)
    have hu' : HasCircle (E.tag u) G :=
      h.stack.circle _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu)))
    have hut : CornersOff (E.tag u) (E.tag c) G :=
      h.stack.off_inner _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu)) _ (by simp)
    refine ⟨su, hlu, (ht.hasCircle_glued hW htt hP hu' hne.1.symm).2.2.trans hsu, ?_,
      fun x hx => ?_⟩
    · rw [hG', ← hcu, ← hsu]
      exact ht.cornersOf_glued hW htt hP hu' hne.1.symm hne.2.symm hut
    · have hxu : E.slot x ∈ cornersOf G (slotAt G (E.tag u).2) := by
        rw [hsu, hcu]
        exact List.mem_map_of_mem hx
      have hxs : E.slot x ∈ itemSlots G := by
        by_contra hn'
        exact hn' ((hu'.circle.sameCycle hxu).eq_of_right
          (hu'.wellFormed.boundaryStep_of_notMem hn') ▸ hu'.slot_mem)
      obtain ⟨y, hy, hxy⟩ := mem_itemSlots.1 hxs
      obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hxy
      rw [← hru x hx, ← hzx]
      refine ht.hasRoom_glued hW htt hP hy (fun e' => ?_) hz ?_
      · rcases ht.cases_mem hy with rfl | rfl | hoff
        · exact hut _ hxu (hzx ▸ List.mem_map_of_mem hz)
        · simp [CellItem.word] at hz
        · simp [offCircle, e'] at hoff
      · rw [IsCircleInsertion.expandSlot_of_notMem]
        · simp
        · rw [(mem_fillings.1 hP).1, hzx]
          exact hu'.corners_disjoint ht hne.2.symm hxu
  · intro t' ht' u hu
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact hdist.1 _ (List.mem_map_of_mem hu)
    · exact h.distinct t' ht' u (List.mem_cons_of_mem _ hu)
  · rw [hg', insertCircle, ← hgfilter, List.filterMap_map, List.filterMap_filter]
    refine List.filterMap_congr fun y _ => ?_
    cases y <;> simp [offPair, CellItem.openInIndex, CellItem.modifyWord, CellItem.annulusIndex,
      CellItem.closedInIndex]
  · have hsplit : (e + (blocks.foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (((r₀.length : ℤ) * ((g₁.map (CellItem.degree d)).sum + 1)), g₁ ++ g₂)).1) =
        e + ((r₀.length : ℤ) * ((g₁.map (CellItem.degree d)).sum + 1) + (blocks.foldr
          (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g₁ ++ g₂)).1) := by
      have hb : ∀ b ∈ blocks, b.2 = [] ∨ ∃ y ∈ g₁ ++ g₂, b.1 ∈ y.word.map Prod.fst :=
        fun b hb => Or.inr (hcorner_mem b.1 (List.of_mem_zip hb).1)
      have := (foldr_insertAfter_append d blocks
        ((r₀.length : ℤ) * ((g₁.map (CellItem.degree d)).sum + 1)) (g' := []) hb).1
      rw [List.append_nil, List.append_nil] at this
      rw [this]
    rw [hsplit, Int.cast_add]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← ht.cast_exponent hW htt hP (pre := pre) (post := post) (by rw [← hW]; exact hG) d]
    -- the exponent in the larger list
    have hthin0 : ∀ y ∈ pre ++ post, p y = false → y.degree d = 0 ∧
        ∀ b ∈ renameBlocks E.slot blocks, b.1 ∉ y.word.map Prod.fst := fun y hy hpy => by
      have hyG : y ∈ G := by
        rw [hG]
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        tauto
      obtain ⟨-, hz, hd⟩ := hthin' y hyG hpy c List.mem_cons_self
      refine ⟨hd d, fun b hb hm => ?_⟩
      obtain ⟨z, hzy, hzb⟩ := List.mem_map.1 hm
      exact hz z hzy (hzb ▸ (mem_fillings.1 hP).1 ▸ List.mem_map_of_mem hb)
    have hdeg : ∀ l : List (CellItem L W CI OI OO), (∀ y ∈ l, p y = false → y.degree d = 0) →
        (l.map (CellItem.degree d)).sum = ((l.filter p).map (CellItem.degree d)).sum := by
      intro l hl
      induction l with
      | nil => rfl
      | cons y l ih =>
        have ih := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
        cases hpy : p y with
        | true => simp [List.filter_cons_of_pos hpy, ih]
        | false => simp [hpy, ih, hl y List.mem_cons_self hpy]
    have hkept : ∀ y ∈ g₁ ++ g₂, ∀ o b, y = CellItem.openOut o b → (E.openOut o).isSome :=
      fun y hy => h.kept y (by
        rw [hg]
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        tauto)
    have hpp' : (pre ++ post).filter p = front ++ (g₁ ++ g₂).filterMap E.item ++ back := by
      simp [List.filter_append, hpre, hpost]
    have hfold := (foldr_insertAfter_filter d hp (renameBlocks E.slot blocks) 0
      fun y hy hpy => ⟨(hthin0 y hy hpy).1, fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact (hthin0 y hy hpy).2 b hb⟩).1
    rw [hpp', foldr_insertAfter_between d _ (g := (g₁ ++ g₂).filterMap E.item)] at hfold
    · have he := congrArg Prod.fst hfold
      dsimp only at he
      rw [← he, show (g₁ ++ g₂).filterMap E.item =
        (g₁ ++ g₂).filterMap (CellItem.embed E.slot E.annulus E.closed E.openIn E.openOut) from rfl,
        foldr_insertAfter_embed E.slot_injective d blocks 0 hkept, Prod.map_fst, id_eq,
        hdeg pre fun y hy => (hthin0 y (List.mem_append_left _ hy) ·|>.1), hpre,
        show ((front ++ g₁.filterMap E.item).map (CellItem.degree d)).sum =
          itemsDegree d front + itemsDegree d g₁ by
          rw [← E.itemsDegree_item d fun y hy => hkept y (List.mem_append_left _ hy)]
          simp [itemsDegree]]
      have hlen : ((renameBlocks E.slot blocks).flatMap Prod.snd).length = r₀.length := by
        rw [(mem_fillings.1 hP).2.1, List.length_map]
      rw [hlen, List.length_map]
      simp only [itemsDegree]
      push_cast
      linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]))
    · intro b hb y hy hm
      obtain ⟨z, hzy, hzb⟩ := List.mem_map.1 hm
      exact (h.outside y (List.mem_append_left _ hy) c List.mem_cons_self).2 z hzy
        (hzb ▸ (mem_fillings.1 hP).1 ▸ List.mem_map_of_mem hb)
    · intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      obtain ⟨y, hy, hby⟩ := hcorner_mem b₀.1 (List.of_mem_zip hb₀).1
      obtain ⟨y', hy', hw'⟩ := exists_embed_of_word (φ := E.slot) (fW := E.annulus)
        (fCI := E.closed) (fIn := E.openIn) (fOut := E.openOut) (x := y)
        (fun e' => by simp [e'] at hby)
      refine Or.inr ⟨y', List.mem_filterMap.2 ⟨y, hy, hy'⟩, ?_⟩
      rw [hw', List.map_map]
      obtain ⟨z, hz, hzb⟩ := List.mem_map.1 hby
      exact List.mem_map.2 ⟨z, hz, congrArg E.slot hzb⟩

/-- Closed gluing from several terms is gluing from each. -/
theorem foldl_glueClosed (d : ℤ) (cs : List (Fin β.numClosed))
    (ts : List (ℤ × List (PairItem α β γ))) :
    cs.foldl (fun ts c => ts.flatMap (CellList.glueClosed d g₀ c)) ts =
      ts.flatMap fun t => cs.foldl (fun ts c => ts.flatMap (CellList.glueClosed d g₀ c)) [t] := by
  induction cs generalizing ts with
  | nil => exact (List.flatMap_singleton' ts).symm
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatMap_singleton]
    rw [ih, List.flatMap_assoc]
    refine congrArg (fun f => ts.flatMap f) (funext fun t => ?_)
    rw [ih (CellList.glueClosed d g₀ c t)]

/-- **Gluing all closed boundaries of the pair is gluing all their circles.** -/
theorem foldl (h : E.IsMatch g₀ cs D front back g G) (d e : ℤ) :
    List.Forall₂ (fun t G' => E.IsMatch g₀ [] ((cs.map E.tag).reverse ++ D) front back t.2 G' ∧
        t.2.filterMap CellItem.openInIndex = g.filterMap CellItem.openInIndex ∧
        (t.1 : ZMod 2) = e + (markerParity (itemLetters d G) +
          markerParity (itemLetters d G') + (cs.length : ℕ)))
      (cs.foldl (fun ts c => ts.flatMap (CellList.glueClosed d g₀ c)) [(e, g)])
      (glueCircles (cs.map E.tag) G) := by
  induction cs generalizing g G D e with
  | nil =>
    refine List.Forall₂.cons ⟨by simpa using h, rfl, ?_⟩ List.Forall₂.nil
    rw [List.length_nil, Nat.cast_zero, add_zero, ← two_mul,
      show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  | cons c cs ih =>
    rw [List.map_cons, glueCircles_cons, List.foldl_cons, List.flatMap_singleton,
      foldl_glueClosed]
    refine forall₂_flatMap (h.glueClosed d e) fun t G' hR => ?_
    obtain ⟨hM, hop, he⟩ := hR
    refine List.Forall₂.imp (fun u G'' hR' => ?_) (ih hM t.1)
    obtain ⟨hM', hop', he'⟩ := hR'
    refine ⟨?_, hop'.trans hop, ?_⟩
    · simpa using hM'
    · rw [he', he, List.length_cons]
      push_cast
      linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]))

end IsMatch

end PairEmbedding

end ChainFactorization
