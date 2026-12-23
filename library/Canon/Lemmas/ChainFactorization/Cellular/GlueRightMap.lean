/-
Markers of a first cell on the side of the second.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface

/-!
# The markers of a first cell on the side of the second

Renaming the slots of the annuli of a first cell renames the terms on the side of the second, and
a marker of an annulus other than the first lands on a component with room, away from its first
slot.

* `ChainFactorization.CellList.glueRight_map`: renaming slots.
* `ChainFactorization.HasInnerSlot`: a slot on a component with room, not the first one there.
* `ChainFactorization.CellList.hasInnerSlot_of_mem_glueRight`: where the markers land.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

/-- The slot `a` is on an annulus or on a disc with four slots or more, and is not the first. -/
def HasInnerSlot (g : List (CellItem L W CI OI OO)) (a : ℕ) : Prop :=
  ∃ y ∈ g, y.isStable = true ∧ (∀ w, y = .disc w → 4 ≤ w.length) ∧
    a ∈ y.word.tail.map Prod.fst

/-- An insertion keeps inner slots and gives some, if a block goes after a stable slot. -/
theorem hasInnerSlot_insertAfter (d : ℤ) {x a : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (hx : IsStableSlot g x)
    (h : HasInnerSlot g a ∨ a ∈ B.map Prod.fst) : HasInnerSlot (insertAfter d x B g).2 a := by
  induction g with
  | nil =>
    obtain ⟨⟨y, hy, -⟩, -⟩ := hx
    cases hy
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨p, l, q, hw, hp⟩ := exists_split hy
      rw [insertAfter_cons_split d B g hw hp]
      have hst := hx.2 y List.mem_cons_self hy
      have hword := CellItem.word_modifyWord (x := y) (by rw [hw]; simp)
        fun _ => p ++ (x, l) :: (B ++ q)
      have hst' : (y.modifyWord fun _ => p ++ (x, l) :: (B ++ q)).isStable = true := by
        cases y <;> simp [CellItem.isStable, CellItem.word] at hst hw ⊢ <;>
          simp [CellItem.modifyWord]
        subst hw
        simp at hst
        omega
      by_cases hz : ∃ z ∈ g, z.isStable = true ∧ (∀ w, z = .disc w → 4 ≤ w.length) ∧
          a ∈ z.word.tail.map Prod.fst
      · obtain ⟨z, hz, h'⟩ := hz
        exact ⟨z, List.mem_cons_of_mem _ hz, h'⟩
      have hB : ¬(a ∈ y.word.tail.map Prod.fst ∧ ∀ w, y = .disc w → 4 ≤ w.length) →
          a ∈ B.map Prod.fst := fun hn => h.resolve_left fun ⟨z, hz', h₁, h₂, h₃⟩ => by
        rcases List.mem_cons.1 hz' with rfl | hz'
        exacts [hn ⟨h₃, h₂⟩, hz ⟨z, hz', h₁, h₂, h₃⟩]
      refine ⟨_, List.mem_cons_self, hst', fun w hyw => ?_, ?_⟩
      · cases y <;> simp [CellItem.modifyWord] at hyw
        subst hyw
        rename_i w₀
        simp only [CellItem.word] at hw hB
        subst hw
        simp [CellItem.isStable] at hst
        by_cases h4 : 4 ≤ (p ++ (x, l) :: q).length
        · simp at h4 ⊢
          omega
        · obtain ⟨b, hb, -⟩ := List.mem_map.1 (hB fun hn => h4 (hn.2 _ rfl))
          have := List.length_pos_of_mem hb
          simp at h4 ⊢
          omega
      · rw [hword]
        by_cases hn : a ∈ y.word.tail.map Prod.fst
        · rw [hw] at hn
          cases p <;> simp only [List.nil_append, List.cons_append, List.tail_cons,
            List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hn ⊢
          · exact .inr hn
          · rcases hn with hn | hn | hn
            exacts [.inl hn, .inr (.inl hn), .inr (.inr (.inr hn))]
        · have hb := hB fun h => hn h.1
          cases p <;> simp only [List.nil_append, List.cons_append, List.tail_cons,
            List.map_append, List.map_cons, List.mem_append, List.mem_cons]
          · exact .inl hb
          · exact .inr (.inr (.inl hb))
    · rw [insertAfter_cons_of_notMem d B g hy]
      have hst : IsStableSlot g x := by
        obtain ⟨⟨w, hw, hxw⟩, hst⟩ := hx
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd hxw hy
        · exact ⟨⟨w, hw, hxw⟩, fun w hw => hst w (List.mem_cons_of_mem _ hw)⟩
      rcases h with ⟨z, hz, h'⟩ | hb
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨z, List.mem_cons_self, h'⟩
        · obtain ⟨z', hz', h''⟩ := ih hst (.inl ⟨z, hz, h'⟩)
          exact ⟨z', List.mem_cons_of_mem _ hz', h''⟩
      · obtain ⟨z', hz', h''⟩ := ih hst (.inr hb)
        exact ⟨z', List.mem_cons_of_mem _ hz', h''⟩

/-- A family of insertions keeps inner slots and gives some. -/
theorem hasInnerSlot_foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    {g : List (CellItem L W CI OI OO)} (hb : ∀ b ∈ blocks, b.2 = [] ∨ IsStableSlot g b.1) {a : ℕ}
    (h : HasInnerSlot g a ∨ a ∈ (blocks.flatMap Prod.snd).map Prod.fst) :
    HasInnerSlot (blocks.foldr
      (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
      (e, g)).2 a := by
  induction blocks with
  | nil => simpa using h
  | cons b blocks ih =>
    have hb' := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    rw [List.flatMap_cons, List.map_append, List.mem_append] at h
    rw [List.foldr_cons]
    rcases hb b List.mem_cons_self with h₀ | h₀
    · simp only [h₀, insertAfter_nil]
      exact ih hb' (h.imp id fun h => h.resolve_left (by simp [h₀]))
    · refine hasInnerSlot_insertAfter d _ ((degree_foldr_insertAfter d blocks e hb').2 _ h₀) ?_
      rcases h with h | h | h
      exacts [.inl (ih hb' (.inl h)), .inr h, .inl (ih hb' (.inr h))]

namespace CellItem

variable (f : ℕ → ℕ) (x : CellItem L W CI OI OO)

/-- Renaming slots keeps stability. -/
theorem isStable_mapSlots : (x.mapSlots f).isStable = x.isStable := by
  cases x <;> simp [isStable, mapSlots]

end CellItem

/-- Renaming slots commutes with insertions. -/
theorem insertAfter_mapSlots (d : ℤ) {τ : ℕ → ℕ} (hτ : Function.Injective τ) (x : ℕ)
    (B : List (ℕ × Option L)) (g : List (CellItem L W CI OI OO)) :
    insertAfter d (τ x) (B.map (Prod.map τ id)) (g.map (CellItem.mapSlots τ)) =
      ((insertAfter d x B g).1, (insertAfter d x B g).2.map (CellItem.mapSlots τ)) := by
  have hword : ∀ y : CellItem L W CI OI OO, (y.mapSlots τ).word = y.word.map (Prod.map τ id) :=
    fun y => by cases y <;> rfl
  have hmem : ∀ w : List (ℕ × Option L),
      τ x ∈ (w.map (Prod.map τ id)).map Prod.fst ↔ x ∈ w.map Prod.fst := fun w => by
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hpx⟩
      exact ⟨p, hp, hτ hpx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  induction g with
  | nil => rfl
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨p, l, q, hw, hp⟩ := exists_split hy
      rw [List.map_cons, insertAfter_cons_split d B g hw hp,
        insertAfter_cons_split d _ _ (a := p.map (Prod.map τ id)) (c := q.map (Prod.map τ id))
          (l := l) (by rw [hword, hw]; simp) fun h => hp ((hmem p).1 h)]
      refine Prod.ext (by simp) ?_
      cases y <;> simp [CellItem.mapSlots, CellItem.modifyWord]
    · rw [List.map_cons, insertAfter_cons_of_notMem d B g hy,
        insertAfter_cons_of_notMem d _ _ (by rwa [hword, hmem]), ih]
      simp [CellItem.degree_mapSlots]

/-- Renaming slots commutes with the branes of a chain of corners. -/
theorem cornerLabels_map (f : ℕ → ℕ) (cur : Option L)
    (blocks : List (ℕ × List (ℕ × Option L))) :
    cornerLabels cur (blocks.map (Prod.map f (List.map (Prod.map f id)))) =
      (cornerLabels cur blocks).map (Prod.map f id) := by
  induction blocks generalizing cur with
  | nil => rfl
  | cons b blocks ih =>
    simp [cornerLabels, ih, List.getLast?_map, Option.map_map, Function.comp_def]

namespace CellList

variable {α β γ : OpenClosedBoundary L} {r r' : CellList β γ}

/-- Renaming slots renames the corners along a circle. -/
theorem circleCorners_mapSlots (τ : Equiv.Perm ℕ) (g : List (PairItem α β γ)) (s : ℕ) :
    circleCorners (g.map (CellItem.mapSlots τ)) (τ s) = (circleCorners g s).map τ := by
  set g' := g.map (CellItem.mapSlots τ) with hg'
  have e₁ : g'.map (fun y : PairItem α β γ => y.word.map Prod.fst) =
      (g.map fun y : PairItem α β γ => y.word.map Prod.fst).map (List.map τ) := by
    rw [hg', List.map_map, List.map_map]
    exact List.map_congr_left fun y _ => by
      cases y <;> simp [CellItem.word, CellItem.mapSlots, Prod.map]
  have e₂ : g'.map CellItem.ends = (g.map CellItem.ends).map (List.map τ) := by
    rw [hg', List.map_map, List.map_map]
    exact List.map_congr_left fun y _ => by cases y <;> rfl
  have hn : ∀ x, CellItem.nextSlot g' (τ x) = τ (CellItem.nextSlot g x) := fun x => by
    rw [CellItem.nextSlot_eq, CellItem.nextSlot_eq, e₁]
    exact prod_formPerm_map_apply τ.injective _ x
  have ho : ∀ x, CellItem.oppositeEnd g' (τ x) = τ (CellItem.oppositeEnd g x) := fun x => by
    rw [CellItem.oppositeEnd_eq, CellItem.oppositeEnd_eq, e₂]
    exact prod_formPerm_map_apply τ.injective _ x
  have hstep : ∀ k x, (⇑(CellItem.oppositeEnd g' * CellItem.nextSlot g'))^[k] (τ x) =
      τ ((⇑(CellItem.oppositeEnd g * CellItem.nextSlot g))^[k] x) := fun k => by
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hn, ho, ih]
  have hlen : (g'.flatMap CellItem.word).length = (g.flatMap CellItem.word).length := by
    have : ∀ y : PairItem α β γ, (y.mapSlots τ).word.length = y.word.length := fun y => by
      cases y <;> simp [CellItem.word, CellItem.mapSlots]
    simp [hg', List.length_flatMap, List.map_map, Function.comp_def, this]
  simp only [circleCorners, hlen, hstep]
  rw [List.map_cons]
  refine congrArg (τ s :: ·) ?_
  generalize (⇑(CellItem.oppositeEnd g * CellItem.nextSlot g)) = F
  rw [show (fun k => τ (F^[k + 1] s)) = ⇑τ ∘ fun k => F^[k + 1] s from rfl, ← List.map_map,
    List.takeWhile_map]
  refine congrArg (List.map τ) (congrArg (List.takeWhile · _) (funext fun x => ?_))
  simp [bne, τ.injective.eq_iff]

/-- Renaming the slots renames the terms of a step. -/
theorem insertAnnulus_mapSlots (d : ℤ) (τ : Equiv.Perm ℕ) (g₀ : List (PairItem α β γ))
    (c : Fin β.numClosed) (w : List (ℕ × Option L)) (g : List (PairItem α β γ)) :
    insertAnnulus d (g₀.map (CellItem.mapSlots τ)) c (w.map (Prod.map τ id))
        (g.map (CellItem.mapSlots τ)) =
      (insertAnnulus d g₀ c w g).map fun t => (t.1, t.2.map (CellItem.mapSlots τ)) := by
  have hlookup : ((g₀.map (CellItem.mapSlots τ)).filterMap CellItem.closedInIndex).lookup
      (Sum.inr c) = ((g₀.filterMap CellItem.closedInIndex).lookup (Sum.inr c)).map τ := by
    rw [List.filterMap_map, ← lookup_map_of_beq (f := id) (fun _ _ => rfl) τ, List.map_filterMap]
    exact congrArg (List.lookup _) (List.filterMap_congr fun y _ => by cases y <;> rfl)
  cases hl : (g₀.filterMap CellItem.closedInIndex).lookup (Sum.inr c) with
  | none =>
    rw [hl, Option.map_none] at hlookup
    simp only [insertAnnulus, hl, hlookup, List.map_nil]
  | some s =>
    rw [hl, Option.map_some] at hlookup
    cases w with
    | nil => simp only [insertAnnulus, hl, hlookup, List.map_nil]
    | cons first rest =>
      have hroom : ∀ x : ℕ, ((g₀.map (CellItem.mapSlots τ)).any fun y =>
          y.isStable && y.word.any fun z => z.1 = τ x) =
          g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x := fun x => by
        rw [List.any_map]
        congr 1
        funext y
        cases y <;> simp [CellItem.isStable, CellItem.mapSlots, CellItem.word, List.any_map,
          Function.comp_def, τ.injective.eq_iff]
      simp only [insertAnnulus, hl, hlookup, circleCorners_mapSlots, List.map_cons,
        distributions_map, List.map_map, Function.comp_def, hroom]
      refine List.map_congr_left fun pieces _ => ?_
      set corners := circleCorners g₀ s
      rw [List.zip_map (f := τ) (g := List.map (Prod.map τ id))]
      have hfold : ∀ blocks : List (ℕ × List (ℕ × Option L)),
          (blocks.map (Prod.map τ (List.map (Prod.map τ id)))).foldr
            (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
            (0, g.map (CellItem.mapSlots τ)) =
          ((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
              (0, g)).1,
            (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
              (0, g)).2.map (CellItem.mapSlots τ)) := by
        intro blocks
        induction blocks with
        | nil => rfl
        | cons b blocks ih =>
          rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih]
          simp [insertAfter_mapSlots d τ.injective]
      rw [hfold]
      refine Prod.ext rfl ?_
      simp only [cornerLabels_map, List.filter_map, List.map_map]
      have hclosed : ∀ y : PairItem α β γ,
          ((y.mapSlots τ).closedInIndex.map Prod.fst) = y.closedInIndex.map Prod.fst := fun y => by
        cases y <;> rfl
      simp only [Function.comp_def, hclosed]
      refine List.map_congr_left fun y _ => ?_
      cases y <;> simp [CellItem.mapSlots, CellItem.modifyWord, Prod.map]
      all_goals
        intro a b _
        rw [lookup_map_of_beq (fun a b => by simp [τ.injective.eq_iff, beq_eq_decide]) id,
          Option.map_id_fun]
        cases (cornerLabels first.2 (corners.zip pieces)).lookup a with
        | none => simp
        | some l => by_cases hs : a = s <;> simp [hs]

/-- Joining open boundaries commutes with renaming. -/
theorem joinOpen_mapSlots (τ : ℕ → ℕ) (g : List (PairItem α β γ)) :
    joinOpen (g.map (CellItem.mapSlots τ)) = (joinOpen g).map (CellItem.mapSlots τ) := by
  have hlookup : ∀ o : Fin β.numOpen,
      ((g.map (CellItem.mapSlots τ)).filterMap CellItem.openInIndex).lookup (Sum.inr o) =
        ((g.filterMap CellItem.openInIndex).lookup (Sum.inr o)).map τ := fun o => by
    rw [List.filterMap_map, ← lookup_map_of_beq (f := id) (fun _ _ => rfl) τ, List.map_filterMap]
    exact congrArg (List.lookup _) (List.filterMap_congr fun y _ => by cases y <;> rfl)
  unfold joinOpen
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun y _ => ?_
  cases y with
  | openOut o b =>
    cases o with
    | inl o => rfl
    | inr o =>
      simp only [Function.comp_apply, CellItem.mapSlots, hlookup]
      cases (g.filterMap CellItem.openInIndex).lookup (Sum.inr o) <;> rfl
  | openIn o b => cases o <;> rfl
  | _ => rfl

/-- **Renaming the slots renames the terms** on the side of the second cell. -/
theorem glueRight_map (d : ℤ) (τ : Equiv.Perm ℕ)
    (hr : pairList ([] : CellList α β) r' =
      (pairList ([] : CellList α β) r).map (CellItem.mapSlots τ))
    (V : Fin β.numClosed → List (ℕ × Option L)) (cs : List (Fin β.numClosed)) :
    glueRight (α := α) d r' (fun c => (V c).map (Prod.map τ id)) cs =
      (glueRight d r V cs).map fun t => (t.1, t.2.map (CellItem.mapSlots τ)) := by
  have key : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))),
      cs.foldl (fun ts c => ts.flatMap (rightStep d r' (fun c => (V c).map (Prod.map τ id)) c))
          (ts.map fun t => (t.1, t.2.map (CellItem.mapSlots τ))) =
        (cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts).map fun t =>
          (t.1, t.2.map (CellItem.mapSlots τ)) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro ts
      rw [List.foldl_cons, List.foldl_cons, ← ih, List.flatMap_map, List.map_flatMap]
      congr 1
      refine List.flatMap_congr fun t _ => ?_
      simp [rightStep, hr, insertAnnulus_mapSlots, List.map_map, Function.comp_def,
        itemsDegree, CellItem.degree_mapSlots]
  have := key cs [(0, joinOpen (pairList ([] : CellList α β) r))]
  simpa [glueRight, hr, joinOpen_mapSlots] using this

/-- A renaming that fixes odd slots fixes the second cell of a pair. -/
theorem pairList_nil_mapSlots {τ : ℕ → ℕ} (hodd : ∀ b, τ (2 * b + 1) = 2 * b + 1) :
    (pairList ([] : CellList α β) r).map (CellItem.mapSlots τ) =
      pairList ([] : CellList α β) r := by
  refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
  simp only [pairList, List.map_nil, List.append_nil, List.mem_map] at hy
  obtain ⟨x, -, rfl⟩ := hy
  cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex, hodd]

/-- A step puts the markers of its annulus into inner slots and keeps inner slots. -/
theorem hasInnerSlot_of_mem_insertAnnulus {d : ℤ} {c : Fin β.numClosed}
    {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)} (hst : IsRightState r (c :: cs) g)
    {w : List (ℕ × Option L)} {a : ℕ} (ha : Even a)
    (h : HasInnerSlot g a ∨ a ∈ w.tail.map Prod.fst) {u : ℤ × List (PairItem α β γ)}
    (hu : u ∈ insertAnnulus d (pairList ([] : CellList α β) r) c w g) :
    HasInnerSlot u.2 a := by
  unfold insertAnnulus at hu
  split at hu
  case h_2 => cases hu
  rename_i s first rest hl
  obtain ⟨pieces, hp, rfl⟩ := List.mem_map.1 hu
  simp only
  obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
  set g₁ := pairList ([] : CellList α β) r
  have hblocks : ∀ b ∈ (circleCorners g₁ s).zip pieces, b.2 = [] ∨ IsStableSlot g b.1 := by
    rintro ⟨x, B⟩ hb
    by_cases hx : (g₁.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true
    · exact .inr (hst.stable c List.mem_cons_self s hl x (List.of_mem_zip hb).1 hx)
    · refine .inl (List.forall₂_zip hfit (a := g₁.any fun y => y.isStable &&
        y.word.any fun z => z.1 = x) ?_ (by simpa using hx))
      rw [List.zip_map_left]
      exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
  have hsnd : ((circleCorners g₁ s).zip pieces).flatMap Prod.snd = rest := by
    have hlen := length_of_mem_distributions hp
    rw [List.length_map] at hlen
    rw [List.flatMap_def, List.map_snd_zip hlen.le, hflat]
  obtain ⟨z, hz, hst', h4, hz'⟩ := hasInnerSlot_foldr_insertAfter d _ 0 hblocks (a := a)
    (by rw [hsnd]; exact h)
  refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hz, ?_⟩), ?_, ?_, ?_⟩
  · cases z <;> first | rfl | simp [CellItem.word] at hz'
  · cases z <;> simp [CellItem.isStable, CellItem.modifyWord] at hst' ⊢
    exact hst'
  · intro w' hw'
    cases z <;> simp [CellItem.modifyWord] at hw'
    subst hw'
    simpa using h4 _ rfl
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hz'
    have hword : ∀ (y : PairItem α β γ) (f : ℕ × Option L → ℕ × Option L),
        (y.modifyWord (List.map f)).word = y.word.map f := fun y f => by
      cases y <;> simp [CellItem.word, CellItem.modifyWord]
    rw [hword, ← List.map_tail]
    refine List.mem_map.2 ⟨_, List.mem_map_of_mem hp', ?_⟩
    rw [cornerLabels_lookup_eq_none fun h => ?_]
    obtain ⟨b, hb, hbz⟩ := List.mem_map.1 h
    obtain ⟨q, rfl, -⟩ := exists_of_lookup_closedInIndex _ r hl
    obtain ⟨b', hb', -⟩ := exists_of_mem_circleCorners _ r (List.of_mem_zip hb).1
    rw [hbz] at hb'
    exact Nat.not_even_iff_odd.2 ⟨b', hb'⟩ ha

/-- **A marker of an annulus other than its first** lands in an inner slot of every term. -/
theorem hasInnerSlot_of_mem_glueRight (hr : r.IsNodal) {d : ℤ}
    {V : Fin β.numClosed → List (ℕ × Option L)} (hV : ∀ c, ∀ z ∈ V c, Even z.1)
    {cs : List (Fin β.numClosed)} (hcs : cs.Nodup) {c₀ : Fin β.numClosed} (hc₀ : c₀ ∈ cs) {a : ℕ}
    (ha : a ∈ (V c₀).tail.map Prod.fst) {t : ℤ × List (PairItem α β γ)}
    (ht : t ∈ glueRight d r V cs) : HasInnerSlot t.2 a := by
  have heven : Even a := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact hV c₀ p (List.mem_of_mem_tail hp)
  have key : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (PairItem α β γ))),
      cs.Nodup → (∀ t ∈ ts, IsRightState r cs t.2) →
      (c₀ ∈ cs ∨ ∀ t ∈ ts, HasInnerSlot t.2 a) →
        ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (rightStep d r V c)) ts, HasInnerSlot t.2 a := by
    intro cs
    induction cs with
    | nil => exact fun ts _ _ h => h.resolve_left (by simp)
    | cons c cs ih =>
      intro ts hn hts h
      rw [List.nodup_cons] at hn
      refine ih _ hn.2 (IsRightState.of_mem_flatMap hr hV hn.1 hts) ?_
      by_cases hc : c₀ ∈ cs
      · exact .inl hc
      refine .inr fun u hu => ?_
      obtain ⟨t₀, ht₀, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      refine hasInnerSlot_of_mem_insertAnnulus (hts t₀ ht₀) heven (w := V c) ?_ (u := u') hu'
      rcases h with h | h
      · obtain rfl := (List.mem_cons.1 h).resolve_right hc
        exact .inr ha
      · exact .inl (h t₀ ht₀)
  exact key cs _ hcs (fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    exact isRightState_joinOpen hr cs) (.inl hc₀) t ht

end CellList

end ChainFactorization
