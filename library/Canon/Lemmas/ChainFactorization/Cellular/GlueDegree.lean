/-
The degree of the terms of a composite of cells.
-/
import Canon.ChainFactorization.CellularGluing.Order
import Canon.Lemmas.ChainFactorization.Cellular.Distributions
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Degrees in gluing

Renaming keeps the degree of an item, joining open boundaries keeps that of a pair, and gluing a
closed boundary moves the markers of an annulus into stable components, which keeps the degree of
the list.

* `ChainFactorization.CellList.degree_pairList`, `degree_joinOpen`: side by side and joined.
* `ChainFactorization.IsStableSlot`: every component at a slot is stable and there is one.
* `ChainFactorization.degree_insertAfter`: inserting markers there adds their number.
* `ChainFactorization.CellList.degree_glueClosed`: gluing a closed boundary keeps the degree.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}

/-- The degree of a list of items. -/
abbrev itemsDegree (d : ℤ) (g : List (CellItem L W CI OI OO)) : ℤ :=
  (g.map (CellItem.degree d)).sum

namespace CellItem

variable (d : ℤ) (x : CellItem L W CI OI OO)

@[simp]
theorem degree_mapIndex (fW : W → W') (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO') :
    (x.mapIndex fW fCI fOI fOO).degree d = x.degree d := by
  cases x <;> simp [degree, cellDim, detCount, mapIndex]

@[simp]
theorem degree_modifyWord_map (f : ℕ × Option L → ℕ × Option L) :
    (x.modifyWord (List.map f)).degree d = x.degree d := by
  cases x <;> simp [degree, cellDim, detCount, modifyWord]

/-- New markers in a stable component raise its degree by their number. -/
theorem degree_modifyWord_of_isStable {f : List (ℕ × Option L) → List (ℕ × Option L)} {k : ℕ}
    (hf : ∀ w, (f w).length = w.length + k) (h : x.isStable = true) :
    (x.modifyWord f).degree d = x.degree d + k := by
  cases x <;> simp [isStable] at h <;>
    simp [degree, cellDim, detCount, modifyWord, hf]
  · omega
  · ring

theorem degree_eq_zero_of_closedInIndex {c : CI × ℕ} (h : x.closedInIndex = some c) :
    x.degree d = 0 := by
  cases x <;> simp_all [closedInIndex, degree, cellDim, detCount]

end CellItem

/-- The slot `x` lies on a component of `g`, and every component at it is stable. -/
def IsStableSlot (g : List (CellItem L W CI OI OO)) (x : ℕ) : Prop :=
  (∃ y ∈ g, x ∈ y.word.map Prod.fst) ∧
    ∀ y ∈ g, x ∈ y.word.map Prod.fst → y.isStable = true

theorem findIdx?_slot_isSome {w : List (ℕ × Option L)} {x : ℕ} :
    (w.findIdx? fun z => z.1 = x).isSome ↔ x ∈ w.map Prod.fst := by
  rw [List.findIdx?_isSome]
  simp

/-- The degree after inserting markers at a stable slot. -/
theorem degree_insertAfter (d : ℤ) (x : ℕ) (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (h : IsStableSlot g x) :
    itemsDegree d (insertAfter d x B g).2 = itemsDegree d g + B.length := by
  induction g with
  | nil =>
    obtain ⟨⟨y, hy, -⟩, -⟩ := h
    cases hy
  | cons y g ih =>
    unfold insertAfter
    cases hi : y.word.findIdx? (fun z => z.1 = x) with
    | some i =>
      have hx : x ∈ y.word.map Prod.fst := findIdx?_slot_isSome.1 (by rw [hi]; rfl)
      simp only [itemsDegree, List.map_cons, List.sum_cons]
      rw [y.degree_modifyWord_of_isStable d (k := B.length)
        (fun w => by simp only [List.length_append, List.length_take, List.length_drop]; omega)
        (h.2 y List.mem_cons_self hx)]
      ring
    | none =>
      have hx : x ∉ y.word.map Prod.fst := fun hx => by
        have := findIdx?_slot_isSome.2 hx
        simp [hi] at this
      obtain ⟨⟨z, hz, hxz⟩, hst⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd hxz hx
      have := ih ⟨⟨z, hz, hxz⟩, fun w hw => hst w (List.mem_cons_of_mem _ hw)⟩
      simp only [itemsDegree, List.map_cons, List.sum_cons] at this ⊢
      rw [this]
      ring

/-- Inserting no markers changes nothing. -/
theorem insertAfter_nil (d : ℤ) (x : ℕ) (g : List (CellItem L W CI OI OO)) :
    insertAfter d x [] g = (0, g) := by
  induction g with
  | nil => rfl
  | cons y g ih =>
    unfold insertAfter
    cases y.word.findIdx? (fun z => z.1 = x) with
    | some i =>
      cases y <;> simp [CellItem.modifyWord, List.take_append_drop]
    | none => simp [ih]

/-- An insertion puts slots only into the components at its slot. -/
theorem isStableSlot_insertAfter (d : ℤ) {x a : ℕ} (B : List (ℕ × Option L))
    {g : List (CellItem L W CI OI OO)} (hx : IsStableSlot g x) (ha : IsStableSlot g a) :
    IsStableSlot (insertAfter d x B g).2 a := by
  have key : ∀ g : List (CellItem L W CI OI OO), (∀ y ∈ g, x ∈ y.word.map Prod.fst →
      y.isStable = true) → (∀ y ∈ g, a ∈ y.word.map Prod.fst → y.isStable = true) →
      ((∃ y ∈ g, a ∈ y.word.map Prod.fst) →
        ∃ y ∈ (insertAfter d x B g).2, a ∈ y.word.map Prod.fst) ∧
      ∀ y ∈ (insertAfter d x B g).2, a ∈ y.word.map Prod.fst → y.isStable = true := by
    intro g hgx hga
    induction g with
    | nil => simp [insertAfter]
    | cons y g ih =>
      unfold insertAfter
      cases hi : y.word.findIdx? (fun z => z.1 = x) with
      | some i =>
        have hst := hgx y List.mem_cons_self (findIdx?_slot_isSome.1 (by rw [hi]; rfl))
        set f : List (ℕ × Option L) → List (ℕ × Option L) :=
          fun w => w.take (i + 1) ++ B ++ w.drop (i + 1)
        have hf : ∀ w : List (ℕ × Option L), a ∈ w.map Prod.fst → a ∈ (f w).map Prod.fst := by
          intro w h
          rw [← List.take_append_drop (i + 1) w, List.map_append, List.mem_append] at h
          simp only [f, List.map_append, List.mem_append]
          exact h.elim (fun h => .inl (.inl h)) .inr
        have hsub : a ∈ y.word.map Prod.fst → a ∈ (y.modifyWord f).word.map Prod.fst := by
          cases y <;> simp only [CellItem.word, CellItem.modifyWord]
          case disc w => exact hf w
          case annulus c w => exact hf w
          all_goals exact id
        have hst' : (y.modifyWord f).isStable = true := by
          cases y <;> simp [CellItem.isStable] at hst <;>
            simp [CellItem.isStable, CellItem.modifyWord, f]
          omega
        simp only [List.mem_cons]
        refine ⟨fun ⟨z, hz, haz⟩ => ?_, fun z hz haz => ?_⟩
        · rcases hz with rfl | hz
          exacts [⟨_, .inl rfl, hsub haz⟩, ⟨z, .inr hz, haz⟩]
        · rcases hz with rfl | hz
          exacts [hst', hga z (List.mem_cons_of_mem _ hz) haz]
      | none =>
        obtain ⟨h₁, h₂⟩ := ih (fun z hz => hgx z (List.mem_cons_of_mem _ hz))
          fun z hz => hga z (List.mem_cons_of_mem _ hz)
        simp only [List.mem_cons]
        refine ⟨fun ⟨z, hz, haz⟩ => ?_, fun z hz haz => ?_⟩
        · rcases hz with rfl | hz
          · exact ⟨_, .inl rfl, haz⟩
          · obtain ⟨z', hz', h⟩ := h₁ ⟨z, hz, haz⟩
            exact ⟨z', .inr hz', h⟩
        · rcases hz with rfl | hz
          exacts [hga z List.mem_cons_self haz, h₂ z hz haz]
  exact ⟨(key g hx.2 ha.2).1 ha.1, (key g hx.2 ha.2).2⟩

/-- The degree after inserting a family of blocks, each empty or at a stable slot. -/
theorem degree_foldr_insertAfter (d : ℤ) (blocks : List (ℕ × List (ℕ × Option L)))
    (e : ℤ) {g : List (CellItem L W CI OI OO)}
    (h : ∀ b ∈ blocks, b.2 = [] ∨ IsStableSlot g b.1) :
    itemsDegree d (blocks.foldr
      (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (e, g)).2 =
        itemsDegree d g + (blocks.flatMap Prod.snd).length ∧
      ∀ a, IsStableSlot g a → IsStableSlot (blocks.foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (e, g)).2 a := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    obtain ⟨hdeg, hkeep⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.foldr_cons]
    rcases h b List.mem_cons_self with hb | hb
    · simpa [hb, insertAfter_nil, List.flatMap_cons] using And.intro hdeg hkeep
    · refine ⟨?_, fun a ha => isStableSlot_insertAfter d _ (hkeep _ hb) (hkeep a ha)⟩
      rw [degree_insertAfter d _ _ (hkeep _ hb), hdeg, List.flatMap_cons, List.length_append]
      push_cast
      ring

namespace CellList

variable {α β γ : OpenClosedBoundary L}

/-- Two cells side by side have the sum of their degrees. -/
theorem degree_pairList (d : ℤ) (l : CellList α β) (r : CellList β γ) :
    itemsDegree d (pairList l r) = l.degree d + r.degree d := by
  simp [itemsDegree, pairList, degree, List.map_map, Function.comp_def, add_comm]

/-- Joining open boundaries keeps the degree. -/
theorem degree_joinOpen (d : ℤ) (g : List (PairItem α β γ)) :
    itemsDegree d (joinOpen g) = itemsDegree d g := by
  unfold joinOpen
  generalize g.filterMap CellItem.openInIndex = ins
  induction g with
  | nil => rfl
  | cons x g ih =>
    rw [List.filterMap_cons]
    simp only [itemsDegree] at ih ⊢
    rcases x with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case openOut.inr =>
      cases hl : ins.lookup (Sum.inr o) <;>
        simp [hl, ih, CellItem.degree, CellItem.cellDim, CellItem.detCount]
    all_goals simp [ih, CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- Comparing an optional index with a given one decides equality. -/
theorem bne_some_inr {A B : Type} [DecidableEq A] [DecidableEq B] (x : Option (A ⊕ B)) (c : B) :
    (x != some (Sum.inr c)) = true ↔ x ≠ some (Sum.inr c) := by
  rcases x with _ | a | b
  · exact iff_of_true rfl (by simp)
  · exact iff_of_true rfl (by simp)
  · show (!(decide (b = c))) = true ↔ _
    simp

theorem bne_some_inr_false {A B : Type} [DecidableEq A] [DecidableEq B] (x : Option (A ⊕ B))
    (c : B) : (x != some (Sum.inr c)) = false ↔ x = some (Sum.inr c) := by
  rw [← Bool.not_eq_true, bne_some_inr, not_not]

/-- Items read as closed incoming boundaries of the given index have degree zero. -/
theorem degree_filter_closedIn (d : ℤ) (g : List (PairItem α β γ)) (c : Fin β.numClosed) :
    itemsDegree d (g.filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)) =
      itemsDegree d g := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    simp only [itemsDegree] at ih ⊢
    by_cases h : (x.closedInIndex.map Prod.fst) = some (Sum.inr c)
    · obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 h
      rw [List.filter_cons_of_neg (by simp [(bne_some_inr_false _ _).2 h]), ih, List.map_cons,
        List.sum_cons,
        x.degree_eq_zero_of_closedInIndex d hp, zero_add]
    · rw [List.filter_cons, if_pos ((bne_some_inr _ _).2 h), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons]

/-- **Gluing a closed boundary keeps the degree** of a state whose corners with room are stable. -/
theorem degree_glueClosed (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (t : ℤ × List (PairItem α β γ))
    (h : ∀ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      ∀ x ∈ circleCorners g₀ s,
        (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true →
          IsStableSlot (t.2.filter fun y => y.annulusIndex != some (.inr c)) x)
    (hc : ∀ y ∈ t.2.dropWhile (fun x => x.annulusIndex != some (.inr c)) |>.tail,
      y.annulusIndex ≠ some (.inr c))
    {t' : ℤ × List (PairItem α β γ)} (ht : t' ∈ glueClosed d g₀ c t) :
    itemsDegree d t'.2 = itemsDegree d t.2 := by
  unfold glueClosed at ht
  simp only at ht
  set pre := t.2.takeWhile fun x => x.annulusIndex != some (.inr c) with hpre
  have hdrop : t.2.drop pre.length = t.2.dropWhile fun x => x.annulusIndex != some (.inr c) := by
    conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile
      (p := fun x : PairItem α β γ => x.annulusIndex != some (.inr c)) (l := t.2)]
    exact List.drop_left' rfl
  cases hl : (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) with
  | none => simp [hl] at ht
  | some s =>
    rw [hl, hdrop] at ht
    revert hc
    cases hw : t.2.dropWhile (fun x => x.annulusIndex != some (.inr c)) with
    | nil => simp [hw] at ht
    | cons y post =>
      intro hc
      rw [hw] at ht
      rcases y with l | w | ⟨e, w⟩ | ⟨a, b⟩ | ⟨i, a⟩ | ⟨o, a⟩ | ⟨o, a⟩
      case annulus =>
        cases w with
        | nil => simp at ht
        | cons first rest =>
          have hne : (CellItem.annulus e (first :: rest) : PairItem α β γ).annulusIndex =
              some (.inr c) := by
            have := (List.head?_dropWhile_not (p := fun x : PairItem α β γ =>
              x.annulusIndex != some (.inr c)) (l := t.2))
            refine (bne_some_inr_false _ _).1 ?_
            simpa [hw] using this
          have hsplit : t.2 = pre ++ CellItem.annulus e (first :: rest) :: post := by
            rw [← hw, hpre, List.takeWhile_append_dropWhile]
          have hfilter : t.2.filter (fun y => y.annulusIndex != some (.inr c)) = pre ++ post := by
            rw [hsplit, List.filter_append,
              List.filter_cons_of_neg (by simp [(bne_some_inr_false _ _).2 hne]),
              List.filter_eq_self.2 fun a ha => ?_, List.filter_eq_self.2 fun a ha => ?_]
            · exact (bne_some_inr _ _).2 (hc a (by simpa using ha))
            · exact (List.all_eq_true.1 (List.all_takeWhile (l := t.2)) a ha :)
          simp only [List.mem_map] at ht
          obtain ⟨pieces, hp, rfl⟩ := ht
          set room := (circleCorners g₀ s).map fun x =>
            g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x with hroom
          obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
          have hblocks : ∀ b ∈ (circleCorners g₀ s).zip pieces,
              b.2 = [] ∨ IsStableSlot (pre ++ post) b.1 := by
            rintro ⟨x, B⟩ hb
            by_cases hx : (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true
            · exact .inr (hfilter ▸ h s hl x (List.of_mem_zip hb).1 hx)
            · refine .inl ?_
              have hz : ((g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x), B) ∈
                  room.zip pieces := by
                rw [hroom, List.zip_map_left]
                exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
              exact List.forall₂_zip hfit hz (by simpa using hx)
          have hlen : ((circleCorners g₀ s).zip pieces).flatMap Prod.snd = rest := by
            rw [List.flatMap, List.map_snd_zip (by
              rw [length_of_mem_distributions hp]; simp [hroom]), hflat]
          simp only [itemsDegree, List.map_map, Function.comp_def,
            CellItem.degree_modifyWord_map]
          rw [show ∀ g : List (PairItem α β γ), (g.map fun x => x.degree d).sum = itemsDegree d g
            from fun _ => rfl, degree_filter_closedIn, (degree_foldr_insertAfter d _ _ hblocks).1,
            hlen, hsplit]
          simp [itemsDegree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
          ring
      all_goals simp at ht

end CellList

end ChainFactorization
