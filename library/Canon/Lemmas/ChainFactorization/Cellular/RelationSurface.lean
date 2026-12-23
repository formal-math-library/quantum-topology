/-
The relations between cells preserve surfaces.
-/
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots
import Canon.Lemmas.ChainFactorization.CellularUnion.Transport

/-!
# Relations between cells preserve surfaces

If `[l] = c [l']` is a relation with `c ≠ 0` and `l` is a surface, so is `l'`, of the same degree.
The relations other than the absorptions only reorder or rename.  An absorption removes some
slots; the boundary circles are then followed by the first return of the step to the other slots.

## Main results

* `ChainFactorization.CellList.IsNodal.collapse`: slots removed by an absorption.
* `ChainFactorization.CellRelation.isNodal`: relations preserve surfaces.
* `ChainFactorization.CellRelation.degree_eq`: relations preserve the degree.
-/

universe u

namespace ChainFactorization

open List

/-- If `f'` is the first return of `f` to `S`, two points of `S` have one cycle of `f'` exactly
when they have one cycle of `f`. -/
theorem sameCycle_iff_of_firstReturn {α : Type*} {f f' : Equiv.Perm α} {S : Set α}
    (h : ∀ x ∈ S, f' x ∈ S ∧ ∃ k : ℕ, 0 < k ∧ (f ^ k) x = f' x ∧
      ∀ i, 0 < i → i < k → (f ^ i) x ∉ S) {x z : α} (hx : x ∈ S) (hz : z ∈ S) :
    f'.SameCycle x z ↔ f.SameCycle x z := by
  have hnat : ∀ n : ℕ, ∀ u ∈ S, (f ^ n) u ∈ S → f'.SameCycle u ((f ^ n) u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Equiv.Perm.SameCycle.refl _ _
      · obtain ⟨hu', k, hk, hkf, hmin⟩ := h u hu
        have hkn : k ≤ n := not_lt.1 fun hlt => hmin n hpos hlt hn
        have hsplit : (f ^ n) u = (f ^ (n - k)) (f' u) := by
          rw [← hkf, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn]
        rw [hsplit] at hn ⊢
        exact (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl f' u)).trans
          (ih _ (by omega) _ hu' hn)
  have hfwd : ∀ n : ℕ, ∀ u ∈ S, (f' ^ n) u ∈ S ∧ f.SameCycle u ((f' ^ n) u) := by
    intro n
    induction n with
    | zero => exact fun u hu => ⟨hu, Equiv.Perm.SameCycle.refl _ _⟩
    | succ n ih =>
      intro u hu
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨h1, h2⟩ := ih u hu
      obtain ⟨h3, k, -, hkf, -⟩ := h _ h1
      refine ⟨h3, h2.trans ⟨(k : ℤ), ?_⟩⟩
      rw [zpow_natCast, hkf]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast]
      exact (hfwd n x hx).2
    · have := (hfwd n _ hz).2
      rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      rw [zpow_neg, zpow_natCast]
      exact this.symm
  · rintro ⟨i, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast] at hz ⊢
      exact hnat n x hx hz
    · have hxz : (f ^ n) ((f ^ (-(n : ℤ))) x) = x := by
        rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have := hnat n _ hz (by rw [hxz]; exact hx)
      rw [hxz] at this
      exact this.symm

/-- A key of distinct keys is looked up to its value. -/
theorem lookup_of_mem_nodup {A B : Type*} [BEq A] [LawfulBEq A] :
    ∀ {l : List (A × B)}, (l.map Prod.fst).Nodup → ∀ {a : A} {b : B}, (a, b) ∈ l →
      l.lookup a = some b
  | [], _, _, _, h => absurd h (by simp)
  | (k, v) :: l, hn, a, b, h => by
    simp only [map_cons, nodup_cons] at hn
    rcases mem_cons.1 h with h' | h'
    · cases h'
      simp
    · have hne : a ≠ k := fun e =>
        hn.1 (e ▸ mem_map.2 ⟨(a, b), h', rfl⟩)
      simp [lookup_cons, beq_false_of_ne hne, lookup_of_mem_nodup hn.2 h']

namespace CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- Moving the ends keeps the word. -/
theorem word_mapEnds (f : ℕ → ℕ) (x : CellItem L W CI OI OO) : (x.mapEnds f).word = x.word := by
  cases x <;> rfl

/-- Moving the ends moves the ends. -/
theorem ends_mapEnds (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (x.mapEnds f).ends = x.ends.map f := by
  cases x <;> rfl

/-- Moving the ends keeps the degree. -/
theorem degree_mapEnds (d : ℤ) (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (x.mapEnds f).degree d = x.degree d := by
  cases x <;> rfl

/-- Renaming slots renames the word. -/
theorem word_mapSlots (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (x.mapSlots f).word = x.word.map (Prod.map f id) := by
  cases x <;> rfl

/-- Renaming slots renames the ends. -/
theorem ends_mapSlots (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (x.mapSlots f).ends = x.ends.map f := by
  cases x <;> rfl

end CellItem

namespace CellList

open CellItem

variable {L : Type u} {α β : OpenClosedBoundary L} {l l' : CellList α β}

/-- The next slot of a slot of a word. -/
theorem next_apply_of_mem_word (h : l.slots.Nodup) {x : CellItem L _ _ _ _} (hx : x ∈ l) {a : ℕ}
    (ha : a ∈ x.word.map Prod.fst) : l.next a = (x.word.map Prod.fst).formPerm a := by
  rw [next_eq]
  exact prod_formPerm_apply_of_mem (by rwa [← slots_eq_flatten]) (mem_map.2 ⟨x, hx, rfl⟩) ha

/-- A number that is no slot is fixed by the next slot. -/
theorem next_apply_of_notMem {a : ℕ} (ha : a ∉ l.slots) : l.next a = a := by
  rw [next_eq]
  exact prod_formPerm_apply_of_notMem (by rwa [← slots_eq_flatten])

/-- The next slot of a slot is a slot. -/
theorem next_mem_of_nodup (h : l.slots.Nodup) {a : ℕ} (ha : a ∈ l.slots) : l.next a ∈ l.slots := by
  rw [slots_eq_flatten] at h ha ⊢
  obtain ⟨w, hw, haw⟩ := mem_flatten.1 ha
  exact mem_flatten.2 ⟨w, hw, next_eq l ▸ prod_formPerm_apply_mem h hw haw⟩

/-- The previous slot of a slot is a slot. -/
theorem next_symm_mem_of_nodup {a : ℕ} (ha : a ∈ l.slots) : l.next.symm a ∈ l.slots := by
  by_contra hn
  have := next_apply_of_notMem hn
  rw [Equiv.apply_symm_apply] at this
  exact hn (this ▸ ha)

/-- A number that is no end is fixed by the opposite slot. -/
theorem opposite_apply_of_notMem {a : ℕ} (ha : a ∉ (l.map CellItem.ends).flatten) :
    l.opposite a = a := by
  rw [opposite_eq]
  exact prod_formPerm_apply_of_notMem ha

/-- The brane after a slot of a word. -/
theorem labelAfter_eq (h : l.slots.Nodup) {x : CellItem L _ _ _ _} (hx : x ∈ l) {a : ℕ}
    {v : Option L} (ha : (a, v) ∈ x.word) : l.labelAfter a = v := by
  rw [labelAfter, lookup_of_mem_nodup h (mem_flatMap.2 ⟨x, hx, ha⟩)]
  rfl

/-- A disc with one slot glued to a slot of a surface has the brane after that slot. -/
theorem IsNodal.unit_label_eq (h : l.IsNodal) {a b : ℕ} {la lb : Option L}
    {x : CellItem L _ _ _ _} (hD : CellItem.disc [(b, lb)] ∈ l) (hE : CellItem.edge a b ∈ l)
    (hx : x ∈ l) (ha : (a, la) ∈ x.word) : la = lb := by
  have hb : l.next b = b := by
    rw [next_apply_of_mem_word h.nodup_slots hD (by simp [CellItem.word])]
    simp [CellItem.word]
  obtain ⟨h₁, -⟩ := h.edge_labels a b hE
  have hlb : l.labelAfter b = lb := labelAfter_eq h.nodup_slots hD (by simp [CellItem.word])
  have := labelBefore_next (l := l) b
  rw [hb, hlb] at this
  rw [← labelAfter_eq h.nodup_slots hx (a := a) (v := la) ha, h₁, this]

/-- A disc with one slot glued to a slot of a surface has the brane on both sides of that slot:
the hypotheses of the relations that forget or kill it. -/
theorem IsNodal.unit_labels (h : l.IsNodal) {a b : ℕ} {la lb : Option L}
    {x : CellItem L _ _ _ _} {v w : List (ℕ × Option L)} (hD : CellItem.disc [(b, lb)] ∈ l)
    (hE : CellItem.edge a b ∈ l) (hx : x ∈ l) (hw : x.word = v ++ (a, la) :: w)
    (hne : w ++ v ≠ []) : la = lb ∧ (w ++ v).getLast?.map Prod.snd = some lb := by
  have hb : l.next b = b := by
    rw [next_apply_of_mem_word h.nodup_slots hD (by simp [CellItem.word])]
    simp [CellItem.word]
  obtain ⟨-, h₂⟩ := h.edge_labels a b hE
  have hlb : l.labelAfter b = lb := labelAfter_eq h.nodup_slots hD (by simp [CellItem.word])
  refine ⟨h.unit_label_eq hD hE hx (by simp [hw]), ?_⟩
  obtain ⟨u, p, hu⟩ : ∃ u p, w ++ v = u ++ [p] :=
    ⟨_, _, (dropLast_concat_getLast hne).symm⟩
  suffices p.2 = lb by simp [hu, this]
  have hp : (p.1, p.2) ∈ x.word := by
    have : p ∈ w ++ v := by simp [hu]
    rw [hw]
    simp only [mem_append, mem_cons] at this ⊢
    tauto
  have hk : x.word.map Prod.fst ~r u.map Prod.fst ++ [p.1, a] := by
    rw [hw]
    have e : ((a, la) :: w ++ v).map Prod.fst = a :: (u.map Prod.fst ++ [p.1]) := by
      simp [cons_append, hu]
    refine (isRotated_append.map Prod.fst).trans ?_
    rw [e]
    exact isRotated_append (l := [a]) (l' := u.map Prod.fst ++ [p.1]) |>.trans
      (by simpa using IsRotated.refl _)
  have hn : (x.word.map Prod.fst).Nodup :=
    (nodup_flatten.1 (slots_eq_flatten l ▸ h.nodup_slots)).1 _ (mem_map.2 ⟨x, hx, rfl⟩)
  have hpa : l.next p.1 = a := by
    rw [next_apply_of_mem_word h.nodup_slots hx (mem_map.2 ⟨_, hp, rfl⟩),
      formPerm_eq_of_isRotated hn hk]
    have := formPerm_apply_lt_getElem _ (hk.nodup_iff.1 hn) u.length (by simp)
    simpa [getElem_append] using this
  have := labelBefore_next (l := l) p.1
  rw [hpa, labelAfter_eq h.nodup_slots hx hp, ← h₂, hlb] at this
  exact this.symm

/-- A list with renamed slots is a surface with the first. -/
theorem IsNodal.map_slots (h : l.IsNodal) (f : Equiv.Perm ℕ) :
    CellList.IsNodal (l.map (CellItem.mapSlots f)) := by
  set l' : CellList α β := l.map (CellItem.mapSlots f) with hl'
  have hword : (l'.flatMap CellItem.word) = (l.flatMap CellItem.word).map (Prod.map f id) := by
    simp [hl', flatMap_map, map_flatMap, word_mapSlots]
  have hs : l'.slots = l.slots.map f := by
    rw [slots, slots, hword, map_map, map_map]
    rfl
  have hla : ∀ a, l'.labelAfter (f a) = l.labelAfter a := by
    intro a
    rw [labelAfter, labelAfter, hword]
    congr 1
    induction l.flatMap CellItem.word with
    | nil => rfl
    | cons q t ih =>
      obtain ⟨k, v⟩ := q
      simp only [map_cons, Prod.map_apply, id_eq, lookup_cons, ih]
      by_cases hk : a = k
      · subst hk; simp
      · simp [beq_false_of_ne hk, beq_false_of_ne (f.injective.ne hk)]
  have hn : ∀ a, l'.next (f a) = f (l.next a) := by
    intro a
    rw [next_eq, next_eq]
    have hws : (l'.map fun x => x.word.map Prod.fst) =
        (l.map fun x => x.word.map Prod.fst).map (List.map f) := by
      simp [hl', map_map, Function.comp_def, word_mapSlots, Prod.map]
    rw [hws]
    exact prod_formPerm_map_apply f.injective _ a
  have ho : ∀ a, l'.opposite (f a) = f (l.opposite a) := by
    intro a
    rw [opposite_eq, opposite_eq]
    have hws : l'.map CellItem.ends = (l.map CellItem.ends).map (List.map f) := by
      rw [hl', map_map, map_map]
      exact map_congr_left fun x _ => by cases x <;> rfl
    rw [hws]
    exact prod_formPerm_map_apply f.injective _ a
  have hf : ∀ a, l'.faceStep (f a) = f (l.faceStep a) := fun a => by
    rw [faceStep, faceStep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn, ho]
  have hlb : ∀ a, l'.labelBefore (f a) = l.labelBefore a := fun a => by
    rw [labelBefore, labelBefore]
    have : l'.next.symm (f a) = f (l.next.symm a) := by
      rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
    rw [this, hla]
  have hmem : ∀ x ∈ l', ∃ y ∈ l, y.mapSlots f = x := fun x hx => mem_map.1 hx
  have hci : l'.closedInSlots = l.closedInSlots.map f := by
    rw [closedInSlots, closedInSlots, hl', filterMap_map, map_filterMap, map_map, map_filterMap]
    exact filterMap_congr fun x _ => by cases x <;> rfl
  refine ⟨by rw [hs]; exact h.nodup_slots.map f.injective, by
        have he : l'.flatMap CellItem.ends = (l.flatMap CellItem.ends).map f := by
          simp [hl', flatMap_map, map_flatMap, ends_mapSlots]
        rw [he, hs]
        exact h.ends_perm.map f, by
        refine Perm.trans (Perm.of_eq ?_) h.annulus_perm
        rw [hl', filterMap_map]
        exact filterMap_congr fun x _ => by cases x <;> rfl, by
        refine Perm.trans (Perm.of_eq ?_) h.closedIn_perm
        rw [hl', filterMap_map, map_filterMap, map_filterMap]
        exact filterMap_congr fun x _ => by cases x <;> rfl, by
        refine Perm.trans (Perm.of_eq ?_) h.openIn_perm
        rw [hl', filterMap_map, map_filterMap, map_filterMap]
        exact filterMap_congr fun x _ => by cases x <;> rfl, by
        refine Perm.trans (Perm.of_eq ?_) h.openOut_perm
        rw [hl', filterMap_map, map_filterMap, map_filterMap]
        exact filterMap_congr fun x _ => by cases x <;> rfl, fun w hw => by
        obtain ⟨y, hy, hyw⟩ := hmem _ hw
        cases y <;> simp [CellItem.mapSlots] at hyw
        subst hyw
        simpa using h.disc_ne_nil _ hy, fun c w hw => by
        obtain ⟨y, hy, hyw⟩ := hmem _ hw
        cases y <;> simp [CellItem.mapSlots] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        simpa using h.annulus_ne_nil _ _ hy, fun a b he => by
        obtain ⟨y, hy, hyw⟩ := hmem _ he
        cases y <;> simp [CellItem.mapSlots] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        rw [hla, hla, hlb, hlb]
        exact h.edge_labels _ _ hy, fun o a he => by
        obtain ⟨y, hy, hyw⟩ := hmem _ he
        cases y <;> simp [CellItem.mapSlots] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        rw [hla, hlb]
        exact h.openIn_labels _ _ hy, fun o a he => by
        obtain ⟨y, hy, hyw⟩ := hmem _ he
        cases y <;> simp [CellItem.mapSlots] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        rw [hla, hlb]
        exact h.openOut_labels _ _ hy, fun c a he => by
        obtain ⟨y, hy, hyw⟩ := hmem _ he
        cases y <;> simp [CellItem.mapSlots] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        rw [hla, hlb]
        exact h.closedIn_labels _ _ hy, fun a ha hl => by
        rw [hs] at ha
        obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
        clear ha
        obtain ⟨b, hb, hab⟩ := h.closed_face a ha' (by rw [← hla]; exact hl)
        exact ⟨f b, by rw [hci]; exact mem_map_of_mem hb,
          (PermIntertwines.sameCycle_iff (f := f) hf f.injective).2 hab⟩, fun a ha b hb hab => by
        rw [hci] at ha hb
        obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
        obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
        exact congrArg f (h.closed_face_unique a ha' b hb'
          ((PermIntertwines.sameCycle_iff (f := f) hf f.injective).1 hab))⟩

/-- An edge may be reversed. -/
theorem IsNodal.reverse {pre post : CellList α β} {a b : ℕ}
    (h : CellList.IsNodal (pre ++ CellItem.edge a b :: post)) :
    CellList.IsNodal (pre ++ CellItem.edge b a :: post) := by
  set l : CellList α β := pre ++ CellItem.edge a b :: post with hl
  set l' : CellList α β := pre ++ CellItem.edge b a :: post with hl'
  have hw : l'.flatMap CellItem.word = l.flatMap CellItem.word := by
    simp [hl, hl', CellItem.word]
  have hs : l'.slots = l.slots := by rw [slots, slots, hw]
  have hn : l'.next = l.next := by
    simp [hl, hl', CellList.next, CellItem.nextSlot, CellItem.word]
  have ho : l'.opposite = l.opposite := by
    simp [hl, hl', CellList.opposite, CellItem.oppositeEnd, CellItem.flip, Equiv.swap_comm a b]
  have hla : ∀ x, l'.labelAfter x = l.labelAfter x := fun x => by rw [labelAfter, labelAfter, hw]
  have hlb : ∀ x, l'.labelBefore x = l.labelBefore x := fun x => by
    rw [labelBefore, labelBefore, hn, hla]
  have hci : l'.closedInSlots = l.closedInSlots := by
    simp [hl, hl', closedInSlots, filterMap_cons, CellItem.closedInIndex]
  have hmem : ∀ x : CellItem L _ _ _ _, (∀ p q, x ≠ CellItem.edge p q) → (x ∈ l' ↔ x ∈ l) :=
    fun x hx => by simp [hl, hl', hx a b, hx b a]
  exact ⟨by rw [hs]; exact h.nodup_slots, by
        rw [hs]
        refine Perm.trans ?_ h.ends_perm
        simp only [hl, hl', flatMap_append, flatMap_cons, CellItem.ends]
        exact ((Perm.swap _ _ _).append_right _).append_left _, by
        refine Perm.trans (Perm.of_eq ?_) h.annulus_perm
        simp [hl, hl', filterMap_cons, CellItem.annulusIndex], by
        refine Perm.trans (Perm.of_eq ?_) h.closedIn_perm
        simp [hl, hl', filterMap_cons, CellItem.closedInIndex], by
        refine Perm.trans (Perm.of_eq ?_) h.openIn_perm
        simp [hl, hl', filterMap_cons, CellItem.openInIndex], by
        refine Perm.trans (Perm.of_eq ?_) h.openOut_perm
        simp [hl, hl', filterMap_cons, CellItem.openOutIndex],
    fun w hm => h.disc_ne_nil w ((hmem _ (by simp)).1 hm),
    fun c w hm => h.annulus_ne_nil c w ((hmem _ (by simp)).1 hm), fun p q hm => by
        simp only [hla, hlb]
        simp only [hl', mem_append, mem_cons] at hm
        rcases hm with hm | hm | hm
        · exact h.edge_labels p q (by simp [hl, hm])
        · cases hm
          exact (h.edge_labels _ _ (by simp [hl])).symm
        · exact h.edge_labels p q (by simp [hl, hm]), fun o p hm => by
        rw [hla, hlb]; exact h.openIn_labels o p ((hmem _ (by simp)).1 hm), fun o p hm => by
        rw [hla, hlb]; exact h.openOut_labels o p ((hmem _ (by simp)).1 hm), fun c p hm => by
        rw [hla, hlb]; exact h.closedIn_labels c p ((hmem _ (by simp)).1 hm), fun x hx hxl => by
        rw [hci, faceStep, hn, ho]
        exact h.closed_face x (hs ▸ hx) (by rw [← hla]; exact hxl), by
        rw [hci, faceStep, hn, ho]
        exact h.closed_face_unique⟩

/-- The first slot of a disc may be moved to the end. -/
theorem IsNodal.rotate {pre post : CellList α β} {q : ℕ × Option L} {t : List (ℕ × Option L)}
    (h : CellList.IsNodal (pre ++ CellItem.disc (q :: t) :: post)) :
    CellList.IsNodal (pre ++ CellItem.disc (t ++ [q]) :: post) := by
  set l : CellList α β := pre ++ CellItem.disc (q :: t) :: post with hl
  set l' : CellList α β := pre ++ CellItem.disc (t ++ [q]) :: post with hl'
  have hw : (l'.flatMap CellItem.word).Perm (l.flatMap CellItem.word) := by
    simp only [hl, hl', flatMap_append, flatMap_cons, CellItem.word]
    exact ((perm_append_singleton q t).append_right _).append_left _
  have hs : l'.slots.Perm l.slots := hw.map _
  have hn : l'.next = l.next := by
    have hnd : (q.1 :: t.map Prod.fst).Nodup := by
      refine Nodup.sublist ?_ h.nodup_slots
      simp [hl, slots, CellItem.word]
    have hr : formPerm (t.map Prod.fst ++ [q.1]) = formPerm (q.1 :: t.map Prod.fst) := by
      simpa using formPerm_rotate_one _ hnd
    simp [hl, hl', CellList.next, CellItem.nextSlot, CellItem.word, hr]
  have ho : l'.opposite = l.opposite := by
    simp [hl, hl', CellList.opposite, CellItem.oppositeEnd, CellItem.flip]
  have hla : ∀ x, l'.labelAfter x = l.labelAfter x := fun x => by
    by_cases hx : x ∈ l.slots
    · obtain ⟨⟨x', v⟩, hv, rfl⟩ := mem_map.1 hx
      rw [labelAfter, labelAfter, lookup_of_mem_nodup h.nodup_slots hv,
        lookup_of_mem_nodup (hs.nodup_iff.2 h.nodup_slots) (hw.mem_iff.2 hv)]
    · have hx' : x ∉ l'.slots := fun hm => hx (hs.mem_iff.1 hm)
      rw [labelAfter_eq_none_of_notMem hx, labelAfter_eq_none_of_notMem hx']
  have hlb : ∀ x, l'.labelBefore x = l.labelBefore x := fun x => by
    rw [labelBefore, labelBefore, hn, hla]
  have hci : l'.closedInSlots = l.closedInSlots := by
    simp [hl, hl', closedInSlots, filterMap_cons, CellItem.closedInIndex]
  have hmem : ∀ x : CellItem L _ _ _ _, (∀ w, x ≠ CellItem.disc w) → (x ∈ l' ↔ x ∈ l) :=
    fun x hx => by simp [hl, hl', hx (q :: t), hx (t ++ [q])]
  exact ⟨hs.nodup_iff.2 h.nodup_slots, by
        refine Perm.trans ?_ (h.ends_perm.trans hs.symm)
        simp [hl, hl', CellItem.ends], by
        refine Perm.trans (Perm.of_eq ?_) h.annulus_perm
        simp [hl, hl', filterMap_cons, CellItem.annulusIndex], by
        refine Perm.trans (Perm.of_eq ?_) h.closedIn_perm
        simp [hl, hl', filterMap_cons, CellItem.closedInIndex], by
        refine Perm.trans (Perm.of_eq ?_) h.openIn_perm
        simp [hl, hl', filterMap_cons, CellItem.openInIndex], by
        refine Perm.trans (Perm.of_eq ?_) h.openOut_perm
        simp [hl, hl', filterMap_cons, CellItem.openOutIndex], fun w hm => by
        simp only [hl', mem_append, mem_cons] at hm
        rcases hm with hm | hm | hm
        · exact h.disc_ne_nil w (by simp [hl, hm])
        · simp at hm; subst hm; simp
        · exact h.disc_ne_nil w (by simp [hl, hm]),
    fun c w hm => h.annulus_ne_nil c w ((hmem _ (by simp)).1 hm), fun p r hm => by
        simp only [hla, hlb]; exact h.edge_labels p r ((hmem _ (by simp)).1 hm), fun o p hm => by
        rw [hla, hlb]; exact h.openIn_labels o p ((hmem _ (by simp)).1 hm), fun o p hm => by
        rw [hla, hlb]; exact h.openOut_labels o p ((hmem _ (by simp)).1 hm), fun c p hm => by
        rw [hla, hlb]; exact h.closedIn_labels c p ((hmem _ (by simp)).1 hm), fun x hx hxl => by
        rw [hci, faceStep, hn, ho]
        exact h.closed_face x (hs.mem_iff.1 hx) (by rw [← hla]; exact hxl), by
        rw [hci, faceStep, hn, ho]
        exact h.closed_face_unique⟩

/-- Some discs and edges `D` of a surface are replaced by discs `D'` with fewer slots and the ends
of the other items are moved by `φ`.  The result is a surface if the branes at every moved end
are unchanged, every slot with no brane keeps its brane, a closed incoming slot stays on its
circle, and the step is the first return of the old one. -/
theorem IsNodal.collapse {D D' l₁ : CellList α β} {φ : ℕ → ℕ}
    (h : CellList.IsNodal (D ++ l₁))
    (hD : ∀ x ∈ D, (∃ w, x = CellItem.disc w) ∨ ∃ a b, x = CellItem.edge a b)
    (hD' : ∀ x ∈ D', (∃ w, w ≠ [] ∧ x = CellItem.disc w) ∨ ∃ v, x = CellItem.freeDisc v)
    (hnodup : CellList.slots (D' ++ l₁.map (CellItem.mapEnds φ)) |>.Nodup)
    (hends : ((l₁.flatMap CellItem.ends).map φ).Perm
      (CellList.slots (D' ++ l₁.map (CellItem.mapEnds φ))))
    (hlabel : ∀ x ∈ l₁, ∀ e ∈ x.ends,
      CellList.labelAfter (D' ++ l₁.map (CellItem.mapEnds φ)) (φ e) =
          CellList.labelAfter (D ++ l₁) e ∧
        CellList.labelBefore (D' ++ l₁.map (CellItem.mapEnds φ)) (φ e) =
          CellList.labelBefore (D ++ l₁) e ∧
        (CellList.faceStep (D ++ l₁)).SameCycle e (φ e))
    (hsub : ∀ a ∈ CellList.slots (D' ++ l₁.map (CellItem.mapEnds φ)),
      a ∈ CellList.slots (D ++ l₁) ∧
        CellList.labelAfter (D' ++ l₁.map (CellItem.mapEnds φ)) a =
          CellList.labelAfter (D ++ l₁) a ∧
        CellList.faceStep (D' ++ l₁.map (CellItem.mapEnds φ)) a ∈
          CellList.slots (D' ++ l₁.map (CellItem.mapEnds φ)) ∧
        ∃ k : ℕ, 0 < k ∧ (CellList.faceStep (D ++ l₁) ^ k) a =
          CellList.faceStep (D' ++ l₁.map (CellItem.mapEnds φ)) a ∧
          ∀ i, 0 < i → i < k → (CellList.faceStep (D ++ l₁) ^ i) a ∉
            CellList.slots (D' ++ l₁.map (CellItem.mapEnds φ))) :
    CellList.IsNodal (D' ++ l₁.map (CellItem.mapEnds φ)) := by
  set l' : CellList α β := D' ++ l₁.map (CellItem.mapEnds φ) with hl'
  have hD'ends : ∀ x ∈ D', x.ends = [] := fun x hx => by
    rcases hD' x hx with ⟨w, -, rfl⟩ | ⟨v, rfl⟩ <;> rfl
  have hfrom : ∀ x ∈ l', x.ends ≠ [] → ∃ y ∈ l₁, y.mapEnds φ = x := by
    intro x hx he
    rcases mem_append.1 hx with hx | hx
    · exact absurd (hD'ends x hx) he
    · exact mem_map.1 hx
  have hDci : ∀ x ∈ D, x.closedInIndex = none ∧ x.openInIndex = none ∧
      x.openOutIndex = none ∧ x.annulusIndex = none := fun x hx => by
    rcases hD x hx with ⟨w, rfl⟩ | ⟨a, b, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hD'ci : ∀ x ∈ D', x.closedInIndex = none ∧ x.openInIndex = none ∧
      x.openOutIndex = none ∧ x.annulusIndex = none := fun x hx => by
    rcases hD' x hx with ⟨w, -, rfl⟩ | ⟨v, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hci : l'.closedInSlots = (CellList.closedInSlots (D ++ l₁)).map φ := by
    simp only [closedInSlots, hl', filterMap_append,
      filterMap_eq_nil_iff.2 fun x hx => (hDci x hx).1,
      filterMap_eq_nil_iff.2 fun x hx => (hD'ci x hx).1, nil_append, filterMap_map, map_filterMap]
    exact filterMap_congr fun x _ => by cases x <;> rfl
  have hret := @sameCycle_iff_of_firstReturn _ (CellList.faceStep (D ++ l₁)) l'.faceStep
    {a | a ∈ l'.slots} (fun a ha => ⟨(hsub a ha).2.2.1, (hsub a ha).2.2.2⟩)
  exact ⟨hnodup, by
        refine Perm.trans (Perm.of_eq ?_) hends
        rw [hl', flatMap_append, flatMap_eq_nil_iff.2 hD'ends, nil_append, flatMap_map, map_flatMap]
        exact flatMap_congr fun x _ => ends_mapEnds φ x, by
        refine Perm.trans (Perm.of_eq ?_) h.annulus_perm
        simp only [hl', filterMap_append, filterMap_eq_nil_iff.2 fun x hx => (hDci x hx).2.2.2,
          filterMap_eq_nil_iff.2 fun x hx => (hD'ci x hx).2.2.2, nil_append, filterMap_map]
        exact filterMap_congr fun x _ => by cases x <;> rfl, by
        refine Perm.trans (Perm.of_eq ?_) h.closedIn_perm
        simp only [hl', filterMap_append, filterMap_eq_nil_iff.2 fun x hx => (hDci x hx).1,
          filterMap_eq_nil_iff.2 fun x hx => (hD'ci x hx).1, nil_append, filterMap_map,
          map_filterMap]
        exact filterMap_congr fun x _ => by cases x <;> rfl, by
        refine Perm.trans (Perm.of_eq ?_) h.openIn_perm
        simp only [hl', filterMap_append, filterMap_eq_nil_iff.2 fun x hx => (hDci x hx).2.1,
          filterMap_eq_nil_iff.2 fun x hx => (hD'ci x hx).2.1, nil_append, filterMap_map,
          map_filterMap]
        exact filterMap_congr fun x _ => by cases x <;> rfl, by
        refine Perm.trans (Perm.of_eq ?_) h.openOut_perm
        simp only [hl', filterMap_append, filterMap_eq_nil_iff.2 fun x hx => (hDci x hx).2.2.1,
          filterMap_eq_nil_iff.2 fun x hx => (hD'ci x hx).2.2.1, nil_append, filterMap_map,
          map_filterMap]
        exact filterMap_congr fun x _ => by cases x <;> rfl, fun w hm => by
        rcases mem_append.1 hm with hm | hm
        · rcases hD' _ hm with ⟨w', hw', he⟩ | ⟨v, he⟩
          · obtain rfl : w = w' := by simpa using he
            exact hw'
          · simp at he
        · obtain ⟨y, hy, hyw⟩ := mem_map.1 hm
          cases y <;> simp [CellItem.mapEnds] at hyw
          subst hyw
          exact h.disc_ne_nil _ (mem_append_right _ hy), fun c w hm => by
        rcases mem_append.1 hm with hm | hm
        · rcases hD' _ hm with ⟨w', -, he⟩ | ⟨v, he⟩ <;> simp at he
        · obtain ⟨y, hy, hyw⟩ := mem_map.1 hm
          cases y <;> simp [CellItem.mapEnds] at hyw
          obtain ⟨rfl, rfl⟩ := hyw
          exact h.annulus_ne_nil _ _ (mem_append_right _ hy), fun a b hm => by
        obtain ⟨y, hy, hyw⟩ := hfrom _ hm (by simp [CellItem.ends])
        cases y <;> simp [CellItem.mapEnds] at hyw
        rename_i p q
        obtain ⟨rfl, rfl⟩ := hyw
        obtain ⟨hpa, hpb, -⟩ := hlabel _ hy p (by simp [CellItem.ends])
        obtain ⟨hqa, hqb, -⟩ := hlabel _ hy q (by simp [CellItem.ends])
        rw [hpa, hpb, hqa, hqb]
        exact h.edge_labels p q (mem_append_right _ hy), fun o a hm => by
        obtain ⟨y, hy, hyw⟩ := hfrom _ hm (by simp [CellItem.ends])
        cases y <;> simp [CellItem.mapEnds] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        obtain ⟨hpa, hpb, -⟩ := hlabel _ hy _ (by simp [CellItem.ends]; rfl)
        rw [hpa, hpb]
        exact h.openIn_labels _ _ (mem_append_right _ hy), fun o a hm => by
        obtain ⟨y, hy, hyw⟩ := hfrom _ hm (by simp [CellItem.ends])
        cases y <;> simp [CellItem.mapEnds] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        obtain ⟨hpa, hpb, -⟩ := hlabel _ hy _ (by simp [CellItem.ends]; rfl)
        rw [hpa, hpb]
        exact h.openOut_labels _ _ (mem_append_right _ hy), fun c a hm => by
        obtain ⟨y, hy, hyw⟩ := hfrom _ hm (by simp [CellItem.ends])
        cases y <;> simp [CellItem.mapEnds] at hyw
        obtain ⟨rfl, rfl⟩ := hyw
        obtain ⟨hpa, hpb, -⟩ := hlabel _ hy _ (by simp [CellItem.ends]; rfl)
        rw [hpa, hpb]
        exact h.closedIn_labels _ _ (mem_append_right _ hy), fun a ha hal => by
        obtain ⟨ha₀, hla, -⟩ := hsub a ha
        obtain ⟨b, hb, hab⟩ := h.closed_face a ha₀ (by rw [← hla]; exact hal)
        obtain ⟨c, hc⟩ := mem_closedInSlots.1 hb
        have hc₁ : CellItem.closedIn c b ∈ l₁ := by
          rcases mem_append.1 hc with hc | hc
          · exact absurd (hDci _ hc).1 (by simp [CellItem.closedInIndex])
          · exact hc
        have hb' : φ b ∈ l'.closedInSlots := by rw [hci]; exact mem_map_of_mem hb
        refine ⟨φ b, hb', (hret ha ?_).2 (hab.trans (hlabel _ hc₁ b (by simp [CellItem.ends])).2.2)⟩
        exact hends.mem_iff.1 (mem_map_of_mem (mem_flatMap.2 ⟨_, hc₁, by simp [CellItem.ends]⟩)),
    fun a ha b hb hab => by
        rw [hci] at ha hb
        obtain ⟨a, hac, rfl⟩ := mem_map.1 ha
        obtain ⟨b, hbc, rfl⟩ := mem_map.1 hb
        have key : ∀ z ∈ CellList.closedInSlots (D ++ l₁), φ z ∈ l'.slots ∧
            (CellList.faceStep (D ++ l₁)).SameCycle z (φ z) := fun z hz => by
          obtain ⟨c, hc⟩ := mem_closedInSlots.1 hz
          rcases mem_append.1 hc with hc | hc
          · exact absurd (hDci _ hc).1 (by simp [CellItem.closedInIndex])
          · exact ⟨hends.mem_iff.1
              (mem_map_of_mem (mem_flatMap.2 ⟨_, hc, by simp [CellItem.ends]⟩)),
              (hlabel _ hc z (by simp [CellItem.ends])).2.2⟩
        obtain ⟨ha', hza⟩ := key a hac
        obtain ⟨hb', hzb⟩ := key b hbc
        rw [h.closed_face_unique a hac b hbc ((hza.trans ((hret ha' hb').1 hab)).trans hzb.symm)]⟩

/-- A disc with two slots is absorbed by an edge. -/
theorem IsNodal.absorb_bivalent {l₁ : CellList α β} {a b y : ℕ} {la lb : Option L}
    (h : CellList.IsNodal ([CellItem.disc [(a, la), (b, lb)], CellItem.edge y a] ++ l₁))
    (hy : y ≠ b) :
    CellList.IsNodal (l₁.map (CellItem.mapEnds fun x => if x = b then y else x)) := by
  set φ : ℕ → ℕ := fun x => if x = b then y else x with hφ
  set l₀ : CellList α β := [CellItem.disc [(a, la), (b, lb)], CellItem.edge y a] ++ l₁ with hl₀
  set E₁ := (l₁.map CellItem.ends).flatten with hE₁
  have hnd : (a :: b :: l₁.slots).Nodup := by
    simpa [hl₀, slots, CellItem.word] using h.nodup_slots
  have hne : (y :: a :: E₁).Nodup := by
    simpa [hl₀, hE₁, CellItem.ends] using h.nodup_ends
  have hp : (y :: a :: E₁).Perm (a :: b :: l₁.slots) := by
    simpa [hl₀, hE₁, slots, CellItem.word, CellItem.ends, flatMap_def] using h.ends_perm
  simp only [nodup_cons, mem_cons, not_or] at hnd hne
  obtain ⟨⟨hab, haS⟩, hbS, hS⟩ := hnd
  obtain ⟨⟨hya, hyE⟩, haE, -⟩ := hne
  have hyS : y ∈ l₁.slots := by simpa [hya, hy] using hp.subset mem_cons_self
  have hmemE : ∀ e ∈ E₁, e = b ∨ e ∈ l₁.slots ∧ e ≠ b ∧ e ≠ y := fun e he => by
    have := hp.subset (mem_cons_of_mem y (mem_cons_of_mem a he))
    simp only [mem_cons] at this
    rcases this with rfl | rfl | this
    · exact absurd he haE
    · exact Or.inl rfl
    · exact Or.inr ⟨this, fun e' => hbS (e' ▸ this), fun e' => hyE (e' ▸ he)⟩
  have hES : ∀ c ∈ l₁.slots, c = y ∨ c ∈ E₁ := fun c hc => by
    have := hp.symm.subset (mem_cons_of_mem a (mem_cons_of_mem b hc))
    simp only [mem_cons] at this
    rcases this with h' | rfl | h'
    · exact Or.inl h'
    · exact absurd hc haS
    · exact Or.inr h'
  set l' : CellList α β := [] ++ l₁.map (CellItem.mapEnds φ) with hl'
  have hw : l'.flatMap CellItem.word = l₁.flatMap CellItem.word := by
    simp [hl', flatMap_map, word_mapEnds]
  have hs : l'.slots = l₁.slots := by rw [slots, slots, hw]
  have hσ : l'.map CellItem.ends = (l₁.map CellItem.ends).map (List.map (Equiv.swap b y)) := by
    simp only [hl', nil_append, map_map]
    refine map_congr_left fun x hx => ?_
    show (x.mapEnds φ).ends = x.ends.map (Equiv.swap b y)
    rw [ends_mapEnds]
    refine map_congr_left fun e he => ?_
    rcases hmemE e (mem_flatten.2 ⟨_, mem_map_of_mem hx, he⟩) with rfl | ⟨-, h1, h2⟩
    · simp [hφ]
    · simp [hφ, h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hn' : l'.next = l₁.next := by
    rw [next_eq, next_eq]
    simp [hl', word_mapEnds, Function.comp_def]
  have hn₀ : l₀.next = Equiv.swap a b * l₁.next := by
    simp [hl₀, CellList.next, CellItem.nextSlot, CellItem.word]
  have ho₀ : l₀.opposite = Equiv.swap y a * l₁.opposite := by
    simp [hl₀, CellList.opposite, CellItem.oppositeEnd, CellItem.flip]
  have ho' : ∀ v, l'.opposite (Equiv.swap b y v) = Equiv.swap b y (l₁.opposite v) := fun v => by
    rw [opposite_eq, opposite_eq, hσ]
    exact prod_formPerm_map_apply (Equiv.injective _) _ v
  have hnc : ∀ c ∈ l₁.slots, l₀.next c = l₁.next c := fun c hc => by
    have hm := next_mem_of_nodup hS hc
    rw [hn₀, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun e => haS (by rw [← e]; exact hm)) (fun e => hbS (by rw [← e]; exact hm))]
  have hna : l₀.next a = b := by
    rw [hn₀, Equiv.Perm.mul_apply, next_apply_of_notMem haS, Equiv.swap_apply_left]
  have hnb : l₀.next b = a := by
    rw [hn₀, Equiv.Perm.mul_apply, next_apply_of_notMem hbS, Equiv.swap_apply_right]
  have hoa : l₀.opposite a = y := by
    rw [ho₀, Equiv.Perm.mul_apply, opposite_apply_of_notMem haE, Equiv.swap_apply_right]
  have hoy : l₀.opposite y = a := by
    rw [ho₀, Equiv.Perm.mul_apply, opposite_apply_of_notMem hyE, Equiv.swap_apply_left]
  have hov : ∀ v, v ≠ y → v ≠ a → l₀.opposite v = l₁.opposite v := fun v hvy hva => by
    rw [ho₀, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => hvy (l₁.opposite.injective (e.trans (opposite_apply_of_notMem hyE).symm))
    · exact fun e => hva (l₁.opposite.injective (e.trans (opposite_apply_of_notMem haE).symm))
  have hfb : l₀.faceStep b = y := by rw [faceStep, Equiv.Perm.mul_apply, hnb, hoa]
  have hafa : l₀.labelAfter a = la :=
    labelAfter_eq h.nodup_slots (x := CellItem.disc [(a, la), (b, lb)]) (by simp [hl₀])
      (by simp [CellItem.word])
  have hafb : l₀.labelAfter b = lb :=
    labelAfter_eq h.nodup_slots (x := CellItem.disc [(a, la), (b, lb)]) (by simp [hl₀])
      (by simp [CellItem.word])
  have haf : ∀ c ∈ l₁.slots, l'.labelAfter c = l₀.labelAfter c := fun c hc => by
    rw [labelAfter, labelAfter, hw]
    simp [hl₀, CellItem.word, lookup_cons, beq_false_of_ne fun e : c = a => haS (e ▸ hc),
      beq_false_of_ne fun e : c = b => hbS (e ▸ hc)]
  have hbf : ∀ c ∈ l₁.slots, l'.labelBefore c = l₀.labelBefore c := fun c hc => by
    have hm := next_symm_mem_of_nodup hc
    have e : l₀.next.symm c = l₁.next.symm c := by
      rw [Equiv.symm_apply_eq, hnc _ hm, Equiv.apply_symm_apply]
    rw [labelBefore, labelBefore, hn', e, haf _ hm]
  have hbfb : l₀.labelBefore b = la := by rw [← hna, labelBefore_next, hafa]
  have hbfa : l₀.labelBefore a = lb := by rw [← hnb, labelBefore_next, hafb]
  have hedge := h.edge_labels y a (by simp [hl₀])
  suffices key : l'.IsNodal by simpa [hl'] using key
  refine IsNodal.collapse (D := [CellItem.disc [(a, la), (b, lb)], CellItem.edge y a]) h
    (by simp) (by simp) (by rw [hs]; exact hS) ?_ ?_ ?_
  · rw [hs, flatMap_def]
    have hp' := hp.map φ
    simp only [map_cons, hφ, if_neg hy, if_neg hab] at hp'
    have hSφ : l₁.slots.map φ = l₁.slots :=
      (map_congr_left fun c hc => if_neg fun e : c = b => hbS (e ▸ hc)).trans (map_id _)
    rw [hSφ] at hp'
    exact ((Perm.swap _ _ _).trans hp').cons_inv.cons_inv
  · intro x hx e he
    rcases hmemE e (mem_flatten.2 ⟨_, mem_map_of_mem hx, he⟩) with rfl | ⟨hm, h1, -⟩
    · have e' : φ e = y := by simp [hφ]
      rw [e', haf y hyS, hbf y hyS, hedge.1, hbfa, hafb, ← hedge.2, hafa, hbfb]
      exact ⟨rfl, rfl, ⟨1, by rw [zpow_one]; exact hfb⟩⟩
    · have e' : φ e = e := by simp [hφ, h1]
      rw [e', haf e hm, hbf e hm]
      exact ⟨rfl, rfl, Equiv.Perm.SameCycle.refl _ _⟩
  · intro c hc
    rw [hs] at hc ⊢
    simp only [← hl₀]
    have hs₀ : l₀.slots = a :: b :: l₁.slots := by simp [hl₀, slots, CellItem.word]
    refine ⟨by rw [hs₀]; exact mem_cons_of_mem _ (mem_cons_of_mem _ hc), haf c hc, ?_⟩
    set z := l₁.next c with hz
    have hzS : z ∈ l₁.slots := next_mem_of_nodup hS hc
    have hfc : l₀.faceStep c = l₀.opposite z := by rw [faceStep, Equiv.Perm.mul_apply, hnc c hc]
    have hf' : l'.faceStep c = l'.opposite z := by rw [faceStep, Equiv.Perm.mul_apply, hn']
    have hzb : z ≠ b := fun e => hbS (e ▸ hzS)
    have hza : z ≠ a := fun e => haS (e ▸ hzS)
    have hEmem : ∀ e ∈ E₁, l₁.opposite e ∈ E₁ := fun e he => by
      obtain ⟨w, hw', hew⟩ := mem_flatten.1 he
      refine mem_flatten.2 ⟨w, hw', ?_⟩
      rw [opposite_eq]
      exact prod_formPerm_apply_mem (nodup_cons.1 (nodup_cons.1 (by
        simpa [hl₀, hE₁, CellItem.ends] using h.nodup_ends :
          (y :: a :: E₁).Nodup)).2).2 hw' hew
    by_cases hzy : z = y
    · set p := l₁.opposite b with hp₁
      have hf'c : l'.faceStep c = Equiv.swap b y p := by
        rw [hf', hzy]
        simpa using ho' b
      have h1 : l₀.faceStep c = a := by rw [hfc, hzy, hoy]
      have h2 : l₀.faceStep a = p := by
        rw [faceStep, Equiv.Perm.mul_apply, hna, hov b (Ne.symm hy) (Ne.symm hab)]
      by_cases hpb : p = b
      · rw [hf'c, hpb, Equiv.swap_apply_left]
        refine ⟨hyS, 3, by omega, ?_, fun i hi hi' => ?_⟩
        · simp [pow_succ, h1, h2, hpb, hfb]
        · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
          · simpa [h1] using haS
          · simpa [pow_succ, h1, h2, hpb] using hbS
      · have hpy : p ≠ y := fun e =>
          hy (l₁.opposite.injective (e.trans (opposite_apply_of_notMem hyE).symm)).symm
        rw [hf'c, Equiv.swap_apply_of_ne_of_ne hpb hpy]
        have hbE : b ∈ E₁ := by
          have := hp.symm.subset (mem_cons_of_mem a mem_cons_self)
          simpa [Ne.symm hy, Ne.symm hab] using this
        refine ⟨((hmemE p (hEmem b hbE)).resolve_left hpb).1, 2, by omega, ?_, fun i hi hi' => ?_⟩
        · simp [pow_succ, h1, h2]
        · obtain rfl : i = 1 := by omega
          simpa [h1] using haS
    · set p := l₁.opposite z with hp₁
      have hf'c : l'.faceStep c = Equiv.swap b y p := by
        have := ho' z
        rwa [Equiv.swap_apply_of_ne_of_ne hzb hzy, ← hf'] at this
      have h1 : l₀.faceStep c = p := by rw [hfc, hov z hzy hza]
      by_cases hpb : p = b
      · rw [hf'c, hpb, Equiv.swap_apply_left]
        refine ⟨hyS, 2, by omega, ?_, fun i hi hi' => ?_⟩
        · simp [pow_succ, h1, hpb, hfb]
        · obtain rfl : i = 1 := by omega
          simpa [h1, hpb] using hbS
      · have hpy : p ≠ y := fun e =>
          hzy (l₁.opposite.injective (e.trans (opposite_apply_of_notMem hyE).symm))
        rw [hf'c, Equiv.swap_apply_of_ne_of_ne hpb hpy]
        have hzE : z ∈ E₁ := (hES z hzS).resolve_left hzy
        exact ⟨((hmemE p (hEmem z hzE)).resolve_left hpb).1, 1, one_pos, by simp [h1],
          fun i hi hi' => by omega⟩

/-- A unit at a disc with three slots forgets that slot. -/
theorem IsNodal.absorb_unit {l₁ : CellList α β} {a b q r : ℕ} {la lb lq lr : Option L}
    (h : CellList.IsNodal ([CellItem.disc [(b, lb)], CellItem.edge a b,
      CellItem.disc [(a, la), (q, lq), (r, lr)]] ++ l₁)) :
    CellList.IsNodal ([CellItem.disc [(q, lq), (r, lr)]] ++ l₁) := by
  set l₀ : CellList α β := [CellItem.disc [(b, lb)], CellItem.edge a b,
    CellItem.disc [(a, la), (q, lq), (r, lr)]] ++ l₁ with hl₀
  set E₁ := (l₁.map CellItem.ends).flatten with hE₁
  have hnd : (b :: a :: q :: r :: l₁.slots).Nodup := by
    simpa [hl₀, slots, CellItem.word] using h.nodup_slots
  have hne : (a :: b :: E₁).Nodup := by
    simpa [hl₀, hE₁, CellItem.ends] using h.nodup_ends
  have hp : (a :: b :: E₁).Perm (b :: a :: q :: r :: l₁.slots) := by
    simpa [hl₀, hE₁, slots, CellItem.word, CellItem.ends, flatMap_def] using h.ends_perm
  simp only [nodup_cons, mem_cons, not_or] at hnd hne
  obtain ⟨⟨hba, hbq, hbr, hbS⟩, ⟨haq, har, haS⟩, ⟨hqr, hqS⟩, hrS, hS⟩ := hnd
  obtain ⟨⟨-, haE⟩, hbE, -⟩ := hne
  have hid : l₁.map (CellItem.mapEnds id) = l₁ :=
    (map_congr_left fun x _ => by cases x <;> rfl).trans (map_id _)
  set l' : CellList α β := [CellItem.disc [(q, lq), (r, lr)]] ++ l₁ with hl'
  have hs : l'.slots = q :: r :: l₁.slots := by simp [hl', slots, CellItem.word]
  have hnd' : l'.slots.Nodup := by
    rw [hs]
    simp [hqr, hqS, hrS, hS]
  have hn₀ : ∀ c, c ∈ l₁.slots → l₀.next c = l'.next c := fun c hc => by
    obtain ⟨⟨c', v⟩, hv, rfl⟩ := mem_map.1 hc
    obtain ⟨x, hx, hxv⟩ := mem_flatMap.1 hv
    rw [next_apply_of_mem_word h.nodup_slots (mem_append_right _ hx) (mem_map_of_mem hxv),
      next_apply_of_mem_word hnd' (mem_append_right _ hx) (mem_map_of_mem hxv)]
  have hw₀ : ∀ x : CellItem L _ _ _ _, x ∈ l₀ → ∀ c ∈ x.word.map Prod.fst,
      l₀.next c = (x.word.map Prod.fst).formPerm c := fun x hx c hc =>
    next_apply_of_mem_word h.nodup_slots hx hc
  have hna : l₀.next a = q := by
    rw [hw₀ (CellItem.disc [(a, la), (q, lq), (r, lr)]) (by simp [hl₀]) a (by simp [CellItem.word])]
    simp [CellItem.word, Equiv.swap_apply_of_ne_of_ne haq har]
  have hnq : l₀.next q = r := by
    rw [hw₀ (CellItem.disc [(a, la), (q, lq), (r, lr)]) (by simp [hl₀]) q (by simp [CellItem.word])]
    simp [CellItem.word, Equiv.swap_apply_of_ne_of_ne (Ne.symm har) (Ne.symm hqr)]
  have hnr : l₀.next r = a := by
    rw [hw₀ (CellItem.disc [(a, la), (q, lq), (r, lr)]) (by simp [hl₀]) r (by simp [CellItem.word])]
    simp [CellItem.word]
  have hnb : l₀.next b = b := by
    rw [hw₀ (CellItem.disc [(b, lb)]) (by simp [hl₀]) b (by simp [CellItem.word])]
    simp [CellItem.word]
  have hn'q : l'.next q = r := by
    rw [next_apply_of_mem_word hnd' (x := CellItem.disc [(q, lq), (r, lr)]) (by simp [hl'])
      (by simp [CellItem.word])]
    simp [CellItem.word]
  have hn'r : l'.next r = q := by
    rw [next_apply_of_mem_word hnd' (x := CellItem.disc [(q, lq), (r, lr)]) (by simp [hl'])
      (by simp [CellItem.word])]
    simp [CellItem.word]
  have ho' : l'.opposite = l₁.opposite := by
    simp [hl', CellList.opposite, CellItem.oppositeEnd, CellItem.flip]
  have ho₀ : l₀.opposite = Equiv.swap a b * l₁.opposite := by
    simp [hl₀, CellList.opposite, CellItem.oppositeEnd, CellItem.flip]
  have hoa : l₀.opposite a = b := by
    rw [ho₀, Equiv.Perm.mul_apply, opposite_apply_of_notMem haE, Equiv.swap_apply_left]
  have hob : l₀.opposite b = a := by
    rw [ho₀, Equiv.Perm.mul_apply, opposite_apply_of_notMem hbE, Equiv.swap_apply_right]
  have hov : ∀ v, v ≠ a → v ≠ b → l₀.opposite v = l₁.opposite v := fun v hva hvb => by
    rw [ho₀, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => hva (l₁.opposite.injective (e.trans (opposite_apply_of_notMem haE).symm))
    · exact fun e => hvb (l₁.opposite.injective (e.trans (opposite_apply_of_notMem hbE).symm))
  have haf : ∀ c ∈ l'.slots, l'.labelAfter c = l₀.labelAfter c := fun c hc => by
    obtain ⟨⟨c', v⟩, hv, rfl⟩ := mem_map.1 hc
    obtain ⟨x, hx, hxv⟩ := mem_flatMap.1 hv
    rw [labelAfter_eq hnd' hx hxv]
    rcases mem_append.1 hx with hx | hx
    · obtain rfl := mem_singleton.1 hx
      exact (labelAfter_eq h.nodup_slots (x := CellItem.disc [(a, la), (q, lq), (r, lr)])
        (by simp [hl₀]) (by simp [CellItem.word] at hxv ⊢; tauto)).symm
    · exact (labelAfter_eq h.nodup_slots (mem_append_right _ hx) hxv).symm
  have hlabels := h.edge_labels a b (by simp [hl₀])
  have hbf : ∀ c ∈ l'.slots, l'.labelBefore c = l₀.labelBefore c := fun c hc => by
    have hm := next_symm_mem_of_nodup hc
    obtain ⟨c', rfl⟩ : ∃ c', l'.next c' = c := ⟨_, Equiv.apply_symm_apply _ _⟩
    rw [Equiv.symm_apply_apply] at hm
    rw [labelBefore_next, haf c' hm]
    rw [hs, mem_cons, mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · rw [hn'q, ← hnq, labelBefore_next]
    · have e1 : l₀.labelAfter a = l₀.labelAfter b := by
        rw [hlabels.1]
        nth_rewrite 1 [← hnb]
        rw [labelBefore_next]
      have e2 : l₀.labelAfter b = l₀.labelAfter c' := by
        rw [hlabels.2, ← hnr, labelBefore_next]
      rw [hn'r, ← hna, labelBefore_next, e1, e2]
    · rw [← hn₀ c' hm, labelBefore_next]
  suffices key : CellList.IsNodal ([CellItem.disc [(q, lq), (r, lr)]] ++
      l₁.map (CellItem.mapEnds id)) by rwa [hid] at key
  refine IsNodal.collapse (D := [CellItem.disc [(b, lb)], CellItem.edge a b,
    CellItem.disc [(a, la), (q, lq), (r, lr)]]) h (by simp) (by simp) (by rw [hid]; exact hnd')
    ?_ ?_ ?_ <;> rw [hid]
  · rw [hs, map_id, flatMap_def]
    exact ((Perm.swap _ _ _).trans hp).cons_inv.cons_inv
  · intro x hx e he
    have heE : e ∈ E₁ := mem_flatten.2 ⟨_, mem_map_of_mem hx, he⟩
    have hem : e ∈ l'.slots := by
      rw [hs]
      exact (((Perm.swap _ _ _).trans hp).cons_inv.cons_inv).subset heE
    exact ⟨haf e hem, hbf e hem, Equiv.Perm.SameCycle.refl _ _⟩
  · intro c hc
    simp only [← hl₀, ← hl']
    have hs₀ : l₀.slots = b :: a :: q :: r :: l₁.slots := by simp [hl₀, slots, CellItem.word]
    have hm0 : c ∈ l₀.slots := by
      rw [hs] at hc
      rw [hs₀]
      exact mem_cons_of_mem _ (mem_cons_of_mem _ hc)
    refine ⟨hm0, haf c hc, ?_⟩
    have hz := next_mem_of_nodup hnd' hc
    have hzne : l'.next c ≠ a ∧ l'.next c ≠ b := by
      rw [hs] at hz
      constructor <;> intro e <;> rw [e] at hz
      · simp [haq, har, haS] at hz
      · simp [hbq, hbr, hbS] at hz
    have hmem : l'.faceStep c ∈ l'.slots := by
      have hzE : l'.next c ∈ E₁ := by
        rw [hs] at hz
        exact (((Perm.swap _ _ _).trans hp).cons_inv.cons_inv).symm.subset hz
      obtain ⟨w, hw', hew⟩ := mem_flatten.1 hzE
      have hE₁n : E₁.Nodup := (nodup_cons.1 (nodup_cons.1 (by
        simpa [hl₀, hE₁, CellItem.ends] using h.nodup_ends : (a :: b :: E₁).Nodup)).2).2
      rw [hs, faceStep, Equiv.Perm.mul_apply, ho', opposite_eq]
      exact (((Perm.swap _ _ _).trans hp).cons_inv.cons_inv).subset
        (mem_flatten.2 ⟨w, hw', prod_formPerm_apply_mem hE₁n hw' hew⟩)
    refine ⟨hmem, ?_⟩
    by_cases hcr : c = r
    · subst hcr
      have h1 : l₀.faceStep c = b := by rw [faceStep, Equiv.Perm.mul_apply, hnr, hoa]
      have h2 : l₀.faceStep b = a := by rw [faceStep, Equiv.Perm.mul_apply, hnb, hob]
      have h3 : l₀.faceStep a = l'.faceStep c := by
        rw [faceStep, faceStep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hna, hn'r, ho',
          hov q (Ne.symm haq) (Ne.symm hbq)]
      refine ⟨3, by omega, ?_, fun i hi hi' => ?_⟩
      · show (l₀.faceStep ^ 3) c = l'.faceStep c
        rw [pow_succ, pow_succ, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2, h3]
      rw [hs]
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      · simp [h1, hbq, hbr, hbS]
      · simp [pow_succ, h1, h2, haq, har, haS]
    · have hn : l₀.next c = l'.next c := by
        rw [hs, mem_cons, mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · rw [hnq, hn'q]
        · exact absurd rfl hcr
        · exact hn₀ c hc
      refine ⟨1, one_pos, ?_, fun i hi hi' => by omega⟩
      rw [pow_one, faceStep, faceStep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn, ho',
        hov _ hzne.1 hzne.2]

/-- Two units joined by an edge form the disc without marked points. -/
theorem IsNodal.absorb_unitPair {l₁ : CellList α β} {a b : ℕ} {lb : Option L} {v : L}
    (h : CellList.IsNodal ([CellItem.disc [(b, lb)], CellItem.edge a b,
      CellItem.disc [(a, some v)]] ++ l₁)) :
    CellList.IsNodal ([CellItem.freeDisc v] ++ l₁) := by
  set l₀ : CellList α β := [CellItem.disc [(b, lb)], CellItem.edge a b,
    CellItem.disc [(a, some v)]] ++ l₁ with hl₀
  set E₁ := (l₁.map CellItem.ends).flatten with hE₁
  have hnd : (b :: a :: l₁.slots).Nodup := by
    simpa [hl₀, slots, CellItem.word] using h.nodup_slots
  have hne : (a :: b :: E₁).Nodup := by
    simpa [hl₀, hE₁, CellItem.ends] using h.nodup_ends
  have hp : (a :: b :: E₁).Perm (b :: a :: l₁.slots) := by
    simpa [hl₀, hE₁, slots, CellItem.word, CellItem.ends, flatMap_def] using h.ends_perm
  have hp' : E₁.Perm l₁.slots := ((Perm.swap _ _ _).trans hp).cons_inv.cons_inv
  have hE₁n : E₁.Nodup := (nodup_cons.1 (nodup_cons.1 hne).2).2
  simp only [nodup_cons, mem_cons, not_or] at hnd hne
  obtain ⟨⟨-, hbS⟩, haS, hS⟩ := hnd
  obtain ⟨⟨-, haE⟩, hbE, -⟩ := hne
  have hid : l₁.map (CellItem.mapEnds id) = l₁ :=
    (map_congr_left fun x _ => by cases x <;> rfl).trans (map_id _)
  set l' : CellList α β := [CellItem.freeDisc v] ++ l₁ with hl'
  have hs : l'.slots = l₁.slots := by simp [hl', slots, CellItem.word]
  have hn₀ : l₀.next = l'.next := by
    simp [hl₀, hl', CellList.next, CellItem.nextSlot, CellItem.word]
  have hla : ∀ c ∈ l₁.slots, l'.labelAfter c = l₀.labelAfter c := fun c hc => by
    simp [hl₀, hl', labelAfter, CellItem.word, lookup_cons,
      beq_false_of_ne fun e : c = a => haS (e ▸ hc), beq_false_of_ne fun e : c = b => hbS (e ▸ hc)]
  suffices key : CellList.IsNodal ([CellItem.freeDisc v] ++ l₁.map (CellItem.mapEnds id)) by
    rwa [hid] at key
  refine IsNodal.collapse (D := [CellItem.disc [(b, lb)], CellItem.edge a b,
    CellItem.disc [(a, some v)]]) h (by simp) (by simp) (by rw [hid, hs]; exact hS)
    ?_ ?_ ?_ <;> rw [hid]
  · rw [hs, map_id, flatMap_def]
    exact hp'
  · intro x hx e he
    have hem : e ∈ l₁.slots := hp'.subset (mem_flatten.2 ⟨_, mem_map_of_mem hx, he⟩)
    refine ⟨hla e hem, ?_, Equiv.Perm.SameCycle.refl _ _⟩
    have hm := next_symm_mem_of_nodup (l := l') (hs ▸ hem)
    rw [hs] at hm
    rw [labelBefore, labelBefore, ← hn₀] at *
    exact hla _ hm
  · intro c hc
    have hz := next_mem_of_nodup (l := l') (hs ▸ hS) hc
    simp only [← hl₀]
    have hs₀ : l₀.slots = b :: a :: l₁.slots := by simp [hl₀, slots, CellItem.word]
    rw [hs] at hc hz ⊢
    have ho : l₀.opposite (l'.next c) = l'.opposite (l'.next c) := by
      have hfix : ∀ u, u ∉ E₁ → l₁.opposite u = u := fun u => opposite_apply_of_notMem
      have : l₀.opposite = Equiv.swap a b * l₁.opposite := by
        simp [hl₀, CellList.opposite, CellItem.oppositeEnd, CellItem.flip]
      rw [this, show l'.opposite = l₁.opposite by
        simp [hl', CellList.opposite, CellItem.oppositeEnd, CellItem.flip], Equiv.Perm.mul_apply]
      refine Equiv.swap_apply_of_ne_of_ne (fun e => haS ?_) (fun e => hbS ?_)
      · rwa [← l₁.opposite.injective (e.trans (hfix a haE).symm)]
      · rwa [← l₁.opposite.injective (e.trans (hfix b hbE).symm)]
    refine ⟨by rw [hs₀]; exact mem_cons_of_mem _ (mem_cons_of_mem _ hc),
      hla c hc, ?_, 1, one_pos, ?_, fun i hi hi' => by omega⟩
    · obtain ⟨w, hw', hew⟩ := mem_flatten.1 (hp'.symm.subset hz)
      rw [faceStep, Equiv.Perm.mul_apply, show l'.opposite = l₁.opposite by
        simp [hl', CellList.opposite, CellItem.oppositeEnd, CellItem.flip], opposite_eq]
      exact hp'.subset (mem_flatten.2 ⟨w, hw', prod_formPerm_apply_mem hE₁n hw' hew⟩)
    · rw [pow_one, faceStep, faceStep, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn₀, ho]

end CellList

namespace CellRelation

variable {L : Type u} {α β : OpenClosedBoundary L} {d : ℤ} {l l' : CellList α β} {c : ℤ}

/-- A relation with nonzero coefficient carries a surface to a surface. -/
theorem isNodal (h : CellRelation d l c l') (hl : l.IsNodal) (hc : c ≠ 0) :
    l'.IsNodal := by
  cases h with
  | rename => exact hl.map_slots _
  | exchange pre post x y => exact hl.of_perm ((Perm.swap _ _ _).append_left _)
  | rotate pre post q t => exact hl.rotate
  | reverse pre post a b => exact hl.reverse
  | absorbBivalent pre post a b y la lb hy =>
    refine CellList.IsNodal.absorb_bivalent (a := a) (la := la) (lb := lb) (hl.of_perm ?_) hy
    exact perm_middle.trans ((perm_middle (l₁ := pre)).cons _)
  | absorbUnit pre post a b la lb q r hla hlast =>
    obtain ⟨q, lq⟩ := q
    obtain ⟨r, lr⟩ := r
    refine ((hl.of_perm ?_).absorb_unit (a := a) (b := b) (la := la) (lb := lb)
      (q := q) (r := r) (lq := lq) (lr := lr) (l₁ := pre ++ post)).of_perm
        (by simpa using perm_middle.symm)
    exact perm_middle.trans
      (((perm_middle (l₁ := pre)).trans ((perm_middle (l₁ := pre)).cons _)).cons _)
  | absorbUnitPair pre post a b v lb hlb =>
    refine ((hl.of_perm ?_).absorb_unitPair (a := a) (b := b) (v := v) (lb := lb)
      (l₁ := pre ++ post)).of_perm (by simpa using perm_middle.symm)
    exact perm_middle.trans
      (((perm_middle (l₁ := pre)).trans ((perm_middle (l₁ := pre)).cons _)).cons _)
  | unitAtDisc => exact absurd rfl hc
  | unitAtAnnulus => exact absurd rfl hc

/-- A relation with nonzero coefficient preserves the degree. -/
theorem degree_eq (h : CellRelation d l c l') (hc : c ≠ 0) : l'.degree d = l.degree d := by
  cases h with
  | rename =>
    simp only [CellList.degree, map_map, Function.comp_def, CellItem.degree_mapSlots]
  | exchange pre post x y => simp [CellList.degree]; ring
  | rotate pre post q t =>
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | reverse pre post a b =>
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | absorbBivalent pre post a b y la lb hy =>
    have h0 : (CellItem.disc [(a, la), (b, lb)] : CellItem L (Fin β.numClosed) (Fin α.numClosed)
        (Fin α.numOpen) (Fin β.numOpen)).degree d +
          (CellItem.edge y a : CellItem L (Fin β.numClosed) (Fin α.numClosed)
            (Fin α.numOpen) (Fin β.numOpen)).degree d = 0 := by
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    simp only [CellList.degree, map_map, Function.comp_def, CellItem.degree_mapEnds, map_append,
      map_cons, sum_append, sum_cons]
    linarith
  | absorbUnit pre post a b la lb q r hla hlast =>
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | absorbUnitPair pre post a b v lb hlb =>
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | unitAtDisc => exact absurd rfl hc
  | unitAtAnnulus => exact absurd rfl hc

end CellRelation

end ChainFactorization
