/-
Two surfaces side by side, as one list of items.
-/
import Canon.Lemmas.ChainFactorization.Cellular.JoinOpen
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots

/-!
# A pair of surfaces as a well formed list

The conditions of a surface that do not mention the objects survive an injective renaming and
disjoint concatenation, so two composable surfaces side by side are well formed, and so they are
after joining their open boundaries.

* `ChainFactorization.CellList.IsNodal.isWellFormed`: surfaces are well formed.
* `ChainFactorization.isWellFormed_map`, `isWellFormed_append`: renaming and concatenation.
* `ChainFactorization.CellList.isWellFormed_joinOpen_pairList`: a pair of surfaces, joined.
-/

universe u

namespace ChainFactorization

open List CellItem

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}

/-- A slot is an end of one item only. -/
theorem eq_of_mem_ends {g : List (CellItem L W CI OI OO)}
    (hn : (g.map CellItem.ends).flatten.Nodup) {x y : CellItem L W CI OI OO} (hx : x ∈ g)
    (hy : y ∈ g) {a : ℕ} (hax : a ∈ x.ends) (hay : a ∈ y.ends) : x = y := by
  induction g with
  | nil => cases hx
  | cons z g ih =>
    rw [List.map_cons, List.flatten_cons, List.nodup_append] at hn
    have hmem : ∀ w ∈ g, a ∈ w.ends → a ∈ (g.map CellItem.ends).flatten := fun w hw ha =>
      List.mem_flatten.2 ⟨w.ends, List.mem_map_of_mem hw, ha⟩
    rcases List.mem_cons.1 hx with h₁ | h₁ <;> rcases List.mem_cons.1 hy with h₂ | h₂
    · rw [h₁, h₂]
    · exact absurd rfl (hn.2.2 a (h₁ ▸ hax) a (hmem y h₂ hay))
    · exact absurd rfl (hn.2.2 a (h₂ ▸ hay) a (hmem x h₁ hax))
    · exact ih hn.2.1 h₁ h₂

/-- A surface is well formed. -/
theorem CellList.IsNodal.isWellFormed {α β : OpenClosedBoundary L} {l : CellList α β}
    (hl : l.IsNodal) : IsWellFormed l where
  nodup_slots := hl.nodup_slots
  ends_perm := hl.ends_perm
  disc_ne_nil := hl.disc_ne_nil
  annulus_ne_nil := hl.annulus_ne_nil
  edge_labels := hl.edge_labels
  openIn_labels o a h := by
    obtain ⟨h₁, h₂⟩ := hl.openIn_labels o a h
    exact ⟨fun e => Option.some_ne_none _ (h₁.symm.trans e),
      fun e => Option.some_ne_none _ (h₂.symm.trans e)⟩
  openOut_labels o a h := by
    obtain ⟨h₁, h₂⟩ := hl.openOut_labels o a h
    exact ⟨fun e => Option.some_ne_none _ (h₁.symm.trans e),
      fun e => Option.some_ne_none _ (h₂.symm.trans e)⟩
  closedIn_labels := hl.closedIn_labels
  closed_face a ha hn := by
    obtain ⟨b, hb, hab⟩ := hl.closed_face a ha hn
    obtain ⟨c, hc⟩ := CellList.mem_closedInSlots.1 hb
    exact ⟨c, b, hc, hab⟩
  closed_face_unique c a ha c' b hb hab :=
    hl.closed_face_unique a (CellList.mem_closedInSlots.2 ⟨c, ha⟩) b
      (CellList.mem_closedInSlots.2 ⟨c', hb⟩) hab

section Map

variable {f : ℕ → ℕ} (hf : Function.Injective f) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
  (fOO : OO → OO') (g : List (CellItem L W CI OI OO))

theorem word_mapSlots_mapIndex (x : CellItem L W CI OI OO) :
    ((x.mapSlots f).mapIndex fW fCI fOI fOO).word = x.word.map (Prod.map f id) := by
  cases x <;> rfl

theorem ends_mapSlots_mapIndex (x : CellItem L W CI OI OO) :
    ((x.mapSlots f).mapIndex fW fCI fOI fOO).ends = x.ends.map f := by
  cases x <;> rfl

theorem itemSlots_map : itemSlots (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) =
    (itemSlots g).map f := by
  simp [itemSlots, List.flatMap_map, word_mapSlots_mapIndex, List.map_flatMap, Function.comp_def]

include hf

theorem nextSlot_map (a : ℕ) : nextSlot (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO)
    (f a) = f (nextSlot g a) := by
  have h := (CellList.next_filterMap hf
    (fun x => (some ((x.mapSlots f).mapIndex fW fCI fOI fOO) : Option (CellItem L W' CI' OI' OO')))
    (fun x => by simp [word_mapSlots_mapIndex]) g).1 a
  rw [show g.filterMap (fun x => some ((x.mapSlots f).mapIndex fW fCI fOI fOO)) =
      (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) from
    List.filterMap_eq_map' ▸ rfl] at h
  exact h

theorem oppositeEnd_map (a : ℕ) : oppositeEnd
    (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) (f a) = f (oppositeEnd g a) := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    simp only [oppositeEnd, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply] at ih ⊢
    rw [ih, flip_eq_formPerm, flip_eq_formPerm, ends_mapSlots_mapIndex, formPerm_map_apply hf]

theorem braneAfter_map (a : ℕ) : braneAfter (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO)
    (f a) = braneAfter g a := by
  have hw : (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO).flatMap CellItem.word =
      (g.flatMap CellItem.word).map (Prod.map f id) := by
    simp [List.flatMap_map, word_mapSlots_mapIndex, List.map_flatMap]
  rw [braneAfter, hw, CellList.lookup_map_of_beq (fun x y => by simp [hf.eq_iff]) id, Option.map_id]
  rfl

theorem braneBefore_map (a : ℕ) : braneBefore
    (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) (f a) = braneBefore g a := by
  have h : (nextSlot (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO)).symm (f a) = f
      ((nextSlot g).symm a) := by
    rw [Equiv.symm_apply_eq, nextSlot_map hf, Equiv.apply_symm_apply]
  rw [braneBefore, h, braneAfter_map hf]
  rfl

/-- **Renaming keeps lists well formed.** -/
theorem isWellFormed_map (hg : IsWellFormed g) : IsWellFormed
    (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) := by
  have hstep : ∀ a, boundaryStep (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) (f a) = f
      (boundaryStep g a) := fun a => by
    rw [boundaryStep_apply, nextSlot_map hf, oppositeEnd_map hf]
    rfl
  have hcycle : ∀ a b, a ∈ itemSlots g →
      ((boundaryStep (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO)).SameCycle (f a) (f b)
          ↔ (boundaryStep g).SameCycle a b) :=
    fun a b ha => sameCycle_map_iff (s := {x | x ∈ itemSlots g})
      (itemSlots g).finite_toSet hf (fun x hx => hg.boundaryStep_mem hx) (fun x _ => hstep x) ha
  have hclosed : ∀ {c' a'}, (CellItem.closedIn c' a' : CellItem L W' CI' OI' OO') ∈
      (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO) →
      ∃ c a, CellItem.closedIn c a ∈ g ∧ f a = a' := fun {c' a'} h => by
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 h
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxy
    exact ⟨_, _, hx, hxy.2⟩
  constructor
  · rw [itemSlots_map]
    exact hg.nodup_slots.map hf
  · rw [itemSlots_map, show (g.map fun x => (x.mapSlots f).mapIndex fW fCI fOI fOO).flatMap
      CellItem.ends = (g.flatMap CellItem.ends).map f by
      simp [List.flatMap_map, ends_mapSlots_mapIndex, List.map_flatMap]]
    exact hg.ends_perm.map f
  · intro w hw
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hw
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxy
    subst hxy
    simpa using hg.disc_ne_nil _ hx
  · intro c w hw
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hw
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxy
    obtain ⟨-, rfl⟩ := hxy
    simpa using hg.annulus_ne_nil _ _ hx
  · intro a b hab
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hab
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simpa [braneAfter_map hf, braneBefore_map hf] using hg.edge_labels _ _ hx
  · intro o a ha
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 ha
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxy
    obtain ⟨-, rfl⟩ := hxy
    simpa [braneAfter_map hf, braneBefore_map hf] using hg.openIn_labels _ _ hx
  · intro o a ha
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 ha
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxy
    obtain ⟨-, rfl⟩ := hxy
    simpa [braneAfter_map hf, braneBefore_map hf] using hg.openOut_labels _ _ hx
  · intro c a ha
    obtain ⟨c', a', hm, rfl⟩ := hclosed ha
    simpa [braneAfter_map hf, braneBefore_map hf] using hg.closedIn_labels _ _ hm
  · intro a ha hn
    rw [itemSlots_map] at ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    rw [braneAfter_map hf] at hn
    obtain ⟨c, b, hb, hab⟩ := hg.closed_face a ha' hn
    exact ⟨fCI c, f b, List.mem_map.2 ⟨_, hb, rfl⟩, (hcycle a b ha').2 hab⟩
  · intro c a ha c' b hb hab
    obtain ⟨c₁, a₁, hm, rfl⟩ := hclosed ha
    obtain ⟨c₂, b₁, hm', rfl⟩ := hclosed hb
    rw [hg.closed_face_unique _ _ hm _ _ hm'
      ((hcycle a₁ b₁ (hg.end_mem_slots hm List.mem_cons_self)).1 hab)]

end Map

section Append

variable {g G : List (CellItem L W CI OI OO)}

/-- A well formed part of a list without repetitions sees the same cyclic orders and branes. -/
theorem CellItem.IsWellFormed.agree (hg : IsWellFormed g) (hs : (itemSlots G).Nodup)
    (he : (G.map CellItem.ends).flatten.Nodup) (hsub : g ⊆ G) {a : ℕ} (ha : a ∈ itemSlots g) :
    nextSlot G a = nextSlot g a ∧ boundaryStep G a = boundaryStep g a ∧
      braneAfter G a = braneAfter g a ∧ braneBefore G a = braneBefore g a := by
  have key : ∀ b ∈ itemSlots g,
      nextSlot G b = nextSlot g b ∧ braneAfter G b = braneAfter g b := fun b hb => by
    obtain ⟨x, hx, hbx⟩ := mem_itemSlots.1 hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hbx
    exact ⟨by rw [nextSlot_of_mem hs (hsub hx) hbx, nextSlot_of_mem hg.nodup_slots hx hbx],
      by rw [braneAfter_of_mem hs (hsub hx) hz, braneAfter_of_mem hg.nodup_slots hx hz]⟩
  have hn : nextSlot g a ∈ itemSlots g := by
    by_contra hc
    exact hc (by rwa [(nextSlot g).injective (nextSlot_of_notMem hc)])
  refine ⟨(key a ha).1, ?_, (key a ha).2, ?_⟩
  · obtain ⟨y, hy, hay⟩ := hg.exists_end hn
    rw [boundaryStep_apply, boundaryStep_apply, (key a ha).1,
      oppositeEnd_of_mem_ends he (hsub hy) hay, oppositeEnd_of_mem_ends hg.nodup_ends hy hay]
  · have hp : (nextSlot g).symm a ∈ itemSlots g := by
      by_contra hc
      exact hc (by rwa [← nextSlot_of_notMem hc, Equiv.apply_symm_apply])
    have : (nextSlot G).symm a = (nextSlot g).symm a := by
      rw [Equiv.symm_apply_eq, (key _ hp).1, Equiv.apply_symm_apply]
    rw [braneBefore, this, (key _ hp).2]
    rfl

/-- **Two well formed lists on disjoint slots make one.** -/
theorem isWellFormed_append {g' : List (CellItem L W CI OI OO)} (hg : IsWellFormed g)
    (hg' : IsWellFormed g') (hd : (itemSlots g).Disjoint (itemSlots g')) :
    IsWellFormed (g ++ g') := by
  have hslots : itemSlots (g ++ g') = itemSlots g ++ itemSlots g' := by
    simp [itemSlots]
  have hs : (itemSlots (g ++ g')).Nodup :=
    hslots ▸ List.Nodup.append hg.nodup_slots hg'.nodup_slots hd
  have hp : ((g ++ g').flatMap CellItem.ends).Perm (itemSlots (g ++ g')) := by
    rw [hslots, List.flatMap_append]
    exact hg.ends_perm.append hg'.ends_perm
  have he : ((g ++ g').map CellItem.ends).flatten.Nodup := by
    rw [← List.flatMap_def]
    exact hp.nodup_iff.2 hs
  have part : ∀ p : List (CellItem L W CI OI OO), IsWellFormed p → p ⊆ g ++ g' →
      ∀ a ∈ itemSlots p, braneAfter (g ++ g') a = braneAfter p a ∧
        braneBefore (g ++ g') a = braneBefore p a ∧
        ∀ b, ((boundaryStep (g ++ g')).SameCycle a b ↔ (boundaryStep p).SameCycle a b) :=
    fun p hp hsub a ha => ⟨(hp.agree hs he hsub ha).2.2.1, (hp.agree hs he hsub ha).2.2.2,
      fun b => sameCycle_map_iff (s := {x | x ∈ itemSlots p}) (f := id) (itemSlots p).finite_toSet
        Function.injective_id (fun x hx => hp.boundaryStep_mem hx)
        (fun x hx => (hp.agree hs he hsub hx).2.1) ha⟩
  have hcases : ∀ y ∈ g ++ g', ∃ p : List (CellItem L W CI OI OO),
      IsWellFormed p ∧ p ⊆ g ++ g' ∧ y ∈ p := fun y hy =>
    (List.mem_append.1 hy).elim (fun h => ⟨g, hg, List.subset_append_left _ _, h⟩)
      fun h => ⟨g', hg', List.subset_append_right _ _, h⟩
  refine ⟨hs, hp, fun w hw => ?_, fun c w hw => ?_, fun a b hab => ?_, fun o a ha => ?_,
    fun o a ha => ?_, fun c a ha => ?_, fun a ha hn => ?_, fun c a ha c' b hb hab => ?_⟩
  · obtain ⟨p, hp, -, hm⟩ := hcases _ hw
    exact hp.disc_ne_nil w hm
  · obtain ⟨p, hp, -, hm⟩ := hcases _ hw
    exact hp.annulus_ne_nil c w hm
  · obtain ⟨p, hp, hsub, hm⟩ := hcases _ hab
    obtain ⟨h₁, h₂, -⟩ := part p hp hsub a (hp.end_mem_slots hm (by simp [CellItem.ends]))
    obtain ⟨h₃, h₄, -⟩ := part p hp hsub b (hp.end_mem_slots hm (by simp [CellItem.ends]))
    rw [h₁, h₂, h₃, h₄]
    exact hp.edge_labels a b hm
  · obtain ⟨p, hp, hsub, hm⟩ := hcases _ ha
    obtain ⟨h₁, h₂, -⟩ := part p hp hsub a (hp.end_mem_slots hm (by simp [CellItem.ends]))
    rw [h₁, h₂]
    exact hp.openIn_labels o a hm
  · obtain ⟨p, hp, hsub, hm⟩ := hcases _ ha
    obtain ⟨h₁, h₂, -⟩ := part p hp hsub a (hp.end_mem_slots hm (by simp [CellItem.ends]))
    rw [h₁, h₂]
    exact hp.openOut_labels o a hm
  · obtain ⟨p, hp, hsub, hm⟩ := hcases _ ha
    obtain ⟨h₁, h₂, -⟩ := part p hp hsub a (hp.end_mem_slots hm (by simp [CellItem.ends]))
    rw [h₁, h₂]
    exact hp.closedIn_labels c a hm
  · rw [hslots, List.mem_append] at ha
    obtain ⟨p, hp, hsub, hap⟩ : ∃ p : List (CellItem L W CI OI OO),
        IsWellFormed p ∧ p ⊆ g ++ g' ∧ a ∈ itemSlots p :=
      ha.elim (fun h => ⟨g, hg, List.subset_append_left _ _, h⟩)
        fun h => ⟨g', hg', List.subset_append_right _ _, h⟩
    obtain ⟨h₁, -, h₃⟩ := part p hp hsub a hap
    obtain ⟨c, b, hb, hab⟩ := hp.closed_face a hap (h₁ ▸ hn)
    exact ⟨c, b, hsub hb, (h₃ b).2 hab⟩
  · obtain ⟨p, hp, hsub, hm⟩ := hcases _ ha
    have has := hp.end_mem_slots hm (show a ∈ (CellItem.closedIn c a :
      CellItem L W CI OI OO).ends from List.mem_cons_self)
    have hab' := ((part p hp hsub a has).2.2 b).1 hab
    have hbs : b ∈ itemSlots p := by
      by_contra hc
      exact hc (hab'.symm.eq_of_left (hp.boundaryStep_of_notMem hc) ▸ has)
    obtain ⟨x, hx, hbx⟩ := hp.exists_end hbs
    obtain rfl := eq_of_mem_ends he (hsub hx) hb hbx List.mem_cons_self
    exact hp.closed_face_unique c a hm c' b hx hab'

end Append

namespace CellList

variable {α β γ : OpenClosedBoundary L} {l : CellList α β} {r : CellList β γ}
  (hl : l.IsNodal) (hr : r.IsNodal)

include hl hr

/-- Two composable surfaces side by side are well formed. -/
theorem isWellFormed_pairList : IsWellFormed (pairList l r) := by
  refine isWellFormed_append
    (isWellFormed_map (fun a b h => by simpa using h) _ _ _ _ r hr.isWellFormed)
    (isWellFormed_map (fun a b h => by simpa using h) _ _ _ _ l hl.isWellFormed) ?_
  rw [itemSlots_map, itemSlots_map]
  intro a ha hb
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, -, e⟩ := List.mem_map.1 hb
  omega

/-- The branes of the second cell in a pair. -/
theorem brane_pairList_odd {a : ℕ} (ha : a ∈ r.slots) :
    braneAfter (pairList l r) (2 * a + 1) = r.labelAfter a ∧
      braneBefore (pairList l r) (2 * a + 1) = r.labelBefore a := by
  have hg := isWellFormed_pairList hl hr
  have hf : Function.Injective (fun a => 2 * a + 1) := fun a b h => by simpa using h
  have h := (isWellFormed_map hf Sum.inl Sum.inr Sum.inr Sum.inl r hr.isWellFormed).agree
    (G := pairList l r) hg.nodup_slots hg.nodup_ends (List.subset_append_left _ _)
    (a := 2 * a + 1) (by rw [itemSlots_map]; exact List.mem_map.2 ⟨a, ha, rfl⟩)
  exact ⟨h.2.2.1.trans (braneAfter_map hf _ _ _ _ r a),
    h.2.2.2.trans (braneBefore_map hf _ _ _ _ r a)⟩

/-- The branes of the first cell in a pair. -/
theorem brane_pairList_even {a : ℕ} (ha : a ∈ l.slots) :
    braneAfter (pairList l r) (2 * a) = l.labelAfter a ∧
      braneBefore (pairList l r) (2 * a) = l.labelBefore a := by
  have hg := isWellFormed_pairList hl hr
  have hf : Function.Injective (fun a => 2 * a) := fun a b h => by simpa using h
  have h := (isWellFormed_map hf Sum.inr Sum.inl Sum.inl Sum.inr l hl.isWellFormed).agree
    (G := pairList l r) hg.nodup_slots hg.nodup_ends (List.subset_append_right _ _)
    (a := 2 * a) (by rw [itemSlots_map]; exact List.mem_map.2 ⟨a, ha, rfl⟩)
  exact ⟨h.2.2.1.trans (braneAfter_map hf _ _ _ _ l a),
    h.2.2.2.trans (braneBefore_map hf _ _ _ _ l a)⟩

omit hl hr in
/-- The incoming open boundaries of a pair. -/
theorem openInIndex_pairList :
    ((pairList l r).filterMap CellItem.openInIndex).map Prod.fst =
      ((r.filterMap CellItem.openInIndex).map Prod.fst).map Sum.inr ++
        ((l.filterMap CellItem.openInIndex).map Prod.fst).map Sum.inl := by
  simp only [pairList, List.filterMap_append, List.map_append, List.map_filterMap,
    List.filterMap_map]
  congr 1 <;> refine List.filterMap_congr fun x _ => ?_ <;> cases x <;> rfl

/-- Every boundary index occurs once among the incoming open boundaries of a pair. -/
theorem nodup_openInIndex_pairList :
    (((pairList l r).filterMap CellItem.openInIndex).map Prod.fst).Nodup := by
  rw [openInIndex_pairList]
  refine List.Nodup.append ((hr.openIn_perm.nodup_iff.2 (List.nodup_finRange _)).map
    Sum.inr_injective) ((hl.openIn_perm.nodup_iff.2 (List.nodup_finRange _)).map
    Sum.inl_injective) fun x hx hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, e⟩ := List.mem_map.1 hy
  simp at e

/-- The glued outgoing open boundaries of a pair match the glued incoming ones. -/
theorem innerOpen_perm_pairList :
    (((pairList l r).filterMap innerOpenOut).map Prod.fst).Perm
      (((pairList l r).filterMap innerOpenIn).map Prod.fst) := by
  have ho : ((pairList l r).filterMap innerOpenOut).map Prod.fst =
      (l.filterMap CellItem.openOutIndex).map Prod.fst := by
    simp only [pairList, List.filterMap_append, List.map_append, List.map_filterMap,
      List.filterMap_map]
    rw [List.filterMap_eq_nil_iff.2 fun x _ => by cases x <;> rfl, List.nil_append]
    exact List.filterMap_congr fun x _ => by cases x <;> rfl
  have hi : ((pairList l r).filterMap innerOpenIn).map Prod.fst =
      (r.filterMap CellItem.openInIndex).map Prod.fst := by
    simp only [pairList, List.filterMap_append, List.map_append, List.map_filterMap,
      List.filterMap_map]
    rw [List.filterMap_eq_nil_iff (l := l) |>.2 fun x _ => by cases x <;> rfl, List.append_nil]
    exact List.filterMap_congr fun x _ => by cases x <;> rfl
  rw [ho, hi]
  exact hl.openOut_perm.trans hr.openIn_perm.symm

/-- **A pair of surfaces with its open boundaries joined is well formed.** -/
theorem isWellFormed_joinOpen_pairList : IsWellFormed (joinOpen (pairList l r)) := by
  refine isWellFormed_joinOpen (isWellFormed_pairList hl hr) (nodup_openInIndex_pairList hl hr)
    (innerOpen_perm_pairList hl hr) fun o a b ha hb => ?_
  simp only [pairList, List.mem_append, List.mem_map] at ha hb
  obtain ⟨x, hx, hxa⟩ : ∃ x ∈ r, (x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr
      Sum.inl = (CellItem.openIn (.inr o) a : PairItem α β γ) := by
    rcases ha with h | ⟨x, -, h⟩
    · exact h
    · cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at h
  obtain ⟨y, hy, hyb⟩ : ∃ y ∈ l, (y.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl
      Sum.inr = (CellItem.openOut (.inr o) b : PairItem α β γ) := by
    rcases hb with ⟨x, -, h⟩ | h
    · cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at h
    · exact h
  cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hxa
  cases y <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hyb
  obtain ⟨rfl, rfl⟩ := hxa
  obtain ⟨rfl, rfl⟩ := hyb
  obtain ⟨hr₁, hr₂⟩ := brane_pairList_odd hl hr
    (hr.isWellFormed.end_mem_slots hx List.mem_cons_self)
  obtain ⟨hl₁, hl₂⟩ := brane_pairList_even hl hr
    (hl.isWellFormed.end_mem_slots hy List.mem_cons_self)
  rw [hr₁, hr₂, hl₁, hl₂, (hr.openIn_labels _ _ hx).1, (hr.openIn_labels _ _ hx).2,
    (hl.openOut_labels _ _ hy).1, (hl.openOut_labels _ _ hy).2]
  exact ⟨rfl, rfl⟩

end CellList

end ChainFactorization
