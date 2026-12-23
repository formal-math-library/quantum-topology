/-
What a state of gluing with a reduced second cell gives to the degenerations of the next gluing.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Base
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Classes
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Invariance
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Reduce

/-!
# States of gluing with a reduced second cell

Gluing neither moves an edge nor shrinks a component, and it puts nothing into a component
without room.  So in every state of a composite with a reduced second cell an edge at a corner
leads from a component with room to one with room or from a disc with one slot to the marked
point of an annulus, and the mark of a boundary still to be glued is on a component with room or
alone on its disc.

* `ChainFactorization.CellList.KeepsComponents`: what gluing keeps of the second cell.
* `ChainFactorization.CellList.IsGlueState.exists_isSplitGlue`: the next boundary, slots moved up.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β γ : OpenClosedBoundary L}

/-- The edges of a state are those of the joined pair, and at the slots of the second cell
components with room keep it, annuli keep their first slot and small discs keep their slots. -/
structure KeepsComponents (l : CellList α β) (r : CellList β γ) (g : List (PairItem α β γ)) :
    Prop where
  edge_mem : ∀ a b, CellItem.edge a b ∈ g → CellItem.edge a b ∈ joinOpen (pairList l r)
  stable : ∀ x ∈ pairList l r, x.isStable = true → ∀ q ∈ x.word.map Prod.fst, Odd q →
    ∀ y ∈ g, q ∈ y.word.map Prod.fst → y.isStable = true
  first : ∀ e z w, CellItem.annulus e (z :: w) ∈ pairList l r → Odd z.1 → z.1 ∈ itemSlots g →
    ∃ v w', CellItem.annulus e (v :: w') ∈ g ∧ v.1 = z.1
  small : ∀ w, CellItem.disc w ∈ pairList l r → w.length < 3 →
    (∀ a ∈ w.map Prod.fst, Odd a ∧ a ∈ itemSlots g) →
      ∃ v, CellItem.disc v ∈ g ∧ v.map Prod.fst = w.map Prod.fst

variable {l : CellList α β} {r : CellList β γ}

/-- The joined pair keeps all components. -/
theorem keepsComponents_joinOpen (hl : l.IsNodal) (hr : r.IsNodal) :
    KeepsComponents l r (joinOpen (pairList l r)) where
  edge_mem _ _ h := h
  stable x hx hs q hq _ y hy hqy := by
    rcases mem_joinOpen hy with ⟨hy', -⟩ | ⟨o, a, b, rfl, -⟩
    · rwa [eq_of_mem_word (by simpa [itemSlots, List.map_flatMap] using
        (isWellFormed_pairList hl hr).nodup_slots) hy' hx hqy hq]
    · simp [CellItem.word] at hqy
  first e z w hx _ _ :=
    ⟨z, w, mem_joinOpen_of_mem hx (fun _ _ h => nomatch h) (fun _ _ h => nomatch h), rfl⟩
  small w hw _ _ :=
    ⟨w, mem_joinOpen_of_mem hw (fun _ _ h => nomatch h) (fun _ _ h => nomatch h), rfl⟩

/-- **Gluing keeps the components.** -/
theorem KeepsComponents.of_mem_glueClosed (hl : l.IsNodal) (hr : r.IsNodal) {d : ℤ}
    {c : Fin β.numClosed} {cs : List (Fin β.numClosed)} {g : List (PairItem α β γ)}
    (hk : KeepsComponents l r g) (h : IsGlueState l r (c :: cs) g) (hcs : (c :: cs).Nodup)
    {t : ℤ × List (PairItem α β γ)} (ht : t ∈ glueClosed d (pairList l r) c (0, g)) :
    KeepsComponents l r t.2 := by
  obtain ⟨hready, s, hs, -, -⟩ := h.isGlueReady hr hcs
  obtain ⟨pre, x, post, rfl, hxc, hpp⟩ := exists_split_index CellItem.annulusIndex
    hready.nodup_annulus (v := Sum.inr c)
    (h.annulus_perm.mem_iff.2 (List.mem_append_right _ (by simp)))
  obtain ⟨w, rfl⟩ : ∃ w, CellItem.annulus (.inr c) w = x := by
    cases x <;> simp [CellItem.annulusIndex] at hxc
    exact ⟨_, by rw [hxc]⟩
  have hann : CellItem.annulus (.inr c) w ∈ pre ++ CellItem.annulus (.inr c) w :: post := by simp
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, w = first :: rest :=
    List.exists_cons_of_ne_nil (h.wellFormed.annulus_ne_nil _ _ hann)
  have heven : ∀ a ∈ (first :: rest).map Prod.fst, Even a :=
    fun a ha => even_of_annulus_pairList (h.annulus_mem _ _ hann) ha
  have hcirc := h.circle c List.mem_cons_self s hs
  have hnR : (itemSlots (pre ++ post)).Nodup := by
    refine List.Nodup.sublist ?_ h.wellFormed.nodup_slots
    exact (((List.Sublist.append (List.Sublist.refl pre)
      (List.sublist_cons_self _ post)).flatMap _).map _)
  have hmem := List.mem_map_of_mem (f := Prod.snd) ht
  rw [map_snd_glueClosed d hs (fun y hy => hpp y (List.mem_append_left _ hy)) hcirc.nodup
    (fun x hx hm => Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs hx)
      (heven x (List.mem_cons_of_mem _ hm))) hnR] at hmem
  obtain ⟨pieces, hp, hterm⟩ := List.mem_map.1 hmem
  obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
  have hlen : pieces.length = (circleCorners (pairList l r) s).length := by
    rw [length_of_mem_distributions hp, List.length_map]
  set blocks := (circleCorners (pairList l r) s).zip pieces with hblocks
  set R := (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)
    with hRdef
  have hRg : ∀ i ∈ R, i ∈ pre ++ CellItem.annulus (.inr c) (first :: rest) :: post := by
    intro i hi
    rcases List.mem_append.1 (List.mem_filter.1 hi).1 with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  have hin : ∀ i ∈ pre ++ CellItem.annulus (.inr c) (first :: rest) :: post,
      i.annulusIndex ≠ some (.inr c) → i.closedInIndex = none → i ∈ R := by
    intro i hi h₁ h₂
    refine List.mem_filter.2 ⟨?_, (bne_some_inr _ _).2 (by simp [h₂])⟩
    simp only [List.mem_append, List.mem_cons] at hi ⊢
    rcases hi with hm | rfl | hm
    exacts [.inl hm, absurd rfl h₁, .inr hm]
  have hkey : s ∈ blocks.map Prod.fst := by
    rw [hblocks, List.map_fst_zip hlen.ge]
    exact hcirc.self_mem
  have hold : ∀ {q}, Odd q → ∀ {y}, y ∈ t.2 → q ∈ y.word.map Prod.fst → ∃ i ∈ R,
      i.modifyWord (fun w => w.flatMap (expandSlot s first blocks)) = y ∧
        q ∈ i.word.map Prod.fst ∧ q ≠ s := by
    intro q hodd y hy hqy
    rw [← hterm] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    refine ⟨i, hi, rfl, ?_⟩
    rw [word_modifyWord_flatMap, List.map_flatMap, List.mem_flatMap] at hqy
    obtain ⟨z, hz, hqz⟩ := hqy
    rw [expandSlot, List.map_cons, List.mem_cons] at hqz
    rcases hqz with rfl | hqz
    · by_cases hzs : z.1 = s
      · exfalso
        unfold cornerRelabel at hodd
        split at hodd
        · rw [if_pos hzs] at hodd
          exact Nat.not_even_iff_odd.2 hodd (heven _ List.mem_cons_self)
        · rename_i hlk
          rw [← map_fst_cornerLabels blocks first.2] at hkey
          obtain ⟨p, hp', hps⟩ := List.mem_map.1 hkey
          simpa [hps, hzs] using List.lookup_eq_none_iff.1 hlk p hp'
      · have e : (cornerRelabel s first blocks z).1 = z.1 := by
          unfold cornerRelabel
          split <;> simp [hzs]
        rw [e]
        exact ⟨List.mem_map_of_mem hz, hzs⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hqz
      have ha' := mem_flatMap_of_mem_blockAt ha
      rw [List.flatMap, hblocks, List.map_snd_zip hlen.le, hflat] at ha'
      exact absurd (heven a.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem ha')))
        (Nat.not_even_iff_odd.2 hodd)
  have hslot : ∀ {q}, Odd q → q ∈ itemSlots t.2 →
      q ∈ itemSlots (pre ++ CellItem.annulus (.inr c) (first :: rest) :: post) ∧ q ≠ s := by
    intro q hodd hq
    obtain ⟨y, hy, hqy⟩ := mem_itemSlots.1 hq
    obtain ⟨i, hi, -, hqi, hne⟩ := hold hodd hy hqy
    exact ⟨mem_itemSlots.2 ⟨i, hRg i hi, hqi⟩, hne⟩
  have himage : ∀ i ∈ R,
      i.modifyWord (fun w => w.flatMap (expandSlot s first blocks)) ∈ t.2 :=
    fun i hi => hterm ▸ List.mem_map_of_mem hi
  have hfst : ∀ z : ℕ × Option L, z.1 ≠ s → (cornerRelabel s first blocks z).1 = z.1 := by
    intro z hz
    unfold cornerRelabel
    split <;> simp [hz]
  refine ⟨fun a b hab => ?_, fun x hx hst q hq hodd y hy hqy => ?_,
    fun e z w hx hodd hz => ?_, fun w hw hlt hall => ?_⟩
  · rw [← hterm] at hab
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hab
    cases i <;> simp [CellItem.modifyWord] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hk.edge_mem _ _ (hRg _ hi)
  · obtain ⟨i, hi, rfl, hqi, -⟩ := hold hodd hy hqy
    have hsi := hk.stable x hx hst q hq hodd i (hRg i hi) hqi
    have hgrow : ∀ u : List (ℕ × Option L),
        u.length ≤ (u.flatMap (expandSlot s first blocks)).length := fun u => by
      induction u with
      | nil => simp
      | cons a u ih => simp [expandSlot]; omega
    cases i <;> simp [CellItem.isStable] at hsi <;>
      simp [CellItem.isStable, CellItem.modifyWord]
    exact hsi.trans (by simpa [List.length_flatMap] using hgrow _)
  · obtain ⟨hzg, hne⟩ := hslot hodd hz
    obtain ⟨v, w', hv, hvz⟩ := hk.first e z w hx hodd hzg
    have he : e ≠ .inr c := by
      rintro rfl
      exact Nat.not_even_iff_odd.2 hodd (even_of_annulus_pairList hx (by simp))
    have := himage _ (hin _ hv (by simp [CellItem.annulusIndex, he]) rfl)
    simp only [CellItem.modifyWord, List.flatMap_cons, expandSlot, List.cons_append] at this
    exact ⟨_, _, this, (hfst v (hvz ▸ hne)).trans hvz⟩
  · obtain ⟨v, hv, hvw⟩ := hk.small w hw hlt fun a ha =>
      ⟨(hall a ha).1, (hslot (hall a ha).1 (hall a ha).2).1⟩
    refine ⟨_, himage _ (hin _ hv (by simp [CellItem.annulusIndex]) rfl), ?_⟩
    rw [← hvw, List.map_flatMap, ← List.flatMap_singleton' (v.map Prod.fst), List.flatMap_map]
    refine List.flatMap_congr fun z hz => ?_
    have hzw : z.1 ∈ w.map Prod.fst := hvw ▸ List.mem_map_of_mem hz
    obtain ⟨ho, hzt⟩ := hall _ hzw
    rw [expandSlot, List.map_cons, hfst z (hslot ho hzt).2]
    refine congrArg (z.1 :: ·) (List.map_eq_nil_iff.2 ?_)
    unfold blockAt
    cases hlk : blocks.lookup z.1 with
    | none => rfl
    | some B =>
      obtain ⟨A₁, A₂, hb, -⟩ := List.lookup_eq_some_iff.1 hlk
      have hzB : (z.1, B) ∈ blocks := by simp [hb]
      refine List.forall₂_zip hfit (a := hasRoom (pairList l r) z.1) ?_ ?_
      · rw [List.zip_map_left]
        exact List.mem_map.2 ⟨(z.1, B), hzB, rfl⟩
      · rw [hasRoom_of_mem (isWellFormed_pairList hl hr).nodup_slots hw hzw]
        simpa [CellItem.isStable] using hlt

/-- Where an edge at a corner without brane of the pair comes from. -/
theorem exists_edge_of_mem_joinOpen (hl : l.IsNodal) (hr : r.IsNodal) {a b x : ℕ}
    (he : CellItem.edge a b ∈ joinOpen (pairList l r)) (hx : x = a ∨ x = b) (hodd : Odd x)
    (hn : braneAfter (pairList l r) x = none) :
    ∃ p q, CellItem.edge p q ∈ r ∧ a = 2 * p + 1 ∧ b = 2 * q + 1 := by
  rcases mem_joinOpen he with ⟨hm, -⟩ | ⟨o, p, q, e, hlk, hq⟩
  · rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨y, hy, hye⟩ := List.mem_map.1 hm <;>
      cases y <;> simp [CellItem.mapSlots, CellItem.mapIndex] at hye <;>
      obtain ⟨rfl, rfl⟩ := hye
    · exact ⟨_, _, hy, rfl, rfl⟩
    · rcases hx with rfl | rfl <;> exact absurd (even_two_mul _) (Nat.not_even_iff_odd.2 hodd)
  · obtain ⟨rfl, rfl⟩ : a = p ∧ b = q := by simpa using e
    have := lawfulBEq_sum (A := Fin α.numOpen) (B := Fin β.numOpen)
    obtain ⟨A₁, A₂, hA, -⟩ := List.lookup_eq_some_iff.1 hlk
    obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.1 (show (Sum.inr o, a) ∈
      (pairList l r).filterMap CellItem.openInIndex by simp [hA])
    cases y <;> simp [CellItem.openInIndex] at hyp
    obtain ⟨rfl, rfl⟩ := hyp
    have hw := isWellFormed_pairList hl hr
    rcases hx with rfl | rfl
    · exact absurd hn (hw.openIn_labels _ _ hy).2
    · exact absurd hn (hw.openOut_labels _ _ hq).2

/-- In a reduced cell a disc without room at the slot of a closed boundary has only that slot. -/
theorem IsReduced.mark_singleton (hr : r.IsNodal) (hred : r.IsReduced) {c : Fin β.numClosed}
    {s : ℕ} (hc : CellItem.closedIn c s ∈ r) {w : List (ℕ × Option L)}
    (hw : CellItem.disc w ∈ r) (hlt : w.length < 3) (hsw : s ∈ w.map Prod.fst) :
    w.map Prod.fst = [s] := by
  have hg := hr.isWellFormed
  have hpos : 0 < w.length := List.length_pos_of_ne_nil (hg.disc_ne_nil w hw)
  rcases (show w.length = 1 ∨ w.length = 2 by omega) with h1 | h2
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 h1
    rw [List.map_cons, List.map_nil, List.mem_singleton] at hsw
    simp [hsw]
  exfalso
  obtain ⟨q, hqw, hqs⟩ : ∃ q ∈ w.map Prod.fst, q ≠ s := by
    obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.1 h2
    have hn := nodup_word hg.nodup_slots hw
    simp only [CellItem.word, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hn hsw ⊢
    rcases hsw with rfl | rfl
    · exact ⟨z₂.1, .inr rfl, Ne.symm hn.1⟩
    · exact ⟨z₁.1, .inl rfl, hn.1⟩
  have hnext : nextSlot r s = q := by
    obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.1 h2
    rw [nextSlot_of_mem hg.nodup_slots hw (by simpa [CellItem.word] using hsw)]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hsw hqw
    simp only [CellItem.word, List.map_cons, List.map_nil, List.formPerm_pair]
    rcases hsw with rfl | rfl <;> rcases hqw with rfl | rfl <;> simp_all
  have hss : s ∈ itemSlots r := hg.end_mem_slots hc List.mem_cons_self
  rcases (hg.step_of_none hss (hg.closedIn_labels _ _ hc).2).2 with
    ⟨p₁, p₂, he, hpq⟩ | ⟨c', hc'⟩
  · have key : ∀ p, (CellItem.edge q p ∈ r ∨ CellItem.edge p q ∈ r) → False := by
      intro p hp
      rcases hred q p hp _ hw hqw (by simpa [CellItem.isStable] using hlt) with hpw | ⟨hq1, -⟩
      · obtain ⟨e, he', hpe, hqe⟩ : ∃ e ∈ r, p ∈ e.ends ∧ e.ends.length = 2 := by
          rcases hp with h | h <;> exact ⟨_, h, by simp [CellItem.ends], rfl⟩
        have hps : p ≠ s := by
          rintro rfl
          obtain rfl := eq_of_mem_ends hg.nodup_ends he' hc hpe List.mem_cons_self
          simp [CellItem.ends] at hqe
        have hpq' : p ≠ q := by
          rintro rfl
          have hn := (List.nodup_flatten.1 hg.nodup_ends).1
          rcases hp with h | h <;>
            simpa [CellItem.ends] using hn _ (List.mem_map_of_mem h)
        obtain ⟨z₁, z₂, rfl⟩ := List.length_eq_two.1 h2
        simp only [CellItem.word, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hpw hqw hsw
        omega
      · have hs' : s ∈ w.map Prod.fst := hsw
        simp only [CellItem.word] at hq1
        simp [hq1] at hs'
        exact hqs hs'.symm
    rw [hnext] at hpq
    rcases hpq with rfl | rfl
    exacts [key _ (.inl he), key _ (.inr he)]
  · rw [hnext] at hc'
    refine hqs (hg.closed_face_unique _ _ hc _ _ hc' ?_).symm
    have e : boundaryStep r s = q := by
      rw [boundaryStep_apply, hnext,
        oppositeEnd_of_mem_ends hg.nodup_ends hc' List.mem_cons_self]
      simp [CellItem.ends]
    exact e ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- A component with room is no closed boundary. -/
theorem closedInIndex_eq_none {W CI OI OO : Type} {x : CellItem L W CI OI OO}
    (h : x.isStable = true) : x.closedInIndex = none := by
  cases x <;> first | rfl | simp [CellItem.isStable] at h

namespace IsGlueState

variable {c : Fin β.numClosed} {cs : List (Fin β.numClosed)} {G : List (PairItem α β γ)}
  (h : IsGlueState l r (c :: cs) G) (hcomp : KeepsComponents l r G)
include h hcomp

/-- A component with room of the second cell keeps it at a slot that stays. -/
theorem exists_stable_item {q : ℕ} (hq : 2 * q + 1 ∈ itemSlots G)
    {x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)}
    (hx : x ∈ r) (hqx : q ∈ x.word.map Prod.fst) (hxs : x.isStable = true) :
    ∃ i ∈ G, i.isStable = true ∧ i.annulusIndex ≠ some (.inr c) ∧
      2 * q + 1 ∈ i.word.map Prod.fst := by
  obtain ⟨i, hi, hqi⟩ := mem_itemSlots.1 hq
  refine ⟨i, hi, hcomp.stable _ (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)) ?_ _ ?_
    (odd_two_mul_add_one q) i hi hqi, fun e => ?_, hqi⟩
  · cases x <;> simp [CellItem.isStable] at hxs <;>
      simp [CellItem.isStable, CellItem.mapSlots, CellItem.mapIndex, hxs]
  · rw [word_mapSlots_mapIndex, List.map_map]
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hqx
    exact List.mem_map.2 ⟨z, hz, rfl⟩
  · cases i <;> simp [CellItem.annulusIndex] at e
    subst e
    exact Nat.not_even_iff_odd.2 (odd_two_mul_add_one q)
      (even_of_annulus_pairList (h.annulus_mem _ _ hi) hqi)

omit h in
/-- A small disc of the second cell stays while its slots stay. -/
theorem exists_small_disc {w : List (ℕ × Option L)} (hw : CellItem.disc w ∈ r) (hlt : w.length < 3)
    (hall : ∀ a ∈ w.map Prod.fst, 2 * a + 1 ∈ itemSlots G) :
    ∃ v, CellItem.disc v ∈ G ∧ v.map Prod.fst = (w.map Prod.fst).map (2 * · + 1) := by
  obtain ⟨v, hv, e⟩ := hcomp.small (w.map (Prod.map (2 * · + 1) id))
    (List.mem_append_left _ (List.mem_map.2 ⟨_, hw, rfl⟩)) (by simpa using hlt) (by
      intro a ha
      rw [List.map_map] at ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      exact ⟨odd_two_mul_add_one _, hall _ (List.mem_map_of_mem hz)⟩)
  exact ⟨v, hv, e.trans (by simp [Function.comp_def])⟩

/-- An edge of a reduced second cell from a component with room leads to one, or from the marked
point of an annulus to a disc with one slot. -/
theorem far_end_cases (hr : r.IsNodal) (hred : r.IsReduced) {p q : ℕ}
    (he : CellItem.edge p q ∈ r ∨ CellItem.edge q p ∈ r) (hp : 2 * p + 1 ∈ itemSlots G)
    (hq : 2 * q + 1 ∈ itemSlots G)
    (hps : ∃ y ∈ G, y.isStable = true ∧ 2 * p + 1 ∈ y.word.map Prod.fst) :
    (∃ y ∈ G, y.isStable = true ∧ y.annulusIndex ≠ some (.inr c) ∧
      2 * q + 1 ∈ y.word.map Prod.fst) ∨
      ((∃ lb, CellItem.disc [(2 * q + 1, lb)] ∈ G) ∧
        ∃ i z w, CellItem.annulus (.inl i) (z :: w) ∈ G ∧ z.1 = 2 * p + 1) := by
  have hqr : q ∈ itemSlots r := by
    rcases he with he' | he' <;>
      exact hr.isWellFormed.end_mem_slots he' (by simp [CellItem.ends])
  obtain ⟨x, hx, hqx⟩ := mem_itemSlots.1 hqr
  cases hxs : x.isStable with
  | true => exact .inl (h.exists_stable_item hcomp hq hx hqx hxs)
  | false =>
    obtain ⟨w, rfl⟩ : ∃ w, x = CellItem.disc w := by
      cases x <;> simp [CellItem.word, CellItem.isStable] at hqx hxs ⊢
    have hlt : w.length < 3 := by simpa [CellItem.isStable] using hxs
    rcases hred q p he.symm _ hx hqx hxs with hpw | ⟨hw1, i, z, u, hann, rfl⟩
    · exfalso
      have hpq : p ≠ q := by
        rintro rfl
        have hn := (List.nodup_flatten.1 hr.isWellFormed.nodup_ends).1
        rcases he with h' | h' <;>
          simpa [CellItem.ends] using hn _ (List.mem_map_of_mem h')
      obtain ⟨v, hv, hvw⟩ := exists_small_disc hcomp hx hlt fun a ha => by
        have hsub : [p, q] ⊆ w.map Prod.fst :=
          List.cons_subset.2 ⟨hpw, List.cons_subset.2 ⟨hqx, List.nil_subset _⟩⟩
        have := (List.subperm_of_subset (l₁ := [p, q]) (by simp [hpq]) hsub).perm_of_length_le
          (by simp; omega)
        obtain rfl | rfl : a = p ∨ a = q := by simpa using this.mem_iff.2 ha
        exacts [hp, hq]
      obtain ⟨j, hj, hjs, hjp⟩ := hps
      have hpv : 2 * p + 1 ∈ (CellItem.disc v : PairItem α β γ).word.map Prod.fst := by
        rw [CellItem.word, hvw]
        exact List.mem_map_of_mem hpw
      obtain rfl := eq_of_mem_word (by
        simpa [itemSlots, List.map_flatMap] using h.wellFormed.nodup_slots) hj hv hjp hpv
      have e := congrArg List.length hvw
      simp at e
      simp [CellItem.isStable] at hjs
      omega
    · right
      simp only [CellItem.word] at hw1
      obtain ⟨v, hv, hvw⟩ := exists_small_disc hcomp hx hlt fun a ha => by
        rw [hw1, List.mem_singleton] at ha
        exact ha ▸ hq
      rw [hw1] at hvw
      obtain ⟨v₁, rfl, hv₁⟩ : ∃ v₁, v = [v₁] ∧ v₁.1 = 2 * q + 1 := by
        simpa [List.map_eq_cons_iff, and_assoc] using hvw
      have hannp : CellItem.annulus (Sum.inl i) ((z :: u).map (Prod.map (2 * · + 1) id)) ∈
          pairList l r := List.mem_append_left _ (List.mem_map.2 ⟨_, hann, rfl⟩)
      rw [List.map_cons] at hannp
      obtain ⟨v₂, u', hv₂, e₂⟩ := hcomp.first _ _ _ hannp (odd_two_mul_add_one _) hp
      exact ⟨⟨v₁.2, hv₁ ▸ hv⟩, i, v₂, u', hv₂, e₂⟩

/-- The mark of the next boundary is on a component with room or alone on its disc. -/
theorem mark_cases (hr : r.IsNodal) (hred : r.IsReduced) {s : ℕ}
    (hs : ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s) :
    (∃ y ∈ G, y.isStable = true ∧ y.annulusIndex ≠ some (.inr c) ∧ s ∈ y.word.map Prod.fst) ∨
      ∃ lb, CellItem.disc [(s, lb)] ∈ G := by
  have hsg := h.wellFormed.end_mem_slots (h.closedIn_of_lookup hr List.mem_cons_self hs)
    List.mem_cons_self
  obtain ⟨s₀, rfl, hc₀⟩ := exists_of_lookup_closedInIndex l r hs
  obtain ⟨y, hy, hyc⟩ := List.mem_filterMap.1 hc₀
  cases y <;> simp [CellItem.closedInIndex] at hyc
  obtain ⟨rfl, rfl⟩ := hyc
  rename_i s₀
  obtain ⟨x, hx, hsx⟩ := mem_itemSlots.1 (hr.isWellFormed.end_mem_slots hy List.mem_cons_self)
  cases hxs : x.isStable with
  | true => exact .inl (h.exists_stable_item hcomp hsg hx hsx hxs)
  | false =>
    obtain ⟨w, rfl⟩ : ∃ w, x = CellItem.disc w := by
      cases x <;> simp [CellItem.word, CellItem.isStable] at hsx hxs ⊢
    have hlt : w.length < 3 := by simpa [CellItem.isStable] using hxs
    have hw1 := hred.mark_singleton hr hy hx hlt hsx
    obtain ⟨v, hv, hvw⟩ := exists_small_disc hcomp hx hlt fun a ha => by
      rw [hw1, List.mem_singleton] at ha
      exact ha ▸ hsg
    rw [hw1] at hvw
    obtain ⟨v₁, rfl, hv₁⟩ : ∃ v₁, v = [v₁] ∧ v₁.1 = 2 * s₀ + 1 := by
      simpa [List.map_eq_cons_iff, and_assoc] using hvw
    exact .inr ⟨v₁.2, hv₁ ▸ hv⟩

end IsGlueState

/-- **What a state gives, moved up by two**, when the second cell is reduced. -/
theorem IsGlueState.exists_isSplitGlue (hl : l.IsNodal) (hr : r.IsNodal)
    (hred : r.IsReduced) {c : Fin β.numClosed} {cs : List (Fin β.numClosed)}
    {G : List (PairItem α β γ)} (h : IsGlueState l r (c :: cs) G)
    (hcomp : KeepsComponents l r G)
    (hcs : (c :: cs).Nodup) :
    ∃ pre post first rest s, G.map (mapSlots (· + 2)) =
        pre ++ .annulus (.inr c) (first :: rest) :: post ∧
      ((G.map (mapSlots (· + 2))).filterMap CellItem.closedInIndex).lookup (.inr c) = some s ∧
      IsGlueReady c (G.map (mapSlots (· + 2))) ∧
      ∃ R C, R = ((pre ++ post).filter fun x =>
          (x.closedInIndex.map Prod.fst) != some (Sum.inr c)) ∧
        IsSplitGlue (.inr c) first rest (.inr c) s R C ∧
        (∀ a b, (CellItem.edge a b ∈ R ∨ CellItem.edge b a ∈ R) → (a ∈ C ∨ b ∈ C) →
          a ∈ stableSlots R → b ∈ stableSlots R ∨
            ((∃ lb, CellItem.disc [(b, lb)] ∈ R) ∧
              ∃ i z w, CellItem.annulus i (z :: w) ∈ R ∧ z.1 = a)) ∧
        (s ∈ stableSlots R ∨ ∃ lb, CellItem.disc [(s, lb)] ∈ R) := by
  obtain ⟨hready, s, hs, hsG, hC⟩ := h.isGlueReady hr hcs
  obtain ⟨pre, x, post, rfl, hxc, hpp⟩ := exists_split_index CellItem.annulusIndex
    hready.nodup_annulus (v := Sum.inr c)
    (h.annulus_perm.mem_iff.2 (List.mem_append_right _ (by simp)))
  obtain ⟨w, rfl⟩ : ∃ w, CellItem.annulus (.inr c) w = x := by
    cases x <;> simp [CellItem.annulusIndex] at hxc
    exact ⟨_, by rw [hxc]⟩
  set G := pre ++ CellItem.annulus (Sum.inr c) w :: post with hGdef
  have hann : CellItem.annulus (.inr c) w ∈ G := by simp [hGdef]
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, w = first :: rest :=
    List.exists_cons_of_ne_nil (h.wellFormed.annulus_ne_nil _ _ hann)
  have heven : ∀ a ∈ (first :: rest).map Prod.fst, Even a :=
    fun a ha => even_of_annulus_pairList (h.annulus_mem _ _ hann) ha
  have hclosed := h.closedIn_of_lookup hr List.mem_cons_self hs
  have hcirc := h.circle c List.mem_cons_self s hs
  set C := circleCorners (pairList l r) s with hCdef
  have hpl := isWellFormed_pairList hl hr
  -- the items other than the annulus and the closed boundary
  obtain ⟨P, y, Q, hPQ, hyc, hPQc⟩ := exists_split_index
    (fun x : PairItem α β γ => x.closedInIndex.map Prod.fst) (g := pre ++ post) (v := Sum.inr c)
    (by
      refine (List.map_filterMap ▸ hready.nodup_closedIn).sublist ?_
      exact (List.Sublist.append (List.Sublist.refl pre) (List.sublist_cons_self _ _)).filterMap _)
    (List.mem_filterMap.2 ⟨CellItem.closedIn (.inr c) s, by
      simpa [hGdef] using hclosed, rfl⟩)
  set R₀ := (pre ++ post).filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c)
    with hR₀def
  have hR₀ : R₀ = P ++ Q := by
    rw [hR₀def, hPQ, List.filter_append,
      List.filter_cons_of_neg (by simp [(bne_some_inr_false _ _).2 hyc]),
      List.filter_eq_self.2 fun a ha => (bne_some_inr _ _).2 (hPQc a (List.mem_append_left _ ha)),
      List.filter_eq_self.2 fun a ha => (bne_some_inr _ _).2 (hPQc a (List.mem_append_right _ ha))]
  obtain rfl : y = CellItem.closedIn (.inr c) s := by
    have hym : y ∈ G := by
      have : y ∈ pre ++ post := by rw [hPQ]; simp
      simp only [hGdef, List.mem_append, List.mem_cons] at this ⊢
      tauto
    cases y <;> simp [CellItem.closedInIndex] at hyc
    subst hyc
    obtain rfl := Option.some.inj
      ((lookup_of_mem_closedIn hr (h.closedIn_mem _ _ hym)).symm.trans hs)
    rfl
  have hperm : G.Perm (withCircle (Sum.inr c) first rest (Sum.inr c) s R₀) := by
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [hPQ, hR₀]
    exact List.perm_middle
  have hsub : ∀ {i}, i ∈ R₀ → i ∈ G := fun hi =>
    hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
  have hmemR : ∀ {i : PairItem α β γ}, i ∈ G → i.annulusIndex ≠ some (.inr c) →
      i.closedInIndex = none → i ∈ R₀ := by
    intro i hi h₁ h₂
    rcases List.mem_cons.1 (hperm.mem_iff.1 hi) with rfl | hi
    · exact absurd rfl h₁
    rcases List.mem_cons.1 hi with rfl | hi
    · cases h₂
    · exact hi
  have hnone : ∀ x ∈ C, braneAfter (pairList l r) x = none := fun x hx => by
    have hcp := h.closedIn_mem _ _ hclosed
    have hss := hpl.end_mem_slots hcp List.mem_cons_self
    refine ((isCircleList_circleCorners hpl hss).forall_mem
      (P := fun x => x ∈ itemSlots (pairList l r) ∧ braneAfter (pairList l r) x = none)
      ⟨hss, (hpl.closedIn_labels _ _ hcp).2⟩
      (fun x ⟨h₁, h₂⟩ => ⟨hpl.boundaryStep_mem h₁, (hpl.step_of_none h₁ h₂).1⟩) x hx).2
  -- the shift
  set f : ℕ → ℕ := (· + 2) with hfdef
  have hf : Function.Injective f := fun a b e => by simpa [hfdef] using e
  have hmap : ∀ g : List (PairItem α β γ), g.map (fun x => (x.mapSlots f).mapIndex id id id id) =
      g.map (mapSlots f) := fun g => List.map_congr_left fun x _ => by cases x <;> rfl
  have hwf : IsWellFormed (G.map (mapSlots f)) := hmap G ▸
    isWellFormed_map hf id id id id G h.wellFormed
  have hstep : ∀ a, boundaryStep (G.map (mapSlots f)) (f a) = f (boundaryStep G a) := fun a => by
    rw [← hmap G, boundaryStep_apply, nextSlot_map hf, oppositeEnd_map hf]
    rfl
  have hC' : IsCircleList (boundaryStep (G.map (mapSlots f))) (f s) (C.map f) := by
    refine ⟨?_, hcirc.nodup.map hf, fun x hx => ?_⟩
    · obtain ⟨C₁, hC₁⟩ := hcirc.head
      exact ⟨C₁.map f, by rw [hC₁, List.map_cons]⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [hstep, hcirc.step a ha, formPerm_map_apply hf]
  have hclosedmap : (G.map (mapSlots f)).filterMap CellItem.closedInIndex =
      (G.filterMap CellItem.closedInIndex).map (Prod.map id f) := by
    rw [List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun y _ => by cases y <;> rfl
  have hnc : (((G.map (mapSlots f)).filterMap CellItem.closedInIndex).map Prod.fst).Nodup := by
    rw [hclosedmap, List.map_map]
    exact hready.nodup_closedIn
  have hlook : ((G.map (mapSlots f)).filterMap CellItem.closedInIndex).lookup (Sum.inr c) =
      some (f s) := by
    have := lawfulBEq_sum (A := Fin α.numClosed) (B := Fin β.numClosed)
    exact lookup_eq_some_of_mem hnc (p := (Sum.inr c, f s))
      (List.mem_filterMap.2 ⟨_, List.mem_map_of_mem hclosed, rfl⟩)
  have hdis : ∀ x ∈ C, x ∉ (first :: rest).map Prod.fst := fun x hx hm =>
    Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs hx) (heven x hm)
  have hperm' : (G.map (mapSlots f)).Perm (withCircle (Sum.inr c) (Prod.map f id first)
      (rest.map (Prod.map f id)) (Sum.inr c) (f s) (R₀.map (mapSlots f))) :=
    hperm.map _
  have hdis' : ∀ x ∈ C.map f, x ∉ (Prod.map f id first :: rest.map (Prod.map f id)).map
      Prod.fst := by
    intro x hx hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    rw [← List.map_cons (f := Prod.map f id), List.map_map] at hm
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    exact hdis a ha (hf e ▸ List.mem_map_of_mem hz)
  have hword : ∀ y : PairItem α β γ, (y.mapSlots f).word = y.word.map (Prod.map f id) :=
    fun y => by cases y <;> rfl
  have hst : ∀ {a}, f a ∈ stableSlots (R₀.map (mapSlots f)) ↔
      ∃ i ∈ R₀, i.isStable = true ∧ a ∈ i.word.map Prod.fst := by
    intro a
    unfold stableSlots
    constructor
    · intro ha
      obtain ⟨z, hz, e⟩ := List.mem_map.1 ha
      obtain ⟨i, hi, hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨hi, hs₀⟩ := List.mem_filter.1 hi
      obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.1 hi
      rw [hword] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.1 hz
      exact ⟨i₀, hi₀, by rwa [isStable_mapSlots] at hs₀, List.mem_map.2 ⟨z₀, hz₀, hf e⟩⟩
    · rintro ⟨i, hi, hs₀, ha⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      exact List.mem_map.2 ⟨Prod.map f id z, List.mem_flatMap.2 ⟨_, List.mem_filter.2
        ⟨List.mem_map_of_mem hi, by rwa [isStable_mapSlots]⟩,
        by rw [hword]; exact List.mem_map_of_mem hz⟩, rfl⟩
  refine ⟨pre.map (mapSlots f), post.map (mapSlots f), Prod.map f id first,
    rest.map (Prod.map f id), f s, ?_, hlook, ⟨hwf.nodup_slots, hwf.ends_perm, ?_, hnc, ?_⟩,
    R₀.map (mapSlots f), C.map f, ?_, ⟨hwf.perm hperm', ?_, hdis', ?_⟩, ?_, ?_⟩
  · simp [hGdef, CellItem.mapSlots]
  · rw [List.filterMap_map]
    convert hready.nodup_annulus using 1
    exact List.filterMap_congr fun y _ => by cases y <;> rfl
  · intro s' w' hs' hw' x hx
    obtain rfl := Option.some.inj (hlook.symm.trans hs')
    rw [(isCircleList_circleCorners hwf (hwf.end_mem_slots (List.mem_map_of_mem hclosed)
      List.mem_cons_self)).eq hC'] at hx
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hw'
    cases y <;> simp [CellItem.mapSlots] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    intro hm
    rw [List.map_map] at hm
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    exact Nat.not_even_iff_odd.2 (odd_of_mem_circleCorners hs ha)
      (even_of_annulus_pairList (h.annulus_mem _ _ hy) (hf e ▸ List.mem_map_of_mem hz))
  · rw [hR₀def, ← List.map_append, List.filter_map]
    refine congrArg _ (List.filter_congr fun y _ => ?_)
    cases y <;> rfl
  · obtain ⟨hnext, hopp, -⟩ := hwf.perm_data hperm'
    rwa [boundaryStep, hnext, hopp]
  · intro a ha
    replace ha := ((hperm'.flatMap_right CellItem.word).map Prod.fst).mem_iff.2 ha
    obtain ⟨y, hy, hay⟩ := mem_itemSlots.1 ha
    obtain ⟨y₀, -, rfl⟩ := List.mem_map.1 hy
    rw [hword, List.map_map] at hay
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hay
    simp [hfdef]
  · intro a' b' he hab hast
    obtain ⟨a, b, rfl, rfl, he₀⟩ : ∃ a b, a' = f a ∧ b' = f b ∧
        (CellItem.edge a b ∈ R₀ ∨ CellItem.edge b a ∈ R₀) := by
      rcases he with he | he <;> obtain ⟨y, hy, e⟩ := List.mem_map.1 he <;>
        cases y <;> simp [CellItem.mapSlots] at e
      · exact ⟨_, _, e.1.symm, e.2.symm, .inl hy⟩
      · exact ⟨_, _, e.2.symm, e.1.symm, .inr hy⟩
    rw [List.mem_map_of_injective hf, List.mem_map_of_injective hf] at hab
    obtain ⟨p, q, her, rfl, rfl⟩ : ∃ p q, (CellItem.edge p q ∈ r ∨ CellItem.edge q p ∈ r) ∧
        a = 2 * p + 1 ∧ b = 2 * q + 1 := by
      have hodd : ∀ x ∈ C, Odd x := fun x hx => odd_of_mem_circleCorners hs hx
      rcases he₀ with he₀ | he₀ <;> rcases hab with hx | hx
      all_goals
        obtain ⟨p, q, hpq, e₁, e₂⟩ := exists_edge_of_mem_joinOpen hl hr
          (hcomp.edge_mem _ _ (hsub he₀)) (by first | exact .inl rfl | exact .inr rfl)
          (hodd _ hx) (hnone _ hx)
        first
          | exact ⟨p, q, .inl hpq, e₁, e₂⟩
          | exact ⟨q, p, .inr hpq, e₂, e₁⟩
    obtain ⟨hpg, hqg⟩ : 2 * p + 1 ∈ itemSlots G ∧ 2 * q + 1 ∈ itemSlots G := by
      rcases he₀ with he₀ | he₀ <;>
        exact ⟨h.wellFormed.end_mem_slots (hsub he₀) (by simp [CellItem.ends]),
          h.wellFormed.end_mem_slots (hsub he₀) (by simp [CellItem.ends])⟩
    obtain ⟨j, hj, hjs, hjp⟩ := hst.1 hast
    rcases h.far_end_cases hcomp hr hred her hpg hqg ⟨j, hsub hj, hjs, hjp⟩ with
      ⟨i, hi, his, hic, hqi⟩ | ⟨⟨lb, hb⟩, i, z, w, hw, hz⟩
    · exact .inl (hst.2 ⟨i, hmemR hi hic (closedInIndex_eq_none his), his, hqi⟩)
    · exact .inr ⟨⟨lb, List.mem_map.2 ⟨_, hmemR hb (by simp [CellItem.annulusIndex]) rfl, rfl⟩⟩,
        .inl i, Prod.map f id z, w.map (Prod.map f id),
        List.mem_map.2 ⟨_, hmemR hw (by simp [CellItem.annulusIndex]) rfl, rfl⟩, congrArg f hz⟩
  · rcases h.mark_cases hcomp hr hred hs with ⟨i, hi, his, hic, hsi⟩ | ⟨lb, hb⟩
    · exact .inl (hst.2 ⟨i, hmemR hi hic (closedInIndex_eq_none his), his, hsi⟩)
    · exact .inr ⟨lb, List.mem_map.2 ⟨_, hmemR hb (by simp [CellItem.annulusIndex]) rfl, rfl⟩⟩

end ChainFactorization.CellList
