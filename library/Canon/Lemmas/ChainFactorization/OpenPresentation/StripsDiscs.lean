/-
Surfaces without outgoing boundaries as strips followed by discs.
-/
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.Lemmas.ChainFactorization.Cellular.StableRepresentatives
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscLists
import Canon.Lemmas.ChainFactorization.OpenPresentation.SurfaceTags

/-!
# Strips and discs

Let the surface be made of discs with edges between them, and let all its boundaries be open and
incoming. Cut every edge and every boundary off at its slot. What remains are discs, and what is cut
off are strips. So up to a sign the chain of the surface is the composite of strips with discs.

## Main definitions

* `ChainFactorization.CellList.discs`: discs, whose slots are the incoming boundaries.
* `ChainFactorization.CellList.joined`: the discs with edges and boundaries at the slots.

## Main results

* `ChainFactorization.CellList.exists_strips_discs`: every chain of a cell is zero or, up to a sign,
  the composite of strips with discs. No strip joins two incoming boundaries, and none joins a disc
  with at most two slots to another disc.
-/

universe w u

namespace ChainFactorization

open CellItem
open CellList (glueChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

section Lists

/-- A list whose members have one of two forms is a list of members of the first form and one of the
second, up to the order. -/
theorem exists_perm_map_append {X S T : Type*} (f : S → X) (g : T → X) :
    ∀ l : List X, (∀ x ∈ l, x ∈ Set.range f ∨ x ∈ Set.range g) →
      ∃ (s : List S) (t : List T), l.Perm (s.map f ++ t.map g)
  | [], _ => ⟨[], [], .refl _⟩
  | x :: l, h => by
    obtain ⟨s, t, p⟩ := exists_perm_map_append f g l fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h x List.mem_cons_self
    · exact ⟨y :: s, t, p.cons _⟩
    · exact ⟨s, y :: t, (p.cons _).trans List.perm_middle.symm⟩

theorem filterMap_map_eq_map {X Y Z : Type*} (f : X → Option Y) (g : Z → X) (h : Z → Y)
    (hfg : ∀ z, f (g z) = some (h z)) (l : List Z) : (l.map g).filterMap f = l.map h := by
  rw [List.filterMap_map, ← List.filterMap_eq_map']
  exact List.filterMap_congr fun z _ => hfg z

/-- If the square of the cycle of a list fixes a member, then the list has at most two members. -/
theorem formPerm_apply_eq {v : List ℕ} (hv : v.Nodup) {x : ℕ} (hx : x ∈ v)
    (h : v.formPerm (v.formPerm x) = x) : v.length ≤ 2 ∧ ∀ y ∈ v, y ≠ x → v.formPerm x = y := by
  match v with
  | [] => simp at hx
  | [z] =>
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨by simp, fun y hy hyx => (hyx (List.mem_singleton.1 hy)).elim⟩
  | [z, t] =>
    refine ⟨le_rfl, fun y hy hyx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    obtain rfl | rfl := hx <;> obtain rfl | rfl := hy <;> simp_all
  | z :: t :: u :: r =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h' := List.formPerm_pow_apply_getElem _ hv 2 i hi
    rw [pow_two, Equiv.Perm.mul_apply, h, hv.getElem_inj_iff] at h'
    simp only [List.length_cons] at hi h'
    by_cases hi' : i + 2 < r.length + 1 + 1 + 1
    · rw [Nat.mod_eq_of_lt hi'] at h'
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega

end Lists

/-- Several discs with two slots and edges at them are absorbed. -/
theorem UpToSign.absorb_items {ι : Type*} (a b y : ι → ℕ) (la lb : ι → Option L)
    (x : ι → CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))
    (hx : ∀ i, b i ∈ (x i).ends) :
    ∀ (T : List ι) {l R : CellList α β}, l.IsNodal →
      l.Perm ((T.flatMap fun i =>
        [.disc [(a i, la i), (b i, lb i)], .edge (y i) (a i), x i]) ++ R) →
      UpToSign K d l (T.map (fun i => (x i).mapEnds fun z => if z = b i then y i else z) ++ R)
  | [], l, R, hl, p => .of_perm hl (by simpa using p)
  | i :: T, l, R, hl, p => by
    have h₁ := UpToSign.absorb (K := K) (d := d) (a := a i) (b := b i) (y := y i) (la := la i)
      (lb := lb i) hl (p.trans (by simp)) (D := .disc [(a i, la i), (b i, lb i)])
      (E := .edge (y i) (a i)) (x := x i)
      (R := (T.flatMap fun i => [.disc [(a i, la i), (b i, lb i)], .edge (y i) (a i), x i]) ++ R)
      (.inl rfl) (.inl rfl) (hx i)
    have h₂ := absorb_items a b y la lb x hx T h₁.1
      (R := (x i).mapEnds (fun z => if z = b i then y i else z) :: R) List.perm_middle.symm
    exact (h₁.trans h₂).trans (.of_perm h₂.1 (by simp [List.perm_middle]))

/-- A list of words without repetitions gives a permutation, whose cycles are the words. -/
theorem isCycleWords_prod_formPerm {X : Type*} [DecidableEq X] {W : List (List X)}
    (hW : W.flatten.Nodup) (h : ∀ u ∈ W, u ≠ []) : IsCycleWords (W.map List.formPerm).prod W :=
  ⟨hW, h, fun u hu i hi => by
    rw [prod_formPerm_apply_of_mem hW hu (List.getElem_mem hi),
      List.formPerm_apply_getElem _ ((List.nodup_flatten.1 hW).1 u hu)]⟩

namespace CellList

section Next

variable {l : CellList α β} (h : l.IsNodal)
include h

theorem IsNodal.hasEnd_unique {e : Fin α.numOpen ⊕ Fin β.numOpen} {a b : ℕ} (ha : l.HasEnd e a)
    (hb : l.HasEnd e b) : a = b := by
  obtain o | o := e
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map
      (h.openIn_perm.nodup_iff.2 (List.nodup_finRange _)) (x := (o, a)) (y := (o, b))
      (List.mem_filterMap.2 ⟨_, ha, rfl⟩) (List.mem_filterMap.2 ⟨_, hb, rfl⟩) rfl)
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map
      (h.openOut_perm.nodup_iff.2 (List.nodup_finRange _)) (x := (o, a)) (y := (o, b))
      (List.mem_filterMap.2 ⟨_, ha, rfl⟩) (List.mem_filterMap.2 ⟨_, hb, rfl⟩) rfl)

/-- Without closed boundaries and edges the next slots give a permutation of the open
boundaries. -/
theorem IsNodal.exists_next_eq (hα : α.numClosed = 0) (he : ∀ a b, edge a b ∉ l) :
    ∃ π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen),
      ∀ e a b, l.HasEnd e a → l.HasEnd (π e) b → l.next a = b := by
  choose f hf using h.exists_hasEnd
  let F : (Fin α.numOpen ⊕ Fin β.numOpen) ≃ {a // a ∈ l.slots} :=
    .ofBijective (fun e => ⟨f e, (hf e).mem_slots h⟩)
      ⟨fun e e' hee => by
        have hee : f e = f e' := congrArg Subtype.val hee
        exact (hf e).eq (hee ▸ hf e') h, fun ⟨a, ha⟩ => by
        obtain ⟨x, hx, hxa⟩ := h.exists_end ha
        suffices ∃ e, l.HasEnd e a from
          this.imp fun e h' => Subtype.ext (h.hasEnd_unique (hf e) h')
        cases x with
        | edge a b => exact absurd hx (he a b)
        | closedIn c => exact (Fin.cast hα c).elim0
        | openIn o b => exact ⟨.inl o, List.mem_singleton.1 hxa ▸ hx⟩
        | openOut o b => exact ⟨.inr o, List.mem_singleton.1 hxa ▸ hx⟩
        | _ => simp [ends] at hxa⟩
  let N : Equiv.Perm {a // a ∈ l.slots} := l.next.subtypePerm fun a =>
    ⟨fun ha => by simpa using next_symm_mem_of_nodup ha, h.next_mem_slots⟩
  refine ⟨F.symm.permCongr N, fun e a b ha hb => ?_⟩
  have key : F (F.symm.permCongr N e) = N (F e) := by simp [Equiv.permCongr_apply]
  rw [h.hasEnd_unique ha (hf e), h.hasEnd_unique hb (hf _)]
  exact (congrArg Subtype.val key).symm

end Next

variable (α γ) in
/-- All open boundaries. -/
def allEnds : List (Fin α.numOpen ⊕ Fin γ.numOpen) :=
  (List.finRange α.numOpen).map .inl ++ (List.finRange γ.numOpen).map .inr

theorem mem_allEnds (e : Fin α.numOpen ⊕ Fin γ.numOpen) : e ∈ allEnds α γ := by
  cases e <;> simp [allEnds]

theorem nodup_allEnds : (allEnds α γ).Nodup :=
  List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective, by simp⟩

/-- The ends of strips, each of which has an outgoing end. -/
def stripWords (T : List ((Fin α.numOpen ⊕ Fin γ.numOpen) × Fin γ.numOpen)) :
    List (List (Fin α.numOpen ⊕ Fin γ.numOpen)) :=
  T.map fun t => [.inr t.2, t.1]

section Strips

variable {T : List ((Fin α.numOpen ⊕ Fin γ.numOpen) × Fin γ.numOpen)}
  (hT : (stripWords T).flatten.Perm (allEnds α γ))
include hT

theorem exists_strip (e : Fin α.numOpen ⊕ Fin γ.numOpen) : ∃ t ∈ T, e = .inr t.2 ∨ e = t.1 := by
  obtain ⟨u, hu, h⟩ := List.mem_flatten.1 (hT.mem_iff.2 (mem_allEnds e))
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  exact ⟨t, ht, by simpa using h⟩

/-- Strips are discs, whose permutation exchanges the ends of every strip. -/
theorem exists_isDiscs_strips (hα : α.numClosed = 0) (hγ : γ.numClosed = 0)
    (hlab : ∀ t ∈ T, Sum.elim α.src γ.tgt t.1 = γ.src t.2 ∧
      Sum.elim α.tgt γ.src t.1 = γ.tgt t.2) :
    ∃ σ, (ofWords (stripWords T) [] : CellList α γ).IsDiscs σ 0 ∧
      ∀ t ∈ T, σ (.inr t.2) = t.1 ∧ σ t.1 = .inr t.2 := by
  have hn := hT.nodup_iff.2 nodup_allEnds
  have hW := isCycleWords_prod_formPerm hn fun u hu => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
    simp
  have hσ (t) (ht : t ∈ T) := hW.apply_getElem _ (List.mem_map_of_mem ht)
  have hσ' (t) (ht : t ∈ T) : ((stripWords T).map List.formPerm).prod (.inr t.2) = t.1 ∧
      ((stripWords T).map List.formPerm).prod t.1 = .inr t.2 :=
    ⟨by simpa using hσ t ht 0 (by simp), by simpa using hσ t ht 1 (by simp)⟩
  refine ⟨_, isDiscs_ofWords hα hγ hW (fun e => hT.mem_iff.2 (mem_allEnds e)) fun e => ?_, hσ'⟩
  obtain ⟨t, ht, rfl | rfl⟩ := exists_strip hT e
  · rw [(hσ' t ht).1, (hlab t ht).1]
    rfl
  · rw [(hσ' t ht).2, (hlab t ht).2]
    rfl

end Strips

section Discs

/-- A disc without or with marked points. -/
def component {W CI OI OO : Type} : L ⊕ List (ℕ × Option L) → CellItem L W CI OI OO
  | .inl m => freeDisc m
  | .inr w => disc w

variable (S : List (L ⊕ List (ℕ × Option L))) (slot : Fin γ.numOpen → ℕ)

/-- Discs whose marked points are incoming open boundaries. -/
def discs (β : OpenClosedBoundary L) : CellList γ β :=
  S.map component ++ (List.finRange γ.numOpen).map fun i => openIn i (slot i)

/-- An edge or an incoming open boundary at the slots. -/
def joint (α β : OpenClosedBoundary L) : (Fin α.numOpen ⊕ Fin γ.numOpen) × Fin γ.numOpen →
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)
  | (.inl o, i) => openIn o (slot i)
  | (.inr j, i) => edge (slot j) (slot i)

variable (T : List ((Fin α.numOpen ⊕ Fin γ.numOpen) × Fin γ.numOpen))

/-- Discs with edges and incoming open boundaries. -/
def joined (β : OpenClosedBoundary L) : CellList α β :=
  S.map component ++ T.map (joint slot α β)

variable {S slot T}

theorem word_joint (t) : (joint slot α β t).word = [] := by
  obtain ⟨o | j, i⟩ := t <;> rfl

theorem flatMap_ends_component : (S.map component : CellList α β).flatMap ends = [] :=
  List.flatMap_eq_nil_iff.2 (by
    rintro _ hx
    obtain ⟨c | c, -, rfl⟩ := List.mem_map.1 hx <;> rfl)

theorem filterMap_openInIndex_component :
    (S.map component : CellList α β).filterMap openInIndex = [] :=
  List.filterMap_eq_nil_iff.2 (by
    rintro _ hx
    obtain ⟨c | c, -, rfl⟩ := List.mem_map.1 hx <;> rfl)

theorem mem_joined {x} : x ∈ joined S slot T β ↔
    (∃ c ∈ S, component c = x) ∨ ∃ t ∈ T, joint slot α β t = x := by
  simp [joined]

theorem mem_discs {x} : x ∈ discs S slot β ↔
    (∃ c ∈ S, component c = x) ∨ ∃ i, openIn i (slot i) = x := by
  simp [discs]

theorem slots_discs : (discs S slot β).slots = (joined S slot T β).slots := by
  have h (c : L ⊕ List (ℕ × Option L)) : (component c : CellItem L (Fin β.numClosed)
      (Fin γ.numClosed) (Fin γ.numOpen) (Fin β.numOpen)).word = (component c : CellItem L
        (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)).word := by
    cases c <;> rfl
  have h' (i) : (openIn i (slot i) : CellItem L (Fin β.numClosed) (Fin γ.numClosed)
      (Fin γ.numOpen) (Fin β.numOpen)).word = [] := rfl
  have e {X : Type} (s : List X) : s.flatMap (fun _ => ([] : List (ℕ × Option L))) = [] :=
    List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  simp only [discs, joined, slots, List.flatMap_append, List.flatMap_map, h, h', word_joint, e]

theorem exists_component {a : ℕ} (ha : a ∈ (joined S slot T β).slots) :
    ∃ w, .inr w ∈ S ∧ a ∈ w.map Prod.fst := by
  obtain ⟨x, hx, hax⟩ := mem_slots.1 ha
  obtain ⟨c | w, hc, rfl⟩ | ⟨t, -, rfl⟩ := mem_joined.1 hx
  · simp [component, word] at hax
  · exact ⟨w, hc, hax⟩
  · simp [word_joint] at hax

theorem labels_discs (hn : (joined S slot T β).slots.Nodup) {a : ℕ}
    (ha : a ∈ (joined S slot T β).slots) :
    (discs S slot β).labelAfter a = (joined S slot T β).labelAfter a ∧
      (discs S slot β).labelBefore a = (joined S slot T β).labelBefore a := by
  obtain ⟨w, hw, haw⟩ := exists_component ha
  exact labels_eq_of_mem (m := discs S slot β) hn (slots_discs (T := T) ▸ hn)
    (mem_joined.2 (.inl ⟨_, hw, rfl⟩)) (mem_discs.2 (.inl ⟨_, hw, rfl⟩)) rfl haw

section Joined

variable (h : (joined S slot T β).IsNodal)
  (hs : (joined S slot T β).slots.Perm ((List.finRange γ.numOpen).map slot))
include h

/-- Every open boundary is at one strip. -/
theorem perm_allEnds (hslot : Function.Injective slot)
    (hs : (joined S slot T β).slots.Perm ((List.finRange γ.numOpen).map slot)) :
    (stripWords T).flatten.Perm (allEnds α γ) := by
  obtain ⟨u, v, p⟩ := exists_perm_map_append Sum.inl Sum.inr (stripWords T).flatten
    (by rintro (a | a) _ <;> simp)
  have hu : (u.map Sum.inl ++ v.map Sum.inr : List (Fin α.numOpen ⊕ Fin γ.numOpen)).filterMap
      Sum.getLeft? = u := by simp [List.filterMap_map, Function.comp_def]
  have hv : (u.map Sum.inl ++ v.map Sum.inr : List (Fin α.numOpen ⊕ Fin γ.numOpen)).filterMap
      Sum.getRight? = v := by simp [List.filterMap_map, Function.comp_def]
  refine p.trans (.append (.map _ ?_) (.map _ ?_))
  · rw [← hu]
    refine (p.filterMap Sum.getLeft?).symm.trans (.trans (.of_eq ?_) h.openIn_perm)
    rw [joined, List.filterMap_append, filterMap_openInIndex_component, List.nil_append, stripWords,
      ← List.flatMap_def, List.filterMap_flatMap, List.filterMap_map, List.map_filterMap,
      List.filterMap_eq_flatMap_toList]
    refine List.flatMap_congr fun t _ => ?_
    obtain ⟨t | t, i⟩ := t <;> rfl
  · rw [← List.map_perm_map_iff hslot, ← hv]
    refine ((p.filterMap Sum.getRight?).symm.map _).trans (.trans ?_ (h.ends_perm.trans hs))
    rw [joined, List.flatMap_append, flatMap_ends_component, List.nil_append, stripWords,
      ← List.flatMap_def, List.filterMap_flatMap, List.map_flatMap, List.flatMap_map]
    refine .flatMap_left _ fun t _ => ?_
    obtain ⟨t | t, i⟩ := t
    · exact .refl _
    · exact .swap _ _ _

variable (hb : ∀ i, (joined S slot T β).labelBefore (slot i) = some (γ.src i) ∧
  (joined S slot T β).labelAfter (slot i) = some (γ.tgt i))
include hb

theorem branes_joined {t} (ht : t ∈ T) :
    Sum.elim α.src γ.tgt t.1 = γ.src t.2 ∧ Sum.elim α.tgt γ.src t.1 = γ.tgt t.2 := by
  have hm := mem_joined (β := β) (S := S) (slot := slot).2 (.inr ⟨t, ht, rfl⟩)
  obtain ⟨o | j, i⟩ := t
  · have := h.openIn_labels o (slot i) hm
    rw [(hb i).1, (hb i).2] at this
    exact ⟨(Option.some.inj this.1).symm, (Option.some.inj this.2).symm⟩
  · have := h.edge_labels (slot j) (slot i) hm
    rw [(hb i).1, (hb i).2, (hb j).1, (hb j).2] at this
    exact ⟨Option.some.inj this.1, (Option.some.inj this.2).symm⟩

include hs in
theorem isNodal_discs (hα : α.numClosed = 0) (hγ : γ.numClosed = 0) (hβ : β.numClosed = 0)
    (hβ' : β.numOpen = 0) : (discs S slot β).IsNodal := by
  have hsl := slots_discs (S := S) (slot := slot) (T := T) (β := β)
  refine isNodal_of_local hγ hβ (hsl ▸ h.nodup_slots) ?_ ?_ ?_ (fun w hw => ?_) (fun z hz => ?_)
    (fun a b hab => ?_) (fun o a ha => ?_) fun o => (Fin.cast hβ' o).elim0
  · rw [hsl]
    refine .trans (.of_eq ?_) hs.symm
    rw [discs, List.flatMap_append, flatMap_ends_component, List.nil_append, List.flatMap_map,
      List.map_eq_flatMap]
    rfl
  · refine .of_eq ?_
    rw [discs, List.filterMap_append, filterMap_openInIndex_component, List.nil_append,
      List.filterMap_map, List.map_filterMap]
    simp [openInIndex]
  · rw [List.eq_nil_iff_forall_not_mem.2 (fun o => (Fin.cast hβ' o).elim0 :
        ∀ o, o ∉ List.finRange β.numOpen),
      List.eq_nil_iff_forall_not_mem.2 (fun o => (Fin.cast hβ' o).elim0 :
        ∀ o, o ∉ ((discs S slot β).filterMap openOutIndex).map Prod.fst)]
  · obtain ⟨c | c, hc, h'⟩ | ⟨i, h'⟩ := mem_discs.1 hw <;> cases h'
    exact h.disc_ne_nil _ (mem_joined.2 (.inl ⟨_, hc, rfl⟩))
  · obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨c | c, hc, rfl⟩ | ⟨i, rfl⟩ := mem_discs.1 hx
    · simp [component, word] at hz
    · exact h.corner_ne_none hα z (List.mem_flatMap.2 ⟨_, mem_joined.2 (.inl ⟨_, hc, rfl⟩), hz⟩)
    · simp [word] at hz
  · obtain ⟨c | c, -, h'⟩ | ⟨i, h'⟩ := mem_discs.1 hab <;> cases h'
  · obtain ⟨c | c, -, h'⟩ | ⟨i, h'⟩ := mem_discs.1 ha <;> cases h'
    obtain ⟨h₁, h₂⟩ := labels_discs h.nodup_slots
      (hs.mem_iff.2 (List.mem_map_of_mem (List.mem_finRange o)))
    rw [h₁, h₂]
    exact hb o

end Joined

/-- The item of an open boundary of the strips in the composite with the discs. -/
def gluedEnd (slot : Fin γ.numOpen → ℕ) (α β : OpenClosedBoundary L) :
    Fin α.numOpen ⊕ Fin γ.numOpen →
      CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)
  | .inl o => openIn o (2 * endSlot (β := γ) (.inl o))
  | .inr i => edge (2 * slot i + 1) (2 * endSlot (α := α) (.inr i))

theorem openGlue_strips_discs (hA : (discs S slot β).IsNodal) :
    openGlue (ofWords (stripWords T) [] : CellList α γ) (discs S slot β) =
      (S.map component).map (mapSlots (2 * · + 1)) ++
        (T.map (fun t => disc [(2 * endSlot (α := α) (.inr t.2), some (γ.src t.2)),
          (2 * endSlot t.1, some (Sum.elim α.tgt γ.src t.1))]) ++
            (allEnds α γ).map (gluedEnd slot α β)) := by
  have hA' (i) : inSlot (discs S slot β) i = some (slot i) :=
    hA.lookup_openIn (mem_discs.2 (.inr ⟨i, rfl⟩))
  rw [openGlue, ofWords, endItems, List.map_nil, List.nil_append, stripWords, List.map_map,
    List.filterMap_append, List.filterMap_append, allEnds, List.map_append, List.map_map,
    List.map_map, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) (filterMap_map_eq_map _ _ _ (fun _ => by rfl) _)
    (congrArg₂ (· ++ ·) (filterMap_map_eq_map _ _ _ (fun _ => by rfl) _)
      (filterMap_map_eq_map _ _ _ (fun i => ?_) _)))
  · rw [discs, List.filterMap_append,
      filterMap_map_eq_map _ _ (mapSlots (2 * · + 1) ∘ component) (by rintro (c | c) <;> rfl)]
    simp [List.filterMap_map, Function.comp_def, glueRightItem]
  · simp [glueLeftItem, hA', gluedEnd]

/-- Strips followed by discs are the discs with the strips between them. -/
theorem upToSign_openGlue (hγ : γ.numClosed = 0)
    (hB : (ofWords (stripWords T) [] : CellList α γ).IsNodal) (hA : (discs S slot β).IsNodal)
    (hT : (stripWords T).flatten.Perm (allEnds α γ)) :
    UpToSign K d (openGlue (ofWords (stripWords T) [] : CellList α γ) (discs S slot β))
      ((joined S slot T β).map (mapSlots (2 * · + 1))) := by
  have h₁ := UpToSign.absorb_items (K := K) (d := d) (α := α) (β := β)
    (fun t : (Fin α.numOpen ⊕ Fin γ.numOpen) × Fin γ.numOpen => 2 * endSlot (α := α) (.inr t.2))
    (fun t => 2 * endSlot t.1) (fun t => 2 * slot t.2 + 1) (fun t => some (γ.src t.2))
    (fun t => some (Sum.elim α.tgt γ.src t.1)) (fun t => gluedEnd slot α β t.1)
    (by rintro ⟨o | o, i⟩ <;> simp [gluedEnd, ends]) T (hB.openGlue hγ hA)
    (R := (S.map component).map (mapSlots (2 * · + 1))) ?_
  · refine h₁.trans (.of_perm h₁.1 (List.perm_append_comm.trans (.of_eq ?_)))
    rw [joined, List.map_append, List.map_map (l := T)]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    obtain ⟨o | j, i⟩ := t
    · simp [gluedEnd, mapEnds, joint, mapSlots]
    · simp [gluedEnd, mapEnds, joint, mapSlots]
      omega
  · rw [openGlue_strips_discs hA]
    refine List.perm_append_comm.trans (.append_right _ ?_)
    have h₂ := hT.symm.map (gluedEnd slot α β)
    rw [stripWords, ← List.flatMap_def, List.map_flatMap] at h₂
    refine (h₂.append_left _).trans ?_
    rw [List.map_eq_flatMap]
    exact List.flatMap_append_perm _ _ _

end Discs

/-- A surface without outgoing boundaries whose list is stable is strips followed by discs. -/
theorem IsNodal.exists_strips_discs {l : CellList α β} (h : l.IsNodal) (hs : l.IsStable)
    (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (hβ' : β.numOpen = 0) :
    ∃ (γ : OpenClosedBoundary L) (B : CellList α γ) (A : CellList γ β) (σ : _) (π : _) (s : _)
      (ε : ℤˣ), γ.numClosed = 0 ∧ B.IsDiscs σ 0 ∧ A.IsDiscs π s ∧ (∀ e, σ e ≠ e ∧ σ (σ e) = e) ∧
        (∀ o, (σ (.inl o)).isRight) ∧
        (∀ a b, π (π (.inl a)) = .inl a → σ (.inr a) = .inr b → π (.inl a) = .inl b) ∧
          chainClass K d l =
            ((ε : ℤ) : K) • glueChain K d α γ β (chainClass K d B) (chainClass K d A) := by
  have hget (i : Fin l.slots.length) : l.slots.get i ∈ l.slots := List.get_mem _ _
  choose q hq using fun i => Option.ne_none_iff_exists'.1 (h.labelAfter_ne_none hα
    (next_symm_mem_of_nodup (hget i)))
  choose p hp using fun i => Option.ne_none_iff_exists'.1 (h.labelAfter_ne_none hα (hget i))
  let γ : OpenClosedBoundary L := ⟨0, l.slots.length, q, p⟩
  let slot : Fin γ.numOpen → ℕ := l.slots.get
  have hslot : Function.Injective slot := List.nodup_iff_injective_get.1 h.nodup_slots
  have hmem {a : ℕ} (ha : a ∈ l.slots) : ∃ i, slot i = a := List.mem_iff_get.1 ha
  obtain ⟨S, T, P⟩ := exists_perm_map_append component (joint slot α β) l fun x hx => by
    cases x with
    | freeDisc m => exact .inl ⟨.inl m, rfl⟩
    | disc w => exact .inl ⟨.inr w, rfl⟩
    | annulus c => exact (Fin.cast hβ c).elim0
    | edge a b =>
      obtain ⟨i, rfl⟩ := hmem (h.end_mem_slots hx (a := a) (by simp [ends]))
      obtain ⟨j, rfl⟩ := hmem (h.end_mem_slots hx (a := b) (by simp [ends]))
      exact .inr ⟨(.inr i, j), rfl⟩
    | closedIn c => exact (Fin.cast hα c).elim0
    | openIn o a =>
      obtain ⟨i, rfl⟩ := hmem (h.end_mem_slots hx (a := a) (by simp [ends]))
      exact .inr ⟨(.inl o, i), rfl⟩
    | openOut o => exact (Fin.cast hβ' o).elim0
  have hJ : (joined S slot T β).IsNodal := h.of_perm P
  have hslots : (joined S slot T β).slots.Perm ((List.finRange γ.numOpen).map slot) :=
    ((P.flatMap_right word).map Prod.fst).symm.trans (.of_eq (List.map_get_finRange l.slots).symm)
  have hb (i) : (joined S slot T β).labelBefore (slot i) = some (γ.src i) ∧
      (joined S slot T β).labelAfter (slot i) = some (γ.tgt i) := by
    obtain ⟨x, hx, hax⟩ := mem_slots.1 (hget i)
    obtain ⟨h₁, h₂⟩ := labels_eq_of_mem h.nodup_slots hJ.nodup_slots hx (P.mem_iff.1 hx) rfl hax
    exact ⟨h₂.trans (hq i), h₁.trans (hp i)⟩
  have hT := perm_allEnds hJ hslot hslots
  have hA := isNodal_discs hJ hslots hb hα rfl hβ hβ'
  obtain ⟨σ, hσ, hσT⟩ := exists_isDiscs_strips hT hα rfl fun t ht => branes_joined hJ hb ht
  have he (a b : ℕ) : edge a b ∉ discs S slot β := fun hab => by
    obtain ⟨c | c, -, h'⟩ | ⟨i, h'⟩ := mem_discs.1 hab <;> cases h'
  obtain ⟨π, hπ⟩ := hA.exists_next_eq rfl he
  obtain ⟨-, ε, hε⟩ := ((UpToSign.of_perm (K := K) (d := d) h P).trans (.of_rename hJ
    (f := (2 * · + 1)) fun a _ b _ hab => by simpa using hab)).trans
      ((upToSign_openGlue rfl hσ.isNodal hA hT).symm (hσ.isNodal.openGlue rfl hA))
  have hσe (e) : σ e ≠ e ∧ σ (σ e) = e := by
    obtain ⟨t, ht, h'⟩ := exists_strip hT e
    have hne : Sum.inr t.2 ≠ t.1 := by
      simpa using (List.nodup_flatten.1 (hT.nodup_iff.2 nodup_allEnds)).1 _ (List.mem_map_of_mem ht)
    obtain ⟨h₁, h₂⟩ := hσT t ht
    obtain rfl | rfl := h'
    · rw [h₁, h₂]
      exact ⟨hne.symm, rfl⟩
    · rw [h₂, h₁]
      exact ⟨hne, rfl⟩
  refine ⟨γ, _, discs S slot β, σ, π, _, ε, rfl, hσ, ⟨hA, he, hπ, rfl⟩, hσe, fun o => ?_,
    fun a b h₁ h₂ => ?_, ?_⟩
  · obtain ⟨t, ht, h' | h'⟩ := exists_strip hT (.inl o)
    · cases h'
    · rw [h', (hσT t ht).2]
      rfl
  · have hend (i) : (discs S slot β).HasEnd (.inl i) (slot i) := mem_discs.2 (.inr ⟨i, rfl⟩)
    obtain ⟨c, hc⟩ : ∃ c, π (.inl a) = .inl c := by
      cases hc : π (.inl a) with
      | inl c => exact ⟨c, rfl⟩
      | inr o => exact (Fin.cast hβ' o).elim0
    rw [hc] at h₁ ⊢
    have h₃ := hπ (.inl a) _ _ (hend a) (hc ▸ hend c)
    have h₄ := hπ (.inl c) _ _ (hend c) (h₁ ▸ hend a)
    obtain ⟨w, hw, haw⟩ := exists_component
      (hslots.mem_iff.2 (List.mem_map_of_mem (List.mem_finRange a)))
    have hwA : disc w ∈ discs S slot β := mem_discs.2 (.inl ⟨_, hw, rfl⟩)
    have hn := hA.nodup_slots
    have hwn : (w.map Prod.fst).Nodup := by
      rw [slots_eq_flatten, List.nodup_flatten] at hn
      exact hn.1 _ (List.mem_map.2 ⟨_, hwA, rfl⟩)
    have hF {x : ℕ} (hx : x ∈ w.map Prod.fst) :
        (discs S slot β).next x = (w.map Prod.fst).formPerm x := next_apply_of_mem_word hn hwA hx
    have hcw : slot c ∈ w.map Prod.fst := h₃ ▸ hF haw ▸ List.formPerm_mem_iff_mem.2 haw
    obtain ⟨hlen, hw₂⟩ := formPerm_apply_eq hwn haw (by rw [← hF haw, h₃, ← hF hcw, h₄])
    have hedge : edge (slot b) (slot a) ∈ l ∨ edge (slot a) (slot b) ∈ l := by
      obtain ⟨⟨t, i⟩, ht, h'⟩ := exists_strip hT (.inr a)
      have hm : joint slot α β (t, i) ∈ l := P.mem_iff.2 (mem_joined.2 (.inr ⟨_, ht, rfl⟩))
      obtain ⟨h₅, h₆⟩ := hσT _ ht
      obtain h' | rfl := h'
      · obtain rfl := Sum.inr_injective h'
        obtain rfl := h₅.symm.trans h₂
        exact .inl hm
      · obtain rfl := Sum.inr_injective (h₆.symm.trans h₂)
        exact .inr hm
    have hab : slot b ≠ slot a := fun h' => (hσe (.inr a)).1 (h₂.trans (congrArg _ (hslot h')))
    obtain hbw | ⟨-, c, -⟩ := hs w (P.mem_iff.2 (mem_joined.2 (.inl ⟨_, hw, rfl⟩)))
      (Nat.lt_succ_of_le (by simpa using hlen)) _ _ hedge haw
    · exact congrArg _ (hslot (h₃.symm.trans ((hF haw).trans (hw₂ _ hbw hab))))
    · exact (Fin.cast hβ c).elim0
  · rw [hε, glueChain_chainClass hσ.isNodal hA, glueSum_eq_chainClass K d rfl]

/-- Every chain of a cell without outgoing boundaries is zero or, up to a sign, the composite of
strips with discs, and no disc with at most two marked points has a strip to another disc. -/
theorem exists_strips_discs (l : CellList α β) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hβ' : β.numOpen = 0) : chainClass K d l = 0 ∨
      ∃ (γ : OpenClosedBoundary L) (B : CellList α γ) (A : CellList γ β) (σ : _) (π : _) (s : _)
        (ε : ℤˣ), γ.numClosed = 0 ∧ B.IsDiscs σ 0 ∧ A.IsDiscs π s ∧ (∀ e, σ e ≠ e ∧ σ (σ e) = e) ∧
          (∀ o, (σ (.inl o)).isRight) ∧
          (∀ a b, π (π (.inl a)) = .inl a → σ (.inr a) = .inr b → π (.inl a) = .inl b) ∧
            chainClass K d l =
              ((ε : ℤ) : K) • glueChain K d α γ β (chainClass K d B) (chainClass K d A) := by
  obtain h₀ | ⟨l', ⟨⟨h', hd⟩, hs⟩, u, hu⟩ :=
    cellClass_eq_zero_or_exists_isStable (K := K) (d := d) (m := l.degree d) l
  · exact .inl (by rw [chainClass, h₀, map_zero])
  · obtain ⟨γ, B, A, σ, π, s, ε, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      h'.exists_strips_discs (K := K) (d := d) hs hα hβ hβ'
    refine .inr ⟨γ, B, A, σ, π, s, u * ε, h₁, h₂, h₃, h₄, h₅, h₆, ?_⟩
    have h₈ : chainClass K d l = ((u : ℤ) : K) • chainClass K d l' := by
      rw [chainClass, chainClass, hd, hu, map_smul]
    rw [h₈, h₇, chains_smul_smul, Units.val_mul, Int.cast_mul]

end CellList

end ChainFactorization
