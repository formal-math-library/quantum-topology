import Canon.CobordismLow.DimensionOne.Proofs.Lists.Degeneracy
import Canon.CobordismLow.DimensionOne.Proofs.Lists.Renaming

/-!
# Used slabs and number of components of a family

The slabs in which some component of a family turns, and the number of its components. Maps of
levels do not increase the number of used slabs, and when they keep it every component keeps one
piece with the same turns, seen by the new levels.

## Main definitions

* `CobordismLow.DimensionOne.Lists.Family.usedSlabs`, `Family.size`: the slabs with a turn, and
  the number of components.

## Main results

* `CobordismLow.DimensionOne.Lists.Family.card_usedSlabs_pull_le`,
  `Family.size_pull_le`: maps do not raise these numbers.
* `CobordismLow.DimensionOne.Lists.Family.nonempty_hom_pull_of_fixed`: a map of levels which fixes
  the used slabs changes a family only up to renaming.
-/

open CategoryTheory

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' m m' : ℕ}

/-! ### Turns of pieces -/

/-- A turn of two sequences put one after the other is a turn of one of them or the slab between
them. -/
theorem mem_turns_append {A B : List (Crossing k α)} {x : ℕ} (h : x ∈ turns (A ++ B)) :
    x ∈ turns A ∨ x ∈ turns B ∨ ∃ hA : A ≠ [], x = (A.getLast hA).1.out := by
  induction A with
  | nil => exact Or.inr (Or.inl h)
  | cons p A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => exact Or.inl h
      | cons q B =>
        simp only [List.cons_append, List.nil_append, turns] at h
        split_ifs at h
        · exact Or.inr (Or.inl h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr (Or.inr ⟨by simp, rfl⟩)
          · exact Or.inr (Or.inl h)
    | cons q A =>
      have key : x ∈ turns (q :: A ++ B) →
          x ∈ turns (p :: q :: A) ∨ x ∈ turns B ∨
            ∃ hA : p :: q :: A ≠ [], x = ((p :: q :: A).getLast hA).1.out := fun h' ↦ by
        rcases ih h' with h' | h' | ⟨hA, rfl⟩
        · left
          simp only [turns]
          split_ifs
          · exact h'
          · exact List.mem_cons_of_mem _ h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨by simp, by simp⟩)
      simp only [List.cons_append, turns] at h
      split_ifs at h with hpq
      · exact key h
      · rcases List.mem_cons.1 h with rfl | h
        · left
          simp [turns, hpq]
        · exact key h

/-- The turns of the walk through given slabs are among these slabs. -/
theorem mem_of_mem_turns_expand {P : List ℕ} (hP : ∀ y ∈ P, y ≤ k + 1) {x : ℕ}
    (h : x ∈ turns (expand k P)) : x ∈ P := by
  induction P with
  | nil => simp [expand, turns] at h
  | cons u P ih =>
    cases P with
    | nil => simp [expand, turns] at h
    | cons v P =>
      have hu := hP u (by simp)
      have hv := hP v (by simp)
      rcases mem_turns_append h with h | h | ⟨hA, rfl⟩
      · rw [turns_eq_nil (s := decide (u < v)) fun p hp ↦ ?_] at h
        · simp at h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          exact sign_of_mem_straight hu hv hj
      · exact List.mem_cons_of_mem _ (ih (fun y hy ↦ hP y (List.mem_cons_of_mem _ hy)) h)
      · rw [(walk_straight () hu hv).out_getLast hA]
        simp

/-- The turns of a part are turns of the whole. -/
theorem mem_turns_of_mem_split {l c : List (Crossing k α)} (hc : c ∈ split l) {x : ℕ}
    (hx : x ∈ turns c) : x ∈ turns l := by
  induction l generalizing c with
  | nil => simp [split, cutAfter] at hc
  | cons p l ih =>
    cases l with
    | nil =>
      obtain rfl : c = [p] := by
        by_cases hp : IsEnd k p.1.out <;> simpa [split, cutAfter, hp] using hc
      exact hx
    | cons q l =>
      have hmem : x ∈ turns (q :: l) → x ∈ turns (p :: q :: l) := fun h ↦ by
        simp only [turns]
        split_ifs
        · exact h
        · exact List.mem_cons_of_mem _ h
      by_cases hp : IsEnd k p.1.out
      · have hsplit : split (p :: q :: l) = [p] :: split (q :: l) := by
          simp [split, cutAfter, hp]
        rw [hsplit, List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp [turns] at hx
        · exact hmem (ih hc hx)
      · cases e : split (q :: l) with
        | nil =>
          have := flatten_cutAfter (fun r : Crossing k α => decide (IsEnd k r.1.out)) (q :: l)
          rw [show cutAfter _ (q :: l) = split (q :: l) from rfl, e] at this
          simp at this
        | cons a t =>
          rw [split_cons hp e, List.mem_cons] at hc
          rcases hc with rfl | hc
          · have ha : a ≠ [] := ne_nil_of_mem_cutAfter (e ▸ List.mem_cons_self (l := t))
            obtain ⟨b, rfl⟩ : ∃ b, a = q :: b := by
              obtain ⟨r, b, rfl⟩ := List.exists_cons_of_ne_nil ha
              have := flatten_cutAfter (fun r : Crossing k α => decide (IsEnd k r.1.out)) (q :: l)
              rw [show cutAfter _ (q :: l) = split (q :: l) from rfl, e] at this
              simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at this
              exact ⟨b, by rw [this.1]⟩
            have hq : x ∈ turns (q :: b) → x ∈ turns (p :: q :: l) := fun h ↦
              hmem (ih (e ▸ List.mem_cons_self) h)
            simp only [turns] at hx
            split_ifs at hx with hpq
            · exact hq hx
            · rcases List.mem_cons.1 hx with rfl | hx
              · simp [turns, hpq]
              · exact hq hx
          · exact hmem (ih (e ▸ List.mem_cons_of_mem _ hc) hx)

/-- The slabs visited by a component are at most the top one. -/
theorem le_of_mem_path {up : Bool} {t : List ℕ} (h : Zigzag k up (startSlab k up) t) {x : ℕ}
    (hx : x ∈ path k up t) : x ≤ k + 1 := by
  simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | hx | rfl
  · cases up <;> simp [startSlab]
  · have := (h.mem_bounds hx).2
    omega
  · exact finish_le k up t

/-- A component seen by new levels, up to names. -/
theorem pullSeq_shape (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (hl : IsList l) :
    pullSeq θ (shape l) = word k' (startsUp l) ((turns l).map (slabMap θ)) := by
  obtain ⟨hz, hs⟩ := shape_eq_word hl
  rw [hs, word, pullSeq_expand θ fun x ↦ le_of_mem_path hz]
  simp [word, path, slabMap_startSlab, slabMap_finish]

/-- The turns of a piece are images of turns of the component, in inner slabs. -/
theorem mem_turns_pieces (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (hl : IsList l) {c : List (Crossing k' α)} (hc : c ∈ pieces θ l) {x : ℕ}
    (hx : x ∈ turns c) : x ∈ (turns l).map (slabMap θ) ∧ 1 ≤ x ∧ x ≤ k' := by
  have hb := (shape_eq_word (isList_of_mem_pieces hl hc)).1.mem_bounds hx
  refine ⟨?_, hb⟩
  have hmem : shape c ∈ pieces θ (shape l) := pieces_shape θ l ▸ List.mem_map_of_mem hc
  rw [← turns_shape] at hx
  have h := mem_turns_of_mem_split hmem hx
  rw [pullSeq_shape θ hl] at h
  have h' := mem_of_mem_turns_expand (fun y hy ↦ ?_) h
  · simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h'
    rcases h' with h' | h' | h'
    · cases hu : startsUp l <;> simp [hu, startSlab] at h' <;> omega
    · exact h'
    · rcases finish_isEnd k' (startsUp l) ((turns l).map (slabMap θ)) with e | e <;> omega
  · simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hy
    rcases hy with rfl | hy | rfl
    · cases startsUp l <;> simp [startSlab]
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact slabMap_le θ z
    · exact finish_le _ _ _

/-- A map of levels which separates the slabs of the turns of a component and keeps them inner
leaves one piece, with these turns. -/
theorem exists_piece_of_injOn (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (hl : IsList l) {T : Finset ℕ} (hT : ∀ x ∈ turns l, x ∈ T)
    (hinj : Set.InjOn (slabMap θ) T) (hinner : ∀ x ∈ T, 1 ≤ slabMap θ x ∧ slabMap θ x ≤ k') :
    ∃ c, pieces θ l = [c] ∧ startsUp c = startsUp l ∧
      turns c = (turns l).map (slabMap θ) := by
  obtain ⟨hz, -⟩ := shape_eq_word hl
  have hlt : ∀ a ∈ turns l, ∀ b ∈ turns l, a < b → slabMap θ a < slabMap θ b :=
    fun a ha b hb h ↦ lt_of_le_of_ne (slabMap_mono θ h.le) fun e ↦
      h.ne (hinj (hT a ha) (hT b hb) e)
  have hz' : Zigzag k' (startsUp l) (startSlab k' (startsUp l))
      ((turns l).map (slabMap θ)) := by
    rw [← slabMap_startSlab θ]
    refine hz.map (fun s hs ↦ hinner s (hT s hs)) (fun s hs ↦ ?_)
      (fun a ha b hb h ↦ hlt a ha b (List.mem_of_mem_tail hb) h)
      fun a ha b hb h ↦ hlt b (List.mem_of_mem_tail hb) a ha h
    have := hinner s (hT s (List.mem_of_mem_head? hs))
    cases startsUp l <;> simp [startSlab] <;> omega
  obtain ⟨-, hup, hturns⟩ := word_spec hz'
  have hp : (pieces θ l).map shape = [word k' (startsUp l) ((turns l).map (slabMap θ))] := by
    rw [← pieces_shape, pieces, pullSeq_shape θ hl, word, path]
    exact split_expand (by cases startsUp l <;> simp [startSlab]) hz'
  obtain ⟨c, hc, hs⟩ := List.map_eq_singleton_iff.1 hp
  exact ⟨c, hc, by rw [← startsUp_shape, hs, hup], by rw [← turns_shape, hs, hturns]⟩

/-- Components with the same start and turns have the same shape. -/
theorem shape_eq_of_turns {l l' : List (Crossing k α)} (hl : IsList l) (hl' : IsList l')
    (hs : startsUp l = startsUp l') (ht : turns l = turns l') : shape l = shape l' := by
  rw [(shape_eq_word hl).2, (shape_eq_word hl').2, hs, ht]

/-! ### Sections of the counting map -/

/-- Along a section of the counting map followed by it, the slabs of the set are fixed. -/
theorem slabMap_comp_section {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 k)
    {s : Fin (T.card + 1) →o Fin (k + 1)} (hs : ∀ i, usedMap k T (s i) = i) {x : ℕ}
    (hx : x ∈ T) : slabMap (s.comp (usedMap k T)) x = x := by
  have hxk := (Finset.mem_Icc.1 (hT hx)).2
  have key : ∀ j : Fin (k + 1), (j : ℕ) < slabMap (s.comp (usedMap k T)) x ↔ (j : ℕ) < x := by
    intro j
    rw [lt_slabMap_iff]
    constructor
    · intro h
      by_contra hj
      have h₁ : T.filter (· ≤ (s (usedMap k T j) : ℕ)) ⊂ T.filter (· ≤ (j : ℕ)) := by
        refine Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun z _ hz ↦ ?_)
          |>.2 ⟨x, Finset.mem_filter.2 ⟨hx, not_lt.1 hj⟩, fun hx' ↦ ?_⟩
        · exact hz.trans (h.le.trans (not_lt.1 hj))
        · exact absurd (Finset.mem_filter.1 hx').2 (not_le.2 h)
      have e := congrArg Fin.val (hs (usedMap k T j))
      exact (Finset.card_lt_card h₁).ne e
    · intro h
      by_contra hj
      have h₁ : T.filter (· ≤ (j : ℕ)) ⊂ T.filter (· ≤ (s (usedMap k T j) : ℕ)) := by
        refine Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun z _ hz ↦ ?_)
          |>.2 ⟨x, Finset.mem_filter.2 ⟨hx, not_lt.1 hj⟩, fun hx' ↦ ?_⟩
        · exact hz.trans (h.le.trans (not_lt.1 hj))
        · exact absurd (Finset.mem_filter.1 hx').2 (not_le.2 h)
      have e := congrArg Fin.val (hs (usedMap k T j))
      exact (Finset.card_lt_card h₁).ne e.symm
  have hle := slabMap_le (s.comp (usedMap k T)) x
  rcases lt_trichotomy (slabMap (s.comp (usedMap k T)) x) x with hlt | heq | hgt
  · exact absurd ((key ⟨slabMap (s.comp (usedMap k T)) x, by omega⟩).2 hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((key ⟨x, by omega⟩).1 hgt) (lt_irrefl _)

/-- A map of levels which keeps the inner slabs apart and inner is surjective. -/
theorem surjective_of_injOn_slabMap (θ : Fin (k' + 1) →o Fin (k + 1))
    (hinj : Set.InjOn (slabMap θ) (Finset.Icc 1 k))
    (hinner : ∀ x ∈ Finset.Icc 1 k, 1 ≤ slabMap θ x ∧ slabMap θ x ≤ k') :
    Function.Surjective θ := by
  intro i
  by_contra hi
  push Not at hi
  have hne : ∀ j, (θ j : ℕ) ≠ i := fun j h ↦ hi j (Fin.ext h)
  have he : slabMap θ (i : ℕ) = slabMap θ ((i : ℕ) + 1) :=
    congrArg Finset.card (Finset.filter_congr fun j _ ↦ by have := hne j; omega)
  have hik := i.isLt
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0, zero_add, slabMap_zero] at he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      exact hi 0 (Fin.ext (by omega))
    · have := (hinner 1 (Finset.mem_Icc.2 ⟨le_rfl, hk⟩)).1
      omega
  · by_cases htop : (i : ℕ) = k
    · rw [htop, slabMap_top] at he
      have := (hinner k (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).2
      omega
    · have := hinj (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hpos, by omega⟩))
        (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨(by omega : 1 ≤ (i : ℕ) + 1), by omega⟩)) he
      omega

/-- A section of a surjective monotone map. -/
theorem exists_section_orderHom {θ : Fin (k' + 1) →o Fin (k + 1)}
    (hθ : Function.Surjective θ) : ∃ s : Fin (k + 1) →o Fin (k' + 1), θ.comp s = OrderHom.id := by
  refine ⟨⟨Function.surjInv hθ, fun i j h ↦ ?_⟩,
    OrderHom.ext _ _ (funext fun i ↦ Function.surjInv_eq hθ i)⟩
  by_contra hlt
  have := θ.monotone (not_le.1 hlt).le
  rw [Function.surjInv_eq hθ, Function.surjInv_eq hθ] at this
  exact hlt (le_of_eq (congrArg _ (le_antisymm h this)))

namespace Family

variable {F G : Family m k}

/-- The slabs in which some component turns. -/
def usedSlabs (F : Family m k) : Finset ℕ :=
  Finset.univ.biUnion fun β ↦ (F.lists β).biUnion fun l ↦ (turns l).toFinset

/-- The number of components. -/
def size (F : Family m k) : ℕ := ∑ β, (F.lists β).card

/-- A used slab is a turn of a component. -/
theorem mem_usedSlabs {x : ℕ} : x ∈ F.usedSlabs ↔ ∃ β, ∃ l ∈ F.lists β, x ∈ turns l := by
  simp [usedSlabs]

/-- The used slabs are inner. -/
theorem usedSlabs_subset : F.usedSlabs ⊆ Finset.Icc 1 k := fun x hx ↦ by
  obtain ⟨β, l, hl, hx⟩ := mem_usedSlabs.1 hx
  exact Finset.mem_Icc.2 ((shape_eq_word (F.isList β l hl)).1.mem_bounds hx)

/-- Renaming keeps the used slabs. -/
theorem usedSlabs_eq_of_hom (f : F ⟶ G) : F.usedSlabs = G.usedSlabs := by
  have ht : ∀ l : List (Pt k), turns (l.map (Hom.toFun f)) = turns l := fun l ↦ by
    rw [← turns_shape, Hom.shape_map f l, turns_shape]
  ext x
  simp only [mem_usedSlabs]
  constructor
  · rintro ⟨β, l, hl, hx⟩
    exact ⟨β, _, Hom.map_mem f hl, (ht l).symm ▸ hx⟩
  · rintro ⟨β, c, hc, hx⟩
    obtain ⟨l, hl, rfl⟩ := Hom.exists_map_eq f hc
    exact ⟨β, l, hl, ht l ▸ hx⟩

/-- Renaming keeps the number of components. -/
theorem size_eq_of_hom (f : F ⟶ G) : F.size = G.size :=
  Finset.sum_congr rfl fun β _ ↦ by
    simpa using Fintype.card_congr (Hom.listEquiv f β)

variable {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}

/-- Used slabs of an image are images of used slabs. -/
theorem mem_usedSlabs_pull {x : ℕ} (hx : x ∈ (F.pull φ θ).usedSlabs) :
    x ∈ F.usedSlabs.image (slabMap θ) ∧ 1 ≤ x ∧ x ≤ k' := by
  obtain ⟨β', c, hc, hx⟩ := mem_usedSlabs.1 hx
  obtain ⟨β, -, l, hl, hc⟩ := mem_lists_pull.1 hc
  obtain ⟨h, hb⟩ := mem_turns_pieces θ (F.isList β l hl) hc hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact ⟨Finset.mem_image_of_mem _ (mem_usedSlabs.2 ⟨β, l, hl, hy⟩), hb⟩

/-- Maps do not raise the number of used slabs. -/
theorem card_usedSlabs_pull_le : (F.pull φ θ).usedSlabs.card ≤ F.usedSlabs.card :=
  (Finset.card_le_card fun _ hx ↦ (mem_usedSlabs_pull hx).1).trans Finset.card_image_le

/-- Maps which keep the number of used slabs separate them and keep them inner. -/
theorem injOn_of_card_usedSlabs_le (h : F.usedSlabs.card ≤ (F.pull φ θ).usedSlabs.card) :
    Set.InjOn (slabMap θ) F.usedSlabs ∧
      ∀ x ∈ F.usedSlabs, 1 ≤ slabMap θ x ∧ slabMap θ x ≤ k' := by
  have hsub : (F.pull φ θ).usedSlabs ⊆ F.usedSlabs.image (slabMap θ) :=
    fun _ hx ↦ (mem_usedSlabs_pull hx).1
  have heq := Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans h)
  refine ⟨Finset.card_image_iff.1 (le_antisymm Finset.card_image_le (by rw [← heq]; exact h)),
    fun x hx ↦ ?_⟩
  exact (mem_usedSlabs_pull (F := F) (φ := φ)
    (by rw [heq]; exact Finset.mem_image_of_mem _ hx)).2

/-- A map of labels and of levels which keeps the number of used slabs does not raise the number
of components. -/
theorem size_pull_le (h : F.usedSlabs.card ≤ (F.pull φ θ).usedSlabs.card) :
    (F.pull φ θ).size ≤ ∑ β, if φ β = none then 0 else (F.lists β).card := by
  classical
  obtain ⟨hinj, hinner⟩ := injOn_of_card_usedSlabs_le h
  have hone : ∀ β, ((F.lists β).biUnion fun l ↦ (pieces θ l).toFinset).card ≤
      (F.lists β).card := fun β ↦ by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun l hl ↦ ?_).trans (by simp)
    obtain ⟨c, hc, -⟩ := exists_piece_of_injOn θ (F.isList β l hl)
      (fun x hx ↦ mem_usedSlabs.2 ⟨β, l, hl, hx⟩) hinj hinner
    simp [hc]
  calc (F.pull φ θ).size
      ≤ ∑ β', ∑ β ∈ Finset.univ.filter (fun β ↦ φ β = some β'), (F.lists β).card :=
        Finset.sum_le_sum fun β' _ ↦
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun β _ ↦ hone β)
    _ = _ := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        cases φ β with
        | none => simp
        | some b => simp

/-- A map of labels which kills no label keeps the used slabs. -/
theorem usedSlabs_pull_labels (hφ : ∀ β, φ β ≠ none) :
    (F.pull φ OrderHom.id).usedSlabs = F.usedSlabs := by
  ext x
  simp only [mem_usedSlabs, mem_lists_pull]
  constructor
  · rintro ⟨β', c, ⟨β, -, l, hl, hc⟩, hx⟩
    rw [pieces_id (F.isList _ _ hl), List.mem_singleton] at hc
    exact ⟨β, l, hl, hc ▸ hx⟩
  · rintro ⟨β, l, hl, hx⟩
    obtain ⟨β', hβ'⟩ := Option.ne_none_iff_exists'.1 (hφ β)
    exact ⟨β', l, ⟨β, hβ', l, hl, by rw [pieces_id (F.isList _ _ hl)]; simp⟩, hx⟩

/-- A map of labels which kills no label keeps the number of components. -/
theorem size_pull_labels (hφ : ∀ β, φ β ≠ none) : (F.pull φ OrderHom.id).size = F.size := by
  classical
  have hmem : ∀ β', (F.pull φ OrderHom.id).lists β' =
      (Finset.univ.filter fun β ↦ φ β = some β').biUnion F.lists := fun β' ↦ by
    ext c
    simp only [mem_lists_pull, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine exists_congr fun β ↦ and_congr_right fun _ ↦ ⟨fun ⟨l, hl, hc⟩ ↦ ?_, fun hc ↦
      ⟨c, hc, by rw [pieces_id (F.isList _ _ hc)]; simp⟩⟩
    rw [pieces_id (F.isList _ _ hl), List.mem_singleton] at hc
    exact hc ▸ hl
  have hdisj : ∀ β β', β ≠ β' → Disjoint (F.lists β) (F.lists β') := fun β β' hne ↦
    Finset.disjoint_left.2 fun l hl hl' ↦ hne <| by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (F.isList _ _ hl).ne_nil
      exact (F.eq_of_site _ _ _ hl _ hl' _ hp _ hp rfl).1
  calc (F.pull φ OrderHom.id).size
      = ∑ β', ∑ β ∈ Finset.univ.filter (fun β ↦ φ β = some β'), (F.lists β).card :=
        Finset.sum_congr rfl fun β' _ ↦ by
          rw [hmem, Finset.card_biUnion fun β _ β' _ hne ↦ hdisj β β' hne]
    _ = _ := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        cases h : φ β with
        | none => exact absurd h (hφ β)
        | some b => simp

/-- A map of levels which fixes the used slabs changes a family only up to renaming. -/
theorem nonempty_hom_pull_of_fixed {η : Fin (k + 1) →o Fin (k + 1)}
    (hη : ∀ x ∈ F.usedSlabs, slabMap η x = x) :
    Nonempty (F.pull some η ⟶ F) := by
  classical
  have hinj : Set.InjOn (slabMap η) F.usedSlabs := fun x hx y hy e ↦ by
    rwa [hη x hx, hη y hy] at e
  have hinner : ∀ x ∈ F.usedSlabs, 1 ≤ slabMap η x ∧ slabMap η x ≤ k := fun x hx ↦ by
    rw [hη x hx]
    exact Finset.mem_Icc.1 (usedSlabs_subset hx)
  have hone := fun β (l : {l // l ∈ F.lists β}) ↦ exists_piece_of_injOn η (F.isList β _ l.2)
    (fun x hx ↦ mem_usedSlabs.2 ⟨β, _, l.2, hx⟩) hinj hinner
  choose c hc hup ht using hone
  have hshape : ∀ β l, shape (c β l) = shape l.1 := fun β l ↦ shape_eq_of_turns
    (isList_of_mem_pieces (F.isList β _ l.2) (by rw [hc]; exact List.mem_singleton_self _))
    (F.isList β _ l.2) (hup β l) ((ht β l).trans ((List.map_congr_left fun x hx ↦
      hη x (mem_usedSlabs.2 ⟨β, _, l.2, hx⟩)).trans (List.map_id _)))
  let e : ∀ β, {l // l ∈ F.lists β} ≃ {l // l ∈ (F.pull some η).lists β} := fun β ↦
    Equiv.ofBijective
      (fun l ↦ ⟨c β l, mem_lists_pull.2 ⟨β, rfl, l.1, l.2, by rw [hc]; simp⟩⟩)
      ⟨fun l l' e ↦ by
        have e' : c β l = c β l' := congrArg Subtype.val e
        have hcl : c β l ∈ pieces η l.1 := by rw [hc]; simp
        obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
          (isList_of_mem_pieces (F.isList β _ l.2) hcl).ne_nil
        exact Subtype.ext (F.eq_of_site _ _ _ l.2 _ l'.2 _ (exists_of_mem_pieces hcl hq) _
          (exists_of_mem_pieces (by rw [hc]; simp : c β l' ∈ pieces η l'.1) (e' ▸ hq)) rfl).2,
      fun d ↦ by
        obtain ⟨β₀, hβ, l, hl, hd⟩ := mem_lists_pull.1 d.2
        cases Option.some.inj hβ
        rw [hc β ⟨l, hl⟩, List.mem_singleton] at hd
        exact ⟨⟨l, hl⟩, Subtype.ext hd.symm⟩⟩
  obtain ⟨f, -⟩ := exists_hom (F := F) (G := F.pull some η) e fun β l ↦ hshape β l
  exact ⟨Hom.inv f⟩

end Family

end CobordismLow.DimensionOne.Lists
