import Canon.CobordismProgram.Chains.Proofs.Pair
import Canon.CobordismProgram.Chains.Proofs.Pointed

/-!
# The adjunction attached to the left adjoint

The corner of the pair gives exactly the chains of the base, and those of its left sides are the
chains of the straight walk downwards: the base is that walk with the corner of an adjunction
attached.

## Main definitions

* `CobordismProgram.Chains.IsCornerRead g`: a map seeing the pair in its corner.
* `CobordismProgram.Chains.fallSides`, `baseCorner`: the left sides and the corner, among their
  chains.

## Main results

* `CobordismProgram.Chains.isPushout_baseCorner`: the base is the attachment.
* `CobordismProgram.Chains.hasIdleBottom_fallSides`: its bottom is idle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne.Lists

noncomputable section

namespace CobordismProgram.Chains

variable {k : ℕ} {θ : Fin (k + 1) →o Fin 3}

/-! ### The walk between two cuts of the corner -/

/-- The middle slab seen by levels below the top one. -/
theorem slabMap_one_of_le (hθ : ∀ j, 1 ≤ (θ j : ℕ)) : slabMap θ 1 = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ ↦ not_lt.2 (hθ j))

/-- A cap begins upwards. -/
theorem word_cap_eq_cons {y : ℕ} (h₀ : 0 < y) (hy : y ≤ k + 1) :
    ∃ l, word k true [y] = (((0 : Fin (k + 1)), true), ()) :: l := by
  refine ⟨(word k true [y]).tail, ?_⟩
  simp [word, path, expand, finish, startSlab, straight_cons_up h₀ hy]

/-- A straight walk upwards begins upwards. -/
theorem word_up_eq_cons : ∃ l, word k true [] = (((0 : Fin (k + 1)), true), ()) :: l := by
  refine ⟨(word k true []).tail, ?_⟩
  simp [word, path, expand, finish, startSlab, straight_cons_up k.succ_pos le_rfl]

/-- A straight walk downwards begins downwards. -/
theorem word_down_eq_cons : ∃ p l, word k false [] = ((p, false), ()) :: l := by
  refine ⟨Fin.last k, (word k false []).tail, ?_⟩
  simp [word, path, expand, finish, startSlab, straight_cons_down k.succ_pos le_rfl, Fin.last]

/-- A walk which begins upwards has other components than the straight walk downwards. -/
theorem not_mem_fallClass_of_up {p : Fin (k + 1)} {l : List (Crossing k Unit)} :
    ¬ fallClass.Mem (split (((p, true), ()) :: l)) := by
  intro h
  rw [mem_fallClass] at h
  have hf : (split (((p, true), ()) :: l)).flatten = ((p, true), ()) :: l := flatten_cutAfter _ _
  rcases h with h | h
  · rw [h] at hf
    simp at hf
  · obtain ⟨p', l', e⟩ := word_down_eq_cons (k := k)
    rw [h, List.flatten_cons, List.flatten_nil, List.append_nil, e] at hf
    simp at hf

/-- The components of straight walks and caps are in the base. -/
theorem mem_baseClass_split_word {up : Bool} {t : List ℕ}
    (h : t = [] ∨ up = true ∧ ∃ y, y ≤ k + 1 ∧ t = [y]) :
    baseClass.Mem (split (word k up t)) := by
  rcases h with rfl | ⟨rfl, y, hy, rfl⟩
  · rw [(word_spec (t := []) trivial).1.2]
    exact ⟨fun l hl ↦ by
      obtain rfl := List.mem_singleton.1 hl
      exact stage_word_mem_capStages (Or.inl rfl), Or.inl (by simp)⟩
  · have e : pieces OrderHom.id (word k true [y]) = split (word k true [y]) := by
      rw [pieces, pullSeq_id]
    rw [← e]
    rcases pieces_cap OrderHom.id hy with e | ⟨z, hz, hz', e⟩ | e <;> rw [e]
    · exact ⟨fun l hl ↦ by simp at hl, Or.inl (by simp)⟩
    · exact ⟨fun l hl ↦ by
        obtain rfl := List.mem_singleton.1 hl
        exact stage_word_mem_capStages (Or.inr ⟨rfl, z, hz, hz', rfl⟩), Or.inl (by simp)⟩
    · refine ⟨fun l hl ↦ ?_, Or.inr rfl⟩
      rcases List.mem_pair.1 hl with rfl | rfl <;> exact stage_word_mem_capStages (Or.inl rfl)

/-- The walks between two cuts of the corner. -/
theorem pullSeq_pairCuts (hθ : ∀ j, 1 ≤ (θ j : ℕ)) {a b : Fin 4} (ha : 1 ≤ a) (hab : a ≤ b)
    (h₂ : a = 2 ∨ b = 2 → slabMap θ 2 = k + 1) :
    let l := pullSeq θ (pairCuts.map (homOfLE hab)).1
    a = b ∧ l = [] ∨ a = 1 ∧ b = 2 ∧ l = word k false [] ∨
      a = 1 ∧ b = 3 ∧ l = word k true [slabMap θ 2] ∨ a = 2 ∧ b = 3 ∧ l = word k true [] := by
  have h₁ := slabMap_one_of_le hθ
  have key : ∀ {l : List (Crossing 2 Unit)} (P : List ℕ), l = expand 2 P →
      (∀ x ∈ P, x ≤ 3) → pullSeq θ l = expand k (P.map (slabMap θ)) := by
    rintro l P rfl hP
    exact pullSeq_expand θ hP
  fin_cases a <;> fin_cases b <;> first
    | exact absurd ha (by decide)
    | exact absurd hab (by decide)
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, (key [2, 1] rfl (by decide)).trans
        (by simp [h₁, h₂ (Or.inr rfl), word, path, startSlab, finish])⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (key [0, 2, 1] rfl (by decide)).trans
        (by simp [h₁, word, path, startSlab, finish])⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, (key [0, 2] rfl (by decide)).trans
        (by simp [h₂ (Or.inl rfl), word, path, startSlab, finish])⟩))

/-- Which walks between cuts of the corner are downwards or none. -/
theorem mem_fallClass_pairCuts (hθ : ∀ j, 1 ≤ (θ j : ℕ)) {a b : Fin 4} (ha : 1 ≤ a) (hab : a ≤ b)
    (h₂ : a = 2 ∨ b = 2 → slabMap θ 2 = k + 1) :
    baseClass.Mem (split (pullSeq θ (pairCuts.map (homOfLE hab)).1)) ∧
      (fallClass.Mem (split (pullSeq θ (pairCuts.map (homOfLE hab)).1)) ↔
        ¬ (b = 3 ∧ a ≠ 3 ∧ 0 < slabMap θ 2)) := by
  have hle := slabMap_le θ 2
  have hdown : split (word k false []) = [word k false []] := (word_spec (t := []) trivial).1.2
  rcases pullSeq_pairCuts hθ ha hab h₂ with ⟨rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
    ⟨rfl, rfl, e⟩ <;> rw [e]
  · exact ⟨fallClass_le_baseClass _ (mem_fallClass.2 (Or.inl rfl)),
      iff_of_true (mem_fallClass.2 (Or.inl rfl)) fun h ↦ h.2.1 h.1⟩
  · exact ⟨mem_baseClass_split_word (Or.inl rfl),
      iff_of_true (mem_fallClass.2 (Or.inr hdown)) fun h ↦ absurd h.1 (by decide)⟩
  · refine ⟨mem_baseClass_split_word (Or.inr ⟨rfl, _, hle, rfl⟩), ?_⟩
    rcases Nat.eq_zero_or_pos (slabMap θ 2) with hy | hy
    · refine iff_of_true (mem_fallClass.2 (Or.inl ?_)) fun h ↦ absurd h.2.2 (by omega)
      rw [hy]
      simp [word, path, expand, finish, startSlab, split, cutAfter]
    · obtain ⟨l, hl⟩ := word_cap_eq_cons hy hle
      exact iff_of_false (hl ▸ not_mem_fallClass_of_up) (not_not.2 ⟨rfl, by decide, hy⟩)
  · obtain ⟨l, hl⟩ := word_up_eq_cons (k := k)
    exact ⟨mem_baseClass_split_word (Or.inl rfl), iff_of_false (hl ▸ not_mem_fallClass_of_up)
      (not_not.2 ⟨rfl, by decide, by rw [h₂ (Or.inl rfl)]; exact k.succ_pos⟩)⟩

/-! ### Maps seeing the pair in its corner -/

variable {p p' : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A map keeps only cuts and levels of the corner, and with its middle cut none of the bottom. -/
structure IsCornerRead (g : op Local.pairIndex ⟶ p) : Prop where
  /-- The cuts are those after the first. -/
  one_le_cut : ∀ i, (1 : Fin 4) ≤ (g.unop 0).toOrderHom i
  /-- The levels are those below the top one. -/
  one_le_level : ∀ j, 1 ≤ (levels (g.unop 1) j : ℕ)
  /-- With the middle cut all levels are the middle one. -/
  slabMap_two : (∃ i, (g.unop 0).toOrderHom i = (2 : Fin 4)) →
    slabMap (levels (g.unop 1)) 2 = (p.unop 1).len + 1

/-- Further maps keep a map in the corner. -/
theorem IsCornerRead.comp {g : op Local.pairIndex ⟶ p} (h : IsCornerRead g) (g' : p ⟶ p') :
    IsCornerRead (g ≫ g') where
  one_le_cut i := h.one_le_cut _
  one_le_level j := by
    rw [show levels ((g ≫ g').unop 1) = (levels (g.unop 1)).comp (levels (g'.unop 1)) from
      levels_comp (g'.unop 1) (g.unop 1)]
    exact h.one_le_level _
  slabMap_two := fun ⟨i, hi⟩ ↦ by
    rw [show levels ((g ≫ g').unop 1) = (levels (g.unop 1)).comp (levels (g'.unop 1)) from
      levels_comp (g'.unop 1) (g.unop 1), slabMap_comp, h.slabMap_two ⟨_, hi⟩, slabMap_top]

variable {d : Local.Index 2}

/-- Labelled faces of the corner are seen by maps in the corner, and conversely. -/
theorem isCornerRead_iff (u : Local.Index.mk 1 Local.pairIndex ⟶ d)
    (hl : (0 : Fin 1) ∈ Local.labels u) :
    IsCornerRead u.2 ↔ Local.face (d := d) u ∈ Local.pairCorner := by
  constructor
  · intro h
    refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨_, hx, hv⟩ ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (by decide : ∀ x : Fin 4, 1 ≤ x → x ∈ ({1, 2, 3} : Finset (Fin 4))) _ (h.one_le_cut i)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      refine (by decide : ∀ v : Fin 3, 1 ≤ (v.rev : ℕ) → v ∈ ({0, 1} : Finset (Fin 3))) _ ?_
      have := h.one_le_level j.rev
      change 1 ≤ ((Fin.rev ((u.2.unop 1).toOrderHom (Fin.rev j.rev))) : ℕ) at this
      rw [Fin.rev_rev] at this
      exact this
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.singleton_subset_iff.1 hx)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.singleton_subset_iff.1 hv)
      have := (lt_slabMap_iff (levels (u.2.unop 1)) 2 j.rev).1
        (by rw [h.slabMap_two ⟨i, hi⟩]; exact j.rev.isLt)
      change ((Fin.rev ((u.2.unop 1).toOrderHom (Fin.rev j.rev))) : ℕ) < 2 at this
      rw [Fin.rev_rev, show (u.2.unop 1).toOrderHom j = (0 : Fin 3) from hj] at this
      exact absurd this (by decide)
  · rintro ⟨⟨hX, hB⟩, h₂⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · exact (by decide : ∀ x : Fin 4, x ∈ ({1, 2, 3} : Finset (Fin 4)) → 1 ≤ x) _
        (hX (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact (by decide : ∀ v : Fin 3, v ∈ ({0, 1} : Finset (Fin 3)) → 1 ≤ (v.rev : ℕ)) _
        (hB (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · refine le_antisymm (slabMap_le _ _) (Nat.succ_le_of_lt ?_)
      refine (lt_slabMap_iff _ 2 (Fin.last _)).2 ?_
      refine (by decide : ∀ v : Fin 3, v ≠ 0 → (v.rev : ℕ) < 2) _ fun hv ↦ h₂ ⟨hl, ?_, ?_⟩
      · exact Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
      · exact Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨_, Finset.mem_univ _, hv⟩)

/-- A map in the corner keeps only outer cuts. -/
theorem IsCornerRead.isOuterAt {g : op Local.pairIndex ⟶ p} (h : IsCornerRead g) :
    IsOuterAt pairCuts g := fun i ↦ by
  have h1 := h.one_le_cut i
  have h2 := h.slabMap_two
  obtain ⟨a, ha⟩ : ∃ a : Fin 4, (g.unop 0).toOrderHom i = a := ⟨_, rfl⟩
  rw [ha] at h1 ⊢
  fin_cases a
  · exact absurd h1 (by decide)
  · exact Or.inl (slabMap_one_of_le h.one_le_level)
  · exact Or.inr (h2 ⟨i, ha⟩)
  · exact Or.inl (slabMap_zero _)

/-- The components seen in the corner are in the base. -/
theorem IsCornerRead.mem_fallClass {g : op Local.pairIndex ⟶ p} (h : IsCornerRead g) :
    baseClass.Mem (atoms (cutImage pairCuts g h.isOuterAt)) ∧
      (fallClass.Mem (atoms (cutImage pairCuts g h.isOuterAt)) ↔
        ¬ ((g.unop 0).toOrderHom (Fin.last _) = (3 : Fin 4) ∧
          (g.unop 0).toOrderHom 0 ≠ (3 : Fin 4) ∧ 0 < slabMap (levels (g.unop 1)) 2)) :=
  mem_fallClass_pairCuts h.one_le_level (h.one_le_cut 0) _
    fun e ↦ h.slabMap_two (e.elim (fun e ↦ ⟨_, e⟩) fun e ↦ ⟨_, e⟩)

/-- The sides of a chain seen in the corner are upper at the middle cut alone. -/
theorem IsCornerRead.top_iff {g : op Local.pairIndex ⟶ p} (h : IsCornerRead g)
    (i : Fin ((p.unop 0).len + 1)) :
    ((cutImage pairCuts g h.isOuterAt).obj i).top = true ↔
      (g.unop 0).toOrderHom i = (2 : Fin 4) := by
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  have h1 := h.one_le_cut i
  have h2 := h.slabMap_two
  obtain ⟨a, ha⟩ : ∃ a : Fin 4, (g.unop 0).toOrderHom i = a := ⟨_, rfl⟩
  rw [ha] at h1 ⊢
  fin_cases a
  · exact absurd h1 (by decide)
  · exact iff_of_false (fun e ↦ Nat.succ_ne_zero _ (e.symm.trans
      (slabMap_one_of_le h.one_le_level))) (by change ¬ (1 : Fin 4) = 2; decide)
  · exact iff_of_true (h2 ⟨i, ha⟩) rfl
  · exact iff_of_false (fun e ↦ Nat.succ_ne_zero _ (e.symm.trans (slabMap_zero _)))
      (by change ¬ (3 : Fin 4) = 2; decide)

/-- Up to a cut after the first, the crossings count the slab of the turn. -/
theorem IsCornerRead.length_pullSeq {g : op Local.pairIndex ⟶ p} (h : IsCornerRead g)
    (hfirst : (g.unop 0).toOrderHom 0 ≠ (3 : Fin 4)) (hy : 0 < slabMap (levels (g.unop 1)) 2)
    (i : Fin ((p.unop 0).len + 1)) :
    ((g.unop 0).toOrderHom i = (1 : Fin 4) → (pullSeq (levels (g.unop 1)) (pairCuts.map
        (homOfLE ((g.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1).length = 0) ∧
      ((g.unop 0).toOrderHom i = (3 : Fin 4) → 0 < (pullSeq (levels (g.unop 1)) (pairCuts.map
          (homOfLE ((g.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1).length ∧
        ((g.unop 0).toOrderHom 0 = (1 : Fin 4) → (pullSeq (levels (g.unop 1)) (pairCuts.map
            (homOfLE ((g.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1).length =
          2 * slabMap (levels (g.unop 1)) 2)) := by
  have hsize : ∀ (u v : ℕ), ((straight (p.unop 1).len u v).map (·, ())).length =
      if u ≤ v then v - u else u - v := fun u v ↦ by
    simp only [straight]
    split_ifs <;> simp
  rcases pullSeq_pairCuts h.one_le_level (h.one_le_cut 0)
    ((g.unop 0).toOrderHom.monotone (Fin.zero_le i))
    (fun e ↦ h.slabMap_two (e.elim (fun e ↦ ⟨_, e⟩) fun e ↦ ⟨_, e⟩)) with
    ⟨hab, el⟩ | ⟨ha, hb, el⟩ | ⟨ha, hb, el⟩ | ⟨ha, hb, el⟩
  · exact ⟨fun _ ↦ congrArg List.length el, fun hi ↦ absurd (hab.trans hi) hfirst⟩
  · exact ⟨fun hi ↦ absurd (hb.symm.trans hi) (by decide),
      fun hi ↦ absurd (hb.symm.trans hi) (by decide)⟩
  · have hl : (word (p.unop 1).len true [slabMap (levels (g.unop 1)) 2]).length =
        2 * slabMap (levels (g.unop 1)) 2 := by
      simp only [word, path, expand, finish, startSlab, List.length_append, List.length_nil,
        List.cons_append, List.nil_append, if_true, Bool.not_true, Bool.false_eq_true, if_false,
        hsize, Nat.zero_le, Nat.sub_zero]
      split_ifs <;> omega
    exact ⟨fun hi ↦ absurd (hb.symm.trans hi) (by decide), fun _ ↦
      ⟨lt_of_lt_of_eq (Nat.mul_pos Nat.two_pos hy) ((congrArg List.length el).trans hl).symm,
        fun _ ↦ (congrArg List.length el).trans hl⟩⟩
  · refine ⟨fun hi ↦ absurd (hb.symm.trans hi) (by decide), fun _ ↦
      ⟨lt_of_lt_of_eq ?_ (congrArg List.length el).symm,
        fun hi ↦ absurd (ha.symm.trans hi) (by decide)⟩⟩
    simp [word, path, expand, finish, startSlab, hsize]

/-- Maps seeing the same chain in the corner, outside the left sides, are equal. -/
theorem IsCornerRead.eq_of_cutImage {g g' : op Local.pairIndex ⟶ p} (h : IsCornerRead g)
    (h' : IsCornerRead g') (hn : ¬ fallClass.Mem (atoms (cutImage pairCuts g h.isOuterAt)))
    (e : cutImage pairCuts g h.isOuterAt = cutImage pairCuts g' h'.isOuterAt) : g = g' := by
  obtain ⟨hlast, hfirst, hy⟩ := not_not.1 (h.mem_fallClass.2.not.1 hn)
  obtain ⟨hlast', hfirst', hy'⟩ := not_not.1 (h'.mem_fallClass.2.not.1 (e ▸ hn))
  have hlen : ∀ i, (pullSeq (levels (g.unop 1)) (pairCuts.map
        (homOfLE ((g.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1).length =
      (pullSeq (levels (g'.unop 1)) (pairCuts.map
        (homOfLE ((g'.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1).length := fun i ↦
    congrArg (fun t : Chain p ↦ (t.map (homOfLE (Fin.zero_le i))).1.length) e
  have htwo : ∀ i, (g.unop 0).toOrderHom i = (2 : Fin 4) ↔
      (g'.unop 0).toOrderHom i = (2 : Fin 4) := fun i ↦
    ((h.top_iff i).symm.trans (e ▸ Iff.rfl)).trans (h'.top_iff i)
  have hφ : (g.unop 0).toOrderHom = (g'.unop 0).toOrderHom := OrderHom.ext _ _ (funext fun i ↦ by
    by_cases h2 : (g.unop 0).toOrderHom i = (2 : Fin 4)
    · exact h2.trans ((htwo i).1 h2).symm
    have hl := hlen i
    rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x ≠ 2 → x = 1 ∨ x = 3) _ (h.one_le_cut i) h2 with
      h3 | h3 <;>
    rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x ≠ 2 → x = 1 ∨ x = 3) _ (h'.one_le_cut i)
      (fun t ↦ h2 ((htwo i).2 t)) with h3' | h3'
    · exact h3.trans h3'.symm
    · exact absurd (hl.symm.trans ((h.length_pullSeq hfirst hy i).1 h3))
        ((h'.length_pullSeq hfirst' hy' i).2 h3').1.ne'
    · exact absurd (hl.trans ((h'.length_pullSeq hfirst' hy' i).1 h3'))
        ((h.length_pullSeq hfirst hy i).2 h3).1.ne'
    · exact h3.trans h3'.symm)
  have hy2 : slabMap (levels (g.unop 1)) 2 = slabMap (levels (g'.unop 1)) 2 := by
    rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x ≠ 3 → x = 1 ∨ x = 2) _ (h.one_le_cut 0) hfirst with
      h0 | h0
    · exact Nat.eq_of_mul_eq_mul_left Nat.two_pos
        ((((h.length_pullSeq hfirst hy _).2 hlast).2 h0).symm.trans (hlen _) |>.trans
          (((h'.length_pullSeq hfirst' hy' _).2 hlast').2
            ((congrArg (fun φ : _ →o _ ↦ φ 0) hφ).symm.trans h0)))
    · exact (h.slabMap_two ⟨0, h0⟩).trans (h'.slabMap_two ⟨0, (htwo 0).1 h0⟩).symm
  have hθ : ∀ (θ θ' : Fin ((p.unop 1).len + 1) →o Fin 3), (∀ j, 1 ≤ (θ j : ℕ)) →
      (∀ j, 1 ≤ (θ' j : ℕ)) → slabMap θ 2 = slabMap θ' 2 → θ = θ' := fun θ θ' hθ hθ' hs ↦
    OrderHom.ext _ _ (funext fun j ↦ Fin.ext (by
      have := hθ j
      have := hθ' j
      have := (θ j).isLt
      have := (θ' j).isLt
      have := lt_slabMap_iff θ 2 j
      have := lt_slabMap_iff θ' 2 j
      omega))
  exact hom_ext_levels hφ (hθ _ _ h.one_le_level h'.one_le_level hy2)

/-! ### Every chain of the base is seen -/

/-- The reading of the pair at given cuts and levels. -/
def readingAt {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    op Local.pairIndex ⟶ op (multiIndex a b) :=
  Quiver.Hom.op fun i ↦
    match i with
    | 0 => α
    | 1 => β

/-- **A chain of the base outside the left sides is seen in the corner.** -/
theorem exists_cutImage_eq {z : Chain p} (hW : baseClass.Mem (atoms z))
    (hV : ¬ fallClass.Mem (atoms z)) :
    ∃ (g : op Local.pairIndex ⟶ p) (h : IsCornerRead g), cutImage pairCuts g h.isOuterAt = z := by
  have key : ∀ {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (h : IsCornerRead (readingAt α β))
      (θ : Fin ((p.unop 1).len + 1) →o Fin (b + 1)),
      IsSlotwise (cutImage pairCuts (readingAt α β) h.isOuterAt) →
      (∀ l ∈ atoms (cutImage pairCuts (readingAt α β) h.isOuterAt), ∃ e, pieces θ l = [e]) →
      (atoms (cutImage pairCuts (readingAt α β) h.isOuterAt)).flatMap (pieces θ) = atoms z →
      ∃ (g : op Local.pairIndex ⟶ p) (h : IsCornerRead g),
        cutImage pairCuts g h.isOuterAt = z := by
    intro a b α β h θ hslot hone hflat
    obtain ⟨g, -, hg⟩ := exists_pull_eq hslot θ
      (top_eq_of_atoms θ (fun e ↦ hV (mem_fallClass.2 (Or.inl e))) hflat) hone hflat
    exact ⟨_, h.comp g, (pull_cutImage _ _ _ g).symm.trans hg⟩
  let θ₀ : Fin ((p.unop 1).len + 1) →o Fin (0 + 1) := ⟨fun _ ↦ 0, monotone_const⟩
  have hcapRead : IsCornerRead (readingAt (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3))) :=
    ⟨by decide, by decide, fun h ↦ absurd h (show ¬ ∃ i, (SimplexCategory.mkOfLe (n := 3) 1 3
      (by decide)).toOrderHom i = (2 : Fin 4) by decide)⟩
  have hupRead : IsCornerRead (readingAt (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) := ⟨by decide, by decide, fun _ ↦ by decide⟩
  have hpairRead : IsCornerRead
      (readingAt (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) := ⟨by decide, by decide, fun _ ↦ by decide⟩
  rcases hW.2 with hlen | hpair
  swap
  · have e : atoms (cutImage pairCuts _ hpairRead.isOuterAt) =
        [word 0 true [], word 0 false []] := rfl
    refine key hpairRead θ₀ (fun i ↦ by fin_cases i <;> rfl) (fun l hl ↦ ?_) ?_
    · rw [e] at hl
      rcases List.mem_pair.1 hl with rfl | rfl <;> exact ⟨_, pieces_word_nil θ₀ _⟩
    · rw [e, hpair]
      simp [pieces_word_nil]
  obtain ⟨l, hl⟩ : ∃ l, atoms z = [l] := by
    rcases hz : atoms z with _ | ⟨l, _ | _⟩
    · exact absurd (mem_fallClass.2 (Or.inl hz)) hV
    · exact ⟨l, rfl⟩
    · simp [hz] at hlen
  rcases exists_word_of_capStages (isList_of_mem_atoms (c := z) (by simp [hl]))
    (hW.1 l (by simp [hl])) with rfl | rfl | ⟨x, hx₁, hx₂, rfl⟩
  · have e : atoms (cutImage pairCuts _ hupRead.isOuterAt) = [word 0 true []] := rfl
    refine key hupRead θ₀ (fun i ↦ by fin_cases i; rfl) (fun l hl ↦ ?_) ?_
    · rw [e] at hl
      obtain rfl := List.mem_singleton.1 hl
      exact ⟨_, pieces_word_nil θ₀ _⟩
    · rw [e, hl, List.flatMap_singleton, pieces_word_nil]
  · exact absurd (mem_fallClass.2 (Or.inr hl)) hV
  · let θ₁ : Fin ((p.unop 1).len + 1) →o Fin (1 + 1) :=
      ⟨fun j ↦ if (j : ℕ) < x then 0 else 1, fun i j hij ↦ by
        have : (i : ℕ) ≤ j := hij
        dsimp only
        split_ifs <;> first
          | exact le_rfl
          | exact Fin.zero_le _
          | omega⟩
    have hθ : slabMap θ₁ 1 = x := by
      have key : ∀ j : Fin ((p.unop 1).len + 1), (j : ℕ) < slabMap θ₁ 1 ↔ (j : ℕ) < x := fun j ↦ by
        rw [lt_slabMap_iff]
        change ((if (j : ℕ) < x then (0 : Fin 2) else 1 : Fin 2) : ℕ) < 1 ↔ _
        split_ifs with h <;> simp [h]
      have := key ⟨x, by omega⟩
      have := key ⟨x - 1, by omega⟩
      simp only [lt_self_iff_false, iff_false, not_lt] at *
      omega
    have e : atoms (cutImage pairCuts _ hcapRead.isOuterAt) = [word 1 true [1]] := rfl
    have hp : pieces θ₁ (word 1 true [1]) = [word (p.unop 1).len true [x]] := by
      rw [pieces_word_single θ₁ (by omega) (by omega) (by omega), hθ]
    refine key hcapRead θ₁ (fun i ↦ by fin_cases i; rfl) (fun l hl ↦ ?_) ?_
    · rw [e] at hl
      obtain rfl := List.mem_singleton.1 hl
      exact ⟨_, hp⟩
    · rw [e, hl, List.flatMap_singleton, hp]

/-! ### The attachment -/

/-- Whether the image of a map lies in the left sides is read at its ends. -/
theorem mem_cornerLeft_iff (u : Local.Index.mk 1 Local.pairIndex ⟶ d)
    (hu : Local.face (d := d) u ∈ Local.pairCorner) (hl : (0 : Fin 1) ∈ Local.labels u) :
    Local.face (d := d) u ∈ Local.cornerLeft ↔
      ¬ ((u.2.unop 0).toOrderHom (Fin.last _) = (3 : Fin 4) ∧
        (u.2.unop 0).toOrderHom 0 ≠ (3 : Fin 4) ∧ 0 < slabMap (levels (u.2.unop 1)) 2) := by
  have h := (isCornerRead_iff u hl).2 hu
  have h₁ : (1 : Fin 3) ∈ (Local.face (d := d) u).1 1 ↔ 0 < slabMap (levels (u.2.unop 1)) 2 := by
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx
      refine lt_of_le_of_lt (Nat.zero_le _) ((lt_slabMap_iff _ 2 j.rev).2 ?_)
      change ((Fin.rev ((u.2.unop 1).toOrderHom (Fin.rev j.rev))) : ℕ) < 2
      rw [Fin.rev_rev, show (u.2.unop 1).toOrderHom j = (1 : Fin 3) from hj]
      decide
    · refine Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, ?_⟩
      have h' := h.one_le_level 0
      have h'' := (lt_slabMap_iff _ 2 0).1 hy
      change 1 ≤ ((Fin.rev ((u.2.unop 1).toOrderHom (Fin.rev 0))) : ℕ) at h'
      change ((Fin.rev ((u.2.unop 1).toOrderHom (Fin.rev 0))) : ℕ) < 2 at h''
      rw [Fin.rev_zero] at h' h''
      exact (by decide : ∀ v : Fin 3, 1 ≤ (v.rev : ℕ) → (v.rev : ℕ) < 2 → v = 1) _ h' h''
  have hends : ((3 : Fin 4) ∈ (Local.face (d := d) u).1 0 ∧
      ((1 : Fin 4) ∈ (Local.face (d := d) u).1 0 ∨ (2 : Fin 4) ∈ (Local.face (d := d) u).1 0)) ↔
      (u.2.unop 0).toOrderHom (Fin.last _) = (3 : Fin 4) ∧
        (u.2.unop 0).toOrderHom 0 ≠ (3 : Fin 4) := by
    have hm : ∀ i, (u.2.unop 0).toOrderHom 0 ≤ (u.2.unop 0).toOrderHom i ∧
        (u.2.unop 0).toOrderHom i ≤ (u.2.unop 0).toOrderHom (Fin.last _) := fun i ↦
      ⟨(u.2.unop 0).toOrderHom.monotone (Fin.zero_le i),
        (u.2.unop 0).toOrderHom.monotone (Fin.le_last i)⟩
    refine ⟨fun ⟨h3, hlo⟩ ↦ ?_, fun ⟨h3, hlo⟩ ↦
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, h3⟩, ?_⟩⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h3
      refine ⟨(by decide : ∀ x : Fin 4, 3 ≤ x → x = 3) _ (le_of_eq_of_le hi.symm (hm i).2), ?_⟩
      rcases hlo with hlo | hlo <;> obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hlo <;>
      exact fun e ↦ absurd (le_trans (le_of_eq e.symm) (le_of_le_of_eq (hm j).1 hj)) (by decide)
    · exact ((by decide : ∀ x : Fin 4, 1 ≤ x → x ≠ 3 → x = 1 ∨ x = 2) _ (h.one_le_cut 0) hlo).imp
        (fun e ↦ Finset.mem_image.2 ⟨_, Finset.mem_univ _, e⟩)
        fun e ↦ Finset.mem_image.2 ⟨_, Finset.mem_univ _, e⟩
  rw [← and_assoc, ← hends, ← h₁]
  have key : ∀ (a : Finset (Fin 4)) (b : Finset (Fin 3)),
      (¬(({1, 3} : Finset (Fin 4)) ⊆ a ∧ ({0, 1} : Finset (Fin 3)) ⊆ b) ∧
        ¬(({1, 3} : Finset (Fin 4)) ⊆ a ∧ ({1} : Finset (Fin 3)) ⊆ b) ∧
        ¬(({2, 3} : Finset (Fin 4)) ⊆ a ∧ ({1} : Finset (Fin 3)) ⊆ b)) ↔
      ¬(((3 : Fin 4) ∈ a ∧ ((1 : Fin 4) ∈ a ∨ (2 : Fin 4) ∈ a)) ∧ (1 : Fin 3) ∈ b) := by decide
  exact ⟨fun ⟨⟨⟨_, h₂⟩, h₃⟩, h₄⟩ ↦ (key _ _).1 ⟨fun e ↦ h₂ ⟨hl, e⟩, fun e ↦ h₃ ⟨hl, e⟩,
    fun e ↦ h₄ ⟨hl, e⟩⟩, fun e ↦ ⟨⟨⟨hu, fun t ↦ ((key _ _).2 e).1 t.2⟩,
    fun t ↦ ((key _ _).2 e).2.1 t.2⟩, fun t ↦ ((key _ _).2 e).2.2 t.2⟩⟩

/-- Faces of the corner without the label are in the left sides. -/
theorem mem_cornerLeft_of_notMem {G : Local.Face 1 Local.pairIndex}
    (hG : G ∈ Local.pairCorner) (hl : (0 : Fin 1) ∉ G.2) : G ∈ Local.cornerLeft :=
  ⟨⟨⟨hG, fun e ↦ hl e.1⟩, fun e ↦ hl e.1⟩, fun e ↦ hl e.1⟩

/-- The images of the corner are in the base. -/
theorem cornerMember_mem_baseClass {n : SimplexCategoryᵒᵖ}
    (z : ((Local.part Local.pairCorner).toDiagram.obj d).obj n) :
    baseClass.sub.Mem ((cornerMember.app d).app n z) :=
  (hasMem_cutElement_iff baseClass pairCuts _ (pairRegion_le_validFaces
    ((Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)) z.2))).2
    fun hl ↦ ((isCornerRead_iff _ hl).2 z.2).mem_fallClass.1

/-- The images of the left sides are straight walks downwards, or none, and conversely. -/
theorem cornerMember_mem_fallClass_iff {n : SimplexCategoryᵒᵖ}
    (z : ((Local.part Local.pairCorner).toDiagram.obj d).obj n) :
    fallClass.sub.Mem ((cornerMember.app d).app n z) ↔
      Local.face (d := d) z.1 ∈ Local.cornerLeft := by
  refine (hasMem_cutElement_iff fallClass pairCuts _ (pairRegion_le_validFaces
    ((Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)) z.2))).trans ?_
  by_cases hl : (0 : Fin 1) ∈ Local.labels (show Local.Index.mk 1 Local.pairIndex ⟶ d from z.1)
  · exact (forall_prop_of_true hl).trans
      (((isCornerRead_iff _ hl).2 z.2).mem_fallClass.2.trans
        (mem_cornerLeft_iff _ z.2 hl).symm)
  · exact iff_of_true (fun h ↦ absurd h hl) (mem_cornerLeft_of_notMem z.2 hl)

/-- The left sides among the chains of the straight walk downwards. -/
def fallSides : (Local.part Local.cornerLeft).toDiagram ⟶ fallClass.sub.toDiagram :=
  Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono cornerLeft_le_pairCorner) ≫ cornerMember)
    fallClass.sub fun z ↦ (cornerMember_mem_fallClass_iff _).2 z.2

/-- The corner among the chains of the base. -/
def baseCorner : (Local.part Local.pairCorner).toDiagram ⟶ baseClass.sub.toDiagram :=
  Local.Sub.lift cornerMember baseClass.sub fun z ↦ cornerMember_mem_baseClass z

/-- **The base is the straight walk downwards with a corner attached.** -/
theorem isPushout_baseCorner :
    IsPushout fallSides (Local.Sub.homOfLE (Local.part_mono cornerLeft_le_pairCorner))
      (Local.Sub.homOfLE (AtomClass.sub_mono fallClass_le_baseClass)) baseCorner := by
  have sq := Local.Sub.isPushout_attach cornerMember (AtomClass.sub_mono fallClass_le_baseClass)
    (fun {d n} z ↦ cornerMember_mem_baseClass z) (fun {d n} w hw ↦ ?_)
    (fun {d n} y y' hy hy' e ↦ ?_)
  · let κ : (Local.part Local.cornerLeft).toDiagram ⟶
        (Local.Sub.preimage cornerMember fallClass.sub).toDiagram :=
      Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono cornerLeft_le_pairCorner)) _ fun z ↦
        (cornerMember_mem_fallClass_iff _).2 z.2
    have : IsIso κ := Local.Sub.isIso_lift _ _ _
      (fun {d n} z z' e ↦ Subtype.ext (congrArg Subtype.val e :)) fun {d n} z hz ↦
        ⟨⟨z.1, (cornerMember_mem_fallClass_iff z).1 hz⟩, rfl⟩
    exact sq.of_iso (asIso κ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; rfl)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; rfl)
      (by simp) (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
  · by_cases hV : fallClass.HasMem (d := d) w
    · exact Or.inl hV
    · refine Or.inr ?_
      simp only [AtomClass.HasMem, not_forall] at hV
      obtain ⟨x, rfl, hx⟩ := hV
      obtain ⟨g, hg, hgz⟩ := exists_cutImage_eq (hw x rfl) hx
      let u : Local.Index.mk 1 Local.pairIndex ⟶ d :=
        (SegalGamma.ofFun fun _ ↦ (finSuccEquiv d.1).symm (some x.1), g)
      have hlab : labelMap u.1 (0 : Fin 1) = some x.1 :=
        (finSuccEquiv d.1).apply_symm_apply _
      have hl : (0 : Fin 1) ∈ Local.labels u := (mem_labels_iff u).2 (by rw [hlab]; simp)
      refine ⟨⟨u, (isCornerRead_iff u hl).1 hg⟩, ?_⟩
      exact (cutElement_eq_some pairCuts hlab hg.isOuterAt).trans
        (congrArg (fun t ↦ some (x.1, t)) hgz)
  · obtain ⟨u, hu⟩ := y
    obtain ⟨u', hu'⟩ := y'
    change Local.Index.mk 1 Local.pairIndex ⟶ d at u u'
    change cutElement pairCuts u = cutElement pairCuts u' at e
    change ¬ fallClass.HasMem (cutElement pairCuts u) at hy
    change ¬ fallClass.HasMem (cutElement pairCuts u') at hy'
    have hr : ∀ (v : Local.Index.mk 1 Local.pairIndex ⟶ d),
        Local.face (d := d) v ∈ Local.pairCorner → ¬ fallClass.HasMem (cutElement pairCuts v) →
        ∃ β, ∃ h : IsCornerRead v.2, labelMap v.1 (0 : Fin 1) = some β ∧
          cutElement pairCuts v = some (β, cutImage pairCuts v.2 h.isOuterAt) ∧
          ¬ fallClass.Mem (atoms (cutImage pairCuts v.2 h.isOuterAt)) := fun v hv hn ↦ by
      obtain ⟨hl, hn'⟩ := not_forall.1 ((hasMem_cutElement_iff fallClass pairCuts v
        (pairRegion_le_validFaces ((Local.pairCorner_le_old.trans
          (Local.pairOld_le.trans Local.pairCell_le)) hv))).not.1 hn)
      obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.1 ((mem_labels_iff v).1 hl)
      have h := (isCornerRead_iff v hl).2 hv
      exact ⟨β, h, hβ, cutElement_eq_some pairCuts hβ h.isOuterAt, hn'⟩
    obtain ⟨β, h, hβ, ev, hn⟩ := hr u hu hy
    obtain ⟨γ, h', hγ, ev', -⟩ := hr u' hu' hy'
    obtain ⟨rfl, ec⟩ := Prod.mk.inj (Option.some.inj (ev.symm.trans (e.trans ev')))
    exact Subtype.ext (hom_ext_of_some hβ hγ (h.eq_of_cutImage h' hn ec))

/-- A chain over one cut has no component. -/
theorem hasMem_of_cellIndex_zero (V : AtomClass) (hV : V.Mem (k := 0) [])
    (z : Element (Local.Index.mk 1 (cellIndex 0 0))) : V.HasMem z := fun x _ ↦ by
  rw [show atoms x.2 = [] from congrArg (fun l ↦ split l)
    (congrArg Subtype.val ((congrArg x.2.map (Subsingleton.elim _ (𝟙 (0 : Fin 1)))).trans
      (x.2.map_id _)))]
  exact hV

/-- **The bottom of the left sides is idle** among the chains of the straight walk downwards. -/
theorem hasIdleBottom_fallSides : Walls.HasIdleBottom fallSides := by
  have e := cutElement_idleEdge (F := pairCuts)
    (α := SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (c := 0)
    (pairRegion_le_validFaces (pairFace_mem (by decide) (by decide)))
    (pairRegion_le_validFaces (pairFace_mem (by decide) (by decide))) (by decide)
  refine ⟨⟨_, hasMem_of_cellIndex_zero fallClass (mem_fallClass.2 (Or.inl rfl))
    (cutElement pairCuts (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌
      ((SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom 0))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)))⟩, congrArg SSet.π₀.mk (Subtype.ext ?_)⟩
  exact e

end CobordismProgram.Chains

end
