import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BesideValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Walks

/-!
# Levels of vertical strands between the cuts of a diagram

A diagram expands another when its levels are those of the other with levels of vertical strands
between them, whatever the brackets. Its components are those of the other, and its composite
value glues, along the other, the values of its levels on short strands one above another.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.IsExpansion`: levels of vertical strands put between.
* `FiniteTypeFoundations.QTangleDecomposition.IsExpansion.exists_naming`: the components agree.
* `FiniteTypeFoundations.QTangleDecomposition.IsExpansion.sameValue`: expansions of one diagram.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord
open StrandChord.CompletedChordAlgebra (pull glue)

namespace QTangleDecomposition

variable {X X' Y : Type}

/-- A successor is a point of the same component. -/
theorem componentOf_next (D : QTangleDecomposition X) {a b : D.Strand}
    (h : QTangle.next? D.top D.levels a.1 = some b.1) : D.componentOf b = D.componentOf a := by
  rw [componentOf_eq_iff]
  have ha : a.1 ∈ D.walk (D.componentOf a) := (D.componentOf_eq_iff a _).mp rfl
  have hm := List.mem_map_of_mem (f := QTangle.next? D.top D.levels) ha
  rw [h] at hm
  cases hc : D.closed (D.componentOf a)
  · rw [(D.walk_arc _ hc).2] at hm
    simp only [List.mem_append, List.mem_map, Option.some.injEq, exists_eq_right,
      List.mem_singleton, reduceCtorEq, or_false] at hm
    exact List.mem_of_mem_tail hm
  · rw [D.walk_circle _ hc] at hm
    simpa using hm

/-- A successor is the next piece. -/
theorem piece_next (D : QTangleDecomposition X) (hD : ∀ x, D.closed x = false) {a b : D.Strand}
    (h : QTangle.next? D.top D.levels a.1 = some b.1) :
    D.piece b = ((D.piece a).1, (D.piece a).2 + 1) := by
  have hc := D.componentOf_next h
  have ha : a.1 ∈ D.walk (D.componentOf a) := (D.componentOf_eq_iff a _).mp rfl
  have ho := D.isOrbit_walk (D.componentOf a)
  rw [hD] at ho
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ha
  have hlt : i + 1 < (D.walk (D.componentOf a)).length := by
    by_contra hge
    have hl := ho.map_getLast
    simp only [Bool.false_eq_true, if_false, List.getLast_eq_getElem] at hl
    have : i = (D.walk (D.componentOf a)).length - 1 := by omega
    subst this
    rw [e, h] at hl
    cases hl
  have := ho.map_getElem i hlt
  rw [e, h] at this
  simp only [piece, hc, Option.some.inj this, ← e, (D.walk_nodup _).1.idxOf_getElem]

/-- The cut `j` of `E` carries the directions of the cut `blk j` of `E₀`, and between two cuts of
`E` there is a level of vertical strands or the level of `E₀` between theirs. -/
structure IsExpansion (E : QTangleDecomposition X) (E₀ : QTangleDecomposition Y) (blk : ℕ → ℕ) : Prop where
  /-- The top cuts correspond. -/
  first : blk 0 = 0
  /-- The bottom cuts correspond. -/
  last : blk E.levels.length = E₀.levels.length
  /-- The directions on corresponding cuts agree. -/
  dirs : ∀ j ≤ E.levels.length,
    (QTangle.dirs E.top E.levels).getD j [] = (QTangle.dirs E₀.top E₀.levels).getD (blk j) []
  /-- A level is one of vertical strands or one of `E₀`. -/
  step : ∀ j < E.levels.length,
    (blk (j + 1) = blk j ∧ (QTangle.rows E.levels).getD j [] =
      List.replicate ((QTangle.dirs E.top E.levels).getD j []).length .id) ∨
    (blk (j + 1) = blk j + 1 ∧
      (QTangle.rows E.levels).getD j [] = (QTangle.rows E₀.levels).getD (blk j) [])

/-- The cut that corresponds, with the place on it. -/
def shade (blk : ℕ → ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (blk s.1, s.2)

/-- The levels passed along a strand from where it begins on the line at which it may enter. -/
def travel (E : QTangleDecomposition X) (s : ℕ × ℕ) : ℕ :=
  if E.isUp s then E.levels.length - s.1 else s.1

namespace IsExpansion

variable {E : QTangleDecomposition X} {E' : QTangleDecomposition X'} {E₀ : QTangleDecomposition Y} {blk blk' : ℕ → ℕ}

theorem blk_le (h : E.IsExpansion E₀ blk) {j : ℕ} (hj : j ≤ E.levels.length) :
    blk j ≤ E₀.levels.length := by
  have key : ∀ k, j + k ≤ E.levels.length → blk j ≤ blk (j + k) := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      have := ih (by omega)
      rcases h.step (j + k) (by omega) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [← Nat.add_assoc] <;> omega
  have := key (E.levels.length - j) (by omega)
  rwa [Nat.add_sub_cancel' hj, h.last] at this

theorem shade_mem (h : E.IsExpansion E₀ blk) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points E.top E.levels) :
    shade blk s ∈ QTangle.points E₀.top E₀.levels := by
  rw [mem_points_iff] at hs ⊢
  exact ⟨h.blk_le hs.1, h.dirs s.1 hs.1 ▸ hs.2⟩

/-- The short strand of `E₀` that corresponds. -/
def shadeStrand (h : E.IsExpansion E₀ blk) (s : E.Strand) : E₀.Strand :=
  ⟨shade blk s.1, h.shade_mem s.2⟩

theorem isUp_shade (h : E.IsExpansion E₀ blk) {s : ℕ × ℕ} (hs : s.1 ≤ E.levels.length) :
    E₀.isUp (shade blk s) = E.isUp s := by
  unfold QTangleDecomposition.isUp QTangle.isUp shade
  rw [h.dirs s.1 hs]

/-- A step in the expansion is a step along a vertical strand or a step below. -/
theorem next?_shade (h : E.IsExpansion E₀ blk) {u v : E.Strand}
    (hv : QTangle.next? E.top E.levels u.1 = some v.1) :
    (shade blk v.1 = shade blk u.1 ∧ E.travel u.1 < E.travel v.1) ∨
      QTangle.next? E₀.top E₀.levels (shade blk u.1) = some (shade blk v.1) := by
  obtain ⟨⟨j, i⟩, hu⟩ := u
  obtain ⟨v, hv'⟩ := v
  rw [mem_points_iff] at hu hv'
  have hup := h.isUp_shade (s := (j, i)) hu.1
  simp only [QTangleDecomposition.isUp] at hup
  change QTangle.next? E.top E.levels (j, i) = some v at hv
  change _ ∨ QTangle.next? E₀.top E₀.levels (blk j, i) = some (shade blk v)
  simp only [QTangle.next?, shade] at hu hv hv' hup ⊢
  simp only [hup]
  cases hd : QTangle.isUp E.top E.levels (j, i)
  · simp only [hd, Bool.false_eq_true, if_false] at hv ⊢
    split_ifs at hv with hj
    rcases h.step j hj with ⟨e, hr⟩ | ⟨e, hr⟩
    · rw [hr, ← List.append_nil (List.replicate _ _),
        Diagram.simpleThrough_replicate_left _ _ _ _ hu.2] at hv
      obtain rfl := Option.some.inj hv
      have : E.isUp (j + 1, i) = E.isUp (j, i) := by
        rw [← h.isUp_shade (s := (j, i)) hu.1, ← h.isUp_shade (s := (j + 1, i)) hj, shade, shade, e]
      simp only [QTangle.exitPoint, Bool.not_true, Bool.false_eq_true, if_false, travel, e,
        this, show E.isUp (j, i) = false from hd]
      exact Or.inl ⟨trivial, Nat.lt_succ_self j⟩
    · have hlt : blk j < E₀.levels.length := by
        have := h.blk_le (j := j + 1) hj
        omega
      rw [hr] at hv
      rw [if_pos hlt, ← Option.some.inj hv]
      refine Or.inr (congrArg some ?_)
      simp only [QTangle.exitPoint]
      split_ifs <;> simp [e]
  · simp only [hd, if_true] at hv ⊢
    split_ifs at hv with hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hk : k < E.levels.length := hu.1
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hv hu hd ⊢
    rcases h.step k hk with ⟨e, hr⟩ | ⟨e, hr⟩
    · have hi : i < ((QTangle.dirs E.top E.levels).getD k []).length := by
        rw [h.dirs k hk.le, ← e, ← h.dirs (k + 1) hu.1]
        exact hu.2
      rw [hr, ← List.append_nil (List.replicate _ _),
        Diagram.simpleThrough_replicate_left _ _ _ _ hi] at hv
      obtain rfl := Option.some.inj hv
      have : E.isUp (k, i) = E.isUp (k + 1, i) := by
        rw [← h.isUp_shade (s := (k, i)) hk.le, ← h.isUp_shade (s := (k + 1, i)) hu.1, shade,
          shade, e]
      simp only [QTangle.exitPoint, Bool.not_false, if_true, travel, e, this,
        show E.isUp (k + 1, i) = true from hd]
      exact Or.inl ⟨trivial, by omega⟩
    · rw [hr] at hv
      rw [e, if_neg (by omega), ← Option.some.inj hv, Nat.add_sub_cancel]
      refine Or.inr (congrArg some ?_)
      simp only [QTangle.exitPoint]
      split_ifs <;> simp [e]

/-- A point without successor lies over one without successor. -/
theorem next?_shade_eq_none (h : E.IsExpansion E₀ blk) {u : E.Strand}
    (hv : QTangle.next? E.top E.levels u.1 = none) :
    QTangle.next? E₀.top E₀.levels (shade blk u.1) = none := by
  obtain ⟨⟨j, i⟩, hu⟩ := u
  rw [mem_points_iff] at hu
  have hup := h.isUp_shade (s := (j, i)) hu.1
  simp only [QTangleDecomposition.isUp] at hup
  change QTangle.next? E.top E.levels (j, i) = none at hv
  change QTangle.next? E₀.top E₀.levels (blk j, i) = none
  simp only [QTangle.next?, shade] at hu hv hup ⊢
  simp only [hup]
  cases hd : QTangle.isUp E.top E.levels (j, i)
  · simp only [hd, Bool.false_eq_true, if_false] at hv ⊢
    split_ifs at hv with hj
    obtain rfl : j = E.levels.length := by omega
    rw [h.last, if_neg (lt_irrefl _)]
  · simp only [hd, if_true] at hv ⊢
    split_ifs at hv with hj
    obtain rfl := hj
    rw [h.first, if_pos rfl]

theorem enters_shade (h : E.IsExpansion E₀ blk) {s : ℕ × ℕ}
    (he : QTangle.enters E.top E.levels s = true) :
    QTangle.enters E₀.top E₀.levels (shade blk s) = true := by
  simp only [QTangle.enters, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at he ⊢
  obtain ⟨j, i⟩ := s
  dsimp only [shade] at he ⊢
  rcases he with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · exact Or.inl ⟨h.first, (h.isUp_shade (s := (0, i)) (Nat.zero_le _)).trans hd⟩
  · exact Or.inr ⟨h.last, (h.isUp_shade (s := (E.levels.length, i)) le_rfl).trans hd⟩

/-- The place of a short strand in its component, read below and then along the levels. -/
def order (h : E.IsExpansion E₀ blk) (s : E.Strand) : ℕ :=
  (E₀.piece (h.shadeStrand s)).2 * (E.levels.length + 1) + E.travel s.1

theorem travel_le (s : E.Strand) : E.travel s.1 ≤ E.levels.length := by
  have := (mem_points_iff.mp s.2).1
  unfold travel
  split_ifs <;> omega

theorem order_next (h : E.IsExpansion E₀ blk) (h₀ : ∀ y, E₀.closed y = false) {u v : E.Strand}
    (hv : QTangle.next? E.top E.levels u.1 = some v.1) :
    h.order u < h.order v ∧
      E₀.componentOf (h.shadeStrand v) = E₀.componentOf (h.shadeStrand u) := by
  rcases h.next?_shade hv with ⟨e, ht⟩ | e
  · have e' : h.shadeStrand v = h.shadeStrand u := Subtype.ext e
    simp only [order, e', and_true]
    omega
  · have hp := E₀.piece_next h₀ (a := h.shadeStrand u) (b := h.shadeStrand v) e
    refine ⟨?_, congrArg Prod.fst hp⟩
    simp only [order, hp, Nat.succ_mul]
    have := travel_le u
    omega

/-- An expansion of arcs has no circle. -/
theorem closed_eq_false (h : E.IsExpansion E₀ blk) (h₀ : ∀ y, E₀.closed y = false) (x : X) :
    E.closed x = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨m, hm, hmax⟩ := ((E.walk x).pmap Subtype.mk (E.walk_nodup x).2).toFinset.exists_max_image
    h.order ⟨⟨_, (E.walk_nodup x).2 _ (List.head_mem (E.walk_ne_nil x))⟩, by simp⟩
  have hmw : m.1 ∈ E.walk x := by
    simp only [List.mem_toFinset, List.mem_pmap] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    exact ha
  have hn := List.mem_map_of_mem (f := QTangle.next? E.top E.levels) hmw
  rw [E.walk_circle x hc, List.mem_map] at hn
  obtain ⟨v, hv, hv'⟩ := hn
  rw [List.mem_rotate] at hv
  have hvs := (E.walk_nodup x).2 v hv
  have h1 := (h.order_next h₀ (u := m) (v := ⟨v, hvs⟩) hv'.symm).1
  have h2 := hmax ⟨v, hvs⟩ (by simp [hv])
  omega

/-- Along a component of an expansion the order increases and the component below stays. -/
theorem order_getElem (h : E.IsExpansion E₀ blk) (h₀ : ∀ y, E₀.closed y = false) (x : X) :
    ∀ {i k : ℕ} {a b : E.Strand}, i < k → (E.walk x)[i]? = some a.1 →
      (E.walk x)[k]? = some b.1 → h.order a < h.order b ∧
        E₀.componentOf (h.shadeStrand b) = E₀.componentOf (h.shadeStrand a) := by
  intro i k
  induction k with
  | zero => intro a b hik; omega
  | succ k ih =>
    intro a b hik ha hb
    obtain ⟨hk, hb⟩ := List.getElem?_eq_some_iff.mp hb
    have hn := (E.isOrbit_walk x).map_getElem k hk
    rw [hb] at hn
    let c : E.Strand := ⟨_, (E.walk_nodup x).2 _ (List.getElem_mem (show k < _ by omega))⟩
    obtain ⟨h1, h2⟩ := h.order_next h₀ (u := c) (v := b) hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik | rfl
    · obtain ⟨h3, h4⟩ := ih (a := a) (b := c) hik ha
        (List.getElem?_eq_getElem (show k < (E.walk x).length by omega))
      exact ⟨h3.trans h1, h2.trans h4⟩
    · rw [List.getElem?_eq_getElem (show i < (E.walk x).length by omega)] at ha
      obtain rfl : c = a := Subtype.ext (Option.some.inj ha)
      exact ⟨h1, h2⟩

/-- **The components of an expansion are those of the diagram it expands.** -/
theorem exists_naming (h : E.IsExpansion E₀ blk) (h₀ : ∀ y, E₀.closed y = false) :
    ∃ e : X ≃ Y, E.IsMatching E₀ e.symm ∧
      ∀ s : E.Strand, E₀.componentOf (h.shadeStrand s) = e (E.componentOf s) := by
  let hd : X → E.Strand := fun x => ⟨_, (E.walk_nodup x).2 _ (E.walk_head_mem x)⟩
  let f : X → Y := fun x => E₀.componentOf (h.shadeStrand (hd x))
  have hcl := h.closed_eq_false h₀
  have hf : ∀ s : E.Strand, E₀.componentOf (h.shadeStrand s) = f (E.componentOf s) := by
    intro s
    have hs : s.1 ∈ E.walk (E.componentOf s) := (E.componentOf_eq_iff s _).mp rfl
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hs
    have h0 : (E.walk (E.componentOf s))[0]? = some (hd (E.componentOf s)).1 := by
      simp [hd, List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (List.length_pos_iff.mpr (E.walk_ne_nil _))]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [List.getElem?_eq_getElem hi, e] at h0
      exact congrArg _ (congrArg _ (Subtype.ext (Option.some.inj h0)))
    · exact (h.order_getElem h₀ _ hpos h0 ((List.getElem?_eq_getElem hi).trans
        (congrArg some e))).2
  have hhead : ∀ x, (E₀.walk (f x)).headD (0, 0) = shade blk (hd x).1 := by
    intro x
    obtain ⟨y, -, hy⟩ := E₀.exists_arc_of_enters (h.shade_mem (hd x).2)
      (h.enters_shade (E.walk_arc x (hcl x)).1)
    have : f x = y := (E₀.componentOf_eq_iff _ y).mpr (hy ▸ List.head_mem _ : shade blk _ ∈ _)
    rw [this, List.headD_eq_head?_getD, List.head?_eq_some_head (E₀.walk_ne_nil y),
      Option.getD_some, hy]
  have hinj : Function.Injective f := by
    intro x x' e
    have e' := hhead x
    rw [e, hhead x'] at e'
    have h1 := (E.walk_arc x (hcl x)).1
    have h2 := (E.walk_arc x' (hcl x')).1
    have hi : ((E.walk x').headD (0, 0)).2 = ((E.walk x).headD (0, 0)).2 := by
      simpa [shade, hd] using congrArg Prod.snd e'
    have hu : E.isUp ((E.walk x').headD (0, 0)) = E.isUp ((E.walk x).headD (0, 0)) := by
      rw [← h.isUp_shade (mem_points_iff.mp (hd x').2).1,
        ← h.isUp_shade (mem_points_iff.mp (hd x).2).1]
      exact congrArg _ e'
    exact E.eq_of_entryPlace_eq (hcl x) (hcl x') (by simp only [entryPlace, hu, hi])
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨he, -⟩ := E₀.walk_arc y (h₀ y)
    have hp : (E₀.walk y).headD (0, 0) ∈ E₀.walk y := E₀.walk_head_mem y
    generalize (E₀.walk y).headD (0, 0) = s at he hp
    obtain ⟨k, i⟩ := s
    have hs := mem_points_iff.mp ((E₀.walk_nodup y).2 _ hp)
    simp only [QTangle.enters, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨j, hj, rfl⟩ : ∃ j ≤ E.levels.length, blk j = k := by
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [⟨0, Nat.zero_le _, h.first⟩, ⟨_, le_rfl, h.last⟩]
    have hm : (j, i) ∈ QTangle.points E.top E.levels :=
      mem_points_iff.mpr ⟨hj, (h.dirs j hj).symm ▸ hs.2⟩
    exact ⟨_, (hf ⟨(j, i), hm⟩).symm.trans ((E₀.componentOf_eq_iff _ y).mpr hp)⟩
  have hb : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective f hb, ⟨fun y => (hcl _).trans (h₀ y).symm, fun y _ => ?_,
    fun y _ => ?_⟩, hf⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [Equiv.ofBijective_symm_apply_apply f hb x]
    simp only [entryPlace, hhead, h.isUp_shade (mem_points_iff.mp (hd x).2).1, hd]
    rfl
  · obtain ⟨x, rfl⟩ := hsurj y
    rw [Equiv.ofBijective_symm_apply_apply f hb x]
    have hm := E.walk_last_mem x
    let z : E.Strand := ⟨_, (E.walk_nodup x).2 _ hm⟩
    have hz : QTangle.next? E.top E.levels z.1 = none := by
      have := (E.isOrbit_walk x).map_getLast
      simp only [hcl x, Bool.false_eq_true, if_false] at this
      simpa [z, List.getLastD_eq_getLast?,
        List.getLast?_eq_getLast_of_ne_nil (E.walk_ne_nil x)] using this
    obtain ⟨y, -, hy⟩ := E₀.exists_arc_of_next?_eq_none (h.shade_mem z.2)
      (h.next?_shade_eq_none hz)
    have e1 : f x = y := by
      rw [← (E.componentOf_eq_iff z x).mpr hm, ← hf z]
      exact (E₀.componentOf_eq_iff _ y).mpr (hy ▸ List.getLast_mem _ : shade blk _ ∈ _)
    have e2 : (E₀.walk (f x)).getLastD (0, 0) = shade blk z.1 := by
      rw [e1, List.getLastD_eq_getLast?,
        List.getLast?_eq_getLast_of_ne_nil (E₀.walk_ne_nil y), Option.getD_some, hy]
    simp only [exitPlace, e2, h.isUp_shade (mem_points_iff.mp z.2).1]
    rfl

/-- The short strands over one of `E₀`, the higher cut first. -/
def column (h : E.IsExpansion E₀ blk) (s : E.Strand) : E₀.Strand × ℕ :=
  (h.shadeStrand s, E.levels.length - s.1.1)

theorem column_injective (h : E.IsExpansion E₀ blk) : Function.Injective h.column := by
  intro a b e
  simp only [column, shadeStrand, shade, Prod.mk.injEq, Subtype.mk.injEq] at e
  have := (mem_points_iff.mp a.2).1
  have := (mem_points_iff.mp b.2).1
  exact Subtype.ext (Prod.ext (by omega) e.1.2)

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] {R : Type*} [CommRing R]
  [Algebra ℚ R]

omit [Fintype X] in
/-- **The composite value of an expansion glues along the diagram it expands the values of the
levels set one above another.** -/
theorem compositeValue_renamed_eq (h : E.IsExpansion E₀ blk) (h₀ : ∀ y, E₀.closed y = false)
    {e : X ≃ Y} (he : ∀ s : E.Strand, E₀.componentOf (h.shadeStrand s) = e (E.componentOf s))
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    (E.renamed e).compositeValue Φ = glue R E₀.piece (fun s => !E₀.isUp s.1)
      (glue R h.column (fun _ => false) (List.ofFn (E.levelValue Φ)).prod) := by
  have hf : ∀ (y : Y) (x : X), some (e.symm y) = some x ↔ e x = y := fun y x => by
    rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]
  rw [compositeValue_renamed, compositeValue,
    CompletedChordAlgebra.pull_glue_of_injective hf (piece_injective E)]
  refine (CompletedChordAlgebra.glue_glue R h.column_injective (piece_injective E₀)
    (fun _ => false) (fun s => !E₀.isUp s.1) ?_ (fun a => (he a).symm) ?_ ?_ _).symm
  · intro a b hab
    rw [Prod.mk.injEq] at hab
    exact piece_injective E (Prod.ext (e.injective hab.1) hab.2)
  · intro a b hab hlt
    have hc : E.componentOf b = E.componentOf a := (e.injective hab).symm
    have ha : a.1 ∈ E.walk (E.componentOf a) := (E.componentOf_eq_iff a _).mp rfl
    have hb : b.1 ∈ E.walk (E.componentOf a) := (E.componentOf_eq_iff b _).mp hc
    simp only [piece, hc] at hlt
    have hord := (h.order_getElem h₀ _ hlt (List.getElem?_idxOf ha) (List.getElem?_idxOf hb)).1
    simp only [order] at hord
    have hpa := travel_le a
    have hpb := travel_le b
    rcases lt_trichotomy (E₀.piece (h.shadeStrand a)).2 (E₀.piece (h.shadeStrand b)).2 with
      hk | hk | hk
    · exact Or.inl hk
    · have hs : h.shadeStrand a = h.shadeStrand b := piece_injective E₀
        (Prod.ext ((he a).trans ((congrArg e hc.symm).trans (he b).symm)) hk)
      refine Or.inr ⟨hs, ?_⟩
      rw [hk] at hord
      have hua := h.isUp_shade (mem_points_iff.mp a.2).1
      have hub := h.isUp_shade (mem_points_iff.mp b.2).1
      have hab' : shade blk a.1 = shade blk b.1 := congrArg Subtype.val hs
      have := (mem_points_iff.mp a.2).1
      have := (mem_points_iff.mp b.2).1
      simp only [travel, ← hua, ← hub, ← hab'] at hord
      simp only [column, shadeStrand]
      rcases Bool.eq_false_or_eq_true (E₀.isUp (shade blk a.1)) with hu | hu <;>
        simp [hu] at hord ⊢ <;> omega
    · have : (E₀.piece (h.shadeStrand b)).2 * (E.levels.length + 1) + (E.levels.length + 1) ≤
          (E₀.piece (h.shadeStrand a)).2 * (E.levels.length + 1) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hk
      omega
  · intro a
    simp only [Bool.false_xor]
    exact congrArg (! ·) (h.isUp_shade (mem_points_iff.mp a.2).1).symm

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
/-- The minima of an expansion whose minima are those below. -/
theorem numMinima_eq (h : E.IsExpansion E₀ blk) {e : X ≃ Y}
    (he : ∀ s : E.Strand, E₀.componentOf (h.shadeStrand s) = e (E.componentOf s))
    (hc : (cupPoints E.levels).map (shade blk) = cupPoints E₀.levels) (x : X) :
    E.numMinima x = E₀.numMinima (e x) := by
  rw [numMinima_eq_countP, numMinima_eq_countP, ← hc, List.countP_map]
  refine List.countP_congr fun s hs => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  constructor
  · intro hx
    have hp := (E.walk_nodup x).2 s hx
    exact (E₀.componentOf_eq_iff (h.shadeStrand ⟨s, hp⟩) (e x)).mp
      ((he _).trans (congrArg e ((E.componentOf_eq_iff ⟨s, hp⟩ x).mpr hx)))
  · intro hx
    have hs' := fst_lt_of_mem_cupPoints hs
    have hp : s ∈ QTangle.points E.top E.levels :=
      mem_points_iff.mpr ⟨hs'.le, (h.dirs s.1 hs'.le).symm ▸
        (mem_points_iff.mp ((E₀.walk_nodup _).2 _ hx)).2⟩
    refine (E.componentOf_eq_iff ⟨s, hp⟩ x).mp (e.injective ?_)
    rw [← he]
    exact (E₀.componentOf_eq_iff _ _).mpr hx

end IsExpansion

/-- Numbering the components keeps the value. -/
theorem sameValue_renamed {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] [Fintype X]
    [DecidableEq X] (Φ : CompletedChordAlgebra R (Fin 3)) (D : QTangleDecomposition X) (e : X ≃ Fin n) :
    SameValue Φ D (D.renamed e) := by
  refine ⟨rfl, rfl, e.symm, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun d => ?_⟩
  show (completedChordsToJacobi R (fun i => D.closed (e.symm i))
    ((D.renamed e).withNu Φ fun i => D.numMinima (e.symm i))).1 d = _
  rw [withNu_renamed Φ D e]
  exact completedChordsToJacobi_rename e D.closed _ d

/-- **Expansions of one diagram have the same value when their levels, set one above another,
glue to the same series.** -/
theorem IsExpansion.sameValue {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] [Fintype X]
    [DecidableEq X] [Fintype X'] [DecidableEq X'] {Φ : CompletedChordAlgebra R (Fin 3)}
    {E : QTangleDecomposition X} {E' : QTangleDecomposition X'} {E₀ : QTangleDecomposition (Fin n)}
    {blk blk' : ℕ → ℕ} (h : E.IsExpansion E₀ blk) (h' : E'.IsExpansion E₀ blk')
    (h₀ : ∀ y, E₀.closed y = false) (ht : E.top = E'.top) (hb : E.bottom = E'.bottom)
    (hc : (cupPoints E.levels).map (shade blk) = cupPoints E₀.levels)
    (hc' : (cupPoints E'.levels).map (shade blk') = cupPoints E₀.levels)
    (hv : glue R E₀.piece (fun s => !E₀.isUp s.1)
        (glue R h.column (fun _ => false) (List.ofFn (E.levelValue Φ)).prod) =
      glue R E₀.piece (fun s => !E₀.isUp s.1)
        (glue R h'.column (fun _ => false) (List.ofFn (E'.levelValue Φ)).prod)) :
    SameValue Φ E E' := by
  obtain ⟨e, hm, he⟩ := h.exists_naming h₀
  obtain ⟨e', hm', he'⟩ := h'.exists_naming h₀
  refine (sameValue_renamed Φ E e).trans
    (SameValue.trans ?_ (sameValue_renamed Φ E' e').symm)
  have hcl : (E.renamed e).closed = (E'.renamed e').closed :=
    funext fun y => (hm.closed y).trans (hm'.closed y).symm
  have hw : (E.renamed e).withNu Φ (E.renamed e).numMinima =
      (E'.renamed e').withNu Φ (E'.renamed e').numMinima := by
    unfold withNu
    rw [h.compositeValue_renamed_eq h₀ he, h'.compositeValue_renamed_eq h₀ he', hv]
    refine congrArg (fun f : Fin n → ℕ =>
      ((Finset.univ.toList.map fun y => onComponent y (nu Φ ^ f y)).prod * _))
      (funext fun y => ?_)
    rw [numMinima_renamed, numMinima_renamed, h.numMinima_eq he hc, h'.numMinima_eq he' hc']
    simp
  have hmm : (E.renamed e).IsMatching (E'.renamed e') (Equiv.refl (Fin n)) :=
    ⟨fun y => congrFun hcl y,
      fun y hy => (hm.entry y ((hm'.closed y).symm.trans hy)).trans
        (hm'.entry y ((hm'.closed y).symm.trans hy)).symm,
      fun y hy => (hm.exit y ((hm'.closed y).symm.trans hy)).trans
        (hm'.exit y ((hm'.closed y).symm.trans hy)).symm⟩
  refine ⟨ht, hb, Equiv.refl _, hmm, fun d => ?_⟩
  have key : ∀ (cl cl' : Fin n → Bool) (_ : cl = cl') (u : CompletedChordAlgebra R (Fin n))
      (hj : Jacobi.IsJoining (Jacobi.skeletonKinds cl) (Jacobi.skeletonKinds cl') fun y => [y]),
      (completedChordsToJacobi R cl' u).1 d =
        Jacobi.TangleSpace.join R _ _ _ hj ((completedChordsToJacobi R cl u).1 d) := by
    rintro cl _ rfl u hj
    exact (Jacobi.TangleSpace.join_refl R hj _).symm
  show (completedChordsToJacobi R (E'.renamed e').closed _).1 d = _
  rw [← hw]
  exact key _ _ hcl _ _

end QTangleDecomposition

end FiniteTypeFoundations

end
