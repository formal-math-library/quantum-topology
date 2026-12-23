import Canon.CobordismLow.DimensionOne.Proofs.Lists.Key
import Mathlib.Order.Fin.Basic

/-!
# The pairing of cores

A core word uses every inner slab for a turn.  Apart from the two straight cores and the cap,
every core is either a parent or the child of exactly one parent, of the same stage; a face of a
parent has only pieces of lower stage unless it is the face at the first turn, which gives the
child.

## Main definitions

* `Lists.IsCoreWord k p`: the core words over `k + 1` levels.
* `Lists.parentWord`: the parent of a child.
* `Lists.faceMap j`: the levels other than `j`.

## Main results

* `Lists.childWord_spec`, `Lists.parentWord_spec`, `Lists.core_cases`: the pairing.
* `Lists.slabMap_faceMap`, `Lists.stage_face_lt`, `Lists.pieces_child_face`: faces of parents.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' : ℕ}

/-- A word over `k + 1` levels that turns in every inner slab. -/
def IsCoreWord (k : ℕ) (p : Bool × List ℕ) : Prop :=
  Zigzag k p.1 (startSlab k p.1) p.2 ∧ ∀ s, 1 ≤ s → s ≤ k → s ∈ p.2

/-- The parent of a child word. -/
def parentWord : Bool × List ℕ → Bool × List ℕ
  | (true, x :: r) => (true, x :: r.map fun y => if x ≤ y then y + 1 else y)
  | (_, t) => (true, (t.toFinset.card + 1) :: t)

/-- A map that keeps the strict order of neighbours keeps zigzags. -/
theorem Zigzag.map {g : ℕ → ℕ} {up : Bool} {u : ℕ} {t : List ℕ} (h : Zigzag k up u t)
    (hrange : ∀ s ∈ t, 1 ≤ g s ∧ g s ≤ k') (hu : ∀ s ∈ t.head?, if up then g u < g s else g s < g u)
    (hg : ∀ a ∈ t, ∀ b ∈ t.tail, a < b → g a < g b)
    (hg' : ∀ a ∈ t, ∀ b ∈ t.tail, b < a → g b < g a) :
    Zigzag k' up (g u) (t.map g) := by
  induction t generalizing up u with
  | nil => trivial
  | cons x t ih =>
    obtain ⟨hx₁, hx₂, hux, ht⟩ := h
    refine ⟨(hrange x (by simp)).1, (hrange x (by simp)).2, hu x (by simp), ?_⟩
    refine ih ht (fun s hs => hrange s (List.mem_cons_of_mem _ hs)) (fun s hs => ?_)
      (fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_of_mem_tail hb))
      fun a ha b hb => hg' a (List.mem_cons_of_mem _ ha) b (List.mem_of_mem_tail hb)
    cases t with
    | nil => simp at hs
    | cons y t =>
      obtain rfl : y = s := by simpa using hs
      obtain ⟨-, -, hxy, -⟩ := ht
      cases up <;> simp at hxy ⊢
      · exact hg x (by simp) y (by simp) hxy
      · exact hg' x (by simp) y (by simp) hxy

/-- The slabs of a core are all inner slabs. -/
theorem IsCoreWord.toFinset_eq {p : Bool × List ℕ} (h : IsCoreWord k p) :
    p.2.toFinset = Finset.Icc 1 k := by
  ext s
  simp only [List.mem_toFinset, Finset.mem_Icc]
  exact ⟨fun hs => h.1.mem_bounds hs, fun hs => h.2 s hs.1 hs.2⟩

/-- A core has as many slabs as inner slabs. -/
theorem IsCoreWord.card_eq {p : Bool × List ℕ} (h : IsCoreWord k p) : p.2.toFinset.card = k := by
  rw [h.toFinset_eq, Nat.card_Icc]
  omega

/-- The places in a core are the slabs themselves. -/
theorem IsCoreWord.rank_eq {p : Bool × List ℕ} (h : IsCoreWord k p) {s : ℕ} (hs : s ∈ p.2) :
    rank p.2 s = s := by
  have := h.1.mem_bounds hs
  rw [rank, h.toFinset_eq, show (Finset.Icc 1 k).filter (· ≤ s) = Finset.Icc 1 s by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega, Nat.card_Icc]
  omega

/-- A core is its own core. -/
theorem IsCoreWord.coreWord_eq {p : Bool × List ℕ} (h : IsCoreWord k p) :
    coreWord p.1 p.2 = p :=
  Prod.ext rfl ((List.map_congr_left fun _ hs => h.rank_eq hs).trans (List.map_id _))

/-- The core of a component is a core. -/
theorem isCoreWord_core {l : List (Crossing k α)} (hl : IsList l) :
    IsCoreWord (turns l).toFinset.card (core l) := by
  obtain ⟨hz, -⟩ := shape_eq_word hl
  set t := turns l
  have hzero : rank t 0 = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs hs0 => ?_)
    have := (hz.mem_bounds (List.mem_toFinset.1 hs)).1
    omega
  have htop : rank t (k + 1) = t.toFinset.card := by
    refine congrArg Finset.card (Finset.filter_true_of_mem fun s hs => ?_)
    have := (hz.mem_bounds (List.mem_toFinset.1 hs)).2
    omega
  refine ⟨?_, fun s hs₁ hs₂ => ?_⟩
  · change Zigzag t.toFinset.card (startsUp l) (startSlab _ (startsUp l)) (t.map (rank t))
    set g : ℕ → ℕ := fun s => if s = k + 1 then t.toFinset.card + 1 else rank t s with hg
    have hgr : ∀ s ∈ t, g s = rank t s := fun s hs => by
      have := (hz.mem_bounds hs).2
      simp only [hg]
      rw [if_neg (by omega)]
    have hmap : t.map (rank t) = t.map g := (List.map_congr_left hgr).symm
    have hstart : startSlab t.toFinset.card (startsUp l) = g (startSlab k (startsUp l)) := by
      cases startsUp l <;> simp [startSlab, hg, hzero]
    rw [hmap, hstart]
    refine hz.map (fun s hs => by rw [hgr s hs]; exact rank_mem hs) (fun s hs => ?_)
      (fun a ha b hb hab => ?_) fun a ha b hb hab => ?_
    · have hst : s ∈ t := List.mem_of_mem_head? hs
      have hb := rank_mem hst
      rw [hgr s hst]
      cases startsUp l <;> simp [startSlab, hg, hzero] <;> omega
    · rw [hgr a ha, hgr b (List.mem_of_mem_tail hb)]
      exact rank_lt_rank (List.mem_of_mem_tail hb) hab
    · rw [hgr a ha, hgr b (List.mem_of_mem_tail hb)]
      exact rank_lt_rank ha hab
  · change s ∈ t.map (rank t)
    have hsub : (t.map (rank t)).toFinset ⊆ Finset.Icc 1 t.toFinset.card := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
      exact Finset.mem_Icc.2 (rank_mem hw)
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [card_toFinset_map_rank, Nat.card_Icc]
      omega)
    exact List.mem_toFinset.1 (heq ▸ Finset.mem_Icc.2 ⟨hs₁, hs₂⟩)

/-- The child of a parent core is a core with one slab less and the same stage, and is not a
parent; it has the parent back as its parent. -/
theorem childWord_spec {p : Bool × List ℕ} (h : IsCoreWord (k + 1) p) (hp : IsParentWord p) :
    IsCoreWord k (childWord p) ∧ 1 ≤ k ∧ ¬IsParentWord (childWord p) ∧
      parentWord (childWord p) = p ∧
      wordStage (childWord p).1 (childWord p).2 = wordStage p.1 p.2 := by
  obtain ⟨up, _ | ⟨x, r⟩⟩ := p
  · exact hp.elim
  obtain ⟨rfl, hxr, hr⟩ := hp
  have hcard := h.card_eq
  have hrankx := h.rank_eq (s := x) (by simp)
  obtain ⟨⟨hx₁, hx₂, -, ht⟩, hall⟩ := h
  obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  have hyx : y < x := by simpa using ht.2.2.1
  have hy₁ := (ht.mem_bounds (List.mem_cons_self ..)).1
  have hmem : ∀ s, 1 ≤ s → s ≤ k + 1 → s ≠ x → s ∈ y :: r' := fun s h₁ h₂ hne =>
    (List.mem_cons.1 (hall s h₁ h₂)).resolve_left hne
  have hk : 1 ≤ k := by omega
  simp only at hcard
  have hstagep : wordStage true (x :: y :: r') = mkStage (r'.length + 2) (k + 1) x := by
    simp only [wordStage, if_true, if_neg hxr, hrankx, hcard, List.length_cons]
  by_cases hx : x < k + 1
  · have hc : childWord (true, x :: y :: r') =
        (true, x :: (y :: r').map fun z => if x < z then z - 1 else z) := by
      simp only [childWord, hcard, if_pos hx, List.map_cons, lt_irrefl, if_false]
    rw [hc]
    set g := fun z => if x < z then z - 1 else z with hg
    have hgx : g x = x := by simp [hg]
    have hxmem : x ∈ (y :: r').map g :=
      List.mem_map.2 ⟨x + 1, hmem (x + 1) (by omega) (by omega) (by omega), by simp [hg]⟩
    have hcore : IsCoreWord k (true, x :: (y :: r').map g) := by
      refine ⟨⟨hx₁, by omega, by simp [startSlab]; omega, ?_⟩, fun s h₁ h₂ => ?_⟩
      · change Zigzag k false x ((y :: r').map g)
        rw [← hgx]
        refine ht.map (fun s hs => ?_) (fun s hs => ?_) (fun a ha b hb hab => ?_)
          fun a ha b hb hab => ?_
        · have := ht.mem_bounds hs
          simp only [hg]
          split_ifs <;> omega
        · obtain rfl : y = s := by simpa using hs
          simp [hg, not_lt.2 hyx.le]
          omega
        · have h₁ : a ≠ x := fun e => hxr (e ▸ ha)
          have h₂ : b ≠ x := fun e => hxr (e ▸ List.mem_of_mem_tail hb)
          simp only [hg]
          split_ifs <;> omega
        · have h₁ : a ≠ x := fun e => hxr (e ▸ ha)
          have h₂ : b ≠ x := fun e => hxr (e ▸ List.mem_of_mem_tail hb)
          simp only [hg]
          split_ifs <;> omega
      · by_cases hsx : s = x
        · exact hsx ▸ List.mem_cons_self ..
        refine List.mem_cons_of_mem _ (List.mem_map.2 ?_)
        rcases lt_or_gt_of_ne hsx with hlt | hgt
        · exact ⟨s, hmem s h₁ (by omega) hsx, by simp [hg, not_lt.2 hlt.le]⟩
        · exact ⟨s + 1, hmem (s + 1) (by omega) (by omega) (by omega), by simp [hg]; omega⟩
    refine ⟨hcore, hk, fun hp => hp.2.1 hxmem, ?_, ?_⟩
    · simp only [parentWord, List.map_map]
      refine Prod.ext rfl ?_
      simp only [List.cons.injEq, true_and]
      refine (List.map_congr_left fun z hz => ?_).trans (List.map_id _)
      have : z ≠ x := fun e => hxr (e ▸ hz)
      simp only [hg, Function.comp_apply, id_eq]
      split_ifs <;> omega
    · have hcard' : (x :: (y :: r').map g).toFinset.card = k := hcore.card_eq
      have hrank' : rank (x :: (y :: r').map g) x = x := hcore.rank_eq (s := x) (by simp)
      rw [hstagep]
      simp only [wordStage, if_true, if_pos hxmem, hrank', hcard', List.length_map,
        List.length_cons]
  · obtain rfl : x = k + 1 := by omega
    have hc : childWord (true, (k + 1) :: y :: r') = (false, y :: r') := by
      simp only [childWord, hcard, lt_irrefl, if_false]
    rw [hc]
    have hcore : IsCoreWord k (false, y :: r') := by
      refine ⟨?_, fun s h₁ h₂ => hmem s h₁ (by omega) (by omega)⟩
      have := ht.map (g := id) (k' := k) (fun s hs => ⟨(ht.mem_bounds hs).1, ?_⟩)
        (fun s hs => ?_) (fun _ _ _ _ hab => hab) fun _ _ _ _ hab => hab
      · simpa [startSlab] using this
      · have := (ht.mem_bounds hs).2
        have : s ≠ k + 1 := fun e => hxr (e ▸ hs)
        simp only [id_eq]
        omega
      · obtain rfl : y = s := by simpa using hs
        simpa using hyx
    refine ⟨hcore, hk, fun hp => Bool.false_ne_true hp.1, ?_, ?_⟩
    · simp only [parentWord, hcore.card_eq]
    · have hcard' : (y :: r').toFinset.card = k := hcore.card_eq
      rw [hstagep]
      simp only [wordStage, Bool.false_eq_true, if_false, hcard']

/-- A core with turns that is neither the cap nor a parent has a parent core. -/
theorem parentWord_spec {p : Bool × List ℕ} (h : IsCoreWord k p) (hne : p.2 ≠ [])
    (hbase : p ≠ (true, [1])) (hp : ¬IsParentWord p) :
    IsCoreWord (k + 1) (parentWord p) ∧ IsParentWord (parentWord p) ∧
      childWord (parentWord p) = p := by
  obtain ⟨up, _ | ⟨x, r⟩⟩ := p
  · exact absurd rfl hne
  have hcard := h.card_eq
  obtain ⟨⟨hx₁, hx₂, hux, ht⟩, hall⟩ := h
  simp only at hcard
  cases up with
  | false =>
    have hpw : parentWord (false, x :: r) = (true, (k + 1) :: x :: r) := by
      simp only [parentWord, hcard]
    rw [hpw]
    have hxr : k + 1 ∉ x :: r := fun hm => by
      rcases List.mem_cons.1 hm with hm | hm
      · omega
      · have := (ht.mem_bounds hm).2
        omega
    have hcard' : ((k + 1) :: x :: r).toFinset.card = k + 1 := by
      rw [List.toFinset_cons, Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]), hcard]
    refine ⟨⟨⟨by omega, le_rfl, by simp [startSlab], ?_⟩, fun s h₁ h₂ => ?_⟩,
      ⟨rfl, hxr, List.cons_ne_nil _ _⟩, ?_⟩
    · refine ⟨hx₁, by omega, by simpa [startSlab] using hux, ?_⟩
      have := ht.map (g := id) (k' := k + 1) (fun s hs => ?_) (fun s hs => ?_)
        (fun _ _ _ _ hab => hab) fun _ _ _ _ hab => hab
      · simpa using this
      · have := ht.mem_bounds hs
        simp only [id_eq]
        omega
      · cases r with
        | nil => simp at hs
        | cons y r =>
          obtain rfl : y = s := by simpa using hs
          simpa using ht.2.2.1
    · rcases eq_or_ne s (k + 1) with rfl | hs
      · simp
      · exact List.mem_cons_of_mem _ (hall s h₁ (by omega))
    · simp only [childWord, hcard', lt_irrefl, if_false]
  | true =>
    cases r with
    | nil =>
      refine absurd ?_ hbase
      have hx := hall 1 le_rfl (by omega)
      simp only [List.mem_singleton] at hx
      rw [hx]
    | cons y r' =>
      have hxm : x ∈ y :: r' := by
        by_contra hm
        exact hp ⟨rfl, hm, List.cons_ne_nil _ _⟩
      have hyx : y < x := by simpa using ht.2.2.1
      set g := fun z => if x ≤ z then z + 1 else z with hg
      have hxr : x ∉ (y :: r').map g := fun hm => by
        obtain ⟨z, -, e⟩ := List.mem_map.1 hm
        simp only [hg] at e
        split_ifs at e <;> omega
      have hpw : parentWord (true, x :: y :: r') = (true, x :: (y :: r').map g) := rfl
      rw [hpw]
      have hcore : IsCoreWord (k + 1) (true, x :: (y :: r').map g) := by
        refine ⟨⟨hx₁, by omega, by simp [startSlab]; omega, ?_⟩, fun s h₁ h₂ => ?_⟩
        · refine ⟨?_, ?_, ?_, ?_⟩
          · simp [hg, not_le.2 hyx]
            exact (ht.mem_bounds (List.mem_cons_self ..)).1
          · simp [hg, not_le.2 hyx]
            omega
          · simp [hg, not_le.2 hyx]
            exact hyx
          · refine ht.2.2.2.map (fun s hs => ?_) (fun s hs => ?_) (fun a _ b _ hab => ?_)
              fun a _ b _ hab => ?_
            · have := ht.2.2.2.mem_bounds hs
              simp only [hg]
              split_ifs <;> omega
            · cases r' with
              | nil => simp at hs
              | cons z r' =>
                obtain rfl : z = s := by simpa using hs
                have hyz : y < z := by simpa using ht.2.2.2.2.2.1
                simp [hg]
                split_ifs <;> omega
            · simp only [hg]
              split_ifs <;> omega
            · simp only [hg]
              split_ifs <;> omega
        · rcases lt_trichotomy s x with hs | rfl | hs
          · have := (List.mem_cons.1 (hall s h₁ (by omega))).resolve_left (ne_of_lt hs)
            exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨s, this, by simp [hg, not_le.2 hs]⟩)
          · exact List.mem_cons_self ..
          · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨s - 1, ?_, ?_⟩)
            swap
            · simp only [hg]
              rw [if_pos (by omega)]
              omega
            rcases List.mem_cons.1 (hall (s - 1) (by omega) (by omega)) with e | e
            · rw [e]
              exact hxm
            · exact e
      refine ⟨hcore, ⟨rfl, hxr, by simp⟩, ?_⟩
      have hcard' : (x :: (y :: r').map g).toFinset.card = k + 1 := hcore.card_eq
      simp only [childWord, hcard', if_pos (show x < k + 1 by omega)]
      refine Prod.ext rfl ?_
      simp only [List.map_cons, List.map_map, lt_irrefl, if_false, List.cons.injEq, true_and]
      refine ⟨?_, (List.map_congr_left fun z _ => ?_).trans (List.map_id _)⟩
      · simp only [hg]
        split_ifs <;> omega
      · simp only [hg, Function.comp_apply, id_eq]
        split_ifs <;> omega

/-- Every core is straight, the cap, a parent, or the child of a parent. -/
theorem core_cases {p : Bool × List ℕ} (h : IsCoreWord k p) :
    (k = 0 ∧ p.2 = []) ∨ (k = 1 ∧ p = (true, [1])) ∨ IsParentWord p ∨
      (IsParentWord (parentWord p) ∧ IsCoreWord (k + 1) (parentWord p) ∧
        childWord (parentWord p) = p) := by
  by_cases hne : p.2 = []
  · refine Or.inl ⟨?_, hne⟩
    rw [← h.card_eq, hne]
    rfl
  by_cases hbase : p = (true, [1])
  · refine Or.inr (Or.inl ⟨?_, hbase⟩)
    rw [← h.card_eq, hbase]
    rfl
  by_cases hp : IsParentWord p
  · exact Or.inr (Or.inr (Or.inl hp))
  · obtain ⟨h₁, h₂, h₃⟩ := parentWord_spec h hne hbase hp
    exact Or.inr (Or.inr (Or.inr ⟨h₂, h₁, h₃⟩))

/-! ### Faces of parents -/

/-- The levels other than `j`, as a map of levels. -/
def faceMap (j : Fin (k + 2)) : Fin (k + 1) →o Fin (k + 2) :=
  (Fin.succAboveOrderEmb j).toOrderHom

/-- Omitting a level joins the two slabs at it. -/
theorem slabMap_faceMap (j : Fin (k + 2)) {s : ℕ} (hs : s ≤ k + 2) :
    slabMap (faceMap j) s = if s ≤ j then s else s - 1 := by
  have key : ∀ i : Fin (k + 1), (i : ℕ) < slabMap (faceMap j) s ↔
      (i : ℕ) < if s ≤ j then s else s - 1 := by
    intro i
    rw [lt_slabMap_iff]
    change ((j.succAbove i : Fin (k + 2)) : ℕ) < s ↔ _
    rcases lt_or_ge (i : ℕ) j with hij | hij
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hij)]
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hij)]
      simp only [Fin.val_succ]
      split_ifs <;> omega
  have h₁ := slabMap_le (faceMap j) s
  have h₂ : (if s ≤ j then s else s - 1) ≤ k + 1 := by split_ifs <;> omega
  rcases lt_trichotomy (slabMap (faceMap j) s) (if s ≤ j then s else s - 1) with hlt | heq | hgt
  · exact absurd ((key ⟨_, lt_of_lt_of_le hlt h₂⟩).2 hlt) (lt_irrefl _)
  · exact heq
  · exact absurd ((key ⟨_, lt_of_lt_of_le hgt h₁⟩).1 hgt) (lt_irrefl _)

/-- The faces of a parent core other than the one at its first turn lower the stage. -/
theorem stage_face_lt {l : List (Crossing (k + 1) α)} (hl : IsList l)
    (hcore : IsCoreWord (k + 1) (startsUp l, turns l)) (j : Fin (k + 2))
    (hj : ∀ x r, turns l = x :: r → x ≠ (j : ℕ)) {c : List (Crossing k α)}
    (hc : c ∈ pieces (faceMap j) l) : stage c < stage l := by
  rcases stage_pieces (faceMap j) hl hc with h | ⟨-, hsame | ⟨-, -, hcol⟩⟩
  · exact h
  · exfalso
    have h₁ := congrArg (fun p : Bool × List ℕ => p.2.toFinset.card) hsame
    simp only [core, coreWord, card_toFinset_map_rank] at h₁
    have h₂ : (turns l).toFinset.card = k + 1 := hcore.card_eq
    have hz := (shape_eq_word (isList_of_mem_pieces hl hc)).1
    have h₃ : (turns c).toFinset.card ≤ k := by
      refine (Finset.card_le_card (t := Finset.Icc 1 k) fun s hs => ?_).trans (by simp)
      exact Finset.mem_Icc.2 (hz.mem_bounds (List.mem_toFinset.1 hs))
    omega
  · exfalso
    cases ht : turns l with
    | nil => simp [ht, Collapses] at hcol
    | cons x r =>
      have hne := hj x r ht
      have hb : ∀ s ∈ x :: r, 1 ≤ s ∧ s ≤ k + 1 := fun s hs =>
        hcore.1.mem_bounds (ht ▸ hs)
      have hx := hb x (by simp)
      have hjlt := j.isLt
      rw [ht] at hcol
      rcases hcol with e | ⟨y, hy, hxy, e⟩
      · rw [slabMap_faceMap j (by omega)] at e
        split_ifs at e <;> omega
      · have hy' := hb y (List.mem_cons_of_mem _ hy)
        rw [slabMap_faceMap j (by omega), slabMap_faceMap j (by omega)] at e
        split_ifs at e <;> omega

/-- The face of a parent core at its first turn is the child, with a straight piece before it if
that turn is at the top. -/
theorem pieces_child_face {l : List (Crossing (k + 1) α)} (hl : IsList l)
    (hcore : IsCoreWord (k + 1) (startsUp l, turns l))
    (hpar : IsParentWord (startsUp l, turns l)) {x : ℕ} {r : List ℕ} (ht : turns l = x :: r)
    (j : Fin (k + 2)) (hj : (j : ℕ) = x) :
    (pieces (faceMap j) l).map shape =
      if x < k + 1 then
        [word k true (childWord (startsUp l, turns l)).2]
      else [word k true [], word k false (childWord (startsUp l, turns l)).2] := by
  obtain ⟨hchild, hk, -⟩ := childWord_spec hcore hpar
  have hcard : (turns l).toFinset.card = k + 1 := hcore.card_eq
  have hup : startsUp l = true := by rw [ht] at hpar; exact hpar.1
  rw [← pieces_shape, (shape_eq_word hl).2, hup, ht, word, pieces]
  rw [hup, ht] at hchild
  rw [ht] at hcard
  have hb : ∀ s ∈ x :: r, 1 ≤ s ∧ s ≤ k + 1 := fun s hs =>
    hcore.1.mem_bounds (ht ▸ hs)
  have hx := hb x (by simp)
  rw [pullSeq_expand _ (by
    intro s hs
    simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | rfl | hs | rfl
    · simp [startSlab]
    · omega
    · have := (hb s (List.mem_cons_of_mem _ hs)).2
      omega
    · exact finish_le _ _ _)]
  simp only [path, List.map_cons, List.map_append, slabMap_startSlab, slabMap_finish,
    List.cons_append, List.map_nil]
  have hg : ∀ s ∈ x :: r, slabMap (faceMap j) s = if s ≤ x then s else s - 1 := fun s hs => by
    rw [slabMap_faceMap j (by have := (hb s hs).2; omega), hj]
  have hgx : slabMap (faceMap j) x = x := by rw [hg x (by simp), if_pos le_rfl]
  by_cases hxk : x < k + 1
  · rw [if_pos hxk]
    have hmap : (x :: r).map (slabMap (faceMap j)) =
        (childWord (true, x :: r)).2 := by
      simp only [childWord, hcard, if_pos hxk]
      refine List.map_congr_left fun s hs => ?_
      rw [hg s hs]
      split_ifs <;> omega
    have hupc : (childWord (true, x :: r)).1 = true := by
      simp only [childWord, hcard, if_pos hxk]
    have hz := hchild.1
    rw [hupc, ← hmap] at hz
    have := split_expand (k := k) (up := true) (u := startSlab k true) (by simp [startSlab]) hz
    rw [← hmap]
    simp only [List.map_cons, List.cons_append] at this
    exact this
  · obtain rfl : x = k + 1 := by omega
    rw [if_neg hxk]
    have hr : r.map (slabMap (faceMap j)) = r := by
      refine (List.map_congr_left fun s hs => ?_).trans (List.map_id r)
      have := (hb s (List.mem_cons_of_mem _ hs)).2
      rw [hg s (List.mem_cons_of_mem _ hs), if_pos (by omega)]
      rfl
    have hcw : childWord (true, (k + 1) :: r) = (false, r) := by
      simp only [childWord, hcard, lt_irrefl, if_false]
    rw [hcw] at hchild ⊢
    rw [hgx, hr]
    simp only [finish, Bool.not_true]
    have hz : Zigzag k false (k + 1) r := hchild.1
    have h₁ := split_straight_end (k := k) (u := 0) (up := true) (by simp)
    have hw : Walk (k := k) (α := Unit) 0 ((straight k 0 (k + 1)).map (·, ())) (k + 1) :=
      walk_straight () (Nat.zero_le _) le_rfl
    have hexp : expand k ((startSlab k true :: (k + 1) :: (r ++ [finish k false r]))) =
        (straight k 0 (k + 1)).map (·, ()) ++ expand k ((k + 1) :: (r ++ [finish k false r])) := by
      simp [expand, startSlab]
    rw [hexp, split_append hw (Or.inr rfl)]
    have h₂ := split_expand (k := k) (up := false) (u := k + 1) (t := r)
      (by simp) hz
    simp only [finish, if_true] at h₁
    simp only [List.cons_append] at h₂
    rw [h₁, h₂]
    simp [word, path, expand, finish, startSlab]

end CobordismLow.DimensionOne.Lists
