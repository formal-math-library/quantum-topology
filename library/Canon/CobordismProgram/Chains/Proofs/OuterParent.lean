import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterClass
import Canon.CobordismProgram.Chains.Proofs.Base
import Canon.CobordismProgram.Chains.Proofs.Cuts

/-!
# An outer parent read at four cuts

An outer parent turns first in the top inner slab and next in a lower one.  It is read at four
cuts: at its ends, in the slab of the first turn, and one crossing further on.  Over levels which
meet all the inner levels it has one component of the stage, or a straight strand and the child
when the top level is missed; over other levels its pieces are earlier.

## Main definitions

* `CobordismProgram.Chains.parentCuts p`: the parent with its four cuts.
* `CobordismProgram.Chains.childList p`: the component of the child.

## Main results

* `CobordismProgram.Chains.pieces_parentCuts_infix`: the pieces between two valid cuts.
* `CobordismProgram.Chains.pieces_list_bottom`: the pieces when the top level is missed.
* `CobordismProgram.Chains.pieces_list_apex`: the pieces over the two highest levels.
-/

open CategoryTheory
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (Parent expand_cons_constant)

namespace CobordismProgram.Chains

variable {k k' K m n c : ℕ}

/-- The pieces between two cuts are those on either side of a cut between them which is outer for
the new levels. -/
theorem pieces_map_trans (F : ComposableArrows (Cut K) m) (θ : Fin (k' + 1) →o Fin (K + 1))
    {i j l : Fin (m + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (hj : IsEnd k' (slabMap θ (F.obj j).slab)) :
    pieces θ (F.map (homOfLE (hij.trans hjl))).1 =
      pieces θ (F.map (homOfLE hjl)).1 ++ pieces θ (F.map (homOfLE hij)).1 := by
  rw [← homOfLE_comp hij hjl, F.map_comp, Cut.val_comp, pieces,
    show pullSeq θ ((F.map (homOfLE hjl)).1 ++ (F.map (homOfLE hij)).1) =
      pullSeq θ (F.map (homOfLE hjl)).1 ++ pullSeq θ (F.map (homOfLE hij)).1 from
    List.flatMap_append]
  exact split_append ((F.map (homOfLE hjl)).2.pullSeq θ) hj _

/-- A map onto all levels keeps the inner slabs apart and inner. -/
theorem slabMap_of_surjective {θ : Fin (k' + 1) →o Fin (k + 1)} (hθ : Function.Surjective θ) :
    Set.InjOn (slabMap θ) (Finset.Icc 1 k) ∧
      ∀ x ∈ Finset.Icc 1 k, 1 ≤ slabMap θ x ∧ slabMap θ x ≤ k' := by
  have hlt : ∀ x y, x < y → x ≤ k → slabMap θ x < slabMap θ y := fun x y hxy hx ↦ by
    obtain ⟨j, hj⟩ := hθ ⟨x, by omega⟩
    have hjv : (θ j : ℕ) = x := congrArg Fin.val hj
    have h₁ : ¬ (j : ℕ) < slabMap θ x := fun h ↦ by
      have := (lt_slabMap_iff θ x j).1 h
      omega
    have h₂ := (lt_slabMap_iff θ y j).2 (by omega)
    omega
  refine ⟨fun x hx y hy e ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd e (hlt x y h hx.2).ne
    · exact h
    · exact absurd e (hlt y x h hy.2).ne'
  · rw [Finset.mem_Icc] at hx
    have h₁ := hlt 0 x hx.1 (Nat.zero_le k)
    have h₂ := hlt x (k + 1) (by omega) hx.2
    rw [slabMap_zero] at h₁
    rw [slabMap_top] at h₂
    omega

/-- A component seen by all levels is one piece, with the same core. -/
theorem exists_piece_of_surjective {θ : Fin (k' + 1) →o Fin (k + 1)}
    (hθ : Function.Surjective θ) {l : List (Crossing k Unit)} (hl : IsList l) :
    ∃ x, pieces θ l = [x] ∧ startsUp x = startsUp l ∧ turns x = (turns l).map (slabMap θ) ∧
      core x = core l ∧ stage x = stage l := by
  obtain ⟨hinj, hinner⟩ := slabMap_of_surjective hθ
  have hT : ∀ x ∈ turns l, x ∈ Finset.Icc 1 k := fun x hx ↦
    Finset.mem_Icc.2 ((shape_eq_word hl).1.mem_bounds hx)
  obtain ⟨x, hx, hup, ht⟩ := exists_piece_of_injOn θ hl hT hinj hinner
  have hinj' : Set.InjOn (slabMap θ) (turns l).toFinset :=
    hinj.mono fun y hy ↦ hT y (List.mem_toFinset.1 hy)
  exact ⟨x, hx, hup, ht, by rw [core, hup, ht]; exact coreWord_map (slabMap_mono θ) hinj' _,
    by rw [stage, hup, ht]; exact wordStage_map (slabMap_mono θ) hinj' _⟩

/-- Over a single level the pieces are straight. -/
theorem turns_eq_nil_of_const {θ : Fin (k' + 1) →o Fin (k + 1)} (h : ∀ x y, θ x = θ y)
    {l : List (Crossing k Unit)} (hl : IsList l) {x : List (Crossing k' Unit)}
    (hx : x ∈ pieces θ l) : turns x = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun y hy ↦ ?_
  obtain ⟨hy', h₁, h₂⟩ := mem_turns_pieces θ hl hx hy
  obtain ⟨s, -, hs⟩ := List.mem_map.1 hy'
  have e₁ := (lt_slabMap_iff θ s ⟨y - 1, by omega⟩).1 (by simp only; omega)
  have e₂ : ¬ (θ ⟨y, by omega⟩ : ℕ) < s := fun h' ↦ by
    have := (lt_slabMap_iff θ s ⟨y, by omega⟩).2 h'
    simp only at this
    omega
  rw [h ⟨y, by omega⟩ ⟨y - 1, by omega⟩] at e₂
  exact e₂ e₁

variable (p : Parent n c (c + 1))

/-- The later turns of an outer parent. -/
theorem tail_spec : p.1 = (c + 1) :: p.1.tail ∧ p.child = (false, p.1.tail) ∧ p.1.tail ≠ [] ∧
    ∀ s ∈ p.1.tail, 1 ≤ s ∧ s ≤ c := by
  obtain ⟨r, hr, hc, hne, -, hb⟩ := p.exists_turns
  rw [show p.1.tail = r by rw [hr]; rfl]
  exact ⟨hr, hc, hne, hb⟩

/-- The component of the child of an outer parent. -/
def childList : List (Crossing c Unit) :=
  word c false p.1.tail

/-- The child starts downwards, has its word and the stage. -/
theorem childList_spec : IsList (childList p) ∧ startsUp (childList p) = false ∧
    turns (childList p) = p.1.tail ∧ core (childList p) = p.child ∧
    stage (childList p) = mkStage n (c + 1) (c + 1) := by
  obtain ⟨-, hc, -, -⟩ := tail_spec p
  have h : shape (childList p) = word c p.child.1 p.child.2 := by
    rw [shape_unit, hc]
    rfl
  obtain ⟨hs, hu, ht, hcore⟩ := p.spec_child h
  have hw := (childWord_spec p.2.1 p.2.2.1).1.1
  rw [show childWord (true, p.1) = (false, p.1.tail) from hc] at hw
  exact ⟨(word_spec hw).1, hu, by rw [ht, hc], hcore, hs⟩

/-- The parent from its end to the slab of the first turn, cut there and one crossing before. -/
def parentCuts : ComposableArrows (Cut (c + 1)) 3 :=
  ComposableArrows.mk₃
    (show (⟨finish (c + 1) true p.1⟩ : Cut (c + 1)) ⟶ ⟨c⟩ from
      ⟨expand (c + 1) (c :: p.1.tail ++ [finish (c + 1) true p.1]),
        walk_expand (Nat.le_add_right c 2)
          (fun x hx ↦ ((tail_spec p).2.2.2 x hx).2.trans (Nat.le_add_right c 2))
          (finish_le _ _ _)⟩)
    (show (⟨c⟩ : Cut (c + 1)) ⟶ ⟨c + 1⟩ from
      ⟨(straight (c + 1) (c + 1) c).map (·, ()),
        walk_straight () (Nat.le_succ (c + 1)) (Nat.le_add_right c 2)⟩)
    (show (⟨c + 1⟩ : Cut (c + 1)) ⟶ ⟨0⟩ from
      ⟨(straight (c + 1) 0 (c + 1)).map (·, ()),
        walk_straight () (Nat.zero_le _) (Nat.le_succ (c + 1))⟩)

/-- The whole of the cut parent is the parent. -/
theorem val_parentCuts : ((parentCuts p).map (homOfLE (Fin.zero_le (Fin.last 3)))).1 = p.list := by
  obtain ⟨hp, -, hne, hb⟩ := tail_spec p
  obtain ⟨y, r, hr⟩ := List.exists_cons_of_ne_nil hne
  have hy := hb y (hr ▸ List.mem_cons_self ..)
  change ((straight (c + 1) 0 (c + 1)).map (·, ()) ++ (straight (c + 1) (c + 1) c).map (·, ())) ++
    expand (c + 1) (c :: p.1.tail ++ [finish (c + 1) true p.1]) = word (c + 1) true p.1
  rw [hr]
  conv_rhs => rw [hp, hr]
  simp only [word, path, List.cons_append, expand, List.append_assoc]
  rw [show startSlab (c + 1) true = 0 from rfl]
  refine congrArg _ ?_
  rw [← List.append_assoc, ← List.map_append,
    straight_append (by omega) (by omega) (Or.inr ⟨hy.2, Nat.le_succ c⟩), hp, hr]

/-- The pieces between two valid cuts are among those of the parent, in their order. -/
theorem pieces_parentCuts_infix (θ : Fin (k + 1) →o Fin (c + 1 + 1)) {i j : Fin 4} (hij : i ≤ j)
    (hi : IsEnd k (slabMap θ ((parentCuts p).obj i).slab))
    (hj : IsEnd k (slabMap θ ((parentCuts p).obj j).slab)) :
    pieces θ ((parentCuts p).map (homOfLE hij)).1 <:+: pieces θ p.list := by
  rw [← val_parentCuts p]
  have h₁ := pieces_map_trans (parentCuts p) θ (Fin.zero_le i) (hij.trans (Fin.le_last j)) hi
  have h₂ := pieces_map_trans (parentCuts p) θ hij (Fin.le_last j) hj
  exact ⟨pieces θ ((parentCuts p).map (homOfLE (Fin.le_last j))).1,
    pieces θ ((parentCuts p).map (homOfLE (Fin.zero_le i))).1, by
      rw [← h₂]
      exact h₁.symm⟩

/-- A part between equal cuts has no pieces. -/
theorem pieces_parentCuts_self (θ : Fin (k + 1) →o Fin (c + 1 + 1)) {i j : Fin 4} (hij : i ≤ j)
    (h : i = j) : pieces θ ((parentCuts p).map (homOfLE hij)).1 = [] := by
  subst h
  rw [show homOfLE hij = 𝟙 i from Subsingleton.elim _ _, CategoryTheory.Functor.map_id, Cut.val_id]
  rfl

/-- The parent has the stage. -/
theorem stage_list : stage p.list = mkStage n (c + 1) (c + 1) :=
  (p.spec_of_shape (shape_unit _)).1

/-- The pieces are earlier when an inner level is missed. -/
theorem stage_lt_of_missing (θ : Fin (k + 1) →o Fin (c + 1 + 1)) {j : Fin (c + 1 + 1)}
    (hj : (j : ℕ) ≤ c) (h : ∀ x, θ x ≠ j) {x : List (Crossing k Unit)}
    (hx : x ∈ pieces θ p.list) : stage x < mkStage n (c + 1) (c + 1) := by
  obtain ⟨hlist, hup, hturns⟩ := p.list_spec
  obtain ⟨θ', hθ'⟩ := exists_comp_faceMap θ h
  rw [hθ', ← flatMap_pieces _ θ' hlist, List.mem_flatMap] at hx
  obtain ⟨w, hw, hxw⟩ := hx
  refine lt_of_le_of_lt (stage_pieces_le θ' (isList_of_mem_pieces hlist hw) hxw) (stage_list p ▸ ?_)
  refine stage_face_lt hlist (by rw [hup, hturns]; exact p.2.1) j (fun y r e hy ↦ ?_) hw
  rw [hturns, (tail_spec p).1, List.cons.injEq] at e
  omega

/-- Over all levels the parent is one piece of the stage with its core. -/
theorem pieces_list_top (θ : Fin (k + 1) →o Fin (c + 1 + 1)) (hθ : Function.Surjective θ) :
    ∃ x, pieces θ p.list = [x] ∧ startsUp x = true ∧ turns x = p.1.map (slabMap θ) ∧
      core x = (true, p.1) ∧ stage x = mkStage n (c + 1) (c + 1) := by
  obtain ⟨hlist, hup, hturns⟩ := p.list_spec
  obtain ⟨x, hx, hu, ht, hc, hs⟩ := exists_piece_of_surjective hθ hlist
  exact ⟨x, hx, hu.trans hup, by rw [ht, hturns],
    hc.trans (p.spec_of_shape (shape_unit _)).2.2.2, hs.trans (stage_list p)⟩

/-- The face of the parent opposite to the top level is a strand and the child. -/
theorem pieces_list_face :
    pieces (CobordismLow.DimensionOne.Lists.faceMap (Fin.last (c + 1))) p.list =
      [word c true [], childList p] := by
  obtain ⟨hlist, hup, hturns⟩ := p.list_spec
  obtain ⟨hp, hc, -, -⟩ := tail_spec p
  have h := pieces_child_face hlist (by rw [hup, hturns]; exact p.2.1)
    (by rw [hup, hturns]; exact p.2.2.1) (hturns.trans hp) (Fin.last (c + 1)) rfl
  rw [if_neg (lt_irrefl (c + 1)), hup, hturns,
    show childWord (true, p.1) = (false, p.1.tail) from hc] at h
  rwa [List.map_congr_left fun x _ ↦ shape_unit x, List.map_id'] at h

/-- The slabs below the top one are kept by missing the top level. -/
theorem slabMap_of_missing_top {θ : Fin (k + 1) →o Fin (c + 1 + 1)}
    (h : ∀ x, θ x ≠ Fin.last (c + 1)) : slabMap θ (c + 1) = k + 1 := by
  refine le_antisymm (slabMap_le θ _) ?_
  have := (lt_slabMap_iff θ (c + 1) (Fin.last k)).2 (Fin.val_lt_last (h _))
  rw [Fin.val_last] at this
  omega

/-- When only the top level is missed the parent is a straight strand and the child's piece. -/
theorem pieces_list_bottom (θ : Fin (k + 1) →o Fin (c + 1 + 1))
    (hcov : ∀ j : Fin (c + 1 + 1), (j : ℕ) ≤ c → ∃ x, θ x = j)
    (htop : ∀ x, θ x ≠ Fin.last (c + 1)) :
    ∃ x, pieces θ p.list = [word k true [], x] ∧ startsUp x = false ∧
      turns x = p.1.tail.map (slabMap θ) ∧ core x = p.child ∧
      stage x = mkStage n (c + 1) (c + 1) := by
  obtain ⟨θ', hθ'⟩ := exists_comp_faceMap θ htop
  have hsurj : Function.Surjective θ' := fun j ↦ by
    obtain ⟨x, hx⟩ := hcov j.castSucc (Nat.le_of_lt_succ j.isLt)
    refine ⟨x, Fin.castSucc_injective _ ?_⟩
    rw [← hx, hθ', ← Fin.succAbove_last]
    rfl
  obtain ⟨hlist, hup, hturns, hcore, hstage⟩ := childList_spec p
  obtain ⟨x, hx, hu, ht, hc, hs⟩ := exists_piece_of_surjective hsurj hlist
  refine ⟨x, ?_, hu.trans hup, ?_, hc.trans hcore, hs.trans hstage⟩
  · rw [hθ', ← flatMap_pieces _ θ' p.list_spec.1, pieces_list_face]
    simp [pieces_word_nil, hx]
  · rw [ht, hturns]
    refine List.map_congr_left fun s hs ↦ ?_
    have := ((tail_spec p).2.2.2 s hs).2
    rw [hθ', slabMap_comp, slabMap_faceMap _ (by omega), if_pos (by rw [Fin.val_last]; omega)]

/-- The straight part before the first turn, between valid cuts, gives at most a strand. -/
theorem pieces_parentCuts_strand (θ : Fin (k + 1) →o Fin (c + 1 + 1))
    (h : IsEnd k (slabMap θ (c + 1))) :
    (slabMap θ (c + 1) = 0 ∧
        pieces θ ((parentCuts p).map (homOfLE (show (2 : Fin 4) ≤ 3 by decide))).1 = []) ∨
      (slabMap θ (c + 1) = k + 1 ∧
        pieces θ ((parentCuts p).map (homOfLE (show (2 : Fin 4) ≤ 3 by decide))).1 =
          [word k true []]) := by
  have e : pieces θ ((parentCuts p).map (homOfLE (show (2 : Fin 4) ≤ 3 by decide))).1 =
      split ((straight k 0 (slabMap θ (c + 1))).map (·, ())) := by
    change split (pullSeq θ ((straight (c + 1) 0 (c + 1)).map (·, ()))) = _
    rw [show (straight (c + 1) 0 (c + 1)).map (·, ()) = expand (c + 1) [0, c + 1] by simp [expand],
      pullSeq_expand θ (by simp)]
    simp [expand]
  rcases h with h | h <;> rw [h] at e
  · exact Or.inl ⟨h, by rw [e, straight_self]; rfl⟩
  · refine Or.inr ⟨h, e.trans ?_⟩
    have := split_straight_end (k := k) (u := 0) (up := true) (by simp)
    simp only [finish, if_true] at this
    rw [this]
    simp [word, path, expand, finish, startSlab]

/-- **Over the two highest levels the parent is made of straight walks and caps.** -/
theorem pieces_list_apex (θ : Fin (k + 1) →o Fin (c + 1 + 1)) (h : ∀ x, c ≤ (θ x : ℕ))
    {x : List (Crossing k Unit)} (hx : x ∈ pieces θ p.list) : stage x ∈ capStages := by
  obtain ⟨hp, -, hne, hb⟩ := tail_spec p
  have hzero : ∀ s ∈ p.1.tail, slabMap θ s = 0 := fun s hs ↦ by
    refine Nat.eq_zero_of_not_pos fun hpos ↦ ?_
    have := (lt_slabMap_iff θ s 0).1 hpos
    have := h 0
    have := (hb s hs).2
    omega
  have hbound : ∀ s ∈ p.1, s ≤ c + 1 + 1 := fun s hs ↦ by
    rw [hp] at hs
    rcases List.mem_cons.1 hs with rfl | hs
    · omega
    · have := (hb s hs).2
      omega
  rw [show p.list = word (c + 1) true p.1 from rfl, pieces_word θ hbound] at hx
  set y := slabMap θ (c + 1) with hy
  have hyk : y ≤ k + 1 := slabMap_le θ _
  obtain ⟨b, hb'⟩ : ∃ b, b = finish k true (p.1.map (slabMap θ)) := ⟨_, rfl⟩
  have hbend : IsEnd k b := hb' ▸ finish_isEnd k true _
  have hcap : Walk 0 (word k true [y]) 0 := by
    simpa [word, path, finish, startSlab] using
      walk_expand (k := k) (u := 0) (P := [y]) (b := 0) (Nat.zero_le _) (by simpa using hyk)
        (Nat.zero_le _)
  have hword : word k true (p.1.map (slabMap θ)) =
      word k true [y] ++ (straight k 0 b).map (·, ()) := by
    have hb₂ : p.1.map (slabMap θ) = y :: p.1.tail.map (slabMap θ) := by
      conv_lhs => rw [hp]
      rfl
    rw [word, path, ← hb', hb₂]
    have e := expand_cons_constant (k := k) (u := y) (x := 0)
      (r := p.1.tail.map (slabMap θ)) (fun e ↦ hne (List.map_eq_nil_iff.1 e))
      (fun s hs ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs; exact hzero t ht) b
    simp only [List.cons_append] at e
    simp only [List.cons_append, expand, e]
    simp [word, path, expand, finish, startSlab]
  rw [hword, split_append hcap (Or.inl rfl), List.mem_append] at hx
  rcases hx with hx | hx
  · have hmem : x ∈ pieces θ (word (c + 1) true [c + 1]) := by
      rw [pieces_word θ (by simp)]
      exact hx
    rcases pieces_cap θ (show c + 1 ≤ c + 1 + 1 by omega) with e | ⟨z, h₁, h₂, e⟩ | e <;>
      rw [e] at hmem <;> simp at hmem
    · exact hmem ▸ stage_word_mem_capStages (Or.inr ⟨rfl, z, h₁, h₂, rfl⟩)
    · rcases hmem with rfl | rfl <;> exact stage_word_mem_capStages (Or.inl rfl)
  · rcases hbend with rfl | rfl
    · simp [split, cutAfter] at hx
    · have e := split_straight_end (k := k) (u := 0) (up := true) (by simp)
      simp only [finish, if_true] at e
      rw [e, List.mem_singleton] at hx
      rw [hx, show (straight k 0 (k + 1)).map (·, ()) = word k true [] by
        simp [word, path, expand, finish, startSlab]]
      exact stage_word_mem_capStages (Or.inl rfl)

end CobordismProgram.Chains
