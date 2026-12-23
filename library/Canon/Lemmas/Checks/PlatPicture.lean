import Canon.Lemmas.Braid.PlatWalk
import Canon.Lemmas.FoamCategories.Sl2.SlicedDiagram
import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands

/-!
# The plat closure of a braid word is its picture between caps and cups

Above a braid on `2n` strands its first end is joined to the second one, the third to the fourth
and so on, and below the braid likewise: this is the plat closure of Aharonov, Jones and Landau.
Here this picture is drawn for every braid word as a sliced link diagram: a row of `n` maxima, one
row for each letter, which is a crossing between vertical strands, and a row of `n` minima. The
link diagram read off this picture is the plat closure `Braid.platClosure` of the word, up to the
numbering of the ends of the crossings.

## Main definitions and results

* `Checks.PlatPicture.platRows`: the picture.
* `Checks.PlatPicture.iso_platClosure`: the link diagram that it draws is the plat closure.
-/

namespace Checks.PlatPicture

open Diagram Diagram.Sliced FoamCat Braid.PlatModel
open Braid (platClosure platDart)
open BorderedKnot.StateSum (Reaches)

/-- The row of a letter of a braid word on `2 * n` strands: a crossing between the strands in the
positions `x.1` and `x.1 + 1`, and vertical strands elsewhere. -/
def letterRow (n : ℕ) (x : Fin (2 * n - 1) × Bool) : List Elementary :=
  sliceRow x.1 (crossPiece x.2) (2 * n - 2 - x.1)

/-- The plat closure of a braid word, as a picture: a row of caps, the rows of the letters and a
row of cups. -/
def platRows (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) : List (List Elementary) :=
  List.replicate n .max :: (w.map (letterRow n) ++ [List.replicate n .min])

/-! ### The three kinds of rows -/

section Rows

variable {n : ℕ} {W : List (List Elementary)} {j p : ℕ}

/-- A row of equal pieces has that many times the ends of one of them. -/
theorem simpleEnds_replicate (m : ℕ) (e : Elementary) (b : Bool) :
    simpleEnds (List.replicate m e) b = m * e.ends b := by
  simp [simpleEnds]

/-- A crossing has two ends on each side. -/
theorem ends_crossPiece (c b : Bool) : (crossPiece c).ends b = 2 := by
  cases c <;> cases b <;> rfl

/-- The row of a letter has `2 * n` ends on each side. -/
theorem simpleEnds_letterRow (x : Fin (2 * n - 1) × Bool) (b : Bool) :
    simpleEnds (letterRow n x) b = 2 * n := by
  have hx := x.1.isLt
  have hid : Elementary.id.ends b = 1 := rfl
  rw [letterRow, sliceRow, simpleEnds_append_cons, simpleEnds_replicate, simpleEnds_replicate,
    ends_crossPiece, hid]
  omega

/-- The ends of the row of a letter: the strands in the two positions of the letter cross there,
and the other strands run straight through. -/
theorem letterRow_spec {x : Fin (2 * n - 1) × Bool} (h : W[j]? = some (letterRow n x)) (b : Bool)
    (hp : p < 2 * n) :
    IsEnd W (j, b, p) ∧ isCrossEnd W (j, b, p) = (p == x.1.val || p == x.1.val + 1) ∧
      (p ≠ x.1.val → p ≠ x.1.val + 1 → Sliced.exit W (j, b, p) = (j, !b, p)) := by
  have hc : (crossPiece x.2).isCross = true := by cases x.2 <;> rfl
  have hend : p < simpleEnds (letterRow n x) b := by rwa [simpleEnds_letterRow]
  have hisEnd : IsEnd W (j, b, p) := by
    rw [IsEnd, layer_eq_of_getElem? h]
    exact hend
  have hstraight : ∀ s₁ s₂ : List Elementary, letterRow n x = s₁ ++ .id :: s₂ →
      p = simpleEnds s₁ b + 0 → simpleEnds s₁ (!b) = p →
      isCrossEnd W (j, b, p) = false ∧ Sliced.exit W (j, b, p) = (j, !b, p) := by
    intro s₁ s₂ hs ha ha'
    rw [hs] at h
    have h1 := isCrossEnd_of_piece h b (loc := 0) (by simp [Elementary.ends])
    have h2 := exit_eq W j s₁ s₂ _ h b 0 (by simp [Elementary.ends])
    rw [← ha] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    simp [Elementary.through, ha']
  refine ⟨hisEnd, ?_⟩
  rcases sliceRow_end_cases _ _ _ b p hend with ⟨s₁, s₂, hs, ha, ha', hlt⟩ | ⟨loc, hloc, ha⟩ |
    ⟨r, s₁, s₂, hs, ha, ha', har, hr⟩
  · obtain ⟨h1, h2⟩ := hstraight s₁ s₂ hs ha ha'
    refine ⟨h1.trans ?_, fun _ _ => h2⟩
    symm
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  · have h1 := isCrossEnd_of_piece (s₁ := List.replicate x.1 .id) h b hloc
    rw [ends_crossPiece] at hloc
    rw [simpleEnds_replicate, show Elementary.id.ends b = 1 from rfl, mul_one, ← ha, hc] at h1
    refine ⟨h1.trans ?_, fun h3 h4 => absurd ha (by omega)⟩
    symm
    simp only [Bool.or_eq_true, beq_iff_eq]
    omega
  · rw [ends_crossPiece] at ha' har
    obtain ⟨h1, h2⟩ := hstraight s₁ s₂ hs ha (by omega)
    refine ⟨h1.trans ?_, fun _ _ => h2⟩
    symm
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega

/-- A row of `n` equal pieces, cut at one of them. -/
theorem replicate_eq_append {k n : ℕ} (hk : k < n) (e : Elementary) :
    List.replicate n e = List.replicate k e ++ e :: List.replicate (n - k - 1) e := by
  rw [← List.replicate_succ, ← List.replicate_add]
  congr 1
  omega

/-- The ends of a row of caps, or of a row of cups: each cap joins two neighbours. -/
theorem turnRow_spec {e : Elementary} {b : Bool} (he : e = if b then .min else .max)
    (h : W[j]? = some (List.replicate n e)) (hp : p < 2 * n) :
    IsEnd W (j, b, p) ∧ isCrossEnd W (j, b, p) = false ∧
      Sliced.exit W (j, b, p) = (j, b, platMate p) := by
  obtain ⟨k, loc, hloc, rfl⟩ : ∃ k loc, loc < 2 ∧ p = 2 * k + loc :=
    ⟨p / 2, p % 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod p 2).symm⟩
  have he2 : e.ends b = 2 := by subst he; cases b <;> rfl
  have hth : e.through (b, loc) = (b, 1 - loc) := by subst he; cases b <;> rfl
  have hcr : e.isCross = false := by subst he; cases b <;> rfl
  have hsum : ∀ m, simpleEnds (List.replicate m e) b = 2 * m := fun m => by
    rw [simpleEnds_replicate, he2, mul_comm]
  rw [replicate_eq_append (show k < n by omega)] at h
  have h0 := isEnd_of_piece h b (loc := loc) (by rwa [he2])
  have h1 := isCrossEnd_of_piece h b (loc := loc) (by rwa [he2])
  have h2 := exit_eq W j _ _ e h b loc (by rwa [he2])
  rw [hsum] at h0 h1 h2
  refine ⟨h0, h1.trans hcr, h2.trans ?_⟩
  rw [hth, hsum]
  congr 2
  unfold platMate
  split_ifs <;> omega

end Rows

/-! ### Half-edges of the plat closure and ends of pieces of the picture -/

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- The first row of the picture. -/
theorem getElem?_platRows_zero : (platRows n w)[0]? = some (List.replicate n .max) := rfl

/-- The row of a letter in the picture. -/
theorem getElem?_platRows_succ (c : Fin w.length) :
    (platRows n w)[c.val + 1]? = some (letterRow n (w.get c)) := by
  rw [platRows, List.getElem?_cons_succ, List.getElem?_append_left (by simp), List.getElem?_map,
    List.getElem?_eq_getElem c.isLt]
  rfl

/-- The last row of the picture. -/
theorem getElem?_platRows_last :
    (platRows n w)[w.length + 1]? = some (List.replicate n .min) := by
  rw [platRows, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

/-- The picture is a sliced link diagram. -/
theorem isSliced_platRows : IsSliced (platRows n w) 0 0 := by
  have key : ∀ u : List (Fin (2 * n - 1) × Bool),
      IsSliced (u.map (letterRow n) ++ [List.replicate n .min]) 0 (2 * n) := by
    intro u
    induction u with
    | nil =>
      exact ⟨(simpleEnds_replicate _ _ _).trans (mul_comm _ _),
        show 0 = _ from (simpleEnds_replicate n .min false).symm⟩
    | cons x u ih => exact ⟨simpleEnds_letterRow x true, (simpleEnds_letterRow x false).symm ▸ ih⟩
  refine ⟨simpleEnds_replicate _ _ _, ?_⟩
  rw [simpleEnds_replicate, show n * Elementary.max.ends false = 2 * n from mul_comm _ _]
  exact key w

/-- The end of a piece of the picture at a half-edge of the plat closure: below the line `l` lies
the row `l + 1`, above it the row `l`. -/
def toEnd : ℕ × ℕ × Bool → ℕ × Bool × ℕ
  | (l, p, true) => (l + 1, true, p)
  | (l, p, false) => (l, false, p)

/-- Different half-edges are different ends. -/
theorem toEnd_injective : Function.Injective toEnd := by
  rintro ⟨l, p, s⟩ ⟨l', p', s'⟩ h
  cases s <;> cases s' <;> simp_all [toEnd]

/-- The other side of a line. -/
theorem cross_toEnd (x : ℕ × ℕ × Bool) : Sliced.cross (toEnd x) = toEnd (platFlip x) := by
  obtain ⟨l, p, s⟩ := x
  cases s <;> rfl

/-- The half-edges of the plat closure are ends of pieces of the picture. The ends of the
crossings correspond to each other, and elsewhere the pieces of strand are the same. -/
theorem toEnd_spec {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    IsEnd (platRows n w) (toEnd x) ∧ isCrossEnd (platRows n w) (toEnd x) = platIsDart w x ∧
      (platIsDart w x = false →
        Sliced.exit (platRows n w) (toEnd x) = toEnd (platAcross w x)) := by
  obtain ⟨l, p, s⟩ := x
  obtain ⟨hl, hp⟩ := (mem_platPoints w _).1 hx
  simp only at hl hp
  cases s
  · rcases l with _ | l
    · obtain ⟨h1, h2, h3⟩ := turnRow_spec (b := false) rfl (getElem?_platRows_zero w) hp
      exact ⟨h1, h2, fun _ => h3⟩
    · obtain ⟨h1, h2, h3⟩ := letterRow_spec (getElem?_platRows_succ w ⟨l, hl⟩) false hp
      have ht := platTouches_eq w ⟨l, hl⟩ p
      refine ⟨h1, h2.trans ?_, fun h => ?_⟩
      · rw [platIsDart_succ_false]
        exact ht.symm
      · rw [platIsDart_succ_false] at h
        have h' := ht.symm.trans h
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h'
        refine (h3 h'.1 h'.2).trans ?_
        simp [platAcross, toEnd]
  · rcases Nat.lt_or_ge l w.length with h | h
    · obtain ⟨h1, h2, h3⟩ := letterRow_spec (getElem?_platRows_succ w ⟨l, h⟩) true hp
      have ht := platTouches_eq w ⟨l, h⟩ p
      refine ⟨h1, h2.trans ht.symm, fun h0 => ?_⟩
      have h' := ht.symm.trans h0
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h'
      refine (h3 h'.1 h'.2).trans ?_
      simp [platAcross, toEnd, h]
    · obtain rfl : l = w.length := le_antisymm hl h
      obtain ⟨h1, h2, h3⟩ := turnRow_spec (b := true) rfl (getElem?_platRows_last w) hp
      refine ⟨h1, h2.trans (platTouches_of_le w le_rfl p).symm, fun _ => h3.trans ?_⟩
      simp [platAcross, toEnd]

/-- Every end of a piece of the picture is a half-edge of the plat closure. -/
theorem exists_toEnd_eq {g : ℕ × Bool × ℕ} (hg : IsEnd (platRows n w) g) :
    ∃ x ∈ platPoints w, toEnd x = g := by
  have hlen := lt_length_of_lt_simpleEnds hg
  obtain ⟨j, b, a⟩ := g
  simp only [platRows, List.length_cons, List.length_append, List.length_map, List.length_nil]
    at hlen
  have hrow : ∀ s, (platRows n w)[j]? = some s → a < simpleEnds s b := fun s hs => by
    rw [IsEnd, layer_eq_of_getElem? hs] at hg
    exact hg
  rcases j with _ | j
  · have h := hrow _ (getElem?_platRows_zero w)
    rw [simpleEnds_replicate] at h
    cases b
    · exact ⟨(0, a, false), mk_mem_platPoints w _ (Nat.zero_le _) (by rwa [mul_comm] at h), rfl⟩
    · exact absurd h (Nat.not_lt_zero a)
  · rcases Nat.lt_or_ge j w.length with hj | hj
    · have h := hrow _ (getElem?_platRows_succ w ⟨j, hj⟩)
      rw [simpleEnds_letterRow] at h
      cases b
      · exact ⟨(j + 1, a, false), mk_mem_platPoints w _ hj h, rfl⟩
      · exact ⟨(j, a, true), mk_mem_platPoints w _ hj.le h, rfl⟩
    · obtain rfl : j = w.length := by omega
      have h := hrow _ (getElem?_platRows_last w)
      rw [simpleEnds_replicate] at h
      cases b
      · exact absurd h (Nat.not_lt_zero a)
      · exact ⟨(w.length, a, true), mk_mem_platPoints w _ le_rfl (by rwa [mul_comm] at h), rfl⟩

/-! ### The labels of the ends -/

open Classical in
/-- The end of a crossing at which the strand that enters a piece at a half-edge arrives, if it
meets a crossing. -/
noncomputable def label (x : ℕ × ℕ × Bool) : Option (platClosure n w).Dart :=
  if h : x ∈ platPoints w ∧ ∃ d : (platClosure n w).Dart, Reach w x (platDart w d) then
    some h.2.choose
  else none

/-- A half-edge has the label `d` if the strand that enters a piece there first meets a crossing at
the end `d`. -/
theorem label_eq_some_iff {x : ℕ × ℕ × Bool} {d : (platClosure n w).Dart} :
    label w x = some d ↔ x ∈ platPoints w ∧ Reach w x (platDart w d) := by
  unfold label
  split_ifs with h
  · refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [← Option.some.inj hd]
      exact ⟨h.1, h.2.choose_spec⟩
    · exact congrArg some (platDart_injective w (h.2.choose_spec.unique hd.2))
  · exact ⟨fun hd => by simp at hd, fun hd => absurd ⟨hd.1, d, hd.2⟩ h⟩

/-- The strand is followed backwards from the other side of a line: it arrives at the other end of
the arc. -/
theorem reach_flip {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) {d : (platClosure n w).Dart}
    (h : Reach w x (platDart w d)) :
    Reach w (platFlip x) (platDart w ((platClosure n w).edge d)) := by
  revert hx
  refine h.induction (motive := fun x => x ∈ platPoints w →
    Reach w (platFlip x) (platDart w ((platClosure n w).edge d))) (fun _ => reach_edge w d) ?_
  intro z hz _ ih hmem
  obtain ⟨h1, h2⟩ := platAcross_platAcross w hmem hz
  have h3 := ih (platFlip_mem w (platAcross_mem w hmem))
  rw [platStep, platFlip_platFlip] at h3
  have h4 := h3.of_step h2
  rwa [platStep, h1] at h4

/-- Across a line the labels change by the arcs of the plat closure. -/
theorem label_flip (x : ℕ × ℕ × Bool) :
    label w (platFlip x) = (label w x).map (platClosure n w).edge := by
  have key : ∀ y d, label w y = some d →
      label w (platFlip y) = some ((platClosure n w).edge d) := fun y d h => by
    rw [label_eq_some_iff] at h ⊢
    exact ⟨platFlip_mem w h.1, reach_flip w h.1 h.2⟩
  rcases h : label w x with _ | d
  · rcases h' : label w (platFlip x) with _ | d
    · rfl
    · have h2 := key _ d h'
      rw [platFlip_platFlip, h] at h2
      simp at h2
  · exact key x d h

/-- Along a piece of strand that is not at a crossing the labels change by the arcs of the plat
closure. -/
theorem label_across {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) (hd : platIsDart w x = false) :
    label w (platAcross w x) = (label w x).map (platClosure n w).edge := by
  have h : label w (platStep w x) = label w x := by
    ext d
    rw [label_eq_some_iff, label_eq_some_iff]
    exact ⟨fun h => ⟨hx, h.2.step hd⟩,
      fun h => ⟨platFlip_mem w (platAcross_mem w hx), h.2.of_step hd⟩⟩
  rw [← h, platStep, label_flip, Option.map_map]
  rcases label w (platAcross w x) with _ | d
  · rfl
  · exact congrArg some ((platClosure n w).edge_edge d).symm

/-- The label of an end of a crossing. -/
theorem label_platDart (d : (platClosure n w).Dart) : label w (platDart w d) = some d :=
  (label_eq_some_iff w).2 ⟨(platDart_spec w d).1, Reach.refl (platDart_spec w d).2.1⟩

/-- The labels of the ends of the pieces of the picture. -/
noncomputable def endLabel : ℕ × Bool × ℕ → Option (platClosure n w).Dart
  | (0, true, _) => none
  | (j + 1, true, p) => label w (j, p, true)
  | (j, false, p) => label w (j, p, false)

/-- The label of an end of a piece is that of its half-edge. -/
theorem endLabel_toEnd (x : ℕ × ℕ × Bool) : endLabel w (toEnd x) = label w x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · cases l <;> rfl
  · rfl

/-! ### The crossings of the picture -/

/-- A row of caps or cups has no crossing. -/
theorem dartEnds_replicate {e : Elementary} (he : e.isCross = false) (m : ℕ) :
    dartEnds [List.replicate m e] = [] := by
  rw [← List.length_eq_zero_iff, length_dartEnds]
  simp [List.countP_replicate, he]

/-- The row of a letter has one crossing. -/
theorem dartEnds_letterRow (x : Fin (2 * n - 1) × Bool) :
    dartEnds [letterRow n x] =
      [(0, false, x.1.val), (0, false, x.1.val + 1),
        (0, true, x.1.val + 1), (0, true, x.1.val)] := by
  have he : (crossPiece x.2).isCross = true := by cases x.2 <;> rfl
  have hid : Elementary.id.isCross = false := rfl
  have h1 : ∀ b, Elementary.id.ends b = 1 := fun _ => rfl
  obtain ⟨L₁, L₂, hd, hL₁, -⟩ := exists_dartEnds_eq [letterRow n x] 0
    (List.replicate x.1 .id) (List.replicate (2 * n - 2 - x.1) .id) (crossPiece x.2) rfl he
  have hlen4 := congrArg List.length hd
  rw [length_dartEnds, List.length_append, List.length_append,
    length_pieceEnds_of_isCross he, hL₁] at hlen4
  simp [letterRow, sliceRow, crossingsBefore, List.countP_replicate, he, hid] at hlen4 hL₁
  subst hL₁
  subst hlen4
  rw [hd, simpleEnds_replicate, simpleEnds_replicate, h1, h1]
  simp [pieceEnds, ends_crossPiece, List.range_succ]

/-- The ends of the crossings of the picture of a word without its caps. -/
theorem map_dartEnds {β : Type*} (u : List (Fin (2 * n - 1) × Bool)) (f : ℕ × Bool × ℕ → β) :
    (dartEnds (u.map (letterRow n) ++ [List.replicate n .min])).map f =
      (List.finRange u.length).flatMap fun c : Fin u.length =>
        [f (c.val, false, (u.get c).1.val), f (c.val, false, (u.get c).1.val + 1),
          f (c.val, true, (u.get c).1.val + 1), f (c.val, true, (u.get c).1.val)] := by
  induction u generalizing f with
  | nil => rw [List.map_nil, List.nil_append, dartEnds_replicate rfl]; rfl
  | cons x u ih =>
    rw [List.map_cons, List.cons_append, dartEnds_cons, List.map_append, dartEnds_letterRow,
      List.map_map, ih, show List.finRange (x :: u).length = _ from List.finRange_succ,
      List.flatMap_cons, List.flatMap_map]
    rfl

/-- The ends of the pieces of the picture are labelled by the ends of the crossings of the plat
closure at which the strands that enter there arrive. -/
theorem isLabelling_endLabel :
    IsLabelling (platClosure n w).edge (platClosure n w).isOver (platRows n w) []
      ((List.finRange w.length).map fun c => (c, (3 : ZMod 4))) (endLabel w) where
  top a := by simp [endLabel]
  exit g hg hc := by
    obtain ⟨x, hx, rfl⟩ := exists_toEnd_eq w hg
    obtain ⟨-, h2, h3⟩ := toEnd_spec w hx
    rw [h2] at hc
    rw [h3 hc, endLabel_toEnd, endLabel_toEnd, label_across w hx hc]
  line j a _ := by
    rw [show (j + 1, true, a) = toEnd (platFlip (j, a, false)) from rfl,
      show (j, false, a) = toEnd (j, a, false) from rfl, endLabel_toEnd, endLabel_toEnd, label_flip]
  darts := by
    have hneg : ∀ (c : Fin w.length) (b : Bool) (loc : ℕ), loc < 2 →
        isNegEnd (platRows n w) (c.val + 1, b, (w.get c).1.val + loc) = !(w.get c).2 := by
      intro c b loc hloc
      have h1 : ∀ b, Elementary.id.ends b = 1 := fun _ => rfl
      have h := pieceAt_eq _ _ (List.replicate (w.get c).1 .id) _ (crossPiece (w.get c).2)
        (getElem?_platRows_succ w c) b loc (by rwa [ends_crossPiece])
      rw [simpleEnds_replicate, h1, mul_one] at h
      rw [isNegEnd, h]
      cases (w.get c).2 <;> rfl
    have hdart : ∀ (c : Fin w.length) (i : ZMod 4), endLabel w (toEnd (platDart w (c, i))) =
        some (c, i) := fun c i => (endLabel_toEnd w _).trans (label_platDart w (c, i))
    have hover : ∀ c : Fin w.length, (platClosure n w).isOver (c, 3) = (w.get c).2 := fun c => by
      show (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == (w.get c).2) = _
      cases (w.get c).2 <;> decide
    have hrows : dartEnds (platRows n w) =
        (dartEnds (w.map (letterRow n) ++ [List.replicate n .min])).map bump := by
      rw [platRows, dartEnds_cons, dartEnds_replicate rfl, List.nil_append]
    rw [hrows, List.map_map, map_dartEnds]
    refine Eq.trans ?_ (List.flatMap_map (fun c : Fin w.length => (c, (3 : ZMod 4)))
      (quad (n := w.length) (platClosure n w).isOver) (List.finRange w.length)).symm
    refine List.flatMap_congr fun c _ => ?_
    have h0 := hdart c 0
    have h1 := hdart c 1
    have h2 := hdart c 2
    have h3 := hdart c 3
    have k0 := hneg c false 0 two_pos
    have k1 := hneg c false 1 one_lt_two
    have k2 := hneg c true 1 one_lt_two
    have k3 := hneg c true 0 two_pos
    rw [platDart_zero] at h0
    rw [platDart_one] at h1
    rw [platDart_two] at h2
    rw [platDart_three] at h3
    simp only [toEnd] at h0 h1 h2 h3
    simp only [Nat.add_zero] at k0 k3
    simp only [Function.comp_apply, bump, h0, h1, h2, h3, k0, k1, k2, k3]
    exact congrArg (fun b => [(some (c, (3 : ZMod 4)), !b), (some (c, 0), !b), (some (c, 1), !b),
      (some (c, 2), !b)]) (hover c).symm

/-! ### The components without crossings -/

/-- The pairs of neighbouring positions that no letter of the word crosses. -/
def IsFree (k : ℕ) : Prop :=
  ∀ l < w.length, platTouches w l (2 * k) = false ∧ platTouches w l (2 * k + 1) = false

/-- The strand that enters a piece at a half-edge which is not an end of a crossing goes on. -/
theorem next_toEnd {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) (hd : platIsDart w x = false) :
    Sliced.next (platRows n w) (toEnd x) = toEnd (platStep w x) := by
  rw [Sliced.next, (toEnd_spec w hx).2.2 hd, cross_toEnd]
  rfl

/-- Along a strand that meets no crossing no half-edge is an end of a crossing. -/
theorem not_reaches_step {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w)
    (h : ¬ Reaches (platRows n w) (toEnd x)) :
    platIsDart w x = false ∧ ¬ Reaches (platRows n w) (toEnd (platStep w x)) := by
  have hd : platIsDart w x = false := by
    by_contra hd
    exact h ⟨0, (toEnd_spec w hx).2.1.trans (by simpa using hd)⟩
  refine ⟨hd, fun ⟨k, hk⟩ => h ⟨k + 1, ?_⟩⟩
  rwa [Function.iterate_succ_apply, next_toEnd w hx hd]

/-- If the strand of a cap meets no crossing, then no letter crosses the two positions of the
cap. -/
theorem isFree_of_not_reaches {k : ℕ} (hk : k < n)
    (h : ¬ Reaches (platRows n w) (toEnd (0, 2 * k, false))) : IsFree w k := by
  have hm : platMate (2 * k) = 2 * k + 1 := platMate_of_even (by omega)
  have hm' : platMate (2 * k + 1) = 2 * k := (platMate_of_odd (by omega)).trans (by omega)
  have hdown : ∀ l ≤ w.length, ¬ Reaches (platRows n w) (toEnd (l, 2 * k + 1, true)) := by
    intro l
    induction l with
    | zero =>
      intro _
      have h1 := (not_reaches_step w (mk_mem_platPoints w _ (Nat.zero_le _) (by omega)) h).2
      rwa [platStep_false, if_neg (lt_irrefl 0), hm] at h1
    | succ l ih =>
      intro hl
      have h1 := (not_reaches_step w (mk_mem_platPoints w _ (by omega) (by omega))
        (ih (by omega))).2
      rwa [platStep_of_lt w hl] at h1
  have hup : ∀ l ≤ w.length, ¬ Reaches (platRows n w) (toEnd (l, 2 * k, false)) := by
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self =>
      have h1 := (not_reaches_step w (mk_mem_platPoints w _ le_rfl (by omega))
        (hdown _ le_rfl)).2
      rwa [platStep_true, if_neg (lt_irrefl _), hm'] at h1
    | of_succ l hl ih =>
      have h1 := (not_reaches_step w (mk_mem_platPoints w _ hl (by omega)) ih).2
      rwa [platStep_succ_false] at h1
  intro l hl
  refine ⟨?_, (not_reaches_step w (mk_mem_platPoints w _ hl.le (by omega)) (hdown l hl.le)).1⟩
  have h1 := (not_reaches_step w (mk_mem_platPoints w _ hl (by omega)) (hup (l + 1) hl)).1
  rwa [platIsDart_succ_false] at h1

/-- A strand in two positions that no letter crosses stays there and meets no crossing. -/
theorem IsFree.step {k : ℕ} (hk : IsFree w k) {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w)
    (hxk : x.2.1 / 2 = k) :
    platIsDart w x = false ∧ platStep w x ∈ platPoints w ∧ (platStep w x).2.1 / 2 = k := by
  refine ⟨?_, platFlip_mem w (platAcross_mem w hx), ?_⟩
  · obtain ⟨l, p, s⟩ := x
    have ht : ∀ l, platTouches w l p = false := fun l => by
      rcases Nat.lt_or_ge l w.length with hl | hl
      · have hp : p = 2 * k ∨ p = 2 * k + 1 := by simp only at hxk; omega
        rcases hp with rfl | rfl
        · exact (hk l hl).1
        · exact (hk l hl).2
      · exact platTouches_of_le w hl p
    cases s
    · rw [platIsDart_false, ht, Bool.and_false]
    · exact ht l
  · obtain ⟨l, p, s⟩ := x
    have hm : platMate p / 2 = p / 2 := by unfold platMate; split_ifs <;> omega
    cases s
    · rw [platStep_false]
      split_ifs
      · exact hxk
      · exact hm.trans hxk
    · rw [platStep_true]
      split_ifs
      · exact hxk
      · exact hm.trans hxk

/-- A strand that starts in two positions that no letter crosses stays there and meets no
crossing. -/
theorem IsFree.iterate {k : ℕ} (hk : IsFree w k) {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w)
    (hxk : x.2.1 / 2 = k) (m : ℕ) :
    ∃ y ∈ platPoints w, (Sliced.next (platRows n w))^[m] (toEnd x) = toEnd y ∧ y.2.1 / 2 = k ∧
      platIsDart w y = false := by
  induction m with
  | zero => exact ⟨x, hx, rfl, hxk, (hk.step w hx hxk).1⟩
  | succ m ih =>
    obtain ⟨y, hy, h1, h2, h3⟩ := ih
    obtain ⟨-, h4, h5⟩ := hk.step w hy h2
    exact ⟨_, h4, by rw [Function.iterate_succ_apply', h1, next_toEnd w hy h3], h5,
      (hk.step w h4 h5).1⟩

/-- The components of the picture without crossings, by the left ends of their caps. -/
theorem mem_freeLeaders_iff {g : ℕ × Bool × ℕ} :
    g ∈ freeLeaders (platRows n w) ↔ ∃ k < n, IsFree w k ∧ toEnd (0, 2 * k, false) = g := by
  have hW := isSliced_platRows w
  have key : ∀ g ∈ freeLeaders (platRows n w),
      ∃ k < n, IsFree w k ∧ toEnd (0, 2 * k, false) = g := by
    intro g hg
    obtain ⟨hend, hmax, hreach⟩ := mem_freeLeaders hW hg
    obtain ⟨x, hx, rfl⟩ := exists_toEnd_eq w hend
    have hd := (not_reaches_step w hx hreach).1
    have h := exit_of_isMaxEnd hend hmax
    rw [(toEnd_spec w hx).2.2 hd] at h
    obtain ⟨l, p, s⟩ := x
    have hp := ((mem_platPoints w _).1 hx).2
    obtain ⟨k, hk, rfl, rfl, rfl⟩ : ∃ k < n, l = 0 ∧ p = 2 * k ∧ s = false := by
      cases s
      · rcases l with _ | l
        · simp only [platAcross, toEnd, lt_irrefl, if_false, Prod.mk.injEq, true_and] at h
          refine ⟨p / 2, by simp only at hp; omega, rfl, ?_, rfl⟩
          unfold platMate at h
          split_ifs at h <;> omega
        · simp [platAcross, toEnd] at h
      · rcases Nat.lt_or_ge l w.length with hl | hl
        · simp [platAcross, toEnd, hl] at h
        · simp [platAcross, toEnd, hl.not_gt] at h
    exact ⟨k, hk, isFree_of_not_reaches w hk hreach, rfl⟩
  refine ⟨key g, ?_⟩
  rintro ⟨k, hk, hfree, rfl⟩
  have hx : (0, 2 * k, false) ∈ platPoints w := mk_mem_platPoints w _ (Nat.zero_le _) (by omega)
  have hk2 : 2 * k / 2 = k := by omega
  obtain ⟨i, e, m, hm⟩ := exists_freeLeader hW (toEnd_spec w hx).1 fun ⟨m, hm⟩ => by
    obtain ⟨y, hy, h1, -, h2⟩ := hfree.iterate w hx hk2 m
    rw [h1, (toEnd_spec w hy).2.1, h2] at hm
    exact Bool.noConfusion hm
  have hmem := List.getElem_mem i.isLt
  obtain ⟨k', hk', hfree', hg⟩ := key _ hmem
  obtain ⟨y, -, h1, h2, -⟩ := hfree'.iterate w
    (mk_mem_platPoints w false (Nat.zero_le _) (by omega : 2 * k' < 2 * n)) (by simp) m
  rw [← hg, h1] at hm
  have hy : y.2.1 = 2 * k := by
    cases e
    · have h : toEnd y = toEnd (0, 2 * k, false) := hm
      exact congrArg (fun y => y.2.1) (toEnd_injective h)
    · have h : toEnd y = toEnd (platFlip (0, 2 * k, false)) :=
        hm.trans (cross_toEnd (0, 2 * k, false))
      exact congrArg (fun y => y.2.1) (toEnd_injective h)
  obtain rfl : k = k' := by omega
  rwa [hg]

/-- The picture has as many components without crossings as the plat closure. -/
theorem length_freeLeaders : (freeLeaders (platRows n w)).length = (platClosure n w).loops := by
  have hW := isSliced_platRows w
  have hnd : (freeLeaders (platRows n w)).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi := (mem_freeLeaders hW (List.getElem_mem i.isLt)).1
    refine (freeLeader_unique hW hi (i := i) (i' := j) (e := false) (e' := false)
      (Leads.refl _) ?_).1
    have h : (freeLeaders (platRows n w))[i.1] = (freeLeaders (platRows n w))[j.1] := hij
    rw [h]
    exact Leads.refl _
  have hfree : ∀ k, IsFree w k ↔ (w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k &&
      x.1.val != 2 * k + 1) = true := by
    intro k
    rw [List.all_eq_true, List.forall_mem_iff_get]
    have h : ∀ c : Fin w.length, (platTouches w c.val (2 * k) = false ∧
        platTouches w c.val (2 * k + 1) = false) ↔ ((w.get c).1.val + 1 != 2 * k &&
          (w.get c).1.val != 2 * k && (w.get c).1.val != 2 * k + 1) = true := fun c => by
      rw [platTouches_eq, platTouches_eq]
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_true, bne_iff_ne]
      omega
    exact ⟨fun hk c => (h c).1 (hk c.val c.isLt), fun hk l hl => (h ⟨l, hl⟩).2 (hk ⟨l, hl⟩)⟩
  have hperm : (freeLeaders (platRows n w)).Perm (((List.range n).filter fun k =>
      w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).map
        fun k => toEnd (0, 2 * k, false)) := by
    refine (List.perm_ext_iff_of_nodup hnd ?_).2 fun g => ?_
    · refine (List.nodup_range.filter _).map fun k k' h => ?_
      have := congrArg (fun y => y.2.1) (toEnd_injective h)
      simp only at this
      omega
    · rw [mem_freeLeaders_iff, List.mem_map]
      simp only [List.mem_filter, List.mem_range, ← hfree, and_assoc]
  rw [hperm.length_eq, List.length_map]
  rfl

/-- **The plat closure of a braid word is its picture between caps and cups.** For every word on
`2 * n` strands the link diagram drawn by a row of `n` caps, the crossings of the word and a row of
`n` cups is, up to relabelling, the plat closure of the word. -/
theorem iso_platClosure (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    (toPD (platRows n w)).Iso (platClosure n w) := by
  have h : ((List.finRange w.length).map fun c => (c, (3 : ZMod 4))).map Prod.fst =
      List.finRange w.length := by
    rw [List.map_map]
    exact List.map_id _
  exact (isLabelling_endLabel w).iso_toPD (isSliced_platRows w)
    (h.symm ▸ List.nodup_finRange _) (fun c => h.symm ▸ List.mem_finRange c) (length_freeLeaders w)

end Checks.PlatPicture
