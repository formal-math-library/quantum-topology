import Canon.Lemmas.ComplementaryLemmas.AugmentedSigns
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# The components of an augmented diagram

A sliced link diagram has two directions for each component of its code, so its components can be
counted by its orientations.  An augmented word has the directions of the word it comes from, and
two directions of its own for each crossing circle.

## Main results

* `ComplementaryLemmas.card_isOrientation`: a word with `k` components has `2 ^ k` orientations.
* `ComplementaryLemmas.IsAugmentedWord.nonempty_equiv`: the orientations of an augmented word.
* `IsAugmentedDiagram.numComponents`: an augmented diagram has one more component for each twist
  region.
-/

open Diagram Diagram.Sliced FoamCat ComplementaryLemmas.TuraevMoves
open BorderedKnot.StateSum (Reaches)

namespace ComplementaryLemmas

/-- Directions that change along every strand of a row fit its pieces. -/
theorem orientedRow_of_through : ∀ {s : List Elementary} {f : Bool × ℕ → Bool},
    (∀ x : Bool × ℕ, x.2 < simpleEnds s x.1 → f (simpleThrough s x) = !f x) →
    orientedRow s ((List.range (simpleEnds s true)).map fun i => !f (true, i))
      ((List.range (simpleEnds s false)).map fun i => f (false, i)) = true
  | [], _, _ => rfl
  | e :: s, f, h => by
    have h₀ : ∀ x : Bool × ℕ, x.2 < e.ends x.1 → f (e.through x) = !f x := fun x hx => by
      have := h x (by simp only [simpleEnds, List.map_cons, List.sum_cons]; omega)
      rwa [simpleThrough, if_pos hx] at this
    have h₁ := orientedRow_of_through (s := s) (f := fun x => f (x.1, e.ends x.1 + x.2))
      fun x hx => by
        have := h (x.1, e.ends x.1 + x.2) (by
          simp only [simpleEnds, List.map_cons, List.sum_cons] at hx ⊢
          omega)
        simpa [simpleThrough, add_comm] using this
    have hr : ∀ b, List.range (simpleEnds (e :: s) b) =
        List.range (e.ends b) ++ (List.range (simpleEnds s b)).map (e.ends b + ·) := fun b => by
      rw [simpleEnds, List.map_cons, List.sum_cons, List.range_add]
      rfl
    rw [hr, hr]
    have h00 := h₀ (false, 0)
    have h01 := h₀ (false, 1)
    have h10 := h₀ (true, 0)
    have h11 := h₀ (true, 1)
    clear h h₀ hr
    cases e <;> simp [Elementary.ends, Elementary.through, Function.comp_def, List.range_succ,
      orientedRow] at h00 h01 h10 h11 h₁ ⊢
    exacts [⟨h00, h₁⟩, ⟨⟨h01, h00⟩, h₁⟩, ⟨⟨h01, h00⟩, h₁⟩, ⟨by simp [h00], h₁⟩, ⟨by simp [h10], h₁⟩]

/-- Directions that change along every strand of every row are an orientation of the word. -/
theorem exists_isOrientation_of_through : ∀ {w : List (List Elementary)} {b t : ℕ}
    {f : ℕ × Bool × ℕ → Bool}, IsSliced w b t →
    (∀ j a, f (j + 1, true, a) = !f (j, false, a)) →
    (∀ g, IsEnd w g → f (exit w g) = !f g) →
    ∃ o, IsOrientation w (((List.range t).map fun i => !f (0, true, i)) :: o) ∧
      ∀ g, IsEnd w g → along (((List.range t).map fun i => !f (0, true, i)) :: o) g = f g
  | [], _, _, _, _, _, _ => ⟨[], trivial, fun g hg => by simp [IsEnd, layer, simpleEnds] at hg⟩
  | s :: w, b, t, f, hw, hf, he => by
    obtain ⟨o, ho, ha⟩ := exists_isOrientation_of_through (f := fun g => f (g.1 + 1, g.2)) hw.2
      (fun j a => hf (j + 1) a) fun g hg => he (g.1 + 1, g.2) hg
    have hb : ((List.range (simpleEnds s false)).map fun i => !f (0 + 1, true, i)) =
        (List.range (simpleEnds s false)).map fun i => f (0, false, i) :=
      List.map_congr_left fun i _ => by rw [hf, Bool.not_not]
    obtain rfl := hw.1
    dsimp only at ho ha
    rw [hb] at ho ha
    refine ⟨_, isOrientation_cons_iff.2 ⟨_, _, rfl, ?_, ho⟩, ?_⟩
    · exact orientedRow_of_through (f := fun x => f (0, x)) fun x hx => he (0, x) hx
    · rintro ⟨_ | j, side, a⟩ hg
      · have hg' : a < simpleEnds s side := hg
        cases side <;> simp [along, hg']
      · exact ha (j, side, a) hg

variable {w : List (List Elementary)}

/-- A strand that enters a crossing leaves it at the opposite end. -/
theorem exit_dartEnd (c : Fin ((dartEnds w).length / 4)) (i : ZMod 4) :
    exit w (dartEnd w (c, i)) = dartEnd w (c, i + 2) := by
  obtain ⟨j, s₁, e, s₂, hrow, he, h₀, h₁, h₂, h₃⟩ := exists_piece_dartEnd c
  have hk : ∀ side a, a < 2 → exit w (j, side, simpleEnds s₁ side + a) =
      (j, !side, simpleEnds s₁ (!side) + (1 - a)) := fun side a ha => by
    rw [exit_eq w j s₁ s₂ e hrow side a (by
      cases e <;> cases side <;> simp_all [Elementary.isCross, Elementary.ends])]
    cases e <;> simp_all [Elementary.isCross, Elementary.through]
  have h00 := hk false 0 (by omega)
  have h01 := hk false 1 (by omega)
  have h10 := hk true 0 (by omega)
  have h11 := hk true 1 (by omega)
  have e2 : ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = 3) ∧ ((2 : ZMod 4) + 2 = 0) ∧
      ((3 : ZMod 4) + 2 = 1) := by decide
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl <;> simp_all

/-- An orientation of the code of a word gives directions along its strands. -/
theorem exists_along (hw : IsSliced w 0 0) (O : (wordPD w hw).Orientation) :
    ∃ f : ℕ × Bool × ℕ → Bool, (∀ g, IsEnd w g → f (cross g) = !f g) ∧
      (∀ g, IsEnd w g → f (exit w g) = !f g) ∧ (∀ d, f (dartEnd w d) = !O.out d) ∧
      ∀ i : Fin (freeLeaders w).length, f (freeLeaders w)[i.1] = O.loopDir i := by
  classical
  let D := wordPD w hw
  let f : ℕ × Bool × ℕ → Bool := fun g =>
    if h : ∃ d : D.Dart, FirstCross w g (dartEnd w d) then !O.out h.choose
    else if h : ∃ p : Fin (freeLeaders w).length × Bool,
      Leads w (freeLeaders w)[p.1.1] (dirEnd p.2 g) then xor h.choose.2 (O.loopDir h.choose.1)
    else false
  have hmeet : ∀ g d, FirstCross w g (dartEnd w d) → f g = !O.out d := fun g d hd => by
    have h : ∃ d : D.Dart, FirstCross w g (dartEnd w d) := ⟨d, hd⟩
    simp only [f, dif_pos h]
    rw [show h.choose = d from dartEnd_injective (h.choose_spec.unique hd)]
  have hdart : ∀ g, IsEnd w g → Reaches w g →
      ∃ d : D.Dart, FirstCross w g (dartEnd w d) := fun g hg hm => by
    obtain ⟨D', hD'⟩ := exists_firstCross_of_reaches hm
    obtain ⟨d, hd⟩ := exists_dartEnd_eq
      (mem_dartEnds_iff.2 ⟨hD'.isEnd hw hg, hD'.isCrossEnd_eq⟩)
    exact ⟨d, by rwa [hd]⟩
  have hfree : ∀ g, IsEnd w g → ¬ Reaches w g → ∀ (i : Fin (freeLeaders w).length) e,
      Leads w (freeLeaders w)[i.1] (dirEnd e g) → f g = xor e (O.loopDir i) :=
    fun g hg hm i e h => by
    have hex : ∃ p : Fin (freeLeaders w).length × Bool,
      Leads w (freeLeaders w)[p.1.1] (dirEnd p.2 g) := ⟨(i, e), h⟩
    have hnone : ¬ ∃ d : D.Dart, FirstCross w g (dartEnd w d) :=
      fun h => hm (meets_of_firstCross h.choose_spec)
    simp only [f, dif_neg hnone, dif_pos hex]
    obtain ⟨h₂, h₃⟩ := freeLeader_unique hw hg hex.choose_spec h
    rw [h₂, h₃]
  have hcross : ∀ g, IsEnd w g → f (cross g) = !f g := fun g hg => by
    by_cases hm : Reaches w g
    · obtain ⟨d, hd⟩ := hdart _ (hg.cross hw) (reaches_of_cross hw (hg.cross hw)
        (by rwa [hg.cross_cross hw]))
      rw [hmeet _ _ hd, hmeet g (D.edge d)
        ((hd.reverse hw hg _).1 (firstCross_edgeFun hw d)), O.out_edge, Bool.not_not]
    · obtain ⟨i, e, hi⟩ := exists_freeLeader hw hg hm
      rw [hfree g hg hm i e hi, hfree _ (hg.cross hw) (fun h => hm (reaches_of_cross hw hg h)) i
        (!e) (by cases e <;> simpa [dirEnd, hg.cross_cross hw] using hi)]
      cases e <;> simp
  refine ⟨f, hcross, fun g hg => ?_, fun d =>
    hmeet _ d (firstCross_self (mem_dartEnds_iff.1 (dartEnd_mem d)).2), fun i => ?_⟩
  · by_cases hc : isCrossEnd w g = true
    · obtain ⟨d, rfl⟩ := exists_dartEnd_eq (mem_dartEnds_iff.2 ⟨hg, hc⟩)
      have hself : ∀ d : D.Dart, f (dartEnd w d) = !O.out d := fun d =>
        hmeet _ d (firstCross_self (mem_dartEnds_iff.1 (dartEnd_mem d)).2)
      rw [exit_dartEnd, hself, hself]
      exact congrArg not (O.out_opp d)
    · rw [Bool.not_eq_true] at hc
      have hnext : f (next w g) = f g := by
        by_cases hm : Reaches w g
        · obtain ⟨d, hd⟩ := hdart g hg hm
          rw [hmeet g d hd, hmeet _ d ((firstCross_next_iff hc).2 hd)]
        · obtain ⟨i, e, hi⟩ := exists_freeLeader hw hg hm
          have hgn : Leads w g (next w g) := ⟨1, rfl⟩
          have hne : Leads w (freeLeaders w)[i.1] (dirEnd e (next w g)) := by
            cases e
            · exact hi.trans hgn
            · exact hi.trans ((hgn.cross hw hg).symm hw ((hg.next hw).cross hw))
          rw [hfree g hg hm i e hi, hfree _ (hg.next hw) (fun h => hm (hgn.meets h)) i e hne]
      rw [← hnext, next, hcross _ hg.exit, Bool.not_not]
  · have hl := mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) i.2)
    rw [hfree _ hl.1 hl.2.2 i false (Leads.refl _), Bool.false_xor]

/-- The line below a row has as many directions as the row has ends there. -/
theorem length_of_orientedRow {s : List Elementary} {t b : List Bool}
    (h : orientedRow s t b = true) : b.length = simpleEnds s false := by
  fun_induction orientedRow s t b <;> simp_all [simpleEnds, Elementary.ends] <;> omega

/-- An orientation of a word is determined by the directions at its ends. -/
theorem eq_of_along : ∀ {w : List (List Elementary)} {t : List Bool} {o o' : List (List Bool)},
    IsOrientation w (t :: o) → IsOrientation w (t :: o') →
    (∀ g, IsEnd w g → along (t :: o) g = along (t :: o') g) → o = o'
  | [], _, o, o', h, h', _ => by
    rcases o with _ | ⟨_, _⟩ <;> rcases o' with _ | ⟨_, _⟩ <;> simp_all [IsOrientation]
  | s :: w, t, _, _, h, h', ha => by
    obtain ⟨b, o, rfl, hr, ho⟩ := isOrientation_cons_iff.1 h
    obtain ⟨b', o', rfl, hr', ho'⟩ := isOrientation_cons_iff.1 h'
    have hl := length_of_orientedRow hr
    have hl' := length_of_orientedRow hr'
    obtain rfl : b = b' := List.ext_getElem (hl.trans hl'.symm) fun i hi hi' => by
      have := ha (0, false, i) (show i < simpleEnds s false by omega)
      simpa [along, hi, hi'] using this
    rw [eq_of_along ho ho' fun g hg => ha (g.1 + 1, g.2) hg]

/-- **The orientations of a word.**  A sliced link diagram has two directions for each component of
its code. -/
theorem card_isOrientation (hw : IsSliced w 0 0) :
    Nat.card {o : List (List Bool) // IsOrientation w ([] :: o)} =
      2 ^ (toPD w).numComponentsB := by
  rw [← PD.card_orientation, toPD_eq_wordPD hw]
  refine Nat.card_eq_of_bijective (fun o => (⟨fun d => !along ([] :: o.1) (dartEnd w d),
    fun d => congrArg not ((Checks.SlicedSigns.edgeFun_pairing hw o.2).1 d),
    fun d => congrArg not (Checks.SlicedSigns.along_dartEnd_opp o.2 d.1 d.2),
    fun i => along ([] :: o.1) (freeLeaders w)[i.1]⟩ : (wordPD w hw).Orientation)) ⟨?_, ?_⟩
  · rintro ⟨o, ho⟩ ⟨o', ho'⟩ h
    have h₁ : ∀ d, along ([] :: o) (dartEnd w d) = along ([] :: o') (dartEnd w d) := fun d =>
      Bool.not_inj (congrFun (congrArg PD.Orientation.out h) d)
    have h₂ : ∀ i : Fin (freeLeaders w).length,
        along ([] :: o) (freeLeaders w)[i.1] = along ([] :: o') (freeLeaders w)[i.1] :=
      congrFun (congrArg PD.Orientation.loopDir h)
    refine Subtype.ext (eq_of_along ho ho' fun g hg => ?_)
    by_cases hm : Reaches w g
    · obtain ⟨D, hD⟩ := exists_firstCross_of_reaches hm
      obtain ⟨d, rfl⟩ := exists_dartEnd_eq
        (mem_dartEnds_iff.2 ⟨hD.isEnd hw hg, hD.isCrossEnd_eq⟩)
      obtain ⟨k, -, -, hk⟩ := hD
      rw [← Checks.SlicedSigns.along_iterate hw ho hg k,
        ← Checks.SlicedSigns.along_iterate hw ho' hg k, hk, h₁]
    · obtain ⟨i, e, k, hk⟩ := exists_freeLeader hw hg hm
      have hl := (mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) i.2)).1
      have h := h₂ i
      rw [← Checks.SlicedSigns.along_iterate hw ho hl k,
        ← Checks.SlicedSigns.along_iterate hw ho' hl k, hk] at h
      cases e
      · exact h
      · simpa [dirEnd, BorderedKnot.StateSum.along_cross (hg.isOuter hw)] using h
  · intro O
    obtain ⟨f, hc, he, hd, hl⟩ := exists_along hw O
    have hends : ∀ g, IsEnd w g → (if g.2.1 then !f (cross g) else f g) = f g := fun g hg => by
      split
      · rw [hc g hg, Bool.not_not]
      · rfl
    obtain ⟨o, ho, ha⟩ := exists_isOrientation_of_through
      (f := fun g => if g.2.1 then !f (cross g) else f g) hw (fun j a => by simp [cross])
      fun g hg => by rw [hends _ hg.exit, hends _ hg, he g hg]
    refine ⟨⟨o, ho⟩, ?_⟩
    obtain ⟨out, h₁, h₂, dir⟩ := O
    simp only [PD.Orientation.mk.injEq]
    refine ⟨funext fun d => ?_, funext fun i => ?_⟩
    · have h := (ha _ (mem_dartEnds_iff.1 (dartEnd_mem d)).1).trans
        (hends _ (mem_dartEnds_iff.1 (dartEnd_mem d)).1)
      exact (congrArg not (h.trans (hd d))).trans (Bool.not_not _)
    · have hi := (mem_freeLeaders hw (List.getElem_mem (l := freeLeaders w) i.2)).1
      exact ((ha _ hi).trans (hends _ hi)).trans (hl i)

/-- The orientations of a word with given directions along its top line, without that line. -/
abbrev OrientationsBelow (w : List (List Elementary)) (t : List Bool) : Type :=
  {o : List (List Bool) // IsOrientation w (t :: o)}

/-- A row that determines the line below it. -/
theorem nonempty_equiv_of_row {s : List Elementary} {t b : List Bool}
    (h : ∀ b', orientedRow s t b' = true ↔ b' = b) :
    Nonempty (OrientationsBelow (s :: w) t ≃ OrientationsBelow w b) := by
  refine ⟨(Equiv.ofBijective (fun o : OrientationsBelow w b => (⟨b :: o.1,
    isOrientation_cons_iff.2 ⟨b, o.1, rfl, (h b).2 rfl, o.2⟩⟩ : OrientationsBelow (s :: w) t))
    ⟨fun o o' ho => Subtype.ext (List.cons.inj (congrArg Subtype.val ho)).2, ?_⟩).symm⟩
  rintro ⟨o, ho⟩
  obtain ⟨b', o, rfl, hr, ho⟩ := isOrientation_cons_iff.1 ho
  obtain rfl := (h b').1 hr
  exact ⟨⟨o, ho⟩, rfl⟩

/-- Below a crossing its two strands have changed places. -/
theorem nonempty_equiv_cross {e : Elementary} (he : e.isCross = true) {l r : ℕ} {p q : List Bool}
    (hp : p.length = l) (hq : q.length = r) (x y : Bool) :
    Nonempty (OrientationsBelow (pad l r [e] :: w) (p ++ x :: y :: q) ≃
      OrientationsBelow w (p ++ y :: x :: q)) := by
  subst hp hq
  exact nonempty_equiv_of_row fun b => ⟨eq_of_orientedRow_cross he, fun h =>
    (orientedRow_pad_cross he).2 ⟨p, x, y, q, rfl, rfl, rfl, h⟩⟩

/-- Below a column of crossings its two strands have changed places if their number is odd. -/
theorem nonempty_equiv_column {e : Elementary} (he : e.isCross = true) {p q : List Bool} :
    ∀ (k : ℕ) (x y : Bool), Nonempty
      (OrientationsBelow ((List.replicate k [e]).map (pad p.length q.length) ++ w)
        (p ++ x :: y :: q) ≃
      OrientationsBelow w (if k % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q))
  | 0, _, _ => ⟨Equiv.refl _⟩
  | k + 1, x, y => by
    obtain ⟨E⟩ := nonempty_equiv_column he (p := p) (q := q) k y x
    obtain ⟨E'⟩ := nonempty_equiv_cross (w := (List.replicate k [e]).map
      (pad p.length q.length) ++ w) he rfl rfl x y
    have hk : (if (k + 1) % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q) =
        if k % 2 = 0 then p ++ y :: x :: q else p ++ x :: y :: q := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [if_neg (by omega), if_pos h]
      · rw [if_pos (by omega), if_neg (by omega)]
    rw [hk]
    exact ⟨E'.trans E⟩

/-- **A crossing circle has two directions**, and does not change those of the other strands. -/
theorem nonempty_equiv_crossingCircle (p q : List Bool) (x y : Bool) : Nonempty
    (OrientationsBelow (crossingCircle.map (pad p.length q.length) ++ w) (p ++ x :: y :: q) ≃
      Bool × OrientationsBelow w (p ++ x :: y :: q)) := by
  rw [map_pad_crossingCircle]
  simp only [List.cons_append, List.nil_append]
  have hX : Elementary.crossNeg.isCross = true := rfl
  have key : ∀ c : Bool, Nonempty (OrientationsBelow
      (pad (p.length + 1) (q.length + 1) [.crossNeg] :: pad (p.length + 2) q.length [.crossNeg] ::
        pad (p.length + 2) q.length [.crossNeg] ::
        pad (p.length + 1) (q.length + 1) [.crossNeg] :: pad p.length (q.length + 2) [.min] :: w)
      (p ++ c :: (!c) :: x :: y :: q) ≃ OrientationsBelow w (p ++ x :: y :: q)) := fun c => by
    have h₁ := fun u x' y' q' => nonempty_equiv_cross (w := u) hX (l := p.length + 1)
      (r := q.length + 1) (p := p ++ [c]) (q := y' :: q) (by simp) (by simp) x' q'
    have h₂ := fun u x' y' => nonempty_equiv_cross (w := u) hX (l := p.length + 2)
      (r := q.length) (p := p ++ [c, x]) (q := q) (by simp) rfl x' y'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂
    have h₃ := nonempty_equiv_of_row (w := w) (s := pad p.length (q.length + 2) [.min])
      (t := p ++ c :: (!c) :: x :: y :: q) (b := p ++ x :: y :: q) fun b => by
        rw [orientedRow_pad_min]
        constructor
        · rintro ⟨p', c', q', hp, -, ht, rfl⟩
          obtain ⟨rfl, ht⟩ := List.append_inj ht hp.symm
          rw [(by simpa using ht : c = c' ∧ x :: y :: q = q').2]
        · rintro rfl
          exact ⟨p, c, x :: y :: q, rfl, by simp, rfl, rfl⟩
    exact ⟨(h₁ _ _ _ _).some.trans ((h₂ _ _ _).some.trans ((h₂ _ _ _).some.trans
      ((h₁ _ _ _ _).some.trans h₃.some)))⟩
  obtain ⟨E⟩ := Classical.nonempty_pi.2 key
  refine ⟨(Equiv.ofBijective (fun z : Bool × OrientationsBelow w (p ++ x :: y :: q) =>
    (⟨(p ++ z.1 :: (!z.1) :: x :: y :: q) :: ((E z.1).symm z.2).1, isOrientation_cons_iff.2
      ⟨_, _, rfl, orientedRow_pad_max.2 ⟨p, z.1, x :: y :: q, rfl, by simp, rfl, rfl⟩,
        ((E z.1).symm z.2).2⟩⟩ : OrientationsBelow _ (p ++ x :: y :: q))) ⟨?_, ?_⟩).symm⟩
  · rintro ⟨c, o⟩ ⟨c', o'⟩ h
    obtain ⟨h₁, h₂⟩ := List.cons.inj (congrArg Subtype.val h)
    obtain rfl : c = c' := (List.cons.inj (List.append_cancel_left h₁)).1
    exact Prod.ext rfl ((E c).symm.injective (Subtype.ext h₂))
  · rintro ⟨o, ho⟩
    obtain ⟨b, o, rfl, hr, ho⟩ := isOrientation_cons_iff.1 ho
    obtain ⟨p', c, q', hp, -, ht, rfl⟩ := orientedRow_pad_max.1 hr
    obtain ⟨rfl, rfl⟩ := List.append_inj ht hp.symm
    exact ⟨⟨c, E c ⟨o, ho⟩⟩, Subtype.ext (by simp)⟩

namespace IsAugmentedWord

/-- **The directions of an augmented word**: those of the word, and two for each crossing circle. -/
theorem nonempty_equiv {n : ℕ} {w w' : List (List Elementary)} (h : IsAugmentedWord n w w')
    {b t : ℕ} (hw : IsSliced w b t) (T : List Bool) (hT : T.length = t) :
    Nonempty (OrientationsBelow w' T ≃ OrientationsBelow w T × (Fin n → Bool)) := by
  induction h generalizing t T with
  | nil => exact ⟨(Equiv.prodUnique _ _).symm⟩
  | row s hs h ih =>
    rename_i n v v'
    have E₀ : ∀ u, Nonempty (OrientationsBelow (s :: u) T ≃
        Σ b : {b : List Bool // orientedRow s T b = true}, OrientationsBelow u b.1) := fun u => by
      refine ⟨(Equiv.ofBijective (fun o : Σ b : {b : List Bool // orientedRow s T b = true},
        OrientationsBelow u b.1 => (⟨o.1.1 :: o.2.1, isOrientation_cons_iff.2
          ⟨_, _, rfl, o.1.2, o.2.2⟩⟩ : OrientationsBelow (s :: u) T)) ⟨?_, ?_⟩).symm⟩
      · rintro ⟨⟨b, hb⟩, o, ho⟩ ⟨⟨b', hb'⟩, o', ho'⟩ h
        obtain ⟨rfl, rfl⟩ := List.cons.inj (congrArg Subtype.val h)
        rfl
      · rintro ⟨o, ho⟩
        obtain ⟨b, o, rfl, hr, ho⟩ := isOrientation_cons_iff.1 ho
        exact ⟨⟨⟨b, hr⟩, o, ho⟩, rfl⟩
    obtain ⟨E⟩ := Classical.nonempty_pi.2 fun b : {b : List Bool // orientedRow s T b = true} =>
      ih hw.2 b.1 (length_of_orientedRow b.2)
    exact ⟨(E₀ v').some.trans ((Equiv.sigmaCongrRight E).trans
      ((Equiv.sigmaProdDistrib _ _).symm.trans ((E₀ v).some.symm.prodCongr (Equiv.refl _))))⟩
  | column l r k e he hk h ih =>
    rename_i n v v'
    have he₂ : ∀ side, simpleEnds (pad l r [e]) side = l + 2 + r := fun side => by
      rw [simpleEnds_pad]
      cases e <;> simp_all [Elementary.isCross, simpleEnds, Elementary.ends]
    have hs : ∀ k, IsSliced ((List.replicate k [e]).map (pad l r) ++ v) b (l + 2 + r) →
        IsSliced v b (l + 2 + r) := fun k => by
      induction k with
      | zero => exact id
      | succ k ih => exact fun h => ih (he₂ false ▸ h.2)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain rfl : l + 2 + r = t := (he₂ true).symm.trans hw.1
    obtain ⟨p, T, rfl, rfl⟩ : ∃ p T', T = p ++ T' ∧ p.length = l :=
      ⟨T.take l, T.drop l, (List.take_append_drop _ _).symm, by simp; omega⟩
    rcases T with _ | ⟨x, _ | ⟨y, q⟩⟩ <;> simp at hT <;> try omega
    obtain rfl : q.length = r := by omega
    obtain ⟨E⟩ := nonempty_equiv_column (w := v) he (p := p) (q := q) (m + 1) x y
    obtain ⟨E'⟩ := nonempty_equiv_column (w := v') he (p := p) (q := q) ((m + 1) % 2) x y
    rw [Nat.mod_mod] at E'
    rw [List.map_append, List.append_assoc]
    obtain ⟨F⟩ := nonempty_equiv_crossingCircle (w := (List.replicate ((m + 1) % 2) [e]).map
      (pad p.length q.length) ++ v') p q x y
    obtain ⟨G⟩ := ih (hs _ hw) (if (m + 1) % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q)
      (by split <;> simp <;> omega)
    exact ⟨F.trans (((Equiv.refl Bool).prodCongr (E'.trans (G.trans
      (E.symm.prodCongr (Equiv.refl _))))).trans ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
          ((Equiv.refl _).prodCongr (Fin.consEquiv fun _ => Bool))))))⟩

end IsAugmentedWord

end ComplementaryLemmas

namespace IsAugmentedDiagram

/-- **The components of an augmented diagram**: those of the diagram, and one more for each twist
region. -/
theorem numComponents {D D' : PD} (h : IsAugmentedDiagram D D') :
    D'.numComponentsB = D.numComponentsB + twistNumber D := by
  obtain ⟨w, w', hw, h, hD, hD'⟩ := h
  obtain ⟨E⟩ := h.nonempty_equiv hw [] rfl
  have hcard := Nat.card_congr E
  rw [Nat.card_prod, ComplementaryLemmas.card_isOrientation hw,
    ComplementaryLemmas.card_isOrientation (h.isSliced hw), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin, ← pow_add] at hcard
  rw [hD.numComponents_eq, hD'.numComponents_eq]
  exact Nat.pow_right_injective le_rfl hcard

end IsAugmentedDiagram
