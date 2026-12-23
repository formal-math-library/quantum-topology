import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Relative
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.NoMorse
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.NoTwist
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.TwistDisc

/-!
# Tests for relative framed planar diagrams

* A disc is a framed 2-bordism from the empty 1-bordism to a circle with one twist (`exists_disc`).
  It lies over the square with one Morse point, which has to be there (`nonempty_morse`).
* Over a square in which nothing is drawn lies the identity of an identity (`exists_constant`).
* The signs of the ordered sheets over a point form one word, in whatever chart they are read
  (`chamberWord_eq_of_mem`). At a left elbow two letters are added (`wordAt_leftElbow`,
  `isFoldShift_three`).
-/

noncomputable section

namespace GenericMap.RelativeFramedPlanarDiagramSanity

open Set Filter ComplementaryLemmas ComplementaryLemmas.TwistDisc
open scoped Topology

/-- The framed planar data of the disc. -/
def data : FramedPlanarData where
  toOrientedPlanarDiagram := Disc.diagram
  twist := twistGraphic
  stem := fun _ => stem
  isTwistAdapted := isTwistAdapted
  order := fun _ r C => order r C
  order_glue := fun _ _ _ _ _ _ => rfl
  order_fold := fun _ c p hp hpw r r' e he C C' hC hC' => by
    obtain ⟨hr, hr'⟩ := side_of_isInclAt hp he
    refine ⟨0, fun s => (isEmpty_sheets hr).elim s, fun t ht => ?_⟩
    have h : name t = first C' := by
      by_contra h
      exact one_ne_zero ((if_neg h).symm.trans ht)
    rw [first_of_isSideAt hp.2.1 hr' hC'] at h
    refine (sign_eq t).trans ?_
    rw [h]
    cases (show Bool from c) <;> rfl
  order_special := fun p => by
    have hp : p.1 = Cap.top := Finset.mem_singleton.1 p.2
    filter_upwards [self_mem_nhdsWithin] with q hq _ r _ C C' hC hC'
    have hq1 : q 1 < 1 / 2 := hq.1.2.2.lt_of_ne fun h =>
      hq.2 (hp ▸ (eq_mid_iff hq.1.1 _).2 h)
    rw [hp]
    obtain ⟨hr, hy, hz⟩ := first_of_isSideAt_wall hq.1.1 hq1 hC hC'
    refine ⟨⟨sheet hr true, isFoldedNear _⟩, fun s hs => (hs (isFoldedNear _)).elim,
      fun t t' _ _ hne => Fin.ext ?_⟩
    have hne' : name t ≠ name t' := fun h => hne (name_injective h)
    show (if name t = first C' then 0 else 1) = if name t' = first C then 0 else 1
    rw [hy, hz]
    revert hne'
    cases name t <;> cases name t' <;> decide
  inverted := fun _ => true
  twistSheet := fun _ _ r C => sheet (r := r) (side_of_twist C) true
  twistSheet_glue := fun _ _ _ _ _ _ => rfl
  twistSheet_fold := fun _ _ c p hp ha => (disjoint_left.1 disjoint_arc_locus ha
    (Or.inl (Or.inl (mem_iUnion.2 ⟨c, hp.2.1⟩)))).elim
  twistSheet_arc := fun a b h => (h (Subsingleton.elim (α := Unit) a b)).elim
  twistSheet_turn := fun a b h => (h (Subsingleton.elim (α := Unit) a b)).elim
  twistSheet_crossing := fun a b h => (h (Subsingleton.elim (α := Unit) a b)).elim
  twistSheet_morse := fun p _ _ => by
    have hp : p.1 = Cap.top := Finset.mem_singleton.1 p.2
    refine ⟨iff_of_true rfl rfl, fun _ r _ => Eventually.of_forall fun y h => ⟨rfl, ?_⟩⟩
    rw [hp]
    exact isFoldedNear _
  morse_position := fun p _ _ => ⟨univ, univ_mem, fun y hy =>
    ⟨fun z hz _ => iff_of_true (hz.1.symm ▸ lt_half_of_mem_arc hy.1) rfl, fun h => (h rfl).elim⟩⟩

/-! ### The two sides -/

/-- The circle as a sequence of events: a left elbow, an inverted twist on the positive sheet, a
chambering point at which the two sheets change places, and a right elbow. -/
def circlePath : Quiver.Path (V := SheetWord) [] [] :=
  (((Quiver.Path.nil.cons (LinearEvent.leftElbow [] [])).cons
    (LinearEvent.twist [1, -1] 0 true)).cons
    (LinearEvent.chamber (l := [1, -1]) (r := [-1, 1]) (Equiv.swap 0 1) (by decide))).cons
    (LinearEvent.rightElbow [] [])

/-- The places of the four events on the bottom of the square. -/
def place : Fin 4 → ℝ := ![1 / 4, 3 / 8, 1 / 2, 3 / 4]

/-- The four events follow one another from left to right. -/
theorem strictMono_place : StrictMono place := Fin.strictMono_iff_lt_succ.2 fun i => by
  fin_cases i
  · show (1 / 4 : ℝ) < 3 / 8
    norm_num
  · show (3 / 8 : ℝ) < 1 / 2
    norm_num
  · show (1 / 2 : ℝ) < 3 / 4
    norm_num

/-- The linear diagram of the circle on the bottom of the square. -/
def bottom : FramedLinearDiagram [] [] where
  path := circlePath
  pos := place
  strictMono := strictMono_place
  mem_Ioo := show ∀ j, place j ∈ Ioo 0 1 from fun j => by
    rw [mem_Ioo]
    fin_cases j
    · show (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1
      norm_num
    · show (0 : ℝ) < 3 / 8 ∧ (3 / 8 : ℝ) < 1
      norm_num
    · show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      norm_num
    · show (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1
      norm_num

/-- The signs of the sheets over a chamber under the arch. -/
theorem chamberWord_eq {r : Region} (hr : Cap.sideEquiv r 0 = true) (C : Chamber r) :
    data.chamberWord () r C = if first C then [1, -1] else [-1, 1] := by
  refine (List.ofFn_congr (card_sheets hr) _).trans ?_
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  refine (congrArg₂ (fun a b => [a, b]) (sign_order_symm C _) (sign_order_symm C _)).trans ?_
  cases first C <;> rfl

/-- Outside the arch the word of signs is empty. -/
theorem chamberWord_eq_nil {r : Region} (hr : Cap.sideEquiv r 0 = false) (C : Chamber r) :
    data.chamberWord () r C = [] := by
  have : IsEmpty (TwistDisc.Sheets r) := isEmpty_sheets hr
  exact List.eq_nil_of_length_eq_zero
    (List.length_ofFn.trans (Nat.card_of_isEmpty (α := TwistDisc.Sheets r)))

/-- The events on the bottom of the square. -/
theorem mem_eventSet_bottom {κ : LinearEventKind} {x : ℝ} : x ∈ bottom.eventSet κ ↔
    (x = 1 / 4 ∨ x = 3 / 4) ∧ κ = .critical ∨ x = 3 / 8 ∧ κ = .twist ∨
      x = 1 / 2 ∧ κ = .chambering := by
  constructor
  · rintro ⟨(j : Fin 4), rfl, h⟩
    fin_cases j
    · cases h
      exact Or.inl ⟨Or.inl rfl, rfl⟩
    · cases h
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · cases h
      exact Or.inl ⟨Or.inr rfl, rfl⟩
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨(0 : Fin 4), rfl, rfl⟩, ⟨(3 : Fin 4), rfl, rfl⟩, ⟨(1 : Fin 4), rfl, rfl⟩,
      ⟨(2 : Fin 4), rfl, rfl⟩]

/-- The word of signs over a point of the bottom of the square between the events. -/
theorem wordAt_bottom {x : ℝ} (hx : x ∉ range place) : bottom.wordAt x =
    if 1 / 4 < x ∧ x < 3 / 4 then if x < 1 / 2 then [1, -1] else [-1, 1] else [] := by
  have hne (j : Fin 4) : ¬ place j < x ↔ x < place j :=
    not_lt.trans ⟨fun h => h.lt_of_ne fun h => hx ⟨j, h.symm⟩, le_of_lt⟩
  have h (i j : Fin 4) (hij : place j < place i) : decide (place i < x) → decide (place j < x) := by
    simpa using hij.trans
  have hb : bottom.wordAt x = [[], [1, -1], [1, -1], [-1, 1], []].getD
      (Finset.univ.filter fun j => decide (place j < x) = true).card [] := by
    have : {j : Fin 4 | place j < x}.toFinset =
        Finset.univ.filter fun j => decide (place j < x) = true := by
      ext j
      simp
    rw [← this]
    rfl
  rw [hb, (by decide : ∀ b : Fin 4 → Bool, (b 3 → b 2) → (b 2 → b 1) → (b 1 → b 0) →
    [[], [1, -1], [1, -1], [-1, 1], []].getD (Finset.univ.filter fun j => b j = true).card [] =
      if b 0 ∧ ¬ b 3 then if ¬ b 2 then [(1 : ℤˣ), -1] else [-1, 1] else [])
    (fun j => decide (place j < x)) (h 3 2 (strictMono_place (by decide)))
    (h 2 1 (strictMono_place (by decide))) (h 1 0 (strictMono_place (by decide)))]
  simp only [decide_eq_true_eq, hne]
  rfl

/-- The top of the square shows the empty diagram. -/
theorem isSliceOf_top :
    (FramedLinearDiagram.ofPath (.nil : Quiver.Path (V := SheetWord) [] [])).IsSliceOf data 1 := by
  have h (κ : LinearEventKind) (A : Set (Fin 2 → ℝ)) (hA : ∀ y ∈ A, y 1 ≤ 1 / 2) :
      (FramedLinearDiagram.ofPath (.nil : Quiver.Path (V := SheetWord) [] [])).eventSet κ =
        {x | ![x, 1] ∈ A} := by
    ext x
    refine iff_of_false (fun ⟨j, _⟩ => j.elim0) fun h => ?_
    have h1 : (1 : ℝ) ≤ 1 / 2 := hA _ h
    norm_num at h1
  refine ⟨h _ _ fun y hy => ?_, h _ _ fun y hy => (mem_wall_iff.1 hy).2.2, h _ _ fun y hy => ?_,
    fun x _ _ _ r h => ?_, fun j => j.elim0⟩
  · rw [show y 1 = Cap.arch (y 0) from (Cap.graphic_locus.subset hy).1]
    exact Cap.arch_le _
  · exact (twistGraphic_locus.subset hy).2.2.le
  · refine chamberWord_eq_nil ((side_eq h.1).trans (decide_eq_false ?_)) _
    have := Cap.arch_le x
    show ¬ (1 : ℝ) < Cap.arch x
    linarith

/-- The bottom of the square shows the circle. -/
theorem isSliceOf_bottom : bottom.IsSliceOf data 0 := by
  refine ⟨?_, ?_, ?_, fun x hx0 hx _ r h => ?_, ?_⟩
  · ext x
    rw [mem_eventSet_bottom]
    simp only [reduceCtorEq, and_true, and_false, or_false]
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (Set.ext_iff.1 Cap.graphic_locus ![x, 0]).symm
    · rcases h with rfl | rfl
      · exact ⟨by norm_num [Cap.arch], Cap.mem_square.2 (by norm_num)⟩
      · exact ⟨by norm_num [Cap.arch], Cap.mem_square.2 (by norm_num)⟩
    · have h1 : 0 = Cap.arch x := h.1
      have h2 : (x - 1 / 4) * (x - 3 / 4) = 0 := by
        unfold Cap.arch at h1
        linarith
      exact (mul_eq_zero.1 h2).imp sub_eq_zero.1 sub_eq_zero.1
  · ext x
    rw [mem_eventSet_bottom]
    simp only [reduceCtorEq, and_true, and_false, false_or]
    exact ⟨fun h => mem_wall_iff.2 ⟨h, by norm_num⟩, fun h => (mem_wall_iff.1 h).1⟩
  · ext x
    rw [mem_eventSet_bottom]
    simp only [reduceCtorEq, and_true, and_false, false_or, or_false]
    have h : (![x, 0] : Fin 2 → ℝ) ∈ arc ↔ x = 3 / 8 := by
      norm_num [arc]
    exact h.symm.trans (Set.ext_iff.1 twistGraphic_locus ![x, 0]).symm
  · rw [wordAt_bottom hx]
    have hr := side_eq h.1
    by_cases hx' : 1 / 4 < x ∧ x < 3 / 4
    · have hr' := hr.trans (decide_eq_true ((zero_lt_arch_iff x).2 hx'))
      rw [if_pos hx']
      refine (chamberWord_eq hr' _).trans (if_congr ?_ rfl rfl)
      exact (Bool.eq_iff_iff.1 (first_mk hr' ⟨_, h⟩)).trans decide_eq_true_iff
    · rw [if_neg hx']
      exact chamberWord_eq_nil (hr.trans (decide_eq_false (mt (zero_lt_arch_iff x).1 hx'))) _
  · rintro (j : Fin 4) l r ev h
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 4 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    have hE : IsEmpty (TwistDisc.Sheets (region false)) := isEmpty_sheets (side_region false)
    have hfoot (b : Bool) : Cap.foot b ∈ Icc (0 : Fin 2 → ℝ) 1 ∩ Cap.graphic.smoothFold b := by
      have h := ((Cap.arm_inter_frontier b).symm.subset rfl).1
      exact ⟨h.2, (Cap.graphic_smoothFold b).symm ▸ h⟩
    fin_cases j
    · cases h
      obtain ⟨C, hC⟩ := exists_isSideAt_bottom (x := 1 / 4) (by norm_num) (-1) false (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < s := hs
        simp; intro; linarith)
      obtain ⟨C', hC'⟩ := exists_isSideAt_bottom (x := 1 / 4) (by norm_num) 1 true (by
        filter_upwards [self_mem_nhdsWithin, hlt] with s hs hs'
        have : 0 < s := hs
        simp; constructor <;> linarith)
      exact ⟨(), false, hfoot false, region false, region true, hE.elim,
        isInclAt (side_region _) (side_region _) _ _, C, C', hC, hC', hE.elim⟩
    · cases h
      have h : (![3 / 8, 0] : Fin 2 → ℝ) ∈ Disc.diagram.regionSet () (region true) :=
        mem_regionSet_bottom (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ha : (![3 / 8, 0] : Fin 2 → ℝ) ∈ arc := by norm_num [arc]
      have hw : (![3 / 8, 0] : Fin 2 → ℝ) ∉ wall := fun h => by
        have := (mem_wall_iff.1 h).1
        norm_num at this
      refine ⟨(), (), region true, ⟨h, ha⟩, hw, rfl, ?_⟩
      exact if_pos ((first_mk (side_region _) ⟨_, h, hw⟩).trans (decide_eq_true (by norm_num))).symm
    · cases h
      have hb (σ : ℤˣ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 4 < 1 / 2 + ((σ : ℤ) : ℝ) * s ∧
          1 / 2 + ((σ : ℤ) : ℝ) * s < 3 / 4 ↔ true = true) := by
        filter_upwards [self_mem_nhdsWithin, hlt] with s hs hs'
        have : 0 < s := hs
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp <;> constructor <;> linarith
      obtain ⟨C, hC⟩ := exists_isSideAt_bottom (x := 1 / 2) (by norm_num) (-1) true (hb _)
      obtain ⟨C', hC'⟩ := exists_isSideAt_bottom (x := 1 / 2) (by norm_num) 1 true (hb _)
      refine ⟨(), region true, C, C', hC, hC', fun t m hm => ?_⟩
      obtain ⟨hr, h1, h2⟩ := first_of_isSideAt_wall rfl (by norm_num) hC hC'
      have hm' : (m : ℕ) = if name t = first C then 0 else 1 := hm
      show _ = if name t = first C' then 0 else 1
      rw [h1] at hm'
      rw [h2]
      clear hm
      revert m
      cases name t <;> decide
    · cases h
      obtain ⟨C, hC⟩ := exists_isSideAt_bottom (x := 3 / 4) (by norm_num) 1 false (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < s := hs
        simp; intro; linarith)
      obtain ⟨C', hC'⟩ := exists_isSideAt_bottom (x := 3 / 4) (by norm_num) (-1) true (by
        filter_upwards [self_mem_nhdsWithin, hlt] with s hs hs'
        have : 0 < s := hs
        simp; constructor <;> linarith)
      exact ⟨(), true, hfoot true, region false, region true, hE.elim,
        isInclAt (side_region _) (side_region _) _ _, C, C', hC, hC', hE.elim⟩

/-- **The disc**, as a framed 2-bordism from the empty 1-bordism to a circle. -/
def diagram : RelativeFramedPlanarDiagram [] [] where
  toFramedPlanarData := data
  source := .ofPath .nil
  target := bottom
  isSliceOf_source := isSliceOf_top
  isSliceOf_target := isSliceOf_bottom

/-- The linear diagram of a left elbow in the middle of the interval. -/
def leftElbow : FramedLinearDiagram [] [1, -1] where
  path := .cons .nil (LinearEvent.leftElbow [] [])
  pos := fun _ => 1 / 2
  strictMono := Subsingleton.strictMono (α := Fin 1) _
  mem_Ioo := fun _ => by norm_num

/-- To the left of a left elbow there are no sheets, and to its right a positive and a negative
one. -/
theorem wordAt_leftElbow : leftElbow.wordAt (1 / 4) = [] ∧ leftElbow.wordAt (3 / 4) = [1, -1] := by
  have h (x : ℝ) : leftElbow.wordAt x =
      [[], [1, -1]].getD {_j : Fin 1 | (1 / 2 : ℝ) < x}.toFinset.card [1, -1] := rfl
  have h0 : {_j : Fin 1 | (1 / 2 : ℝ) < 1 / 4}.toFinset = ∅ := by
    ext j
    norm_num
  have h1 : {_j : Fin 1 | (1 / 2 : ℝ) < 3 / 4}.toFinset = Finset.univ := by
    ext j
    norm_num
  rw [h, h, h0, h1]
  exact ⟨rfl, rfl⟩

/-- At a fold the sheets before the two folded ones keep their numbers and the later ones move up by
two. -/
theorem isFoldShift_three : IsFoldShift (Equiv.refl (Fin 3)) (Equiv.refl (Fin 5)) ![0, 1, 4] 2 := by
  intro s
  fin_cases s <;> rfl

/-- The twist arc and the special edge of the disc belong to a framing of the disc. -/
theorem exists_data_disc : ∃ D : FramedPlanarData, D.toOrientedPlanarDiagram = Disc.diagram ∧
    D.twist.locus = {y | y 0 = 3 / 8 + y 1 / 4 ∧ y 1 ∈ Ico (0 : ℝ) (1 / 2)} ∧
    ∀ p, D.stem p = {y | y 0 = 1 / 2 ∧ y 1 ∈ Icc (1 / 4 : ℝ) (1 / 2)} :=
  ⟨data, rfl, twistGraphic_locus, fun _ => rfl⟩

/-- The disc: a relative framed planar diagram with one Morse point from the empty linear diagram to
the circle with one twist. -/
theorem exists_disc : ∃ D : RelativeFramedPlanarDiagram [] [],
    D.source.path = .nil ∧ D.target.path = circlePath ∧ D.graphic.morse.card = 1 :=
  ⟨diagram, rfl, rfl, Finset.card_singleton _⟩

/-- A framed 2-bordism from the empty 1-bordism to one with an elbow has a Morse point. -/
theorem nonempty_morse (D : RelativeFramedPlanarDiagram [] []) (hs : D.source.path = .nil) {x : ℝ}
    (hx : x ∈ D.target.eventSet .critical) : D.graphic.morse.Nonempty := by
  by_contra hm
  have hl : D.source.path.length = 0 := by
    rw [hs]
    rfl
  have hE (κ : LinearEventKind) : D.source.eventSet κ = ∅ :=
    subset_empty_iff.1 fun _ ⟨j, _⟩ => (Nat.not_lt_zero _ (j.2.trans_eq hl)).elim
  have hX {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (![t, 1] : Fin 2 → ℝ) ∈ Icc (0 : Fin 2 → ℝ) 1 :=
    Cap.mem_square.2 ⟨ht, zero_le_one, le_rfl⟩
  have htop (t : ℝ) : (![t, 1] : Fin 2 → ℝ) ∉ D.graphic.locus := fun h =>
    ((hE _).subset (D.isSliceOf_source.1.symm.subset h)).elim
  have hy1 {y : Fin 2 → ℝ} (h : y 1 = 1) : y = ![y 0, 1] := by
    ext i
    fin_cases i
    exacts [rfl, h]
  have h0 := NoMorse.locus_eq_empty D.isTwistAdapted.1 (Finset.not_nonempty_iff_eq_empty.1 hm)
    (fun y hy h => htop _ (hy1 h ▸ hy)) fun k y hy h => ?_
  · exact (h0.subset (D.isSliceOf_target.1.subset hx)).elim
  · rw [← not_nonempty_iff]
    intro hne
    have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨l, hl⟩ := mem_iUnion.1 (D.sheetData.iUnion_eq.superset (hX hI))
    have hw : (![1 / 2, 1] : Fin 2 → ℝ) ∉ D.chambering.wall D.stem := fun h =>
      ((hE _).subset (D.isSliceOf_source.2.1.symm.subset h)).elim
    have hx : (1 / 2 : ℝ) ∉ range D.source.pos := fun ⟨j, _⟩ =>
      Nat.not_lt_zero _ (j.2.trans_eq ‹D.source.path.length = 0›)
    have h1 := D.isSliceOf_source.2.2.2.1 (1 / 2) (by norm_num) hx l
      (.mk ⟨_, hl, htop _⟩) ⟨⟨_, rfl⟩, hw⟩
    have h2 : D.source.wordAt (1 / 2) = [] := by
      have : D.source.path.toList = [] := by
        rw [hs]
        rfl
      rw [FramedLinearDiagram.wordAt, this]
      cases {j | D.source.pos j < 1 / 2}.toFinset.card <;> rfl
    have h3 : Nat.card (D.RegionSheets l (.mk ⟨_, hl, htop _⟩)) = 0 :=
      List.length_ofFn.symm.trans (congrArg List.length (h1.trans h2))
    have hy' : ∀ z (hz : z ∈ D.cover k \ D.graphic.locus), y = z →
        Nonempty (D.RegionSheets k (.mk ⟨z, hz⟩)) := by
      rintro z hz rfl
      exact hne
    have hyX : y ∈ Icc (0 : Fin 2 → ℝ) 1 := D.sheetData.iUnion_eq.subset (mem_iUnion_of_mem k hy.1)
    obtain ⟨s⟩ := (NoMorse.nonempty_sheets_iff D.toPlanarDiagram (γ := fun t => ![t, 1])
      ordConnected_Icc (by fun_prop) (fun t ht => ⟨hX ht, htop t⟩)
      ⟨hyX.1 0, hyX.2 0⟩ hI
      (hy1 h ▸ hy) ⟨hl, htop _⟩).1 (hy' _ _ (hy1 h))
    exact Nat.not_lt_zero _ ((D.order l _ (.mk ⟨_, ⟨_, rfl⟩, hw⟩) s).2.trans_eq h3)

/-- The twist graphic misses the left side of the square. -/
theorem apply_zero_ne_zero (D : FramedPlanarData) (y : Fin 2 → ℝ) (hy : y ∈ D.twist.locus) :
    y 0 ≠ 0 :=
  fun h => disjoint_left.1 D.isTwistAdapted.2.1 hy (Or.inl h)

/-- The source of a relative framed planar diagram has its critical points where the graphic meets
the top of the square. -/
theorem mem_eventSet_source_iff (D : RelativeFramedPlanarDiagram [] []) (x : ℝ) :
    x ∈ D.source.eventSet .critical ↔ ![x, 1] ∈ D.graphic.locus :=
  Set.ext_iff.1 D.isSliceOf_source.1 x

/-- The signs of the ordered sheets over a point do not depend on the chart. -/
theorem chamberWord_eq_of_mem (D : FramedPlanarData) (i j : D.ι) (y : Fin 2 → ℝ)
    (h : y ∈ (D.cover i ∩ D.cover j) \ D.graphic.locus) (hy : y ∉ D.chambering.wall D.stem) :
    D.chamberWord i (.mk ⟨y, h.1.1, h.2⟩) (.mk ⟨y, ⟨_, rfl⟩, hy⟩) =
      D.chamberWord j (.mk ⟨y, h.1.2, h.2⟩) (.mk ⟨y, ⟨_, rfl⟩, hy⟩) := by
  refine (List.ofFn_congr (Nat.card_congr (D.sheetData.glue i j (.mk ⟨y, h⟩))) _).trans ?_
  refine congrArg List.ofFn (funext fun k => ?_)
  refine (D.sign_glue i j (.mk ⟨y, h⟩) _).symm.trans
    (congrArg (D.sign j _) ((Equiv.eq_symm_apply _).2 (Fin.ext ?_)))
  exact (D.order_glue i j y h hy _).trans (congrArg Fin.val (Equiv.apply_symm_apply _ _))

/-- The order of the sheets over the square in which nothing is drawn: that of the letters. -/
def letterEquiv (w : List ℤˣ) (i : Unit)
    (r : ConnectedComponents ↥(Icc (0 : Fin 2 → ℝ) 1 \ SwapCharts.graphic.locus)) :
    (Constant.diagram w).RegionSheets i r ≃ Fin (Nat.card ((Constant.diagram w).RegionSheets i r)) :=
  (Constant.sheetEquiv w i _).trans <| finCongr
    ((Nat.card_congr (Constant.sheetEquiv w i _)).trans (Nat.card_fin _)).symm

/-- The framed planar data of a word of signs: nothing is drawn in the square. -/
def constantData (w : List ℤˣ) : FramedPlanarData where
  toOrientedPlanarDiagram := Constant.diagram w
  twist := NoTwist.emptyTwist rfl
  stem := fun _ => ∅
  isTwistAdapted := NoTwist.isTwistAdapted (Constant.isBoundaryAdapted w) rfl
  order := fun i r _ => letterEquiv w i r
  order_glue := fun _ _ _ _ _ _ => rfl
  order_fold := fun _ c => Empty.elim c
  order_special := fun p => (Finset.notMem_empty p.1 p.2).elim
  inverted := Empty.elim
  twistSheet := fun a => Empty.elim a
  twistSheet_glue := fun a => Empty.elim a
  twistSheet_fold := fun a => Empty.elim a
  twistSheet_arc := fun a => Empty.elim a
  twistSheet_turn := fun a => Empty.elim a
  twistSheet_crossing := fun a => Empty.elim a
  twistSheet_morse := fun p => (Finset.notMem_empty p.1 p.2).elim
  morse_position := fun p => (Finset.notMem_empty p.1 p.2).elim

/-- Every horizontal line shows the linear diagram without events. -/
theorem isSliceOf_constantData (w : SheetWord) (t : ℝ) :
    (FramedLinearDiagram.ofPath (.nil : Quiver.Path w w)).IsSliceOf (constantData w) t := by
  have h (κ : LinearEventKind) (A : Set (Fin 2 → ℝ)) (hA : A = ∅) :
      (FramedLinearDiagram.ofPath (.nil : Quiver.Path w w)).eventSet κ = {x | ![x, t] ∈ A} := by
    ext x
    exact iff_of_false (fun ⟨j, _⟩ => j.elim0) fun h => (hA.subset h).elim
  refine ⟨h _ _ SwapCharts.graphic_locus, h _ _ NoTwist.wall_empty,
    h _ _ (NoTwist.emptyTwist_locus (Ψ := SwapCharts.graphic) rfl), fun x _ _ i r h => ?_,
    fun j => j.elim0⟩
  have hw (n : ℕ) : [w].getD n w = w := by cases n <;> rfl
  refine Eq.trans ?_ (hw _).symm
  refine (List.ofFn_congr ((Nat.card_congr (Constant.sheetEquiv w i _)).trans
    (Nat.card_fin _)) _).trans ?_
  exact (congrArg List.ofFn (funext fun _ => rfl)).trans (List.ofFn_get w)

/-- The diagram without events, as a framed 2-bordism from itself to itself. -/
theorem exists_constant (w : SheetWord) : ∃ D : RelativeFramedPlanarDiagram w w,
    D.source.path = .nil ∧ D.target.path = .nil ∧ D.graphic.locus = ∅ :=
  ⟨{ toFramedPlanarData := constantData w
     source := .ofPath .nil
     target := .ofPath .nil
     isSliceOf_source := isSliceOf_constantData w 1
     isSliceOf_target := isSliceOf_constantData w 0 }, rfl, rfl, SwapCharts.graphic_locus⟩

end GenericMap.RelativeFramedPlanarDiagramSanity

end
