/-
The levels of the handle in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.GridPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.HandleMiddle

/-!
# The levels of the handle

The handle is cut at the heights `7`, `21/2`, `18`, `22` and `27` (in fortieths). At each of these
the crossings are found, and between them each ribbon turns once at most.

## Main results

* `DefectTQFT.FRS.exists_section_seven`, `exists_section_ten`, `exists_section_eighteen`,
  `exists_section_twentyTwo`, `exists_section_twentySeven`: the sections.
* `DefectTQFT.FRS.isCrossingList_top`: the two crossings of the top.
* `DefectTQFT.FRS.handle_critical`: the horizontal points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N U U' : C} (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N)

/-- The handle is drawn on the grid. -/
theorem handleDrawing_isGridDrawing :
    (handleDrawing f' h f).IsGridDrawing handleAcross handleHeight handleBox where
  isFlat := handleDrawing_isFlat f' h f
  strand_eq _ _ := rfl
  contDiff_height := contDiff_handleHeight
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos := by
    show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [handleBox]

/-- Where the ribbons of the handle are horizontal. -/
theorem handle_critical {r : Fin 6} {s : ℝ} (h : deriv (handleHeight r) s = 0) :
    (r = 1 ∧ s = 20 / 29 ∧ handleHeight r s = 151 / 29) ∨
      (r = 2 ∧ s = 4 / 13 ∧ handleHeight r s = 162 / 13) ∨
      (r = 4 ∧ s = 11 / 16 ∧ handleHeight r s = 199 / 8) := by
  fin_cases r <;> simp only [handleHeight, deriv_quadHeight] at h ⊢
  · norm_num at h
  · obtain rfl : s = 20 / 29 := by linarith
    exact Or.inl ⟨rfl, rfl, by norm_num [quadHeight]⟩
  · obtain rfl : s = 4 / 13 := by linarith
    exact Or.inr (Or.inl ⟨rfl, rfl, by norm_num [quadHeight]⟩)
  · norm_num at h
  · obtain rfl : s = 11 / 16 := by linarith
    exact Or.inr (Or.inr ⟨rfl, rfl, by norm_num [quadHeight]⟩)
  · norm_num at h

/-- The heights that the ribbons of the handle reach. -/
theorem handle_height_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleHeight 0 s ≤ 8 ∧ handleHeight 1 s ≤ 19 ∧ handleHeight 2 s ≤ 25 / 2 ∧
      21 ≤ handleHeight 3 s ∧ handleHeight 3 s ≤ 28 ∧ 99 / 4 ≤ handleHeight 4 s ∧
      30 ≤ handleHeight 5 s :=
  ⟨by simp [handleHeight, quadHeight]; linarith [hs.2], (handle_lower_bounds hs).1.2,
    (handle_bottom_bounds hs).1.2, (handle_upper_bounds hs).1.1, (handle_upper_bounds hs).1.2,
    (handle_top_bounds hs).1.1, by simp [handleHeight, quadHeight]; linarith [hs.1]⟩

/-- The section at the height `7`. -/
theorem exists_section_seven :
    (handleDrawing f' h f).toSurface.IsCut (7 / 40) ∧
      ∃ Z, (handleDrawing f' h f).IsLevelSection (7 / 40) Z
        [(2 : Fin 6), (0 : Fin 6), (1 : Fin 6), (1 : Fin 6)]
        [(M, false), (N, true), (U', true), (U', false)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 19) (b := -40) (c := 29) (v := 7)
    (l := 21 / 50) (r := 23 / 50) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨b, hb, eb⟩ := exists_quadHeight_eq (a := 19) (b := -40) (c := 29) (v := 7)
    (l := 23 / 25) (r := 24 / 25) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  obtain ⟨m, hm, em⟩ := exists_quadHeight_eq (a := 10) (b := 16) (c := -26) (v := 7)
    (l := 37 / 50) (r := 4 / 5) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha hb hm
  refine (handleDrawing_isGridDrawing f' h f).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((2 : Fin 6), m, 10, false), ((0 : Fin 6), 7 / 8, 30, true), ((1 : Fin 6), b, 32, true),
      ((1 : Fin 6), a, 36, false)] ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [handleBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, em, ?_, (eventually_gt_nhds
        (show (33 / 65 : ℝ) < m by linarith)).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_ge (by norm_num) (by linarith)]
        norm_num
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [handleHeight, quadHeight],
        by norm_num [handleHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
    · refine ⟨⟨by linarith, by linarith⟩, eb, ?_, (eventually_gt_nhds
        (show (229 / 290 : ℝ) < b by linarith)).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_ge (by norm_num) (by linarith),
          smoothStep_of_ge (by norm_num) (by linarith)]
        norm_num
    · refine ⟨⟨by linarith, by linarith⟩, ea, ?_, ((eventually_gt_nhds
        (show (1 / 16 : ℝ) < a by linarith)).and (eventually_lt_nhds
        (show a < (171 / 290 : ℝ) by linarith))).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_ge (by norm_num) (by linarith),
          smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) (by linarith)]
        norm_num
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨-, -, -, h3, -, h4, h5⟩ := handle_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · simp only [handleHeight, quadHeight] at e
      obtain rfl : s = 7 / 8 := by linarith
      simp
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ b by linarith) ea eb e with
      rfl | rfl <;>
        simp
    · obtain ⟨m', hm', em'⟩ := exists_quadHeight_eq (a := 10) (b := 16) (c := -26) (v := 7)
        (l := -1 / 5) (r := 0) (by norm_num) (Or.inl (by norm_num [quadHeight]))
      simp only [mem_Ioo] at hm'
      rcases eq_or_eq_of_quadHeight (by norm_num) (show m' ≠ m by linarith) em' em e with rfl | rfl
      · linarith [hs.1]
      · simp
    all_goals linarith

/-- The section at the height `21/2`. -/
theorem exists_section_ten :
    (handleDrawing f' h f).toSurface.IsCut ((21 / 2) / 40) ∧
      ∃ Z, (handleDrawing f' h f).IsLevelSection ((21 / 2) / 40) Z
        [(2 : Fin 6), (2 : Fin 6), (1 : Fin 6)] [(M, false), (M, true), (U', false)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 19) (b := -40) (c := 29) (v := 21 / 2)
    (l := 6 / 25) (r := 29 / 100) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨a', ha', ea'⟩ := exists_quadHeight_eq (a := 19) (b := -40) (c := 29) (v := 21 / 2)
    (l := 1) (r := 2) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  obtain ⟨m, hm, em⟩ := exists_quadHeight_eq (a := 10) (b := 16) (c := -26) (v := 21 / 2)
    (l := 0) (r := 3 / 50) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  obtain ⟨n, hn, en⟩ := exists_quadHeight_eq (a := 10) (b := 16) (c := -26) (v := 21 / 2)
    (l := 11 / 20) (r := 31 / 50) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha ha' hm hn
  refine (handleDrawing_isGridDrawing f' h f).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((2 : Fin 6), n, 10, false), ((2 : Fin 6), m, 30, true), ((1 : Fin 6), a, 36, false)] ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [handleBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, en, ?_, (eventually_gt_nhds
        (show (33 / 65 : ℝ) < n by linarith)).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_ge (by norm_num) (by linarith)]
        norm_num
    · refine ⟨⟨by linarith, by linarith⟩, em, ?_, (eventually_lt_nhds
        (show m < (7 / 65 : ℝ) by linarith)).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_le (by norm_num) (by linarith)]
        norm_num
    · refine ⟨⟨by linarith, by linarith⟩, ea, ?_, ((eventually_gt_nhds
        (show (1 / 16 : ℝ) < a by linarith)).and (eventually_lt_nhds
        (show a < (171 / 290 : ℝ) by linarith))).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_ge (by norm_num) (by linarith),
          smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) (by linarith)]
        norm_num
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨h0, -, -, h3, -, h4, h5⟩ := handle_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · linarith
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ a' by linarith) ea ea' e with
        rfl | rfl
      · simp
      · linarith [hs.2]
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show m ≠ n by linarith) em en e with
      rfl | rfl <;>
        simp
    all_goals linarith

/-- The section at the height `18`. -/
theorem exists_section_eighteen :
    (handleDrawing f' h f).toSurface.IsCut (18 / 40) ∧
      ∃ Z, (handleDrawing f' h f).IsLevelSection (18 / 40) Z [(1 : Fin 6)] [(U', false)] ∧
        Z.pointList = [((1 / 2, 1 / 2), (1, 0), U', false)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 19) (b := -40) (c := 29) (v := 18)
    (l := 1 / 50) (r := 3 / 100) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨a', ha', ea'⟩ := exists_quadHeight_eq (a := 19) (b := -40) (c := 29) (v := 18)
    (l := 1) (r := 2) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha ha'
  have hu : ∀ s < (1 / 30 : ℝ), handleAcross 1 s = 20 := fun s hs => by
    simp only [handleAcross]
    rw [smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) (by linarith)]
    norm_num
  have hcomp : ∀ r : Fin 6, ∀ s ∈ Icc (0 : ℝ) 1, handleHeight r s = 18 → r = 1 ∧ s = a := by
    intro r s hs e
    obtain ⟨h0, -, h2, h3, -, h4, h5⟩ := handle_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · linarith
    · refine ⟨rfl, ?_⟩
      rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ a' by linarith) ea ea' e with
        rfl | rfl
      · rfl
      · linarith [hs.2]
    all_goals linarith
  obtain ⟨hcut, Z, hZ⟩ := (handleDrawing_isGridDrawing f' h f).exists_section (a := 18)
    ⟨by norm_num, by norm_num⟩ (by
      show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [handleBox])
    [((1 : Fin 6), a, 20, false)] (by
      simp only [List.mem_singleton, forall_eq]
      refine ⟨⟨by linarith, by linarith⟩, ea, ?_,
        (eventually_lt_nhds (show a < (1 / 30 : ℝ) by linarith)).mono hu⟩
      simp [handleHeight, deriv_quadHeight]
      linarith)
    (by simp)
    (show ∀ r : Fin 6, _ from fun r s hs e => by simp [hcomp r s hs e])
  refine ⟨hcut, Z, hZ, ?_⟩
  obtain ⟨xs, hxs, hlist, hlab, hword⟩ := hZ.2.2
  obtain ⟨p, rfl, hp⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨hs, ht, -, -⟩ := hxs.mem p List.mem_cons_self
  obtain ⟨hr, hpa⟩ := hcomp p.1 p.2 hs (by
    change handleHeight p.1 p.2 / 40 = 18 / 40 at ht
    linarith)
  have hx : ((handleDrawing f' h f).strand p.1 p.2).2.1 = 1 / 2 := by
    show handleAcross p.1 p.2 / 40 = _
    rw [hr, hpa, hu a (by linarith)]
    norm_num
  rw [Boundary.colWord, hlist] at hword
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hword
  rw [hlist, List.map_cons, List.map_nil, hx]
  exact congrArg (fun z => [(_, _, z)]) hword

/-- The section at the height `22`. -/
theorem exists_section_twentyTwo :
    (handleDrawing f' h f).toSurface.IsCut (22 / 40) ∧
      ∃ Z, (handleDrawing f' h f).IsLevelSection (22 / 40) Z [(3 : Fin 6)] [(U, true)] ∧
        Z.pointList = [((1 / 2, 1 / 2), (1, 0), U, true)] := by
  have hu : ∀ s < (1 / 6 : ℝ), handleAcross 3 s = 20 := fun s hs => by
    simp only [handleAcross]
    rw [smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  have hcomp : ∀ r : Fin 6, ∀ s ∈ Icc (0 : ℝ) 1, handleHeight r s = 22 → r = 3 ∧ s = 1 / 7 := by
    intro r s hs e
    obtain ⟨h0, h1, h2, -, -, h4, h5⟩ := handle_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    iterate 3 linarith
    · simp only [handleHeight, quadHeight] at e
      exact ⟨rfl, by linarith⟩
    all_goals linarith
  obtain ⟨hcut, Z, hZ⟩ := (handleDrawing_isGridDrawing f' h f).exists_section (a := 22)
    ⟨by norm_num, by norm_num⟩ (by
      show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [handleBox])
    [((3 : Fin 6), 1 / 7, 20, true)] (by
      simp only [List.mem_singleton, forall_eq]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [handleHeight, quadHeight], ?_,
        (eventually_lt_nhds (show (1 / 7 : ℝ) < 1 / 6 by norm_num)).mono hu⟩
      norm_num [handleHeight, deriv_quadHeight])
    (by simp)
    (show ∀ r : Fin 6, _ from fun r s hs e => by simp [hcomp r s hs e])
  refine ⟨hcut, Z, hZ, ?_⟩
  obtain ⟨xs, hxs, hlist, hlab, hword⟩ := hZ.2.2
  obtain ⟨p, rfl, hp⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨hs, ht, -, -⟩ := hxs.mem p List.mem_cons_self
  obtain ⟨hr, hpa⟩ := hcomp p.1 p.2 hs (by
    change handleHeight p.1 p.2 / 40 = 22 / 40 at ht
    linarith)
  have hx : ((handleDrawing f' h f).strand p.1 p.2).2.1 = 1 / 2 := by
    show handleAcross p.1 p.2 / 40 = _
    rw [hr, hpa, hu _ (by norm_num)]
    norm_num
  rw [Boundary.colWord, hlist] at hword
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hword
  rw [hlist, List.map_cons, List.map_nil, hx]
  exact congrArg (fun z => [(_, _, z)]) hword

/-- The section at the height `27`. -/
theorem exists_section_twentySeven :
    (handleDrawing f' h f).toSurface.IsCut (27 / 40) ∧
      ∃ Z, (handleDrawing f' h f).IsLevelSection (27 / 40) Z
        [(4 : Fin 6), (4 : Fin 6), (3 : Fin 6)] [(M, false), (M, true), (U, true)] := by
  obtain ⟨m, hm, em⟩ := exists_quadHeight_eq (a := 40) (b := -44) (c := 32) (v := 27)
    (l := 2 / 5) (r := 9 / 20) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨n, hn, en⟩ := exists_quadHeight_eq (a := 40) (b := -44) (c := 32) (v := 27)
    (l := 23 / 25) (r := 97 / 100) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at hm hn
  refine (handleDrawing_isGridDrawing f' h f).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((4 : Fin 6), m, 10, false), ((4 : Fin 6), n, 30, true), ((3 : Fin 6), 6 / 7, 32, true)]
    ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [handleBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, em, ?_, (eventually_lt_nhds
        (show m < (1 / 2 : ℝ) by linarith)).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_le (by norm_num) (by linarith)]
        norm_num
    · refine ⟨⟨by linarith, by linarith⟩, en, ?_, (eventually_gt_nhds
        (show (7 / 8 : ℝ) < n by linarith)).mono fun s hs => ?_⟩
      · simp [handleHeight, deriv_quadHeight]
        linarith
      · simp only [handleAcross]
        rw [smoothStep_of_ge (by norm_num) (by linarith)]
        norm_num
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [handleHeight, quadHeight],
        by norm_num [handleHeight, deriv_quadHeight], (eventually_gt_nhds
          (show (2 / 5 : ℝ) < 6 / 7 by norm_num)).mono fun s hs => ?_⟩
      simp only [handleAcross]
      rw [smoothStep_of_ge (by norm_num) (by linarith)]
      norm_num
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨h0, h1, h2, -, -, -, h5⟩ := handle_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    iterate 3 linarith
    · simp only [handleHeight, quadHeight] at e
      obtain rfl : s = 6 / 7 := by linarith
      simp
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show m ≠ n by linarith) em en e with
      rfl | rfl <;>
        simp
    all_goals linarith

/-- The two crossings of the top of the handle. -/
theorem isCrossingList_top :
    (handleDrawing f' h f).IsCrossingList 1 [((4 : Fin 6), 0), ((5 : Fin 6), 1)] ∧
      (stripEnds M N).pointList = [((4 : Fin 6), (0 : ℝ)), ((5 : Fin 6), 1)].map fun p =>
        (((1 / 2 : ℝ), ((handleDrawing f' h f).strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)),
          (handleDrawing f' h f).crossEnd p) := by
  have hd : ∀ (r : Fin 6) s,
      (deriv ((handleDrawing f' h f).strand r) s).2.2 = deriv (handleHeight r) s / 40 :=
    (handleDrawing_isGridDrawing f' h f).deriv_height
  have h4 : ∀ s ≤ (1 / 2 : ℝ), handleAcross 4 s = 10 := fun s hs => by
    simp only [handleAcross]
    rw [smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_, eventually_nhdsWithin_of_eventually_nhds
        ((eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun s hs => ?_)⟩
      · show handleHeight 4 0 / 40 = 1
        norm_num [handleHeight, quadHeight]
      · rw [hd]
        norm_num [handleHeight, deriv_quadHeight]
      · show handleAcross 4 s / 40 = handleAcross 4 0 / 40
        rw [h4 s hs, h4 0 (by norm_num)]
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_, ?_, Filter.Eventually.of_forall fun _ => rfl⟩
      · show handleHeight 5 1 / 40 = 1
        norm_num [handleHeight, quadHeight]
      · rw [hd]
        norm_num [handleHeight, deriv_quadHeight]
  · show ∀ r : Fin 6, _
    intro r s hs e
    change handleHeight r s / 40 = 1 at e
    obtain ⟨h0, h1, h2, -, h3, -, -⟩ := handle_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    iterate 4 linarith
    · obtain rfl : s = 0 := (handle_top_bounds hs).2.2.2 (by linarith)
      simp
    · simp only [handleHeight, quadHeight] at e
      obtain rfl : s = 1 := by linarith
      simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq]
    refine ⟨?_, by simp⟩
    show handleAcross 4 0 / 40 < handleAcross 5 1 / 40
    rw [h4 0 (by norm_num)]
    norm_num [handleAcross]
  · refine fun c q hq => ?_
    have := (handleDrawing_isGridDrawing f' h f).avoid (a := 40)
      (by show ∀ c : Fin 3, _; intro c; fin_cases c <;> norm_num [handleBox]) c q hq
    simpa using this
  · refine (pointList_placeBoundary strictMono_stripPlaces.injective stripPlaces_mem ![M, N]
      ![false, true] strictMono_stripPlaces).trans ?_
    simp only [List.ofFn_succ, List.ofFn_zero]
    have e4 : (handleDrawing f' h f).crossEnd ((4 : Fin 6), 0) = (M, false) :=
      Prod.ext rfl (decide_eq_false (by
        rw [hd]; norm_num [handleHeight, deriv_quadHeight]))
    have e5 : (handleDrawing f' h f).crossEnd ((5 : Fin 6), 1) = (N, true) :=
      Prod.ext rfl (decide_eq_true (by
        rw [hd]; norm_num [handleHeight, deriv_quadHeight]))
    refine congrArg₂ List.cons (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl e4.symm))
      (congrArg₂ List.cons (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl e5.symm)) rfl)
    · show stripPlaces 0 = handleAcross 4 0 / 40
      rw [h4 0 (by norm_num)]
      norm_num [stripPlaces]
    · show stripPlaces 1 = handleAcross 5 1 / 40
      norm_num [stripPlaces, handleAcross]

end DefectTQFT.FRS

end
