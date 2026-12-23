/-
The levels of the edge in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Edge
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.GridPieces

/-!
# The levels of the edge

The edge is cut at the heights `21/2`, `14`, `19` and `25` (in fortieths). At each of these the
crossings are found, and between them each ribbon turns once at most.

## Main results

* `DefectTQFT.FRS.edgeDrawing_isGridDrawing`: the edge is drawn on the grid.
* `DefectTQFT.FRS.edge_critical`: the horizontal points.
* `DefectTQFT.FRS.exists_edgeSection_ten`, `exists_edgeSection_fourteen`,
  `exists_edgeSection_nineteen`, `exists_edgeSection_twentyFive`: the sections.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A M N : C} (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N) (p : A ⊗ A ⟶ 𝟙_ C)

/-- The edge is drawn on the grid. -/
theorem edgeDrawing_isGridDrawing :
    (edgeDrawing vM vN p).IsGridDrawing edgeAcross edgeHeight edgeBox where
  isFlat := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  strand_eq _ _ := rfl
  contDiff_height := contDiff_edgeHeight
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos := by
    show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [edgeBox]

/-- Where the ribbons of the edge are horizontal. -/
theorem edge_critical {r : Fin 6} {s : ℝ} (h : deriv (edgeHeight r) s = 0) :
    (r = 3 ∧ s = 5 / 7 ∧ edgeHeight r s = 80 / 7) ∨
      (r = 5 ∧ s = 2 / 7 ∧ edgeHeight r s = 150 / 7) := by
  fin_cases r <;> simp only [edgeHeight, deriv_quadHeight] at h ⊢
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · obtain rfl : s = 5 / 7 := by linarith
    exact Or.inl ⟨rfl, rfl, by norm_num [quadHeight]⟩
  · norm_num at h
  · obtain rfl : s = 2 / 7 := by linarith
    exact Or.inr ⟨rfl, rfl, by norm_num [quadHeight]⟩

/-- The heights that the ribbons of the edge reach. -/
theorem edge_height_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeHeight 0 s ≤ 8 ∧ 11 ≤ edgeHeight 3 s ∧ 18 ≤ edgeHeight 4 s ∧ edgeHeight 5 s ≤ 43 / 2 :=
  ⟨by simp [edgeHeight, quadHeight]; linarith [hs.2], (edge_top_bounds hs).1.1,
    (edge_left_bounds hs).1.1, (edge_bottom_bounds hs).1.2⟩

/-- The lines of `N` and of the edge from it are straight near these heights. -/
theorem edge_straight :
    (∀ᶠ s in 𝓝 (1 / 48 : ℝ), edgeAcross 2 s = 28) ∧ (∀ᶠ s in 𝓝 (1 / 6 : ℝ), edgeAcross 2 s = 28) ∧
      (∀ᶠ s in 𝓝 (3 / 8 : ℝ), edgeAcross 2 s = 28) ∧
        ∀ᶠ s in 𝓝 (5 / 8 : ℝ), edgeAcross 2 s = 28 := by
  have key : ∀ t < (3 / 4 : ℝ), ∀ᶠ s in 𝓝 t, edgeAcross 2 s = 28 := fun t ht =>
    (eventually_lt_nhds ht).mono fun s hs => by
      simp only [edgeAcross]
      rw [smoothStep_of_le (by norm_num) hs.le]
      norm_num
  exact ⟨key _ (by norm_num), key _ (by norm_num), key _ (by norm_num), key _ (by norm_num)⟩

/-- The section at the height `21/2`. -/
theorem exists_edgeSection_ten :
    (edgeDrawing vM vN p).toSurface.IsCut ((21 / 2) / 40) ∧
      ∃ Z, (edgeDrawing vM vN p).IsLevelSection ((21 / 2) / 40) Z
        [(5 : Fin 6), (2 : Fin 6), (1 : Fin 6)] [(M, false), (A, true), (N, true)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 18) (b := 24) (c := -42) (v := 21 / 2)
    (l := 39 / 50) (r := 81 / 100) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨a', ha', ea'⟩ := exists_quadHeight_eq (a := 18) (b := 24) (c := -42) (v := 21 / 2)
    (l := -1) (r := 0) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha ha'
  refine (edgeDrawing_isGridDrawing vM vN p).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((5 : Fin 6), a, 20, false), ((2 : Fin 6), 1 / 48, 28, true), ((1 : Fin 6), 1 / 60, 30, true)]
    ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [edgeBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, ea, ?_, ((eventually_gt_nhds
        (show (3 / 7 : ℝ) < a by linarith)).and (eventually_lt_nhds
        (show a < (9 / 10 : ℝ) by linarith))).mono fun s hs => ?_⟩
      · simp [edgeHeight, deriv_quadHeight]
        linarith
      · simp only [edgeAcross]
        rw [smoothStep_of_le (a := 9 / 10) (by norm_num) hs.2.le,
          smoothStep_of_ge (a := 1 / 7) (by norm_num) hs.1.le]
        norm_num
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], edge_straight.1⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨h0, h3, h4, -⟩ := edge_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · linarith
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 1 / 60 := by linarith
      simp
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 1 / 48 := by linarith
      simp
    · linarith
    · linarith
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ a' by linarith) ea ea' e with
        rfl | rfl
      · simp
      · linarith [hs.1]

/-- The section at the height `14`. -/
theorem exists_edgeSection_fourteen :
    (edgeDrawing vM vN p).toSurface.IsCut (14 / 40) ∧
      ∃ Z, (edgeDrawing vM vN p).IsLevelSection (14 / 40) Z
        [(3 : Fin 6), (3 : Fin 6), (5 : Fin 6), (2 : Fin 6), (1 : Fin 6)]
        [(M, false), (M, true), (M, false), (A, true), (N, true)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 18) (b := 24) (c := -42) (v := 14)
    (l := 7 / 10) (r := 71 / 100) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨a', ha', ea'⟩ := exists_quadHeight_eq (a := 18) (b := 24) (c := -42) (v := 14)
    (l := -1) (r := 0) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha ha'
  refine (edgeDrawing_isGridDrawing vM vN p).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((3 : Fin 6), 1 / 2, 10, false), ((3 : Fin 6), 13 / 14, 15, true),
      ((5 : Fin 6), a, 20, false), ((2 : Fin 6), 1 / 6, 28, true),
      ((1 : Fin 6), 2 / 15, 30, true)] ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [edgeBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], (eventually_lt_nhds
          (show (1 / 2 : ℝ) < 5 / 7 - 1 / 7 by norm_num)).mono fun s hs => ?_⟩
      simp only [edgeAcross]
      rw [smoothStep_of_le (by norm_num) hs.le]
      norm_num
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], (eventually_gt_nhds
          (show (5 / 7 + 1 / 7 : ℝ) < 13 / 14 by norm_num)).mono fun s hs => ?_⟩
      simp only [edgeAcross]
      rw [smoothStep_of_ge (by norm_num) hs.le]
      norm_num
    · refine ⟨⟨by linarith, by linarith⟩, ea, ?_, ((eventually_gt_nhds
        (show (3 / 7 : ℝ) < a by linarith)).and (eventually_lt_nhds
        (show a < (9 / 10 : ℝ) by linarith))).mono fun s hs => ?_⟩
      · simp [edgeHeight, deriv_quadHeight]
        linarith
      · simp only [edgeAcross]
        rw [smoothStep_of_le (a := 9 / 10) (by norm_num) hs.2.le,
          smoothStep_of_ge (a := 1 / 7) (by norm_num) hs.1.le]
        norm_num
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], edge_straight.2.1⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨h0, -, h4, -⟩ := edge_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · linarith
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 2 / 15 := by linarith
      simp
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 1 / 6 := by linarith
      simp
    · rcases eq_or_eq_of_quadHeight (a := 40) (b := -80) (c := 56) (v := 14) (by norm_num)
        (show (1 / 2 : ℝ) ≠ 13 / 14 by norm_num) (by norm_num [quadHeight])
        (by norm_num [quadHeight]) e with rfl | rfl <;> simp
    · linarith
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ a' by linarith) ea ea' e with
        rfl | rfl
      · simp
      · linarith [hs.1]

/-- The section at the height `19`. -/
theorem exists_edgeSection_nineteen :
    (edgeDrawing vM vN p).toSurface.IsCut (19 / 40) ∧
      ∃ Z, (edgeDrawing vM vN p).IsLevelSection (19 / 40) Z
        [(3 : Fin 6), (4 : Fin 6), (5 : Fin 6), (5 : Fin 6), (2 : Fin 6), (1 : Fin 6)]
        [(M, false), (A, true), (M, true), (M, false), (A, true), (N, true)] := by
  obtain ⟨m, hm, em⟩ := exists_quadHeight_eq (a := 40) (b := -80) (c := 56) (v := 19)
    (l := 17 / 50) (r := 7 / 20) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨m', hm', em'⟩ := exists_quadHeight_eq (a := 40) (b := -80) (c := 56) (v := 19)
    (l := 1) (r := 2) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 18) (b := 24) (c := -42) (v := 19)
    (l := 0) (r := 1 / 10) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  obtain ⟨b, hb, eb⟩ := exists_quadHeight_eq (a := 18) (b := 24) (c := -42) (v := 19)
    (l := 1 / 2) (r := 3 / 5) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  simp only [mem_Ioo] at hm hm' ha hb
  refine (edgeDrawing_isGridDrawing vM vN p).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((3 : Fin 6), m, 10, false), ((4 : Fin 6), 1 / 16, 13, true), ((5 : Fin 6), a, 15, true),
      ((5 : Fin 6), b, 20, false), ((2 : Fin 6), 3 / 8, 28, true),
      ((1 : Fin 6), 3 / 10, 30, true)] ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [edgeBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, em, ?_, (eventually_lt_nhds
        (show m < (5 / 7 - 1 / 7 : ℝ) by linarith)).mono fun s hs => ?_⟩
      · simp [edgeHeight, deriv_quadHeight]
        linarith
      · simp only [edgeAcross]
        rw [smoothStep_of_le (by norm_num) hs.le]
        norm_num
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], (eventually_lt_nhds
          (show (1 / 16 : ℝ) < 5 / 8 by norm_num)).mono fun s hs => ?_⟩
      simp only [edgeAcross]
      rw [smoothStep_of_le (by norm_num) hs.le]
      norm_num
    · refine ⟨⟨by linarith, by linarith⟩, ea, ?_, (eventually_lt_nhds
        (show a < (1 / 7 : ℝ) by linarith)).mono fun s hs => ?_⟩
      · simp [edgeHeight, deriv_quadHeight]
        linarith
      · simp only [edgeAcross]
        rw [smoothStep_of_le (a := 9 / 10) (by norm_num) (by linarith),
          smoothStep_of_le (a := 1 / 7) (by norm_num) hs.le]
        norm_num
    · refine ⟨⟨by linarith, by linarith⟩, eb, ?_, ((eventually_gt_nhds
        (show (3 / 7 : ℝ) < b by linarith)).and (eventually_lt_nhds
        (show b < (9 / 10 : ℝ) by linarith))).mono fun s hs => ?_⟩
      · simp [edgeHeight, deriv_quadHeight]
        linarith
      · simp only [edgeAcross]
        rw [smoothStep_of_le (a := 9 / 10) (by norm_num) hs.2.le,
          smoothStep_of_ge (a := 1 / 7) (by norm_num) hs.1.le]
        norm_num
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], edge_straight.2.2.1⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨h0, -, -, -⟩ := edge_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · linarith
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 3 / 10 := by linarith
      simp
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 3 / 8 := by linarith
      simp
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show m ≠ m' by linarith) em em' e with
        rfl | rfl
      · simp
      · linarith [hs.2]
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 1 / 16 := by linarith
      simp
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ b by linarith) ea eb e with
        rfl | rfl <;> simp

/-- The section at the height `25`. -/
theorem exists_edgeSection_twentyFive :
    (edgeDrawing vM vN p).toSurface.IsCut (25 / 40) ∧
      ∃ Z, (edgeDrawing vM vN p).IsLevelSection (25 / 40) Z
        [(3 : Fin 6), (4 : Fin 6), (2 : Fin 6), (1 : Fin 6)]
        [(M, false), (A, true), (A, true), (N, true)] := by
  obtain ⟨m, hm, em⟩ := exists_quadHeight_eq (a := 40) (b := -80) (c := 56) (v := 25)
    (l := 1 / 5) (r := 1 / 4) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨m', hm', em'⟩ := exists_quadHeight_eq (a := 40) (b := -80) (c := 56) (v := 25)
    (l := 1) (r := 2) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at hm hm'
  refine (edgeDrawing_isGridDrawing vM vN p).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((3 : Fin 6), m, 10, false), ((4 : Fin 6), 7 / 16, 13, true),
      ((2 : Fin 6), 5 / 8, 28, true), ((1 : Fin 6), 1 / 2, 30, true)] ?_ ?_ ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [edgeBox]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, em, ?_, (eventually_lt_nhds
        (show m < (5 / 7 - 1 / 7 : ℝ) by linarith)).mono fun s hs => ?_⟩
      · simp [edgeHeight, deriv_quadHeight]
        linarith
      · simp only [edgeAcross]
        rw [smoothStep_of_le (by norm_num) hs.le]
        norm_num
    · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], (eventually_lt_nhds
          (show (7 / 16 : ℝ) < 5 / 8 by norm_num)).mono fun s hs => ?_⟩
      simp only [edgeAcross]
      rw [smoothStep_of_le (by norm_num) hs.le]
      norm_num
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], edge_straight.2.2.2⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [edgeHeight, quadHeight],
        by norm_num [edgeHeight, deriv_quadHeight], Filter.Eventually.of_forall fun _ => rfl⟩
  · norm_num
  · show ∀ r : Fin 6, _
    intro r s hs e
    obtain ⟨h0, -, -, h5⟩ := edge_height_bounds hs
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e
    · linarith
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 1 / 2 := by linarith
      simp
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 5 / 8 := by linarith
      simp
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show m ≠ m' by linarith) em em' e with
        rfl | rfl
      · simp
      · linarith [hs.2]
    · simp only [edgeHeight, quadHeight] at e
      obtain rfl : s = 7 / 16 := by linarith
      simp
    · linarith

end DefectTQFT.FRS

end
