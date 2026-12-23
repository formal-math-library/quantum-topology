/-
A sheet with a dent and its parts can be cut along lines and at levels.
-/
import Canon.Lemmas.CircleCore.Geometry.Dent.Heights
import Canon.Lemmas.CircleCore.Geometry.PlanarCells

/-!
# The parts of a sheet with a dent as planar surfaces

The sheet with the dent of `Heights.lean` can be cut along two outer lines, outside the dent, and
two inner lines, and at four levels. The bounding circle is at the second level. The second inner
line cuts the disc. The first one only meets the falling side of the dent at the third level.

## Main definitions

* `AdditionalLemmas.CircleCore.Dent.grid`: the lines and levels.

## Main results

* `AdditionalLemmas.CircleCore.Dent.isPlanar_dent`: the sheet with the dent can be cut.
* `AdditionalLemmas.CircleCore.Dent.arePlanar_line`: near the second level it consists of a line and a
  circle.
* `AdditionalLemmas.CircleCore.Dent.IsMiddle.arePlanar_sides`: the sides of a surface.
-/

open CategoryTheory Simplicial HigherBord HigherFusion Set Real

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Dent

open Bowl (across along)

/-- The outer lines are those of the bounding circle. -/
def lines : Fin 4 → ℝ × ℝ :=
  ![(0, 1 / 4), (134 / 256, 135 / 256), (148 / 256, 149 / 256), (3 / 4, 1)]

/-- The levels. -/
def levels : Fin 4 → ℝ := ![-3, 0, 16, 342]

/-- All lines and levels. -/
@[simps]
def grid : CutGrid 3 3 where
  line := lines
  level := levels
  lt j := by fin_cases j <;> norm_num [lines]
  mono := Fin.monotone_iff_le_succ.2 fun j => by
    fin_cases j <;> exact Prod.mk_le_mk.2 (by norm_num [lines])
  mono_level := Fin.monotone_iff_le_succ.2 fun j => by
    fin_cases j <;> simp [levels, Matrix.cons_val]
    norm_num

variable {a b : ℕ} {G : CutGrid a b} {q : ℝ × ℝ} {t : ℝ}

theorem abs_fst_le (h : circleHeight q ≤ 19 / 16 ∨ plain q ∈ Icc (-3) 343) : |q.1| ≤ 1 := by
  have h₁ : |across q| ≤ 256 := h.elim (fun h => by linarith [(abs_lt h).1]) fun h =>
    abs_le.2 ⟨by linarith [show 172 - 4 * across q ≤ 343 from h.2],
      by linarith [show -3 ≤ 172 - 4 * across q from h.1]⟩
  rw [across, abs_mul, abs_of_pos (by norm_num)] at h₁
  linarith

theorem abs_fst_le_of_dent (h : dent q ∈ Icc (-3) 343) : |q.1| ≤ 1 := by
  rcases le_total (circleHeight q) (19 / 16) with h₁ | h₁
  · exact abs_fst_le (.inl h₁)
  · exact abs_fst_le (.inr (dent_of_ge h₁ ▸ h))

/-- **The sheet with the dent can be cut** along lines outside the dent, at low levels along lines
that cross the disc, and at high levels along lines in the middle. -/
theorem isPlanar_dent (h₀ : -3 ≤ G.level 0) (h₁ : G.level (Fin.last b) ≤ 342)
    (hl : ∀ (j : Fin (a + 1)) (q : ℝ × ℝ), q.2 ∈ Icc (G.line j).1 (G.line j).2 →
      64 ≤ |along q| ∨ (|along q| ∈ Icc 20 21 ∧ 0 ≤ G.level 0 ∧ G.level (Fin.last b) ≤ 16) ∨
        (|along q| ≤ 8 ∧ 16 ≤ G.level 0))
    (hv : ∀ j, G.level j ≤ -2 ∨ G.level j = 0 ∨ 16 ≤ G.level j) : IsPlanar G dent where
  contDiff := contDiff_dent
  bounded := ⟨1, fun q hq => abs_fst_le_of_dent ⟨h₀.trans hq.2.1.le, hq.2.2.le.trans (by
    linarith)⟩⟩
  line j q hq hj := by
    rcases hl j q hj with h | h | h
    · intro e
      linarith [(abs_lt (of_fderiv_dent_eq_zero e).1.le).2]
    · exact fderiv_dent_ne_zero ⟨h.2.1.trans hq.2.1.le, hq.2.2.le.trans (by linarith [h.2.2])⟩ h.1
    · exact (fderiv_dent_neg (across_neg (h.2.trans hq.2.1.le) h.1)).ne
  level j q _ hj := by
    refine exists_fderiv_dent_ne_zero ?_
    rcases hv j with h | h | h
    · exact .inl (hj.2.trans (by linarith))
    · exact .inr (.inl ⟨h.symm.trans_le hj.1, hj.2.trans (by linarith)⟩)
    · exact .inr (.inr (h.trans hj.1))

theorem isPlanar_plain (h₀ : -3 ≤ G.level 0) (h₁ : G.level (Fin.last b) ≤ 342) :
    IsPlanar G plain where
  contDiff := contDiff_plain
  bounded := ⟨1, fun q hq => abs_fst_le (.inr ⟨h₀.trans hq.2.1.le, hq.2.2.le.trans (by
    linarith)⟩)⟩
  line j q _ _ := by norm_num [fderiv_plain]
  level j q _ _ := ⟨(1, 0), by norm_num [fderiv_plain]⟩

/-- At low levels there is a line and a circle. -/
theorem arePlanar_line (H : IsPlanar G dent) (h₀ : -3 ≤ G.level 0)
    (h₁ : G.level (Fin.last b) ≤ 0) : ArePlanar G ![plain, circleHeight] := by
  have hd {q} (h : circleHeight q < G.level (Fin.last b) + 1) : dent =ᶠ[𝓝 q] circleHeight := by
    filter_upwards [contDiff_circleHeight.continuous.continuousAt.eventually
      (gt_mem_nhds (show circleHeight q < 17 / 16 by linarith))] with p hp
    exact dent_of_le hp.le
  refine ArePlanar.cons (IsPlanar.arePlanar ⟨contDiff_circleHeight, ?_, fun j q hq hj => ?_,
    fun j q hq hj => ?_⟩) (isPlanar_plain h₀ (by linarith)) fun β q hq e => ?_
  · exact ⟨1, fun q hq => abs_fst_le (.inl (hq.2.2.le.trans (by linarith)))⟩
  · have h := hd hq.2.2
    rw [← h.fderiv_eq]
    exact H.line j q (h.self_of_nhds.symm ▸ hq) hj
  · have h := hd hq.2.2
    rw [← h.fderiv_eq]
    exact H.level j q (h.self_of_nhds.symm ▸ hq) (h.self_of_nhds.symm ▸ hj)
  · obtain rfl := Fin.fin_one_eq_zero β
    have h₂ : plain q < 1 := hq.2.2.trans_le (by linarith)
    have e : plain q = circleHeight q := e
    linarith [(plain_mem (q := q) (by linarith)).1]

/-! ### The sides -/

/-- Cuts in the middle, from the level `0` on. -/
structure IsMiddle (G : CutGrid a b) : Prop where
  nonneg : 0 ≤ G.level 0
  abs_along {q : ℝ × ℝ} : q.2 ∈ Ioo (G.line 0).1 (G.line (Fin.last a)).2 → |along q| ≤ 21

variable (hG : IsMiddle G) {g : ℝ × ℝ → ℝ} (hg : HasSides g) {ε : ℝ} (hε : |ε| = 1)

include hG hg hε

theorem IsMiddle.of_mem_box (hq : (q, part ε g q) ∈ G.box) :
    ε * across q < 0 ∧ g q = part ε g q :=
  (hg.part_eq_iff hε (hG.abs_along hq.1) (hG.nonneg.trans hq.2.1.le)).1 rfl

/-- The sides of a surface can be cut where the surface can be cut. -/
theorem IsMiddle.isPlanar_part (H : IsPlanar G g) : IsPlanar G (part ε g) where
  contDiff := hg.contDiff_part
  bounded := H.bounded.imp fun R hR q hq => hR q ((hG.of_mem_box hg hε hq).2 ▸ hq)
  line j q hq hj := by
    obtain ⟨h₁, h₂⟩ := hG.of_mem_box hg hε hq
    rw [(part_eventuallyEq h₁).fderiv_eq]
    exact H.line j q (h₂ ▸ hq) hj
  level j q hq hj := by
    obtain ⟨h₁, h₂⟩ := hG.of_mem_box hg hε hq
    rw [(part_eventuallyEq h₁).fderiv_eq]
    exact H.level j q (h₂ ▸ hq) (h₂ ▸ hj)

omit hε in
/-- **A surface consists of its two sides.** -/
theorem IsMiddle.arePlanar_sides (H : IsPlanar G g) : ArePlanar G ![part 1 g, part (-1) g] := by
  have h : |(-1 : ℝ)| = 1 := by simp
  refine (hG.isPlanar_part hg h H).arePlanar.cons (hG.isPlanar_part hg abs_one H) fun β q hq e => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  have e : part 1 g q = part (-1) g q := e
  linarith [(hG.of_mem_box hg abs_one hq).1, (hG.of_mem_box hg h (e ▸ hq)).1]

omit hg hε in
/-- The falling side can be cut everywhere. -/
theorem IsMiddle.isPlanar_fall (h : G.level (Fin.last b) ≤ 342) : IsPlanar G (part 1 dent) where
  contDiff := hasSides_dent.contDiff_part
  bounded := ⟨1, fun q hq => abs_fst_le_of_dent (by
    rw [(hG.of_mem_box hasSides_dent abs_one hq).2]
    exact ⟨by linarith [hG.nonneg, hq.2.1], by linarith [hq.2.2]⟩)⟩
  line j q hq hj := by
    have h₁ := (hG.of_mem_box hasSides_dent abs_one hq).1
    rw [(part_eventuallyEq h₁).fderiv_eq]
    exact (fderiv_dent_neg (by linarith)).ne
  level j q hq hj := by
    have h₁ := (hG.of_mem_box hasSides_dent abs_one hq).1
    rw [(part_eventuallyEq h₁).fderiv_eq]
    exact ⟨(1, 0), (fderiv_dent_neg (by linarith)).ne⟩

omit hg hε in
/-- In the middle a line and a circle consist of the two sides of the circle and the line. -/
theorem IsMiddle.arePlanar_points (H : ArePlanar G ![plain, circleHeight]) :
    ArePlanar G ![part 1 circleHeight, part (-1) circleHeight, plain] := by
  have hc := hasSides_circleHeight
  have h : |(-1 : ℝ)| = 1 := by simp
  have hd {ε} (hε : |ε| = 1) {q} (hq : (q, part ε circleHeight q) ∈ G.box) :
      part ε circleHeight q ≠ plain q := fun e => by
    exact absurd (H.disjoint 0 1 q (show (q, plain q) ∈ G.box from e ▸ hq)
      (e.symm.trans (hG.of_mem_box hc hε hq).2.symm)) (by decide)
  have hs := hG.arePlanar_sides hc (H.isPlanar 1)
  refine ((H.isPlanar 0).arePlanar.cons (hs.isPlanar 1) fun β q hq => ?_).cons (hs.isPlanar 0)
    fun β q hq => ?_
  · obtain rfl := Fin.fin_one_eq_zero β
    exact hd h hq
  · fin_cases β
    · exact (hs.disjoint 0 1 q hq).mt (by decide)
    · exact hd abs_one hq

/-! ### The cuts -/

omit hG hg hε

theorem abs_along_mem {j : Fin 4} (hq : q.2 ∈ Icc (lines j).1 (lines j).2) :
    |along q| ∈ (![Ici 64, Icc 6 7, Icc 20 21, Ici 64] : Fin 4 → Set ℝ) j := by
  rw [along]
  fin_cases j
  · have h : q.2 ≤ 1 / 4 := hq.2
    exact mem_Ici.2 (le_abs.2 (.inr (by linarith)))
  · have h : 134 / 256 ≤ q.2 ∧ q.2 ≤ 135 / 256 := hq
    exact ⟨le_abs.2 (.inl (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h : 148 / 256 ≤ q.2 ∧ q.2 ≤ 149 / 256 := hq
    exact ⟨le_abs.2 (.inl (by linarith)), abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h : 3 / 4 ≤ q.2 := hq.1
    exact mem_Ici.2 (le_abs.2 (.inl (by linarith)))

variable (α : Fin (a + 1) →o Fin 4) (β : Fin (b + 1) →o Fin 4)

theorem isPlanar_select (h : ∀ j, α j = 0 ∨ α j = 3 ∨ (α j = 2 ∧ 1 ≤ β 0 ∧ β (Fin.last b) ≤ 2) ∨
    (α j = 1 ∧ 2 ≤ β 0) := by decide) : IsPlanar (grid.select α β) dent := by
  have h₁ := grid.mono_level
  refine isPlanar_dent (h₁ (Fin.zero_le (β 0))) (h₁ (Fin.le_last (β _))) (fun j q hq => ?_)
    fun j => ?_
  · have hq : q.2 ∈ Icc (lines (α j)).1 (lines (α j)).2 := hq
    have hq {i} (e : α j = i) := abs_along_mem (j := i) (e ▸ hq)
    rcases h j with h | h | h | h
    · exact .inl (hq h)
    · exact .inl (hq h)
    · exact .inr (.inl ⟨hq h.1, h₁ h.2.1, h₁ h.2.2⟩)
    · exact .inr (.inr ⟨(hq h.1).2.trans (by norm_num), h₁ h.2⟩)
  · change levels (β j) ≤ -2 ∨ levels (β j) = 0 ∨ 16 ≤ levels (β j)
    generalize β j = i
    fin_cases i <;> norm_num [levels]

theorem isMiddle_select (h : 1 ≤ α 0 ∧ α (Fin.last a) ≤ 2 ∧ 1 ≤ β 0 := by decide) :
    IsMiddle (grid.select α β) where
  nonneg := grid.mono_level h.2.2
  abs_along {q} hq := by
    have h₁ : 134 / 256 < q.2 := (grid.mono h.1).1.trans_lt hq.1
    have h₂ : q.2 < 149 / 256 := hq.2.trans_le (grid.mono h.2.1).2
    rw [along]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The surfaces -/

/-- The line and the circle beside it, up to the level of the circle. -/
theorem arePlanar_low :
    ArePlanar (grid.select (pick ![0, 3]) (pick ![0, 1])) ![plain, circleHeight] :=
  arePlanar_line (isPlanar_select _ _) le_rfl le_rfl

/-- The line and the circle beside it. -/
theorem arePlanar_row :
    ArePlanar (grid.select (pick ![0, 2, 3]) (pick ![1])) ![plain, circleHeight] :=
  arePlanar_line (isPlanar_select _ _) (grid.mono_level (Fin.zero_le 1)) le_rfl

/-- The falling side, the rising side and the sheet beside them, on the second inner line. -/
theorem arePlanar_points : ArePlanar (grid.select (pick ![2]) (pick ![1]))
    ![part 1 circleHeight, part (-1) circleHeight, plain] :=
  (isMiddle_select _ _).arePlanar_points
    (arePlanar_line (isPlanar_select _ _) (grid.mono_level (Fin.zero_le 1)) le_rfl)

/-- The whole sheet. -/
theorem arePlanar_total : ArePlanar (grid.select (pick ![0, 3]) (pick ![0, 1, 2, 3])) ![dent] :=
  (isPlanar_select _ _).arePlanar

/-- The sheet between the level of the circle and the upper level. -/
theorem arePlanar_middle : ArePlanar (grid.select (pick ![0, 2, 3]) (pick ![1, 2])) ![dent] :=
  (isPlanar_select _ _).arePlanar

/-- The falling side and the rest of the sheet, on the second inner line. -/
theorem arePlanar_edge : ArePlanar (grid.select (pick ![2]) (pick ![1, 2]))
    ![part 1 dent, part (-1) dent] :=
  (isMiddle_select _ _).arePlanar_sides hasSides_dent (isPlanar_select _ _)

/-- The upper level. -/
theorem arePlanar_upper : ArePlanar (grid.select (pick ![0, 1, 2, 3]) (pick ![2])) ![dent] :=
  (isPlanar_select _ _).arePlanar

/-- The falling side and the rest of the upper level, between the inner lines. -/
theorem arePlanar_arc : ArePlanar (grid.select (pick ![1, 2]) (pick ![2]))
    ![part 1 dent, part (-1) dent] :=
  (isMiddle_select _ _).arePlanar_sides hasSides_dent (isPlanar_select _ _)

end AdditionalLemmas.CircleCore.Dent

end
