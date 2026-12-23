import Canon.Bridge.Proofs.Skein.Ribbon.RowBands
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureRows

/-!
# The strands of a crossing

The two strands of the figure of a crossing are graphs over the height: each changes sides once,
one before and one behind the plane of the other ends. Their second coordinates are in one order
before the middle of the change and in the other after it.

## Main definitions

* `RibbonSkein.OtherBridge.crossPush`, `crossX`, `crossY`, `crossStrandX`, `crossStrandY`.

## Main results

* `RibbonSkein.OtherBridge.hasGraphs_crossing`: the figure of the expression of a crossing.
* `RibbonSkein.OtherBridge.crossStrandY_lt_iff`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

open RibbonDiagramB.OtherBridge (nest nestPair generatorExpression)

universe u v

/-- The middle step of a crossing passes one half exactly in the middle. -/
theorem smoothStep_lt_half_iff {t : ℝ} :
    (smoothStep (4 / 9) (5 / 9) t < 1 / 2 ↔ t < 1 / 2) ∧
      (1 / 2 < smoothStep (4 / 9) (5 / 9) t ↔ 1 / 2 < t) := by
  have hab : (4 / 9 : ℝ) < 5 / 9 := by norm_num
  have hmono := monotone_smoothStep hab
  have hstep : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := smoothStep_half hab (by norm_num)
  have hstrict : StrictMonoOn (smoothStep (4 / 9) (5 / 9)) (Icc (4 / 9) (5 / 9)) :=
    strictMonoOn_smoothStep hab
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hn
    exact absurd (hstep.symm.trans_le (hmono (not_lt.1 hn))) (not_le.2 h)
  · rcases le_or_gt t (4 / 9) with h4 | h4
    · rw [smoothStep_of_le hab h4]; norm_num
    · exact hstep ▸ hstrict ⟨h4.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
  · by_contra hn
    exact absurd ((hmono (not_lt.1 hn)).trans_eq hstep) (not_le.2 h)
  · rcases le_or_gt (5 / 9) t with h5 | h5
    · rw [smoothStep_of_ge hab h5]; norm_num
    · exact hstep ▸ hstrict ⟨by norm_num, by norm_num⟩ ⟨by linarith, h5.le⟩ h

/-- The distance from the middle plane of the strand `i` of a crossing: the first one is nearer to
the viewer exactly if the flag says so. -/
def crossPush (o : Bool) (i : Fin 2) : ℝ := if (i = 0 ↔ o = true) then 1 / 4 else -(1 / 4)

/-- The first coordinate in a change of sides. -/
def crossX (d t : ℝ) : ℝ :=
  1 / 2 + d * (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t)

/-- The second coordinate in a change of sides. -/
def crossY (y y' t : ℝ) : ℝ := y + smoothStep (4 / 9) (5 / 9) t * (y' - y)

/-- The first coordinate of the strand `i` of a crossing. -/
def crossStrandX (o : Bool) (i : Fin 2) : ℝ → ℝ :=
  wrapPath (1 / 2) (crossX (crossPush o i)) (1 / 2)

/-- The second coordinate of the strand `i` of a crossing. -/
def crossStrandY (i : Fin 2) : ℝ → ℝ :=
  wrapPath (rowPos i) (if i = 0 then crossY (1 / 4) (3 / 4) else crossY (3 / 4) (1 / 4))
    (rowPos (Equiv.swap (0 : Fin 2) 1 i))

theorem crossX_eq_of_le {t : ℝ} (d : ℝ) (ht : t ≤ 1 / 9) : crossX d t = 1 / 2 := by
  rw [crossX, smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem crossX_eq_of_ge {t : ℝ} (d : ℝ) (ht : 8 / 9 ≤ t) : crossX d t = 1 / 2 := by
  rw [crossX, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) ht]
  ring

theorem crossX_zero (d : ℝ) : crossX d 0 = 1 / 2 := crossX_eq_of_le d (by norm_num)

theorem crossX_one (d : ℝ) : crossX d 1 = 1 / 2 := crossX_eq_of_ge d (by norm_num)

theorem isFlatPath_crossX (d : ℝ) : IsFlatPath (crossX d) where
  contDiff := contDiff_const.add
    (contDiff_const.mul ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)))
  low t ht := by rw [crossX_eq_of_le d (by linarith), crossX_zero]
  high t ht := by rw [crossX_eq_of_ge d (by linarith), crossX_one]

theorem crossY_eq_of_le {t : ℝ} (y y' : ℝ) (ht : t ≤ 4 / 9) : crossY y y' t = y := by
  rw [crossY, smoothStep_of_le (by norm_num) ht]
  ring

theorem crossY_eq_of_ge {t : ℝ} (y y' : ℝ) (ht : 5 / 9 ≤ t) : crossY y y' t = y' := by
  rw [crossY, smoothStep_of_ge (by norm_num) ht]
  ring

theorem crossY_zero (y y' : ℝ) : crossY y y' 0 = y := crossY_eq_of_le y y' (by norm_num)

theorem crossY_one (y y' : ℝ) : crossY y y' 1 = y' := crossY_eq_of_ge y y' (by norm_num)

theorem isFlatPath_crossY (y y' : ℝ) : IsFlatPath (crossY y y') where
  contDiff := contDiff_const.add ((contDiff_smoothStep _ _).mul contDiff_const)
  low t ht := by rw [crossY_eq_of_le y y' (by linarith), crossY_zero]
  high t ht := by rw [crossY_eq_of_ge y y' (by linarith), crossY_one]

theorem crossY_mem {y y' : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    crossY y y' t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := smoothStep_nonneg (4 / 9) (5 / 9) t
  have h1 := smoothStep_le_one (4 / 9) (5 / 9) t
  simp only [crossY, mem_Ioo]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa using hy
  constructor <;> nlinarith [mul_pos h hy'.1, mul_pos h (sub_pos.2 hy'.2),
    mul_nonneg (sub_nonneg.2 h1) hy.1.le, mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hy.2).le]

theorem isFlatPath_crossStrandY (i : Fin 2) : IsFlatPath (crossStrandY i) := by
  refine IsFlatPath.wrap ?_ _ _
  fin_cases i <;> exact isFlatPath_crossY _ _

theorem isFlatPath_crossStrandX (o : Bool) (i : Fin 2) : IsFlatPath (crossStrandX o i) :=
  (isFlatPath_crossX _).wrap _ _

theorem crossStrandX_mem (o : Bool) (i : Fin 2) (t : ℝ) :
    crossStrandX o i t ∈ Ioo (0 : ℝ) 1 := by
  have hd : crossPush o i ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
    unfold crossPush
    split_ifs <;> norm_num
  have hx : ∀ u, crossX (crossPush o i) u ∈ Ioo (0 : ℝ) 1 := fun u => by
    have := smoothStep_nonneg (1 / 9) (2 / 9) u
    have := smoothStep_le_one (1 / 9) (2 / 9) u
    have := smoothStep_nonneg (7 / 9) (8 / 9) u
    have := smoothStep_le_one (7 / 9) (8 / 9) u
    simp only [crossX, mem_Ioo]
    constructor <;> nlinarith [hd.1, hd.2]
  constructor
  · exact (wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _) (isFlatPath_crossX _)
      (by norm_num) (fun u _ => (hx u).1) (by norm_num) t)
  · exact (wrapPath_lt (isFlatPath_crossX _) (isFlatPath_const _) (by norm_num)
      (fun u _ => (hx u).2) (by norm_num) t).trans_eq (wrapPath_const 1 t)

theorem crossStrandY_mem (i : Fin 2) (t : ℝ) : crossStrandY i t ∈ Ioo (0 : ℝ) 1 := by
  have hy : ∀ u, (if i = 0 then crossY (1 / 4) (3 / 4) else crossY (3 / 4) (1 / 4)) u ∈
      Ioo (0 : ℝ) 1 := fun u => by
    split_ifs <;> exact crossY_mem (by norm_num) (by norm_num) u
  have hflat : IsFlatPath (if i = 0 then crossY (1 / 4) (3 / 4) else crossY (3 / 4) (1 / 4)) := by
    split_ifs <;> exact isFlatPath_crossY _ _
  constructor
  · exact (wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _) hflat
      (rowPos_mem _).1 (fun u _ => (hy u).1) (rowPos_mem _).1 t)
  · exact (wrapPath_lt hflat (isFlatPath_const _) (rowPos_mem _).2
      (fun u _ => (hy u).2) (rowPos_mem _).2 t).trans_eq (wrapPath_const 1 t)

/-- The strands of a crossing are in the order of the bottom before the middle of the change, in
the other order after it, and meet there. -/
theorem crossStrandY_lt_iff (t : ℝ) :
    (t < 5 / 8 → crossStrandY 0 t < crossStrandY 1 t) ∧
      (5 / 8 < t → crossStrandY 1 t < crossStrandY 0 t) ∧
        crossStrandY 0 (5 / 8) = crossStrandY 1 (5 / 8) := by
  have e0 : crossStrandY 0 = wrapPath (rowPos 0) (crossY (1 / 4) (3 / 4)) (rowPos 1) := by
    simp [crossStrandY]
  have e1 : crossStrandY 1 = wrapPath (rowPos 1) (crossY (3 / 4) (1 / 4)) (rowPos 0) := by
    simp [crossStrandY]
  have hr : rowPos 0 < rowPos 1 := by norm_num [rowPos]
  rw [e0, e1]
  refine ⟨fun ht => ?_, fun ht => ?_, ?_⟩
  · rcases le_or_gt t (1 / 2) with h | h
    · rw [wrapPath_of_le (isFlatPath_crossY _ _) h, wrapPath_of_le (isFlatPath_crossY _ _) h,
        crossY_zero, crossY_zero]
      exact slidePath_lt hr (by norm_num) _
    · rw [wrapPath_of_mem ⟨h.le, by linarith⟩, wrapPath_of_mem ⟨h.le, by linarith⟩, crossY, crossY]
      linarith [(smoothStep_lt_half_iff (t := 4 * t - 2)).1.2 (by linarith)]
  · rcases le_or_gt t (3 / 4) with h | h
    · rw [wrapPath_of_mem ⟨by linarith, h⟩, wrapPath_of_mem ⟨by linarith, h⟩, crossY, crossY]
      linarith [(smoothStep_lt_half_iff (t := 4 * t - 2)).2.2 (by linarith)]
    · rw [wrapPath_of_ge (isFlatPath_crossY _ _) h.le, wrapPath_of_ge (isFlatPath_crossY _ _) h.le,
        crossY_one, crossY_one]
      exact slidePath_lt (by norm_num) hr _
  · rw [wrapPath_of_mem ⟨by norm_num, by norm_num⟩, wrapPath_of_mem ⟨by norm_num, by norm_num⟩,
      crossY, crossY]
    have h1 := (smoothStep_lt_half_iff (t := 1 / 2)).1
    have h2 := (smoothStep_lt_half_iff (t := 1 / 2)).2
    have h : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 :=
      le_antisymm (not_lt.1 fun h => lt_irrefl _ (h2.1 h)) (not_lt.1 fun h => lt_irrefl _ (h1.1 h))
    rw [show (4 * (5 / 8) - 2 : ℝ) = 1 / 2 by norm_num, h]
    norm_num

/-- In the middle of the change the strands are pushed off the middle plane. -/
theorem crossStrandX_middle (o : Bool) (i : Fin 2) :
    crossStrandX o i (5 / 8) = 1 / 2 + crossPush o i := by
  rw [crossStrandX, wrapPath_of_mem ⟨by norm_num, by norm_num⟩, crossX,
    smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
  ring

/-- Graphs with the same ends and coordinates. -/
theorem HasGraphs.congr {C : Type u} [Category.{v} C] {n : ℕ} {F : Figure C}
    {e e' : Fin n → C × Bool} {X X' Y Y' : Fin n → ℝ → ℝ} (h : HasGraphs F e X Y)
    (he : ∀ i, e i = e' i) (hX : ∀ i, X i = X' i) (hY : ∀ i, Y i = Y' i) :
    HasGraphs F e' X' Y' := by
  obtain rfl : e = e' := funext he
  obtain rfl : X = X' := funext hX
  obtain rfl : Y = Y' := funext hY
  exact h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The centre and the first direction of the halves of the square. -/
theorem half_spec (i : Fin 2) :
    (if (i : ℕ) = 0 then Block.lHalf else Block.rHalf).app (1 / 2, 1 / 2) =
        (1 / 2, if i = 0 then 1 / 4 else 3 / 4) ∧
      (if (i : ℕ) = 0 then Block.lHalf else Block.rHalf).lin (1, 0) = (1, 0) := by
  fin_cases i <;>
    simp [Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect] <;> norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
    [Canon.RibbonCategory C] in
/-- The places of two single ends side by side. -/
theorem places_pair (a b : C × Bool) :
    RibbonDiagramB.places (FreeMonoidalCategory.tensor (.of a) (.of b)) =
      (List.range 2).map fun i => if i = 0 then Block.lHalf else Block.rHalf := by
  simp [RibbonDiagramB.places, List.range_succ]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
    [Canon.RibbonCategory C] in
/-- The places of a nested row of two ends. -/
theorem places_nest_pair (a b : C × Bool) :
    RibbonDiagramB.places (nest [a, b]) = (List.range 2).map nestBlock := by
  rw [places_nest]
  simp [nestBlocks]

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The slide from a nested pair into the halves of the square. -/
theorem hasGraphs_nestPair_hom (a b : C × Bool) :
    HasGraphs (RibbonDiagramB.struct (nestPair a b).hom : RibbonDiagramB C _ _).figure
      [a, b].get (fun _ _ => 1 / 2)
      fun i => slidePath (rowPos i) (if i = 0 then 1 / 4 else 3 / 4) := by
  have := hasGraphs_rowSlide (n := 2) nestBlock
    (fun i => if i = 0 then Block.lHalf else Block.rHalf)
    [a, b] rfl (fun i : Fin 2 => ⟨nestBlock_app_centre i, by simp [nestBlock, Block.lin_rect]⟩)
    half_spec
  rw [← places_pair a b, ← places_nest_pair a b] at this
  exact this

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The slide from the halves of the square into a nested pair. -/
theorem hasGraphs_nestPair_inv (a b : C × Bool) :
    HasGraphs (RibbonDiagramB.struct (nestPair a b).inv : RibbonDiagramB C _ _).figure
      [a, b].get (fun _ _ => 1 / 2)
      fun i => slidePath (if i = 0 then 1 / 4 else 3 / 4) (rowPos i) := by
  have := hasGraphs_rowSlide (n := 2) (fun i => if i = 0 then Block.lHalf else Block.rHalf)
      nestBlock
    [a, b] rfl half_spec
    fun i : Fin 2 => ⟨nestBlock_app_centre i, by simp [nestBlock, Block.lin_rect]⟩
  rw [← places_pair a b, ← places_nest_pair a b] at this
  exact this

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- One strand changing sides is one graph. -/
theorem hasGraphs_cross (a : C × Bool) (h : Bool) (front : Bool) :
    HasGraphs ((RibbonDiagramB.point a).tubeFigure
      (Block.cross (bif front then Block.front else Block.back)
        (bif h then Block.lHalf else Block.rHalf) (bif h then Block.rHalf else Block.lHalf)))
      (fun _ : Fin 1 => a) (fun _ => crossX (bif front then 1 / 4 else -(1 / 4)))
      fun _ => bif h then crossY (1 / 4) (3 / 4) else crossY (3 / 4) (1 / 4) := by
  refine hasGraphs_tube_point a (Block.contDiff_cross _ _ _) (isFlatPath_crossX _) ?_
    (fun t => ?_) fun t => ?_
  · cases h <;> exact isFlatPath_crossY _ _
  · cases h <;> cases front <;>
      simp [Block.cross, Block.slide3, Block.app, Block.comp, Block.lin, Block.front, Block.back,
        Block.lHalf, Block.rHalf, Block.rect, crossX, crossY] <;> constructor <;> ring
  · have h1 := smoothStep_nonneg (7 / 9) (8 / 9) t
    have h2 := smoothStep_le_one (1 / 9) (2 / 9) t
    refine ⟨1 - smoothStep (1 / 9) (2 / 9) t / 2 + smoothStep (7 / 9) (8 / 9) t / 2,
      by linarith, ?_⟩
    cases h <;> cases front <;>
      simp [Block.cross, Block.slide3, Block.app, Block.comp, Block.lin, Block.front, Block.back,
        Block.lHalf, Block.rHalf, Block.rect] <;> ring

/-- The figure of the expression of a crossing consists of its two strands. -/
theorem hasGraphs_crossing (a b : C × Bool) (o : Bool) :
    HasGraphs (generatorExpression
      (Canon.SlicedTangle.Generator.crossing a b o : Canon.SlicedTangle.Generator C
        (Canon.CouponColour C))).figure
      [a, b].get (crossStrandX o) crossStrandY := by
  have hin := hasGraphs_nestPair_hom a b
  have hout : HasGraphs (RibbonDiagramB.struct (nestPair b a).inv : RibbonDiagramB C _ _).figure
      [a, b].get (fun _ _ => 1 / 2)
      fun i => slidePath (if i = 0 then 3 / 4 else 1 / 4) (rowPos (Equiv.swap (0 : Fin 2) 1 i)) :=
    HasGraphs.congr (n := 2) ((hasGraphs_nestPair_inv b a).reindex (Equiv.swap (0 : Fin 2) 1))
      (fun i => by fin_cases i <;> rfl) (fun i => rfl) fun i => by fin_cases i <;> simp
  have hmid : HasGraphs (bif o then (RibbonDiagramB.point a).tubeFigure
        (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
      (RibbonDiagramB.point b).tubeFigure (Block.cross Block.back Block.rHalf Block.lHalf)
      else (RibbonDiagramB.point a).tubeFigure
        (Block.cross Block.back Block.lHalf Block.rHalf) ⊔
      (RibbonDiagramB.point b).tubeFigure (Block.cross Block.front Block.rHalf Block.lHalf))
      [a, b].get (fun i => crossX (crossPush o i))
      fun i => if i = 0 then crossY (1 / 4) (3 / 4) else crossY (3 / 4) (1 / 4) := by
    have h0 := hasGraphs_cross a true o
    have h1 := hasGraphs_cross b false (!o)
    refine ⟨fun i => isFlatPath_crossX _, fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> exact isFlatPath_crossY _ _
    · have hu : ∀ f : Fin [a, b].length → Set (Core C), ⋃ i, f i = f (0 : Fin 2) ∪ f (1 : Fin 2) :=
          fun f => by
        ext w
        simp only [mem_iUnion, mem_union]
        exact Fin.exists_fin_two
      rw [hu]
      cases o <;> simp only [cond_true, cond_false] <;>
        rw [figureCores_sup] <;>
        · refine congrArg₂ (· ∪ ·) (h0.cores.trans (iUnion_const _)) ?_
          exact h1.cores.trans (iUnion_const _)
    · cases o <;> exact h0.framed.sup h1.framed
    · cases o <;> simp only [cond_true, cond_false] <;>
        · show _ ∪ _ = _
          rw [Boundary.tubeFigure_snd, Boundary.tubeFigure_snd, empty_union]
  have htop := hmid.stack hout (fun i => (crossX_one _).symm) fun i => by
    fin_cases i <;> simp [slidePath_zero, crossY_one]
  have hall := hin.stack htop
    (fun i => by rw [gluePath_zero (isFlatPath_const _) (crossX_one _).symm, crossX_zero])
    fun i => by
      rw [gluePath_zero (isFlatPath_slidePath _ _) (by
        fin_cases i <;> simp [slidePath_zero, crossY_one]), slidePath_one]
      fin_cases i <;> simp [crossY_zero]
  convert hall using 1
  · cases o <;> rfl
  · funext i
    simp only [crossStrandX, wrapPath, crossX_zero, crossX_one]
    congr 1
    · funext t; simp [slidePath_self]
    · congr 1
      funext t; simp [slidePath_self]
  · funext i
    fin_cases i <;> simp [crossStrandY, wrapPath, crossY_zero, crossY_one]

end RibbonSkein.OtherBridge
