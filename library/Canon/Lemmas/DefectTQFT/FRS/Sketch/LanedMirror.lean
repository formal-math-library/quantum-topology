/-
Lanes seen from behind.
-/
import Canon.Lemmas.RibbonGraph.LaneBraid

/-!
# Lanes seen from behind

Lanes seen from behind draw the inverse crossings.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace RibbonGraphB.Lanes

variable {k : ℕ}

/-- Lanes seen from behind: every depth is reflected at the centre line. -/
def mirror (L : Lanes k) : Lanes k where
  pos i t := (1 - (L.pos i t).1, (L.pos i t).2)
  contDiff_pos i := (contDiff_const.sub (L.contDiff_pos i).fst).prodMk (L.contDiff_pos i).snd
  pos_mem i t := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := L.pos_mem i t
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  pos_injective i j t h := by
    simp only [Prod.mk.injEq, sub_right_inj] at h
    exact L.pos_injective i j t (Prod.ext h.1 h.2)
  const_near := by
    obtain ⟨δ, hδ, h⟩ := L.const_near
    exact ⟨δ, hδ, fun i t => ⟨fun ht => by rw [(h i t).1 ht], fun ht => by rw [(h i t).2 ht]⟩⟩
  fst_zero i := by rw [L.fst_zero]; norm_num
  fst_one i := by rw [L.fst_one]; norm_num

/-- Seen from behind the order of the layers is reversed. -/
theorem layered_mirror {L : Lanes k} {rank : Fin k → ℝ} (h : L.Layered fun i => -rank i) :
    L.mirror.Layered rank := fun t i j hy hr => by
  have := h t j i hy.symm (neg_lt_neg hr)
  simp only [mirror]
  linarith

end RibbonGraphB.Lanes

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace IsLaned

/-- The ends of two lanes which cross. -/
theorem crossLanes_ends :
    Lanes.crossLanes.pos 0 0 = (1 / 2, 1 / 4) ∧ Lanes.crossLanes.pos 1 0 = (1 / 2, 3 / 4) ∧
      Lanes.crossLanes.pos 0 1 = (1 / 2, 3 / 4) ∧ Lanes.crossLanes.pos 1 1 = (1 / 2, 1 / 4) := by
  simp only [Lanes.crossLanes, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num),
    braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num), Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem boundary_pair (x y : C) (d : Bool := true) (e : Bool := true) :
    (RibbonDiagramB.boundary
        (FreeMonoidalCategory.tensor (.of (x, d)) (.of (y, e)))).pts =
      {((1 / 2, 1 / 4), (1, 0), x, d), ((1 / 2, 3 / 4), (1, 0), y, e)} := by
  show ((RibbonDiagramB.point (x, d)).tensor (RibbonDiagramB.point (y, e))).pts = _
  ext z
  simp [RibbonDiagramB.point, Boundary.tensor, Boundary.movePt, Block.app_rect, Block.lin_rect,
    Block.lHalf, Block.rHalf]
  norm_num [or_comm]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The centres of the blocks of an inverse crossing run along mirrored lanes. -/
theorem tube_crossInv (s : ℝ) :
    Block.tube (Block.cross Block.back Block.lHalf Block.rHalf) (1 / 2, 1 / 2, s) =
        (1 - (braidLine 1 s).1, (braidLine 1 s).2.1, s) ∧
      Block.tube (Block.cross Block.front Block.rHalf Block.lHalf) (1 / 2, 1 / 2, s) =
        (1 - (braidLine (-1) s).1, (braidLine (-1) s).2.1, s) ∧
      (Block.cross Block.back Block.lHalf Block.rHalf s).lin (1, 0) = (braidScale s, 0) ∧
      (Block.cross Block.front Block.rHalf Block.lHalf s).lin (1, 0) = (braidScale s, 0) := by
  simp only [Block.tube, Block.cross, Block.slide3, Block.front, Block.back, Block.lHalf,
    Block.rHalf, Block.comp_rect, braidLine, braidScale]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ rfl), Prod.ext ?_ (Prod.ext ?_ rfl), Prod.ext ?_ ?_,
    Prod.ext ?_ ?_⟩ <;>
  · simp only [Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd, Block.rect,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    ring

/-- **Mirrored lanes which cross** sweep out the figure of an inverse crossing. -/
theorem figure_mirror_crossLanes (x y : C) (d e : Bool) :
    (RibbonDiagramB.crossingInv (.of (x, d)) (.of (y, e)) : RibbonDiagramB C _ _).figure =
      (Lanes.crossLanes.mirror.tracks ![y, x] ![e, d]).figure := by
  set T := Lanes.crossLanes.mirror.tracks ![y, x] ![e, d] with hT
  have hc : ∀ (i : Fin 2) (s : ℝ), T.curve i s =
      (1 - (braidLine (![1, -1] i) s).1, (braidLine (![1, -1] i) s).2.1, s) := fun i s => rfl
  have hlin : ∀ (t w : ℝ) (u : ℝ × ℝ × ℝ),
      w • (braidScale t, (0 : ℝ), (0 : ℝ)) + u = (w * braidScale t) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
        + u := fun t w u => by simp
  have hP : ∀ (a : C) (b : Bool), (RibbonDiagramB.boundary (.of (a, b))).pts =
      {((1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ)), a, b)} := fun a b => rfl
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · show z ∈ ((RibbonDiagramB.boundary (.of (y, e))).tubeFigure _).1 ∪
      ((RibbonDiagramB.boundary (.of (x, d))).tubeFigure _).1 ↔ _
    have h1 := Boundary.mem_tubeFigure_of_pts_eq_singleton (hP y e)
      (Block.contDiff_slide3 _ _ _ _ :
        ContDiff ℝ ∞ (Block.cross Block.back Block.lHalf Block.rHalf))
      (γ := T.curve 0) (fun s => (tube_crossInv s).1.trans (hc 0 s).symm)
      (fun s => (tube_crossInv s).2.2.1) z
    have h2 := Boundary.mem_tubeFigure_of_pts_eq_singleton (hP x d)
      (Block.contDiff_slide3 _ _ _ _ :
        ContDiff ℝ ∞ (Block.cross Block.front Block.rHalf Block.lHalf))
      (γ := T.curve 1) (fun s => (tube_crossInv s).2.1.trans (hc 1 s).symm)
      (fun s => (tube_crossInv s).2.2.2) z
    refine (or_congr h1 h2).trans ?_
    simp only [MovingPoints.figure, mem_ofPred_eq, ← MovingPoints.deriv_curve, hlin]
    constructor
    · rintro (⟨s, hs, a, ha, b, hb, w, rfl⟩ | ⟨s, hs, a, ha, b, hb, w, rfl⟩)
      · exact ⟨0, s, hs, a, ha, b * braidScale s, mul_pos hb (braidScale_pos s), w, by
          simp [T, MovingPoints.normal, Lanes.tracks]⟩
      · exact ⟨1, s, hs, a, ha, b * braidScale s, mul_pos hb (braidScale_pos s), w, by
          simp [T, MovingPoints.normal, Lanes.tracks]⟩
    · rintro ⟨i, s, hs, a, ha, b, hb, w, rfl⟩
      have hp := braidScale_pos s
      fin_cases i
      · exact Or.inl ⟨s, hs, a, ha, b / braidScale s, div_pos hb hp, w, by
          simp [T, div_mul_cancel₀ _ hp.ne', MovingPoints.normal, Lanes.tracks]⟩
      · exact Or.inr ⟨s, hs, a, ha, b / braidScale s, div_pos hb hp, w, by
          simp [T, div_mul_cancel₀ _ hp.ne', MovingPoints.normal, Lanes.tracks]⟩
  · show ((RibbonDiagramB.boundary (.of (y, e))).tubeFigure _).2 ∪
      ((RibbonDiagramB.boundary (.of (x, d))).tubeFigure _).2 = ∅
    rw [Boundary.tubeFigure_snd, Boundary.tubeFigure_snd, union_self]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of lanes side by side. -/
theorem boundary_juxtapose {a b : ℕ} (L : Lanes a) (M : Lanes b) (col : Fin (a + b) → C)
    (dir : Fin (a + b) → Bool) (t : ℝ) :
    (((L.juxtapose M).tracks col dir).boundary t).pts =
      Boundary.movePt Block.lHalf '' ((L.tracks (fun i => col (Fin.castAdd b i))
          fun i => dir (Fin.castAdd b i)).boundary t).pts ∪
        Boundary.movePt Block.rHalf '' ((M.tracks (fun j => col (Fin.natAdd a j))
          fun j => dir (Fin.natAdd a j)).boundary t).pts := by
  simp only [MovingPoints.boundary, Lanes.tracks, ← range_comp]
  ext z
  simp only [mem_range, mem_union, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by
        simp [Boundary.movePt, Lanes.juxtapose, Block.lHalf, Block.lin_rect]⟩
    | right j => exact Or.inr ⟨j, by
        simp [Boundary.movePt, Lanes.juxtapose, Block.rHalf, Block.lin_rect]⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd b i, by
        simp [Boundary.movePt, Lanes.juxtapose, Block.lHalf, Block.lin_rect]⟩
    · exact ⟨Fin.natAdd a j, by
        simp [Boundary.movePt, Lanes.juxtapose, Block.rHalf, Block.lin_rect]⟩

end IsLaned

end DefectTQFT.FRS

end
