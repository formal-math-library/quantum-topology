import Canon.Bridge.Proofs.Skein.Ribbon.CrossingPaths
import Canon.Bridge.Proofs.Skein.Ribbon.SliceCores

/-!
# The figure of a crossing slice

The middle part of the figure of a slice with a crossing consists of two graphs over the height
between the walls. They show the crossing: they change places once, the strand from the lower left
being nearer to the viewer exactly if the flag says so.

## Main results

* `RibbonSkein.OtherBridge.isMiddle_crossing`, `figureCores_middle_crossing`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle CouponColour)
open RibbonGraphB (outward)
open RibbonDiagramB.OtherBridge (generatorExpression)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {a b : ℝ}

/-- The first coordinate of the strand `i` in a slice with a crossing. -/
def crossMiddleX (o : Bool) (i : Fin 2) : ℝ → ℝ := wrapPath (1 / 2) (crossStrandX o i) (1 / 2)

/-- The second coordinate of the strand `i` in a slice with a crossing after `L` strands. -/
def crossMiddleY (L : ℕ) (i : Fin 2) : ℝ → ℝ :=
  wrapPath (rowPos (L + i)) (fun u => 1 / 2 + 1 / 4 * crossStrandY i u)
    (rowPos (L + Equiv.swap (0 : Fin 2) 1 i))

theorem isFlatPath_crossMiddleX (o : Bool) (i : Fin 2) : IsFlatPath (crossMiddleX o i) :=
  (isFlatPath_crossStrandX o i).wrap _ _

theorem isFlatPath_crossMiddleY (L : ℕ) (i : Fin 2) : IsFlatPath (crossMiddleY L i) :=
  ((isFlatPath_crossStrandY i).comp_affine _ _).wrap _ _

/-- The strands of a crossing are in one order before the height of the change and in the other
after it, and there one of them is nearer to the viewer. -/
theorem crossMiddleY_order (L : ℕ) (t : ℝ) :
    (t < 21 / 32 → crossMiddleY L 0 t < crossMiddleY L 1 t) ∧
      (21 / 32 < t → crossMiddleY L 1 t < crossMiddleY L 0 t) ∧
        crossMiddleY L 0 (21 / 32) = crossMiddleY L 1 (21 / 32) := by
  have hflat : ∀ i, IsFlatPath fun u => 1 / 2 + 1 / 4 * crossStrandY i u :=
    fun i => (isFlatPath_crossStrandY i).comp_affine _ _
  have hr : rowPos L < rowPos (L + 1) := rowPos_strictMono (Nat.lt_succ_self L)
  simp only [crossMiddleY, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_zero,
    Fin.val_one, add_zero]
  refine ⟨fun ht => ?_, fun ht => ?_, ?_⟩
  · rcases le_or_gt t (1 / 2) with h | h
    · rw [wrapPath_of_le (hflat 0) h, wrapPath_of_le (hflat 1) h]
      exact slidePath_lt hr (by linarith [(crossStrandY_lt_iff 0).1 (by norm_num)]) _
    · rw [wrapPath_of_mem ⟨h.le, by linarith⟩, wrapPath_of_mem ⟨h.le, by linarith⟩]
      linarith [(crossStrandY_lt_iff (4 * t - 2)).1 (by linarith)]
  · rcases le_or_gt t (3 / 4) with h | h
    · rw [wrapPath_of_mem ⟨by linarith, h⟩, wrapPath_of_mem ⟨by linarith, h⟩]
      linarith [(crossStrandY_lt_iff (4 * t - 2)).2.1 (by linarith)]
    · rw [wrapPath_of_ge (hflat 0) h.le, wrapPath_of_ge (hflat 1) h.le]
      exact slidePath_lt (by linarith [(crossStrandY_lt_iff 1).2.1 (by norm_num)]) hr _
  · rw [wrapPath_of_mem ⟨by norm_num, by norm_num⟩, wrapPath_of_mem ⟨by norm_num, by norm_num⟩,
      show (4 * (21 / 32) - 2 : ℝ) = 5 / 8 by norm_num, (crossStrandY_lt_iff 0).2.2]

theorem crossMiddleX_middle (o : Bool) (i : Fin 2) :
    crossMiddleX o i (21 / 32) = 1 / 2 + crossPush o i := by
  rw [crossMiddleX, wrapPath_of_mem ⟨by norm_num, by norm_num⟩,
    show (4 * (21 / 32) - 2 : ℝ) = 5 / 8 by norm_num, crossStrandX_middle]

theorem crossMiddleX_mem (o : Bool) (i : Fin 2) (t : ℝ) : crossMiddleX o i t ∈ Ioo (0 : ℝ) 1 :=
  ⟨(wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _)
      (isFlatPath_crossStrandX o i) (by norm_num) (fun u _ => (crossStrandX_mem o i u).1)
      (by norm_num) t),
    (wrapPath_lt (isFlatPath_crossStrandX o i) (isFlatPath_const _) (by norm_num)
      (fun u _ => (crossStrandX_mem o i u).2) (by norm_num) t).trans_eq (wrapPath_const 1 t)⟩

/-- The strands of a crossing lie between the walls. -/
theorem crossMiddleY_between (L : ℕ) (i : Fin 2) (t : ℝ) :
    0 < crossMiddleY L i t ∧ wallLeft L t < crossMiddleY L i t ∧
      crossMiddleY L i t < wallRight (L + 2) (L + 2) t := by
  have hflat := (isFlatPath_crossStrandY i).comp_affine (1 / 2) (1 / 4)
  have hy := crossStrandY_mem i
  refine ⟨?_, ?_, ?_⟩
  · exact (wrapPath_const 0 t).symm.trans_lt (wrapPath_lt (isFlatPath_const _) hflat
      (rowPos_mem _).1 (fun u _ => by linarith [(hy u).1]) (rowPos_mem _).1 t)
  · exact wrapPath_lt (isFlatPath_const _) hflat (wall_lt_rowPos (Nat.le_add_right L _)).1
      (fun u _ => by linarith [(hy u).1]) (wall_lt_rowPos (Nat.le_add_right L _)).1 t
  · exact wrapPath_lt hflat (isFlatPath_const _) (rowPos_lt_wallRight (by omega))
      (fun u _ => by linarith [(hy u).2]) (rowPos_lt_wallRight (by omega)) t

/-- Where the strands of a crossing meet in the plane they differ in front. -/
theorem crossMiddle_ne (o : Bool) (L : ℕ) {i j : Fin 2} (h : i ≠ j) (t : ℝ) :
    crossMiddleX o i t ≠ crossMiddleX o j t ∨ crossMiddleY L i t ≠ crossMiddleY L j t := by
  rcases eq_or_ne t (21 / 32) with rfl | ht
  · left
    rw [crossMiddleX_middle, crossMiddleX_middle]
    fin_cases i <;> fin_cases j <;> cases o <;> simp_all [crossPush] <;> norm_num
  · right
    have h01 : crossMiddleY L 0 t ≠ crossMiddleY L 1 t := ht.lt_or_gt.elim
      (fun h => ((crossMiddleY_order L t).1 h).ne) fun h => ((crossMiddleY_order L t).2.1 h).ne'
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, h01, h01.symm, absurd rfl h]

variable {x : SlicedTangle.Slice κ Coupon} {p q : TangleEnd κ} {o : Bool}

/-- **The middle part of a crossing.** -/
theorem isMiddle_crossing (hab : a < b) (hx : x.gen = .crossing p q o) :
    IsMiddle x a b (fun i => graphCurve (crossMiddleX o i) (crossMiddleY x.left.length i))
      (fun _ => Icc 0 1) (fun i => outward (![p, q] i).2) (fun i => (![p, q] i).1) ∅ := by
  set L := x.left.length
  have hlen : x.gen.src.length = 2 ∧ x.gen.tgt.length = 2 := by rw [hx]; exact ⟨rfl, rfl⟩
  have hdX : ∀ i, Differentiable ℝ (crossMiddleX o i) := fun i =>
    (isFlatPath_crossMiddleX o i).contDiff.differentiable (by simp)
  have hdY : ∀ i, Differentiable ℝ (crossMiddleY L i) := fun i =>
    (isFlatPath_crossMiddleY L i).contDiff.differentiable (by simp)
  have hinj : ∀ i j : Fin 2, ∀ s t : ℝ, graphCurve (crossMiddleX o i) (crossMiddleY L i) s =
      graphCurve (crossMiddleX o j) (crossMiddleY L j) t → i = j ∧ s = t := by
    intro i j s t e
    obtain rfl : s = t := congrArg (fun w => w.2.2) e
    refine ⟨by_contra fun hij => ?_, rfl⟩
    rcases crossMiddle_ne o L hij s with h | h
    exacts [h (congrArg Prod.fst e), h (congrArg (fun w => w.2.1) e)]
  refine
    { contDiff := fun i =>
        contDiff_graphCurve (isFlatPath_crossMiddleX o i).contDiff (isFlatPath_crossMiddleY L
            i).contDiff
      interval := fun _ => ⟨0, 1, zero_lt_one, rfl⟩
      sign_ne_zero := fun i => by cases (![p, q] i).2 <;> simp [outward]
      regular := fun i u _ => Or.inr (by simp [(hasDerivAt_graphCurve (hdX i u) (hdY i u)).deriv])
      injective := fun i j s _ t _ e => hinj i j s t e
      height := fun i u hu => hu
      between := fun i u _ => ?_
      coupons := fun e he => absurd he (notMem_empty e)
      elementary := ?_
      bottom := ?_
      top := ?_
      face := fun i => ⟨0, left_mem_Icc.2 zero_le_one, Or.inl rfl⟩ }
  · rw [hlen.1, hlen.2]
    exact ⟨crossMiddleX_mem o i u, crossMiddleY_between L i u⟩
  · rw [hx]
    have hba : 0 < b - a := sub_pos.2 hab
    have hγ : IsArcFamily (fun i => slabChart a b ∘ graphCurve (crossMiddleX o i) (crossMiddleY L
        i))
        (fun _ => Icc 0 1) fun i => outward (![p, q] i).2 := by
      refine ⟨fun i => contDiff_slabChart.comp (contDiff_graphCurve
        (isFlatPath_crossMiddleX o i).contDiff (isFlatPath_crossMiddleY L i).contDiff),
        fun _ => ⟨0, 1, zero_lt_one, rfl⟩, fun i => ?_, fun i u _ => Or.inr ?_,
        fun i j s _ t _ e => hinj i j s t (slabChart_injective hab e)⟩
      · cases (![p, q] i).2 <;> simp [outward]
      · rw [deriv_slabChart_comp a b (hasDerivAt_graphCurve (hdX i u) (hdY i u)).differentiableAt,
          (hasDerivAt_graphCurve (hdX i u) (hdY i u)).deriv, slabLinear_apply]
        simp [hba.ne']
    have ht : ∀ y, ((y - a) / (b - a) < 21 / 32 ↔ y < a + 21 / 32 * (b - a)) ∧
        (21 / 32 < (y - a) / (b - a) ↔ a + 21 / 32 * (b - a) < y) := fun y => by
      constructor
      · rw [div_lt_iff₀ hba]; constructor <;> intro h <;> linarith
      · rw [lt_div_iff₀ hba]; constructor <;> intro h <;> linarith
    refine ⟨rfl, _, a + 21 / 32 * (b - a), ⟨by linarith, by linarith⟩,
      isStrands_graphs hab hdX hdY hγ, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
    · have := (crossMiddleY_order L ((y - a) / (b - a))).1 ((ht y).1.2 hy.2)
      simp [heightCurve, slabChart, graphCurve]
      linarith
    · have := (crossMiddleY_order L ((y - a) / (b - a))).2.1 ((ht y).2.2 hy.1)
      simp [heightCurve, slabChart, graphCurve]
      linarith
    · simp [heightCurve, slabChart, graphCurve, hba.ne', (crossMiddleY_order L 0).2.2]
    · cases o <;>
        simp [heightCurve, slabChart, graphCurve, hba.ne', crossMiddleX_middle, crossPush]
  · rw [hx, show (SlicedTangle.Generator.crossing p q o : SlicedTangle.Generator κ Coupon).src =
      [p, q] from rfl]
    refine isRowBand_graphs (s := [p, q]) (Equiv.refl (Fin 2)) (fun i => by fin_cases i <;> rfl)
        hdX hdY
      (Icc_subset_Icc le_rfl (by norm_num)) (uniqueDiffOn_Icc (by norm_num)) (fun i t ht => ?_)
      fun i t ht => ?_
    · show crossMiddleX o i t = 1 / 2
      rw [crossMiddleX, wrapPath_of_le (isFlatPath_crossStrandX o i) (by linarith [ht.2]),
        slidePath_of_le (by linarith [ht.2])]
    · show crossMiddleY L i t = rowPos (L + i)
      rw [crossMiddleY, wrapPath_of_le ((isFlatPath_crossStrandY i).comp_affine _ _)
        (by linarith [ht.2]), slidePath_of_le (by linarith [ht.2])]
  · rw [hx, show (SlicedTangle.Generator.crossing p q o : SlicedTangle.Generator κ Coupon).tgt =
      [q, p] from rfl]
    refine isRowBand_graphs (s := [q, p]) (Equiv.swap (0 : Fin 2) 1) (fun i => by fin_cases i <;>
        rfl) hdX hdY
      (Icc_subset_Icc (by norm_num) le_rfl) (uniqueDiffOn_Icc (by norm_num)) (fun i t ht => ?_)
      fun i t ht => ?_
    · show crossMiddleX o i t = 1 / 2
      rw [crossMiddleX, wrapPath_of_ge (isFlatPath_crossStrandX o i) (by linarith [ht.1]),
        slidePath_of_ge (by linarith [ht.1])]
    · show crossMiddleY L i t = rowPos (L + Equiv.swap (0 : Fin 2) 1 i)
      rw [crossMiddleY, wrapPath_of_ge ((isFlatPath_crossStrandY i).comp_affine _ _)
        (by linarith [ht.1]), slidePath_of_ge (by linarith [ht.1])]

section Figure

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V] {x : SlicedTangle.Slice V (CouponColour V)}
  {p q : TangleEnd V} {o : Bool}

/-- The middle part of the figure of a slice with a crossing consists of the two graphs. -/
theorem figureCores_middle_crossing (hx : x.gen = .crossing p q o) :
    figureCores (middleFigure x) = (⋃ i : Fin 2, arcCores (graphCurve (crossMiddleX o i)
        (crossMiddleY x.left.length i)) (Icc 0 1) (outward (![p, q] i).2) (![p, q] i).1) ∧
      IsFramedByFirst (middleFigure x) ∧ (middleFigure x).2 = ∅ := by
  rw [middleFigure, hx]
  have hend : ∀ i : Fin 2, crossStrandX o i 0 = 1 / 2 ∧ crossStrandX o i 1 = 1 / 2 :=
    fun i => ⟨wrapPath_zero (isFlatPath_crossX _) _ _, wrapPath_one (isFlatPath_crossX _) _ _⟩
  have hendY : ∀ i : Fin 2, crossStrandY i 0 = rowPos i ∧
      crossStrandY i 1 = rowPos (Equiv.swap (0 : Fin 2) 1 i) := fun i => by
    fin_cases i <;>
      exact ⟨wrapPath_zero (isFlatPath_crossY _ _) _ _, wrapPath_one (isFlatPath_crossY _ _) _ _⟩
  have h : HasGraphs (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length [p, q] [q, p]
      (generatorExpression (.crossing p q o : SlicedTangle.Generator V (CouponColour V))).figure)
      [p, q].get (crossMiddleX o) (crossMiddleY x.left.length) :=
    HasGraphs.placed (s := [p, q]) (t := [q, p]) (hasGraphs_crossing p q o)
      (Equiv.swap (0 : Fin 2) 1)
      (fun i => by fin_cases i <;> rfl) hend hendY _ _ _ _
  refine ⟨h.cores.trans (iUnion_congr fun i => ?_), h.framed, h.coupons⟩
  fin_cases i <;> rfl

end Figure

end RibbonSkein.OtherBridge
