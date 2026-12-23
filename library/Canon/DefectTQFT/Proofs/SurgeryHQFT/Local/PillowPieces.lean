/-
The pieces of the dual graph in the cells of the pillow.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowDrawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowSides
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.RibbonSet

/-!
# The pieces in the pillow

In the two cells of the pillow the dual graph consists of the legs over and under the plane, made
thin.  The column shows the same points, up to the time at which the last leg leaves the cube.

## Main results

* `DefectTQFT.Pillow.image_piece_layer`: the pieces of the two cells.
* `DefectTQFT.Pillow.image_cross_foot`: the crossings at the feet.
* `DefectTQFT.Pillow.image_arcs`: the arcs seen in the column.
-/

open Set Function Filter CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT

namespace DualModel

variable {C : Type u} [Category.{v} C]

theorem pieceFigure_fst (pos : Bool) (obj : Fin 4 → C) (f : Arrow C) :
    (pieceFigure pos obj f).1 = ⋃ j,
      ribbonSet (leg j) (legFraming j) (outward (pos == isUpper j)) (obj j) (Ico (0 : ℝ) 1) := by
  ext z
  simp [pieceFigure, ribbonSet]

theorem crossFigure_fst (col : C) :
    (crossFigure col).1 = ribbonSet (fun t => (0, 0, t)) (fun _ => (1, 0, 0)) 1 col {0} := by
  have h : deriv (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) 0 = (0, 0, 1) :=
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))).deriv
  ext z
  simp [crossFigure, ribbonSet, h, show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl]

end DualModel

namespace Pillow

open Flatten TetraSystem
open DualModel hiding height

variable {C : Type u}

/-! ### The legs over and under the plane -/

/-- A leg of a cell of the pillow. -/
def sideLeg (up : Bool) (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  thinning (onSide up (flatLeg j t))

/-- Its framing. -/
def sideFraming (up : Bool) (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  thinning (onSide up (flatFraming j t))

/-- The time until which a leg runs in the cube. -/
def cutEnd (j : Fin 4) : ℝ :=
  if j = 3 then topTime else 1

theorem contDiff_sideLeg (up : Bool) (j : Fin 4) : ContDiff ℝ ∞ (sideLeg up j) :=
  thinning.contDiff.comp ((onSide up).contDiff.comp (contDiff_flatLeg j))

theorem deriv_sideLeg (up : Bool) (j : Fin 4) (t : ℝ) :
    deriv (sideLeg up j) t = thinning (onSide up (deriv (flatLeg j) t)) :=
  (thinning.hasFDerivAt.comp_hasDerivAt t ((onSide up).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_flatLeg j).differentiable (by simp) t).hasDerivAt)).deriv

theorem deriv_flatLeg_foot (i : Fin 3) :
    deriv (flatLeg i.castSucc) 1 = (0, 0, -(17 / 80)) := by
  have h : flatLeg i.castSucc =ᶠ[𝓝 1] fun t =>
      (![-1 / 3, 0, 1 / 3] i, ![1 / 3, -2 / 3, 1 / 3] i, 17 / 80 * (1 - t)) :=
    (eventually_ge_nhds (show (49 / 50 : ℝ) < 1 by norm_num)).mono fun t ht =>
      (flatLeg_near_foot i ht).1
  rw [h.deriv_eq]
  exact ((hasDerivAt_const (1 : ℝ) _).prodMk ((hasDerivAt_const (1 : ℝ) _).prodMk
    (((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul _))).deriv.trans (by simp)

/-- At a foot the two sides meet. -/
theorem side_foot (up : Bool) (i : Fin 3) :
    onSide (!up) (flatLeg i.castSucc 1) = onSide up (flatLeg i.castSucc 1) ∧
      onSide (!up) (deriv (flatLeg i.castSucc) 1) =
        -onSide up (deriv (flatLeg i.castSucc) 1) ∧
      onSide (!up) (flatFraming i.castSucc 1) = onSide up (flatFraming i.castSucc 1) := by
  obtain ⟨h₁, h₂⟩ := flatLeg_near_foot i (t := 1) (by norm_num)
  rw [h₁, h₂, deriv_flatLeg_foot]
  cases up <;> simp [onSide]

theorem ribbonSet_sideLeg_foot (up : Bool) (i : Fin 3) (X : C) :
    ribbonSet (sideLeg (!up) i.castSucc) (sideFraming (!up) i.castSucc)
        (outward (!up == isUpper i.castSucc)) X {1} =
      ribbonSet (sideLeg up i.castSucc) (sideFraming up i.castSucc)
        (outward (up == isUpper i.castSucc)) X {1} := by
  obtain ⟨h₁, h₂, h₃⟩ := side_foot up i
  refine ribbonSet_singleton_eq (k := -1) (congrArg thinning h₁.symm) ?_ ?_ ?_ ?_ one_pos ?_
  · cases up <;> cases isUpper i.castSucc <;> simp [outward]
  · cases (!up) == isUpper i.castSucc <;> simp [outward]
  · cases up == isUpper i.castSucc <;> simp [outward]
  · rw [deriv_sideLeg, deriv_sideLeg, h₂, map_neg, neg_one_smul]
  · rw [one_smul, sideFraming, sideFraming, h₃]

/-! ### The formulas of the cells -/

theorem nearCell_eq_thinning (up : Bool) (i : Fin 3) :
    nearCell up i = fun p => thinning (onSide up (flatPoint i p)) := by
  funext p
  cases up <;> simp [nearCell, flatPoint, onSide, outward]

theorem isNear_leg (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsNear (footIndex j) (bary (leg j t)) := by
  rcases em (j = 3 ∨ t ≤ 23 / 25) with h | h
  · exact Or.inl (least_face_leg ht h)
  rw [not_or, not_le] at h
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from h.1)
  have hb := leg_eq_bend (show 4 / 5 ≤ t by linarith) i rfl
  have hi : footIndex i.castSucc = i := by fin_cases i <;> rfl
  refine Or.inr fun k hk => ?_
  rw [hi] at hk ⊢
  show bary (leg i.castSucc t) i.castSucc + _ < bary (leg i.castSucc t) k.castSucc
  rw [hb]
  simp [hk]
  linarith [ht.2]

theorem layer_positive (σ up : Bool) :
    (onBall σ split).positive (layer (xor σ up)) = up := by
  cases σ <;> cases up <;> rfl

/-- Near a point of a piece a cell of the pillow is read by the flattening. -/
theorem layer_eventuallyEq (σ up : Bool) {p : ℝ × ℝ × ℝ} {i : Fin 3} (hp : p ∈ openTetrahedron)
    (h : IsNear i (bary p)) :
    (onBall σ split).spaceChart (layer (xor σ up)) =ᶠ[𝓝 p]
      fun q => thinning (onSide up (flatPoint i q)) := by
  have hc : (fun q => splitCell (layer (xor σ up)) (bary q)) =ᶠ[𝓝 p] nearCell (xor σ up) i := by
    rw [splitCell_layer]
    exact pillow_eventuallyEq _ hp h
  refine ((split_eventuallyEq (layer (xor σ up)) hp).trans hc).mono fun q hq => ?_
  refine (congrFun (spaceChart_onBall σ split _) q).trans ?_
  rw [Function.comp_apply, hq, nearCell_eq_thinning]
  show onSide (!σ) (thinning _) = _
  rw [onSide_thinning, onSide_xor]
  cases σ <;> cases up <;> rfl

variable [Category.{v} C] [MonoidalCategory C]

/-- **The piece of a cell of the pillow.** -/
theorem image_piece_layer (σ up : Bool) (obj : Fin 4 → C) (f : Arrow C) :
    (Figure.map ((onBall σ split).spaceChart (layer (xor σ up))) (pieceFigure up obj f)).1 =
      ⋃ j, ribbonSet (sideLeg up j) (sideFraming up j) (outward (up == isUpper j)) (obj j)
        (Ico (0 : ℝ) 1) := by
  rw [Figure.map, pieceFigure_fst, image_iUnion]
  refine iUnion_congr fun j => ?_
  rw [image_ribbonSet_of_eventuallyEq
    (fun t _ => (contDiff_leg j).differentiable (by simp) t)
    (fun t ht => layer_eventuallyEq σ up (leg_mem_openTetrahedron j ht)
      (isNear_leg j (Ico_subset_Icc_self ht)))
    (fun t _ => (thinning.contDiff.comp ((onSide up).contDiff.comp
      (contDiff_flatPoint _))).differentiable (by simp) _)]
  congr 1
  funext t
  exact (DFunLike.congr_fun (thinning.hasFDerivAt.comp (leg j t) ((onSide up).hasFDerivAt.comp _
    ((contDiff_flatPoint _).differentiable (by simp) _).hasFDerivAt)).fderiv _)

/-- The coupon of a cell of the pillow is read in the cube. -/
theorem chart_square (σ up : Bool) (q : unitSquare) :
    (onBall σ split).spaceChart (layer (xor σ up))
        (square ((q : ℝ × ℝ).1, if up then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2)) =
      chartOn σ (1 / 2, curves.square (couponOf up) q) := by
  obtain ⟨hq, e⟩ := square_curves up q.2
  have hm : 1 / 100 < least (face (bary (square
      ((q : ℝ × ℝ).1, if up then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2)))) := by
    obtain ⟨k, hk⟩ := exists_eq_least (face (bary (square
      ((q : ℝ × ℝ).1, if up then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2))))
    rw [← hk]
    exact lt_of_lt_of_le (b := 1 / 10) (by norm_num) (tenth_le_bary_square k.castSucc hq)
  rw [(layer_eventuallyEq σ up (i := 0) (square_mem_openTetrahedron hq)
    (Or.inl hm)).self_of_nhds]
  show thinning (onSide up (flatPoint 0 _)) = _
  rw [flatPoint_eq_affine _ hm.le]
  refine Eq.trans ?_ (congrArg (chartOn σ) e)
  refine ((chartOn_readBack σ ?_).1).symm
  obtain ⟨-, -, hz, -⟩ := square_room hq
  have h₁ := hq.2.1
  have h₂ := hq.2.2
  cases up <;> simp [onSide] at hz h₁ h₂ ⊢ <;> rw [abs_le] <;>
    constructor <;> simp [cubeLevel] <;> linarith

/-- **The crossing at a foot.** -/
theorem image_cross_foot (σ up : Bool) (i : Fin 3) (h : (up == isUpper i.castSucc) = false)
    (X : C) :
    (Figure.map ((onBall σ split).spaceSew (layer (!(xor σ up)), i.castSucc)
      (layer (xor σ up), i.castSucc)) (crossFigure X)).1 =
      ribbonSet (sideLeg up i.castSucc) (sideFraming up i.castSucc)
        (outward (up == isUpper i.castSucc)) X {1} := by
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := onSide (!σ) ∘ footSew (xor σ up) i
  have hev : (onBall σ split).spaceSew (layer (!(xor σ up)), i.castSucc)
      (layer (xor σ up), i.castSucc) =ᶠ[𝓝 0] g := by
    erw [spaceSew_onBall σ split _ _]
    exact (spaceSew_foot _ _).fun_comp _
  have hg : ContDiff ℝ ∞ g := (onSide (!σ)).contDiff.comp (contDiff_footSew _ _)
  have hl : ∀ t ∈ ({0} : Set ℝ), DifferentiableAt ℝ (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) t :=
    fun t _ => by fun_prop
  show _ '' (crossFigure X).1 = _
  rw [crossFigure_fst]
  erw [image_ribbonSet_of_eventuallyEq hl
    (fun t ht => by rw [mem_singleton_iff.1 ht]; exact hev)
    (fun t _ => hg.differentiable (by simp) _)]
  obtain ⟨h₁, h₂⟩ := flatLeg_near_foot i (t := 1) (by norm_num)
  have hline : ∀ t : ℝ, g (0, 0, t) =
      thinning (onSide up (![-1 / 3, 0, 1 / 3] i, ![1 / 3, -2 / 3, 1 / 3] i, t / 4)) := fun t => by
    cases σ <;> cases up <;> fin_cases i <;> simp [g, footSew, onSide, outward, planePoint, face,
      insertNth_eq] <;> ring_nf <;> simp
  refine ribbonSet_singleton_eq (k := -(20 / 17)) (b := 2) ?_ ?_ (one_pow 2) ?_ ?_ two_pos ?_
  · show sideLeg up i.castSucc 1 = g (0, 0, 0)
    rw [hline, sideLeg, h₁]
    norm_num
  · rw [h]
    norm_num [outward]
  · rw [h]
    norm_num [outward]
  · have hd : HasDerivAt (fun t : ℝ => thinning (onSide up
        (![-1 / 3, 0, 1 / 3] i, ![1 / 3, -2 / 3, 1 / 3] i, t / 4)))
        (thinning (onSide up (0, 0, 1 / 4))) 0 :=
      thinning.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((onSide up).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) ((hasDerivAt_const (0 : ℝ) _).prodMk ((hasDerivAt_const (0 : ℝ) _).prodMk
          ((hasDerivAt_id (0 : ℝ)).div_const 4))))
    rw [deriv_sideLeg, deriv_flatLeg_foot,
      show g ∘ (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) = _ from funext hline,
      hd.deriv, ← map_smul, ← map_smul]
    congr 2
    norm_num
  · have hline' : HasDerivAt (fun r : ℝ => g (r, 0, 0))
        ((2 : ℝ) • sideFraming up i.castSucc 1) 0 := by
      have e : (fun r : ℝ => g (r, 0, 0)) = fun r => g 0 + r • (2 : ℝ) •
          sideFraming up i.castSucc 1 := by
        funext r
        rw [sideFraming, h₂]
        cases σ <;> cases up <;> fin_cases i <;> simp [g, footSew, onSide, outward, planePoint,
          face, insertNth_eq] <;> ring_nf <;> simp
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((2 : ℝ) • sideFraming up i.castSucc 1))
        |>.const_add (g 0)
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))) rfl).unique hline'

/-! ### The arcs in the column -/

theorem abs_flatLeg_le (up : Bool) {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hj : j = 3 → t ≤ topTime) : |(onSide up (flatLeg j t)).2.2| ≤ cubeLevel := by
  obtain ⟨-, -, h₀⟩ := flatLeg_room (j := j) ht
  have h : (flatLeg j t).2.2 ≤ cubeLevel := by
    by_cases h : j = 3 ∧ t = topTime
    · rw [h.1, h.2, flatLeg_top]
    · exact ((flatLeg_height ht).2 fun e => lt_of_le_of_ne (hj e) fun e' => h ⟨e, e'⟩).le
  cases up <;> simp [onSide, abs_of_nonneg h₀, h]

theorem arcTime_mem (up : Bool) {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hj : j = 3 → t ≤ topTime) : arcTime up j t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := ht
  simp only [arcTime]
  by_cases h : j = 3
  · have hT : (0 : ℝ) < topTime := by norm_num [topTime]
    have := div_le_one_of_le₀ (hj h) hT.le
    have := div_nonneg h₀ hT.le
    cases up <;> simp [h] <;> constructor <;> linarith
  · simp only [h, if_false]
    split_ifs <;> constructor <;> linarith

/-- The point of a leg on its arc. -/
theorem arc_arcTime (up : Bool) {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hj : j = 3 → t ≤ topTime) :
    arc (arcOfLeg up j) (arcTime up j t) = onSide up (flatLeg j t) ∧
      deriv (arc (arcOfLeg up j)) (arcTime up j t) =
        arcRate up j • onSide up (deriv (flatLeg j) t) ∧
      arcFraming (arcOfLeg up j) (arcTime up j t) = onSide up (flatFraming j t) := by
  obtain ⟨up', j', t', ht', hj', hr, hs, e₁, e₂, e₃⟩ :=
    arc_cases (arcOfLeg up j) (arcTime_mem up ht hj)
  rw [e₁, e₂, e₃]
  by_cases hjj : j = 3
  · obtain ⟨rfl, rfl, rfl⟩ : up = up' ∧ j = j' ∧ t = t' := by
      subst hjj
      have hT : topTime ≠ 0 := by norm_num [topTime]
      cases up <;> cases up' <;> fin_cases j' <;> simp [arcOfLeg] at hr ⊢ <;>
        simp [arcTime] at hs <;> field_simp at hs <;> linarith
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from hjj)
  obtain rfl : j' = i.castSucc := by
    cases up <;> cases up' <;> fin_cases i <;> fin_cases j' <;> simp [arcOfLeg] at hr ⊢
  by_cases hu : up' = up
  · subst hu
    obtain rfl : t = t' := by
      simp only [arcTime, hjj, if_false] at hs
      split_ifs at hs <;> linarith
    exact ⟨rfl, rfl, rfl⟩
  obtain rfl : up' = !up := by cases up <;> cases up' <;> simp at hu ⊢
  obtain ⟨rfl, rfl⟩ : t = 1 ∧ t' = 1 := by
    simp only [arcTime, hjj, if_false] at hs
    cases up <;> cases hU : isUpper i.castSucc <;> simp [hU] at hs <;>
      constructor <;> linarith [ht.2, ht'.2]
  obtain ⟨h₁, h₂, h₃⟩ := side_foot up i
  refine ⟨h₁, ?_, h₃⟩
  rw [h₂, smul_neg, ← neg_smul]
  congr 1
  cases up <;> cases hU : isUpper i.castSucc <;> simp [arcRate, hU, outward, hjj]

/-- The facts about a point of an arc in the column. -/
theorem chartOn_arc (σ : Bool) (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    chartOn σ (strand r s) = thinning (arc r s) ∧
      fderiv ℝ (chartOn σ) (strand r s) (deriv (strand r) s) = thinning (deriv (arc r) s) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, fderiv ℝ (chartOn σ) (strand r s) (framing r s) =
        b • thinning (arcFraming r s) + c • thinning (deriv (arc r) s) := by
  obtain ⟨up, j, t, ht, hj, -, -, e, -, -⟩ := arc_cases r hs
  have hq : |(arc r s).2.2| ≤ cubeLevel := e ▸ abs_flatLeg_le up ht hj
  obtain ⟨h₁, h₂⟩ := chartOn_readBack σ hq
  refine ⟨h₁, ?_, ?_⟩
  · rw [deriv_strand]
    exact h₂ _
  · obtain ⟨b, hb, c, hf⟩ := Diagram.exists_frontFraming_eq (τ := deriv (strand r))
      (ν := fun s => fderiv ℝ readBack (arc r s) (arcFraming r s)) hs (strand_front r hs).2
      (strand_front r hs).1
    refine ⟨b, hb, c, ?_⟩
    rw [framing, hf, map_add, map_smul, map_smul, deriv_strand]
    exact congrArg₂ (fun x y => b • x + c • y) (h₂ _) (h₂ _)

variable [RightRigidCategory C]

/-- **The arcs seen in the column.** -/
theorem image_arcs (σ : Bool) (X : Fin 5 → C) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (chartOn σ z.1, fderiv ℝ (chartOn σ) z.1 z.2.1, fderiv ℝ (chartOn σ) z.1 z.2.2.1,
          z.2.2.2)) '' (⋃ r, ribbonSet (strand r) (framing r) 1 (X r) (Icc 0 1)) =
      ⋃ up, ⋃ j, ribbonSet (sideLeg up j) (sideFraming up j) (outward (up == isUpper j))
        (X (arcOfLeg up j)) (Icc 0 (cutEnd j)) := by
  rw [image_iUnion]
  have hd : ∀ r s, HasDerivAt (chartOn σ ∘ strand r)
      (fderiv ℝ (chartOn σ) (strand r s) (deriv (strand r) s)) s := fun r s =>
    ((contDiff_chartOn σ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((contDiff_strand r).differentiable (by simp) s).hasDerivAt
  have hpos : ∀ (up : Bool) (j : Fin 4), 0 < arcRate up j * outward (up == isUpper j) := by
    intro up j
    have hT : (0 : ℝ) < if j = 3 then topTime else 2 := by split_ifs <;> norm_num [topTime]
    rw [arcRate, mul_right_comm]
    refine mul_pos ?_ hT
    cases up == isUpper j <;> norm_num [outward]
  have hout : ∀ (up : Bool) (j : Fin 4), outward (up == isUpper j) ^ 2 = 1 := fun up j => by
    cases up == isUpper j <;> norm_num [outward]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨r, hz⟩
    rw [image_ribbonSet (fun s _ => (contDiff_strand r).differentiable (by simp) s)
      (fun s _ => (contDiff_chartOn σ).differentiable (by simp) _)] at hz
    obtain ⟨s, hs, a, ha, b, hb, c, rfl⟩ := hz
    obtain ⟨h₁, h₂, b₀, hb₀, c₀, h₃⟩ := chartOn_arc σ r hs
    obtain ⟨up, j, t, ht, hj, rfl, rfl, e₁, e₂, e₃⟩ := arc_cases r hs
    refine ⟨up, j, mem_ribbonSet_of_eq (γ := chartOn σ ∘ strand (arcOfLeg up j))
      (ν := fun u => fderiv ℝ (chartOn σ) (strand _ u) (framing (arcOfLeg up j) u))
      (t := arcTime up j t) (k := arcRate up j) ⟨ht.1, ?_⟩ ?_ ?_ (hout up j) ?_ hb₀
      (c' := c₀ * arcRate up j) ?_ ha hb rfl⟩
    · simp only [cutEnd]
      split_ifs with h3
      exacts [hj h3, ht.2]
    · rw [Function.comp_apply, h₁, e₁, sideLeg]
    · rw [mul_one]
      exact hpos up j
    · rw [(hd _ _).deriv, h₂, e₂, map_smul, deriv_sideLeg]
    · rw [h₃, e₂, e₃, map_smul, smul_smul, sideFraming, deriv_sideLeg]
  · rintro ⟨up, j, t, ⟨h₀, h₁⟩, a, ha, b, hb, c, rfl⟩
    have hc : cutEnd j ≤ 1 := by
      simp only [cutEnd]
      split_ifs
      exacts [topTime_mem.2, le_rfl]
    have hj : j = 3 → t ≤ topTime := fun h => by simpa [cutEnd, h] using h₁
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h₀, h₁.trans hc⟩
    obtain ⟨e₁, e₂, e₃⟩ := arc_arcTime up ht hj
    obtain ⟨k₁, k₂, b₀, hb₀, c₀, k₃⟩ := chartOn_arc σ (arcOfLeg up j) (arcTime_mem up ht hj)
    refine ⟨arcOfLeg up j, ?_⟩
    rw [image_ribbonSet (fun s _ => (contDiff_strand _).differentiable (by simp) s)
      (fun s _ => (contDiff_chartOn σ).differentiable (by simp) _)]
    have hk : arcRate up j ≠ 0 := fun h0 => by have := hpos up j; simp [h0] at this
    have hkd := hpos up j
    refine mem_ribbonSet_of_eq (γ := sideLeg up j) (ν := sideFraming up j) (t := t)
      (k := (arcRate up j)⁻¹) (arcTime_mem up ht hj) ?_ ?_ (one_pow 2) ?_
      (inv_pos.2 hb₀) (c' := -(c₀ / b₀)) ?_ ha hb rfl
    · rw [Function.comp_apply, k₁, e₁, sideLeg]
    · rw [mul_one]
      have : (arcRate up j)⁻¹ * outward (up == isUpper j) =
          (arcRate up j * outward (up == isUpper j)) / arcRate up j ^ 2 := by
        field_simp
      rw [this]
      exact div_pos hkd (by positivity)
    · rw [(hd _ _).deriv, k₂, e₂, map_smul, smul_smul, inv_mul_cancel₀ hk, one_smul, deriv_sideLeg]
    · rw [(hd _ _).deriv, k₂, k₃, e₃, e₂, sideFraming, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ hb₀.ne', one_smul, add_assoc, ← add_smul]
      rw [show b₀⁻¹ * c₀ + -(c₀ / b₀) = 0 by ring, zero_smul, add_zero]

end Pillow

end DefectTQFT

end
