/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Columns read level by level

A point of space is read in a column by its height, rescaled, and by two independent linear forms
of its shifted horizontal place, the forms and the shift depending on the height; the first form,
the depth, may be corrected by a function of the second and of the height.  Such a reading is a
positive diffeomorphism of space, so its inverse is a chart of a column, whose horizontal slices
are horizontal slices of space.

## Main definitions

* `DefectTQFT.MoveBall.ColumnShape`: the data of a reading.
* `DefectTQFT.MoveBall.ColumnShape.read`, `DefectTQFT.MoveBall.ColumnShape.chart`: the reading
  and its inverse.

## Main results

* `DefectTQFT.MoveBall.ColumnShape.isSpaceChart_chart`: the chart.
-/

open Set RibbonGraphB
open LatticeConjectures.Skein (IsPositiveMap IsSpaceChart)
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.MoveBall

/-- **The shape of a column read level by level.** -/
structure ColumnShape where
  /-- The form of the depth at a height. -/
  front : ℝ → ℝ × ℝ
  /-- The form of the place from left to right at a height. -/
  across : ℝ → ℝ × ℝ
  /-- The shift of the horizontal plane at a height. -/
  shift : ℝ → ℝ × ℝ
  /-- The correction of the depth at a place from left to right and a height. -/
  depth : ℝ × ℝ → ℝ
  /-- The height in the column. -/
  level : ℝ → ℝ
  contDiff_front : ContDiff ℝ ∞ front
  contDiff_across : ContDiff ℝ ∞ across
  contDiff_shift : ContDiff ℝ ∞ shift
  contDiff_depth : ContDiff ℝ ∞ depth
  contDiff_level : ContDiff ℝ ∞ level
  det_pos : ∀ z, 0 < (front z).1 * (across z).2 - (front z).2 * (across z).1
  deriv_level_pos : ∀ z, 0 < deriv level z
  level_surjective : Function.Surjective level

namespace ColumnShape

variable (S : ColumnShape)

/-- The place from left to right of a point. -/
def sidePlace (x : ℝ × ℝ × ℝ) : ℝ :=
  (S.across x.2.2).1 * (x.1 - (S.shift x.2.2).1) +
    (S.across x.2.2).2 * (x.2.1 - (S.shift x.2.2).2)

/-- **A point of space read in the column.** -/
def read (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((S.front x.2.2).1 * (x.1 - (S.shift x.2.2).1) +
      (S.front x.2.2).2 * (x.2.1 - (S.shift x.2.2).2) + S.depth (S.sidePlace x, x.2.2),
    S.sidePlace x, S.level x.2.2)

theorem strictMono_level : StrictMono S.level :=
  strictMono_of_deriv_pos S.deriv_level_pos

/-- The height as a homeomorphism of the line. -/
def levelHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective S.level S.strictMono_level S.level_surjective).toHomeomorph

theorem levelHomeomorph_apply (z : ℝ) : S.levelHomeomorph z = S.level z :=
  rfl

theorem level_symm (h : ℝ) : S.level (S.levelHomeomorph.symm h) = h :=
  S.levelHomeomorph.apply_symm_apply h

theorem symm_level (z : ℝ) : S.levelHomeomorph.symm (S.level z) = z :=
  S.levelHomeomorph.symm_apply_apply z

theorem contDiff_levelHomeomorph_symm : ContDiff ℝ ∞ S.levelHomeomorph.symm :=
  S.levelHomeomorph.contDiff_symm_deriv (f' := deriv S.level)
    (fun z => (S.deriv_level_pos z).ne')
    (fun z => ((S.contDiff_level.differentiable (by simp)) z).hasDerivAt) S.contDiff_level

/-- The point of a height with given forms. -/
def solve (z X Y : ℝ) : ℝ × ℝ × ℝ :=
  ((S.shift z).1 + (X * (S.across z).2 - Y * (S.front z).2) /
      ((S.front z).1 * (S.across z).2 - (S.front z).2 * (S.across z).1),
    (S.shift z).2 + (Y * (S.front z).1 - X * (S.across z).1) /
      ((S.front z).1 * (S.across z).2 - (S.front z).2 * (S.across z).1), z)

/-- **The chart of the column.** -/
def chart (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  S.solve (S.levelHomeomorph.symm q.2.2)
    (q.1 - S.depth (q.2.1, S.levelHomeomorph.symm q.2.2)) q.2.1

theorem chart_height (q : ℝ × ℝ × ℝ) : (S.chart q).2.2 = S.levelHomeomorph.symm q.2.2 :=
  rfl

theorem read_chart (q : ℝ × ℝ × ℝ) : S.read (S.chart q) = q := by
  set z := S.levelHomeomorph.symm q.2.2 with hz
  have hd := (S.det_pos z).ne'
  have hY : S.sidePlace (S.chart q) = q.2.1 := by
    simp only [sidePlace, chart, solve, ← hz, add_sub_cancel_left]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
    ring
  refine Prod.ext ?_ (Prod.ext hY (S.level_symm _))
  simp only [read, hY, chart_height, ← hz]
  simp only [chart, solve, ← hz, add_sub_cancel_left]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← eq_sub_iff_add_eq, div_eq_iff hd]
  ring

theorem chart_read (x : ℝ × ℝ × ℝ) : S.chart (S.read x) = x := by
  have hd := (S.det_pos x.2.2).ne'
  simp only [chart, read, symm_level, add_sub_cancel_right, solve, sidePlace]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    rw [← eq_sub_iff_add_eq', div_eq_iff hd]
    ring
  · dsimp only
    rw [← eq_sub_iff_add_eq', div_eq_iff hd]
    ring

theorem injective_chart : Function.Injective S.chart :=
  Function.LeftInverse.injective S.read_chart

theorem contDiff_sidePlace : ContDiff ℝ ∞ S.sidePlace := by
  have h := S.contDiff_across
  have h' := S.contDiff_shift
  unfold sidePlace
  fun_prop

theorem contDiff_read : ContDiff ℝ ∞ S.read := by
  have h := S.contDiff_front
  have h' := S.contDiff_shift
  have h'' := S.contDiff_depth
  have hl := S.contDiff_level
  have hs := S.contDiff_sidePlace
  unfold read
  fun_prop

theorem contDiff_chart : ContDiff ℝ ∞ S.chart := by
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => S.levelHomeomorph.symm q.2.2 :=
    S.contDiff_levelHomeomorph_symm.comp (by fun_prop)
  have hf := S.contDiff_front.comp hz
  have ha := S.contDiff_across.comp hz
  have hs := S.contDiff_shift.comp hz
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      q.1 - S.depth (q.2.1, S.levelHomeomorph.symm q.2.2) :=
    contDiff_fst.sub (S.contDiff_depth.comp ((contDiff_fst.comp contDiff_snd).prodMk hz))
  have hd : ∀ q : ℝ × ℝ × ℝ, (S.front (S.levelHomeomorph.symm q.2.2)).1 *
      (S.across (S.levelHomeomorph.symm q.2.2)).2 - (S.front (S.levelHomeomorph.symm q.2.2)).2 *
      (S.across (S.levelHomeomorph.symm q.2.2)).1 ≠ 0 := fun q => (S.det_pos _).ne'
  have hden := (hf.fst.mul ha.snd).sub (hf.snd.mul ha.fst)
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ hz)
  · exact hs.fst.add (((hX.mul ha.snd).sub
      ((contDiff_fst.comp contDiff_snd).mul hf.snd)).div hden hd)
  · exact hs.snd.add ((((contDiff_fst.comp contDiff_snd).mul hf.fst).sub
      (hX.mul ha.fst)).div hden hd)

theorem fderiv_read_height (x v : ℝ × ℝ × ℝ) :
    (fderiv ℝ S.read x v).2.2 = deriv S.level x.2.2 * v.2.2 := by
  have hr := (S.contDiff_read.differentiable (by simp) x).hasFDerivAt
  have hz : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h₂ : HasFDerivAt (fun y => (S.read y).2.2) _ x := hr.snd.snd
  have h₁ : HasFDerivAt (fun y : ℝ × ℝ × ℝ => S.level y.2.2) _ x :=
    (((S.contDiff_level.differentiable (by simp)) x.2.2).hasDerivAt).hasFDerivAt.comp x hz
  have e := DFunLike.congr_fun (HasFDerivAt.unique h₂ h₁) v
  simp at e
  rw [mul_comm]
  exact e

/-- The derivative of the reading along a horizontal vector. -/
theorem fderiv_read_horizontal (x : ℝ × ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ S.read x (a, b, 0) =
      ((S.front x.2.2).1 * a + (S.front x.2.2).2 * b +
          ((S.across x.2.2).1 * a + (S.across x.2.2).2 * b) *
            fderiv ℝ S.depth (S.sidePlace x, x.2.2) (1, 0),
        (S.across x.2.2).1 * a + (S.across x.2.2).2 * b, 0) := by
  set φ := (S.across x.2.2).1 * a + (S.across x.2.2).2 * b with hφ
  have hline : HasDerivAt (fun t : ℝ => x + t • ((a, b, 0) : ℝ × ℝ × ℝ)) (a, b, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b, 0) : ℝ × ℝ × ℝ)).const_add x
  have h₁ := (S.contDiff_read.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  refine h₁.unique ?_
  have haff : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hside : HasDerivAt (fun t : ℝ => S.sidePlace x + t * φ) φ 0 := haff _ _
  have hdepth : HasDerivAt (fun t : ℝ => S.depth (S.sidePlace x + t * φ, x.2.2))
      (φ * fderiv ℝ S.depth (S.sidePlace x, x.2.2) (1, 0)) 0 := by
    have := (S.contDiff_depth.differentiable (by simp)
      (S.sidePlace x, x.2.2)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hside.prodMk (hasDerivAt_const (0 : ℝ) x.2.2)) (by simp)
    refine this.congr_deriv ?_
    rw [show ((φ, 0) : ℝ × ℝ) = φ • ((1, 0) : ℝ × ℝ) by simp, map_smul, smul_eq_mul]
  refine (((haff ((S.front x.2.2).1 * (x.1 - (S.shift x.2.2).1) +
      (S.front x.2.2).2 * (x.2.1 - (S.shift x.2.2).2))
      ((S.front x.2.2).1 * a + (S.front x.2.2).2 * b)).add hdepth).prodMk
    (hside.prodMk (hasDerivAt_const (0 : ℝ) (S.level x.2.2)))).congr_of_eventuallyEq ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hs : S.sidePlace (x.1 + t * a, x.2.1 + t * b, x.2.2) = S.sidePlace x + t * φ := by
    simp only [sidePlace, hφ]
    ring
  have hx : x + t • ((a, b, 0) : ℝ × ℝ × ℝ) = (x.1 + t * a, x.2.1 + t * b, x.2.2) := by
    ext <;> simp
  simp only [Function.comp_apply, hx, read, hs, Pi.add_apply]
  refine Prod.ext ?_ rfl
  ring

/-- **The reading keeps the orientation.** -/
theorem det3_read_pos (x : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ S.read x (1, 0, 0))
    (fderiv ℝ S.read x (0, 1, 0)) (fderiv ℝ S.read x (0, 0, 1)) := by
  have h₃ := S.fderiv_read_height x (0, 0, 1)
  rw [mul_one] at h₃
  rw [S.fderiv_read_horizontal x 1 0, S.fderiv_read_horizontal x 0 1]
  simp only [det3, mul_one, mul_zero, add_zero, zero_add, h₃]
  have := mul_pos (S.det_pos x.2.2) (S.deriv_level_pos x.2.2)
  linarith

/-- **The chart is a positive map.** -/
theorem isPositiveMap_chart : IsPositiveMap S.chart univ := by
  refine ⟨S.contDiff_chart.contDiffOn, S.injective_chart.injOn, fun q _ => ?_⟩
  have hc : S.read ∘ S.chart = id := funext S.read_chart
  have he : ∀ v, fderiv ℝ S.read (S.chart q) (fderiv ℝ S.chart q v) = v := fun v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp q (S.contDiff_read.differentiable
      (by simp) _) (S.contDiff_chart.differentiable (by simp) _), hc, fderiv_id]
    rfl
  have h := det3_map (fderiv ℝ S.read (S.chart q)) (fderiv ℝ S.chart q (1, 0, 0))
    (fderiv ℝ S.chart q (0, 1, 0)) (fderiv ℝ S.chart q (0, 0, 1))
  rw [he, he, he, show det3 ((1, 0, 0) : ℝ × ℝ × ℝ) (0, 1, 0) (0, 0, 1) = 1 by simp [det3]] at h
  exact (mul_pos_iff_of_pos_left (S.det3_read_pos _)).1 (h ▸ one_pos)

/-- **The chart over the inside of a set.** -/
theorem isSpaceChart_chart (K : Set (ℝ × ℝ × ℝ)) :
    IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) S.chart
      (S.chart ⁻¹' interior K) :=
  IsPositiveMap.isSpaceChart
    ⟨S.contDiff_chart.contDiffOn, S.injective_chart.injOn,
      fun q _ => S.isPositiveMap_chart.det_pos q trivial⟩
    (isOpen_interior.preimage S.contDiff_chart.continuous)

end ColumnShape

end DefectTQFT.MoveBall

end
