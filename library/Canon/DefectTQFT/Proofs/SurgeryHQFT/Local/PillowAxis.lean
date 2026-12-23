/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Topology/Order/IntermediateValue.lean
  Copyright (c) 2021 Yury Kudryashov. Authors: Yury Kudryashov, Alistair Tucker, Wen Yang
-/
/-
The dual graph of the pillow on the vertical through the barycentre.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowPieces
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily

/-!
# The vertical through the barycentre

Near the face in question the dual graphs of both systems run on the vertical through its
barycentre: the end of the leg of the base, the crossing of the seam, the ends of the last legs
of the pillow and the straight ribbons of the column above and below the cube.  The rest of the
piece of the base lies under the column.

## Main definitions

* `DefectTQFT.Pillow.axisSet`: coloured points of the vertical, directed upwards.
* `DefectTQFT.Pillow.colouredAxis`: those with one colour above the plane and one below.
* `DefectTQFT.Pillow.underMap`: the cell of the base under the column.

## Main results

* `DefectTQFT.Pillow.image_base`: the piece of the base.
* `DefectTQFT.Pillow.image_cylinders`: the straight ribbons of the column.
-/

open Set Function Filter CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology
open DGGPR.Spanning (shift columnSlab)

universe v u

noncomputable section

namespace DefectTQFT.Pillow

open Flatten TetraSystem
open DualModel hiding height

variable {C : Type u}

/-- The coloured points of the vertical over the times `I`, directed upwards and framed towards
the depth. -/
def axisSet (X : C) (I : Set ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ w ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ((0, 0, w), (0, 0, a), (b, 0, c), X)}

theorem axisSet_union (X : C) (I J : Set ℝ) :
    axisSet X (I ∪ J) = axisSet X I ∪ axisSet X J := by
  ext z
  constructor
  · rintro ⟨w, hw | hw, h⟩
    exacts [Or.inl ⟨w, hw, h⟩, Or.inr ⟨w, hw, h⟩]
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    exacts [⟨w, Or.inl hw, h⟩, ⟨w, Or.inr hw, h⟩]

theorem fst_mem_of_mem_axisSet {X : C} {I : Set ℝ} {z} (h : z ∈ axisSet X I) :
    z.1.2.2 ∈ I := by
  obtain ⟨w, hw, a, -, b, -, c, rfl⟩ := h
  exact hw

/-- A framed curve on the vertical. -/
theorem ribbonSet_eq_axisSet {γ ν : ℝ → ℝ × ℝ × ℝ} {d : ℝ} {X : C} {I : Set ℝ} (f f' : ℝ → ℝ)
    (h : ∀ t ∈ I, γ t = (0, 0, f t) ∧ deriv γ t = (0, 0, f' t) ∧ 0 < f' t * d ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, ν t = (b, 0, c)) :
    ribbonSet γ ν d X I = axisSet X (f '' I) := by
  ext z
  constructor
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨e, e', hd, b', hb', c', hn⟩ := h t ht
    refine ⟨f t, mem_image_of_mem f ht, a * (f' t * d), mul_pos ha hd, b * b', mul_pos hb hb',
      b * c' + c * f' t, ?_⟩
    rw [e, e', hn]
    simp [mul_comm, mul_left_comm]
  · rintro ⟨-, ⟨t, ht, rfl⟩, a, ha, b, hb, c, rfl⟩
    obtain ⟨e, e', hd, b', hb', c', hn⟩ := h t ht
    have hf : f' t ≠ 0 := fun h0 => by simp [h0] at hd
    have hd0 : d ≠ 0 := fun h0 => by simp [h0] at hd
    refine ⟨t, ht, a / (f' t * d), div_pos ha hd, b / b', div_pos hb hb',
      (c - b / b' * c') / f' t, ?_⟩
    rw [e, e', hn]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero,
      div_mul_cancel₀ _ hb'.ne', div_mul_cancel₀ _ hf]
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext
      (Prod.ext rfl (Prod.ext rfl ?_)) rfl))
    · field_simp
    · ring

theorem image_Ico_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) : f '' Ico a b = Ico (f a) (f b) := by
  refine (Subset.antisymm ?_ (intermediate_value_Ico hab hc))
  rintro - ⟨t, ht, rfl⟩
  exact ⟨hm.monotoneOn (left_mem_Icc.2 hab) (Ico_subset_Icc_self ht) ht.1,
    hm (Ico_subset_Icc_self ht) (right_mem_Icc.2 hab) ht.2⟩

theorem image_Ioc_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) : f '' Ioc a b = Ioc (f a) (f b) := by
  refine (Subset.antisymm ?_ (intermediate_value_Ioc hab hc))
  rintro - ⟨t, ht, rfl⟩
  exact ⟨hm (left_mem_Icc.2 hab) (Ioc_subset_Icc_self ht) ht.1,
    hm.monotoneOn (Ioc_subset_Icc_self ht) (right_mem_Icc.2 hab) ht.2⟩

theorem onSide_axis (σ : Bool) (a w : ℝ) :
    onSide (!σ) (a, 0, w) = (a, 0, outward (!σ) * w) := by
  cases σ <;> simp [onSide, outward]

/-! ### The parts of the vertical -/

/-- The height on the vertical at which the piece of the base comes to it. -/
def axisStart : ℝ :=
  -17 / 2400

/-- The top of the slab on the vertical. -/
def slabTop : ℝ :=
  thin * profile 2

/-- The part of the vertical in the column outside the cube. -/
def cylinderHeights : Set ℝ :=
  Ioc (-(3 * thin * cubeLevel)) (-(thin * cubeLevel)) ∪ Ico (thin * cubeLevel) slabTop

/-- The part of the vertical that the two dual graphs have outside the column. -/
def restHeights : Set ℝ :=
  Icc axisStart (-(3 * thin * cubeLevel)) ∪ Ico slabTop (thin / 3)

/-- The part of the vertical that the two dual graphs have outside the cube. -/
def outerHeights : Set ℝ :=
  Icc axisStart (-(thin * cubeLevel)) ∪ Ico (thin * cubeLevel) (thin / 3)

/-- A set of heights mirrored or not. -/
def mirrorHeights (σ : Bool) (I : Set ℝ) : Set ℝ :=
  (fun w => outward (!σ) * w) '' I

theorem mirrorHeights_union (σ : Bool) (I J : Set ℝ) :
    mirrorHeights σ (I ∪ J) = mirrorHeights σ I ∪ mirrorHeights σ J :=
  image_union _ _ _

/-- The coloured points of the vertical over the heights `I`, mirrored or not, in the colour
`E true` above the plane and `E false` elsewhere. -/
def colouredAxis (σ : Bool) (E : Bool → C) (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  axisSet (E false) (mirrorHeights σ (I ∩ Iic 0)) ∪ axisSet (E true) (mirrorHeights σ (I ∩ Ioi 0))

theorem colouredAxis_union (σ : Bool) (E : Bool → C) (I J : Set ℝ) :
    colouredAxis σ E (I ∪ J) = colouredAxis σ E I ∪ colouredAxis σ E J := by
  simp only [colouredAxis, union_inter_distrib_right, mirrorHeights_union, axisSet_union]
  exact union_union_union_comm _ _ _ _

theorem colouredAxis_const (σ : Bool) (X : C) (I : Set ℝ) :
    colouredAxis σ (fun _ => X) I = axisSet X (mirrorHeights σ I) := by
  rw [colouredAxis, ← axisSet_union, ← mirrorHeights_union, ← inter_union_distrib_left,
    Iic_union_Ioi, inter_univ]

theorem colouredAxis_of_nonpos (σ : Bool) (E : Bool → C) {I : Set ℝ} (h : ∀ w ∈ I, w ≤ 0) :
    colouredAxis σ E I = axisSet (E false) (mirrorHeights σ I) := by
  rw [colouredAxis, inter_eq_left.2 (show I ⊆ Iic 0 from h),
    eq_empty_of_forall_notMem (s := I ∩ Ioi 0) fun w hw => hw.2.not_ge (h w hw.1)]
  simp [mirrorHeights, axisSet]

theorem colouredAxis_of_pos (σ : Bool) (E : Bool → C) {I : Set ℝ} (h : ∀ w ∈ I, 0 < w) :
    colouredAxis σ E I = axisSet (E true) (mirrorHeights σ I) := by
  rw [colouredAxis, inter_eq_left.2 (show I ⊆ Ioi 0 from h),
    eq_empty_of_forall_notMem (s := I ∩ Iic 0) fun w hw => hw.2.not_gt (h w hw.1)]
  simp [mirrorHeights, axisSet]

theorem exists_of_mem_colouredAxis {σ : Bool} {E : Bool → C} {I : Set ℝ} {z}
    (h : z ∈ colouredAxis σ E I) : ∃ w ∈ I, z.1.2.2 = outward (!σ) * w := by
  rcases h with h | h <;> obtain ⟨w, hw, e⟩ := fst_mem_of_mem_axisSet h <;>
    exact ⟨w, hw.1, e.symm⟩

theorem profile_values : profile (-1) = -(3 * cubeLevel) ∧ profile 0 = -cubeLevel ∧
    profile 1 = cubeLevel ∧ cubeLevel < profile 2 ∧ profile 2 < 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [profile_of_le (by norm_num)]
    ring
  · rw [profile_of_le (by norm_num)]
    ring
  · rw [profile_of_le le_rfl]
    ring
  · have h := strictMono_profile (show (1 : ℝ) < 2 by norm_num)
    rwa [profile_of_le le_rfl, show 2 * cubeLevel * (1 - 1 / 2) = cubeLevel by ring] at h
  · linarith [profile_lt (show (2 : ℝ) < 9 / 4 by norm_num)]

theorem restHeights_union : restHeights ∪ cylinderHeights = outerHeights := by
  obtain ⟨-, -, -, h₁, h₂⟩ := profile_values
  have hc : (0 : ℝ) < cubeLevel := by norm_num [cubeLevel]
  have ht : (0 : ℝ) < thin := by norm_num [thin]
  have a₁ : axisStart ≤ -(3 * thin * cubeLevel) := by norm_num [axisStart, thin, cubeLevel]
  have a₂ : -(3 * thin * cubeLevel) ≤ -(thin * cubeLevel) := by nlinarith
  have a₃ : thin * cubeLevel ≤ slabTop := mul_le_mul_of_nonneg_left h₁.le ht.le
  have a₄ : slabTop ≤ thin / 3 := by
    rw [slabTop]
    nlinarith
  rw [restHeights, cylinderHeights, union_union_union_comm, Icc_union_Ioc_eq_Icc a₁ a₂,
    union_comm (Ico slabTop _), Ico_union_Ico_eq_Ico a₃ a₄]
  rfl

/-- A point outside the heights of the slab is not in the column. -/
theorem notMem_chartOn_slab (σ : Bool) {x : ℝ × ℝ × ℝ}
    (h : outward (!σ) * x.2.2 ≤ -(3 * thin * cubeLevel) ∨ slabTop ≤ outward (!σ) * x.2.2) :
    x ∉ chartOn σ '' columnSlab := by
  rintro ⟨p, ⟨-, hp₀, hp₁⟩, rfl⟩
  obtain ⟨e, -⟩ := profile_values
  have hz : ∃ u ∈ Ioo (-1 : ℝ) 2, outward (!σ) * (chartOn σ p).2.2 = thin * profile u := by
    cases σ
    · exact ⟨p.2.2, ⟨hp₀, hp₁⟩, by simp [chartOn, onSide, outward, columnChart]⟩
    · exact ⟨1 - p.2.2, ⟨by linarith, by linarith⟩,
        by simp [chartOn, onSide, outward, columnChart, flipCube]⟩
  obtain ⟨u, ⟨hu₀, hu₁⟩, hu⟩ := hz
  rw [hu] at h
  have h₀ := strictMono_profile hu₀
  have h₁ := strictMono_profile hu₁
  rw [e] at h₀
  simp only [slabTop, thin] at h
  rcases h with h | h <;> linarith

/-! ### The piece of the base -/

/-- The cell of the base away from the plane, mirrored or not. -/
def underMap (σ : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  onSide (!σ) (bary p 0 - bary p 3, 2 * bary p 2 - bary p 0 - bary p 3, -bary p 1 / 3)

theorem contDiff_underMap (σ : Bool) : ContDiff ℝ ∞ (underMap σ) := by
  have hb : ∀ i, ContDiff ℝ ∞ fun p => bary p i := fun i => contDiff_pi.1 contDiff_bary i
  exact (onSide (!σ)).contDiff.comp (((hb 0).sub (hb 3)).prodMk
    ((((contDiff_const.mul (hb 2)).sub (hb 0)).sub (hb 3)).prodMk ((hb 1).neg.div_const 3)))

theorem nearBase_eventuallyEq_underMap (σ up : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ openTetrahedron)
    (h : 1 / 100 < bary p 1) :
    (fun q => onSide (!σ) (nearBase up q)) =ᶠ[𝓝 p] underMap σ := by
  filter_upwards [eventually_bary_mem hp,
    (contDiff_pi.1 contDiff_bary 1).continuous.continuousAt.eventually (eventually_gt_nhds h)]
    with q hq h₁
  have hs := hq.2.2
  simp only [Fin.sum_univ_four] at hs
  simp only [underMap, nearBase]
  rw [lift_of_le up (by linarith [hq.1 0, hq.1 1, hq.1 3])
    (by linarith [hq.1 0, hq.1 2, hq.1 3])]

/-- The time until which a leg of the base stays under the column. -/
def baseCut (j : Fin 4) : ℝ :=
  if j = 1 then 9 / 10 else 1

theorem baseCut_le (j : Fin 4) : baseCut j ≤ 1 := by
  simp only [baseCut]
  split_ifs <;> norm_num

theorem bary_one_leg {j : Fin 4} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (baseCut j)) :
    1 / 100 < bary (leg j t) 1 := by
  have h1 : t ≤ 1 := ht.2.le.trans (baseCut_le j)
  by_cases hj : j = 1
  · subst hj
    have hz : DualModel.height 1 t = 1 / 20 + 17 / 60 * t := by
      simp [DualModel.height, isUpper, outward]
    have ht' : t < 9 / 10 := by simpa [baseCut] using ht.2
    obtain ⟨hr₀, hr₁⟩ := tenth_le_radius (DualModel.height 1 t)
    have hr : radius (DualModel.height 1 t) ≤ 61 / 200 := hr₁.trans (max_le (by norm_num) (by
      rw [abs_height ht.1]
      linarith))
    have hs := abs_le.1 (Real.abs_sin_le_one (angle (DualModel.height 1 t)))
    have key : 0 ≤ radius (DualModel.height 1 t) *
        (Real.sin (angle (DualModel.height 1 t)) + 1) := mul_nonneg (by linarith) (by linarith)
    simp [bary, leg, turn, side]
    linarith
  · exact lt_of_lt_of_le (by norm_num) (tenth_le_bary_leg (Ne.symm hj) ⟨ht.1, h1⟩)

/-- The part of the piece of the base under the column. -/
def commonStrands (σ : Bool) (obj : Fin 4 → C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ⋃ j, ribbonSet (underMap σ ∘ leg j) (fun t => fderiv ℝ (underMap σ) (leg j t) (legFraming j t))
    (outward ((!σ) == isUpper j)) (obj j) (Ico 0 (baseCut j))

theorem notMem_of_mem_commonStrands (σ : Bool) {obj : Fin 4 → C} {z}
    (hz : z ∈ commonStrands σ obj) : z.1 ∉ chartOn σ '' columnSlab := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  obtain ⟨t, ht, e⟩ := fst_mem_of_mem_ribbonSet hj
  refine notMem_chartOn_slab σ (Or.inl ?_)
  rw [← e]
  have h := bary_one_leg ht
  cases σ <;> simp [underMap, onSide, outward, thin, cubeLevel] <;> linarith

theorem leg_one_axis (up : Bool) {t : ℝ} (ht : 4 / 5 ≤ t) :
    nearBase up (leg 1 t) = (0, 0, lift up (1 / 3) (-17 / 240 * (1 - t))) := by
  have hb := leg_eq_bend ht 1 (j := 1) rfl
  simp only [nearBase, hb]
  refine Prod.ext ?_ (Prod.ext ?_ (congrArg₂ (lift up) ?_ ?_)) <;> simp <;> ring

theorem hasDerivAt_lift (up : Bool) (g w : ℝ) :
    HasDerivAt (lift up g) (deriv (lift up g) w) w := by
  have hc : ContDiff ℝ ∞ fun w : ℝ => restore (-256 * w / g) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul ((contDiff_const.mul contDiff_id).div_const g)).sub contDiff_const)
  exact ((((contDiff_const.sub hc).mul (contDiff_const.add (contDiff_const.mul contDiff_id))).add
    (hc.mul contDiff_id)).differentiable (by simp) w).hasDerivAt

/-- The end of the leg of the base on the vertical. -/
theorem image_leg_one (σ up : Bool) (X : C) :
    ribbonSet ((fun q => onSide (!σ) (nearBase up q)) ∘ leg 1)
        (fun t => fderiv ℝ (fun q => onSide (!σ) (nearBase up q)) (leg 1 t) (legFraming 1 t))
        (outward ((!σ) == isUpper 1)) X (Ico (9 / 10 : ℝ) 1) =
      axisSet X (mirrorHeights σ (Ico axisStart (outward up * thin / 3))) := by
  set f : ℝ → ℝ := fun t => lift up (1 / 3) (-17 / 240 * (1 - t)) with hf
  have hg : (0 : ℝ) < 1 / 3 := by norm_num
  have hdf : ∀ t, HasDerivAt f (deriv (lift up (1 / 3)) (-17 / 240 * (1 - t)) * (17 / 240)) t :=
    fun t => (hasDerivAt_lift up (1 / 3) _).comp t
      ((((hasDerivAt_id t).const_sub 1).const_mul (-17 / 240 : ℝ)).congr_deriv (by norm_num))
  have himg : f '' Ico (9 / 10) 1 = Ico axisStart (outward up * thin / 3) := by
    rw [image_Ico_eq (by norm_num) (fun t _ => (hdf t).continuousAt.continuousWithinAt)
      fun a ha b hb hab => strictMonoOn_lift up hg
        (show (-17 / 240 * (1 - a) : ℝ) ≤ 0 by linarith [ha.2])
        (show (-17 / 240 * (1 - b) : ℝ) ≤ 0 by linarith [hb.2]) (by linarith)]
    congr 1
    · simp only [hf, axisStart]
      rw [lift_of_le up hg (by norm_num)]
      norm_num
    · simp only [hf, sub_self, mul_zero, lift_zero]
      ring
  have hrfl : mirrorHeights σ (f '' Ico (9 / 10) 1) =
      (fun t => outward (!σ) * f t) '' Ico (9 / 10) 1 := by rw [mirrorHeights, image_image]
  rw [← himg, hrfl]
  refine ribbonSet_eq_axisSet _
    (fun t => outward (!σ) * (deriv (lift up (1 / 3)) (-17 / 240 * (1 - t)) * (17 / 240)))
    fun t ht => ⟨?_, ?_, ?_, 1, one_pos, 0, ?_⟩
  · rw [Function.comp_apply, leg_one_axis up (by linarith [ht.1]), onSide_axis]
  · refine ((HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hdf t).const_mul (outward (!σ))))).congr_of_eventuallyEq ?_).deriv
    filter_upwards [eventually_gt_nhds (show (4 / 5 : ℝ) < t by linarith [ht.1])] with u hu
    rw [Function.comp_apply, leg_one_axis up hu.le, onSide_axis]
  · have hl := deriv_lift_pos up (w := -17 / 240 * (1 - t)) hg
    cases σ <;> simp [outward, isUpper] <;> linarith
  · have hpiece : leg 1 t ∈ piece :=
      Or.inr (mem_iUnion.2 ⟨1, mem_image_of_mem _ ⟨by linarith [ht.1], ht.2⟩⟩)
    have hF : HasFDerivAt (nearBase up) (fderiv ℝ (nearBase up) (leg 1 t)) (leg 1 t) :=
      ((contDiffAt_nearBase up (nearBase_gap hpiece)).differentiableAt (by simp)).hasFDerivAt
    rw [(show HasFDerivAt (fun q => onSide (!σ) (nearBase up q)) _ _ from
      (onSide (!σ)).hasFDerivAt.comp _ hF).fderiv, ContinuousLinearMap.comp_apply,
      show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, outward (!σ) * 0) by rw [mul_zero],
      ← onSide_axis]
    refine congrArg _ ?_
    have hline : HasDerivAt (fun r : ℝ => nearBase up (leg 1 t + r • legFraming 1 t))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 := by
      have e : (fun r : ℝ => nearBase up (leg 1 t + r • legFraming 1 t)) =
          fun r => nearBase up (leg 1 t) + r • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        funext r
        rw [legFraming_eq ht.1]
        simp only [nearBase]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [bary, firstVertex, lastVertex, vertex, Matrix.cons_val_two] <;>
          first
            | ring1
            | (congr 1 <;> ring)
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ), (0 : ℝ))).const_add
        (nearBase up (leg 1 t))
    exact (hF.comp_hasDerivAt_of_eq (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).smul_const
      (legFraming 1 t)).const_add (leg 1 t)).congr_deriv (one_smul _ _)) (by simp)).unique hline

variable [Category.{v} C] [MonoidalCategory C]

/-- **The piece of the base.** -/
theorem image_base (σ up : Bool) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ p ∈ piece, g =ᶠ[𝓝 p] fun q => onSide (!σ) (nearBase up q))
    (obj : Fin 4 → C) (f : Arrow C) :
    (Figure.map g (pieceFigure (!σ) obj f)).1 = commonStrands σ obj ∪
      axisSet (obj 1) (mirrorHeights σ (Ico axisStart (outward up * thin / 3))) := by
  show _ '' (pieceFigure (!σ) obj f).1 = _
  rw [pieceFigure_fst, image_iUnion]
  have hI : ∀ j, Ico (0 : ℝ) 1 = Ico 0 (baseCut j) ∪ Ico (baseCut j) 1 := fun j =>
    (Ico_union_Ico_eq_Ico (by simp only [baseCut]; split_ifs <;> norm_num) (baseCut_le j)).symm
  have hmem : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, leg j t ∈ piece := fun j t ht =>
    Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩)
  have hdN : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1,
      DifferentiableAt ℝ (fun q => onSide (!σ) (nearBase up q)) (leg j t) := fun j t ht =>
    (onSide (!σ)).differentiableAt.comp _
      ((contDiffAt_nearBase up (nearBase_gap (hmem j t ht))).differentiableAt (by simp))
  have key : ∀ j, ∀ I ⊆ Ico (0 : ℝ) 1,
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
          (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
          ribbonSet (leg j) (legFraming j) (outward ((!σ) == isUpper j)) (obj j) I =
        ribbonSet ((fun q => onSide (!σ) (nearBase up q)) ∘ leg j)
          (fun t => fderiv ℝ (fun q => onSide (!σ) (nearBase up q)) (leg j t) (legFraming j t))
          (outward ((!σ) == isUpper j)) (obj j) I := fun j I hI' =>
    image_ribbonSet_of_eventuallyEq (fun t _ => (contDiff_leg j).differentiable (by simp) t)
      (fun t ht => hg _ (hmem j t (hI' ht))) fun t ht => hdN j t (hI' ht)
  have low : ∀ j,
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
          (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
          ribbonSet (leg j) (legFraming j) (outward ((!σ) == isUpper j)) (obj j)
            (Ico 0 (baseCut j)) =
        ribbonSet (underMap σ ∘ leg j)
          (fun t => fderiv ℝ (underMap σ) (leg j t) (legFraming j t))
          (outward ((!σ) == isUpper j)) (obj j) (Ico 0 (baseCut j)) := fun j =>
    image_ribbonSet_of_eventuallyEq (fun t _ => (contDiff_leg j).differentiable (by simp) t)
      (fun t ht => (hg _ (hmem j t (Ico_subset_Ico_right (baseCut_le j) ht))).trans
        (nearBase_eventuallyEq_underMap σ up
          (leg_mem_openTetrahedron j (Ico_subset_Ico_right (baseCut_le j) ht)) (bary_one_leg ht)))
      fun t _ => (contDiff_underMap σ).differentiable (by simp) _
  have hsum : ∀ j,
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
          (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
          ribbonSet (leg j) (legFraming j) (outward ((!σ) == isUpper j)) (obj j) (Ico 0 1) =
        ribbonSet (underMap σ ∘ leg j)
            (fun t => fderiv ℝ (underMap σ) (leg j t) (legFraming j t))
            (outward ((!σ) == isUpper j)) (obj j) (Ico 0 (baseCut j)) ∪
          (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
            (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
            ribbonSet (leg j) (legFraming j) (outward ((!σ) == isUpper j)) (obj j)
              (Ico (baseCut j) 1) := fun j => by rw [hI j, ribbonSet_union, image_union, low j]
  rw [iUnion_congr hsum, iUnion_union_distrib]
  refine congrArg₂ (· ∪ ·) rfl ?_
  rw [← image_leg_one σ up]
  refine Subset.antisymm (iUnion_subset fun j => ?_) ?_
  · by_cases hj : j = 1
    · subst hj
      rw [key 1 _ (Ico_subset_Ico_left (by norm_num [baseCut]))]
      simp [baseCut]
    · simp [baseCut, hj, ribbonSet]
  · refine Subset.trans ?_ (subset_iUnion _ (1 : Fin 4))
    rw [key 1 _ (Ico_subset_Ico_left (by norm_num [baseCut]))]
    simp [baseCut]

/-! ### The crossing of the seam and the tops of the pillow -/

/-- **The crossing of the seam.** -/
theorem image_seam (σ : Bool) (X : C) :
    (Figure.map ((onBall σ split).spaceSew (seamFace (!σ)) (seamFace σ)) (crossFigure X)).1 =
      axisSet X (mirrorHeights σ {-(thin / 3)}) := by
  set k : ℝ := if (!σ) = true then 1 else -1 with hk
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w => onSide (!σ) (seamPoint false w (k * w.2.2 / 12))
    with hgdef
  have hg : ContDiff ℝ ∞ g := (onSide (!σ)).contDiff.comp (by
    simp [seamPoint, planePoint]
    fun_prop)
  have hev : (onBall σ split).spaceSew (seamFace (!σ)) (seamFace σ) =ᶠ[𝓝 0] g := by
    erw [spaceSew_onBall σ split _ _]
    have h := spaceSew_seam (!σ)
    rw [Bool.not_not] at h
    exact h.fun_comp _
  have hl : ∀ t ∈ ({0} : Set ℝ), DifferentiableAt ℝ (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) t :=
    fun t _ => by fun_prop
  show _ '' (crossFigure X).1 = _
  rw [crossFigure_fst]
  erw [image_ribbonSet_of_eventuallyEq hl
    (fun t ht => by rw [mem_singleton_iff.1 ht]; exact hev)
    (fun t _ => hg.differentiable (by simp) _)]
  have hline : ∀ a t : ℝ,
      g (a, 0, t) = (2 * a, 0, outward (!σ) * (-(thin / 3) + thin * (k * t / 12))) := fun a t => by
    simp only [hgdef]
    rw [← onSide_axis]
    congr 1
    simp only [seamPoint]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [planePoint, outward] <;> ring
  have himg : mirrorHeights σ {-(thin / 3)} =
      (fun t => outward (!σ) * (-(thin / 3) + thin * (k * t / 12))) '' {0} := by
    simp [mirrorHeights]
  rw [himg]
  refine ribbonSet_eq_axisSet _ (fun _ => outward (!σ) * (thin * (k / 12))) fun t ht =>
    ⟨(hline 0 t).trans (by simp), ?_, ?_, 2, two_pos, 0, ?_⟩
  · rw [show g ∘ (fun t : ℝ => ((0 : ℝ), (0 : ℝ), t)) =
      fun t => (0, 0, outward (!σ) * (-(thin / 3) + thin * (k * t / 12))) from
        funext fun t => (hline 0 t).trans (by simp)]
    refine ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((((((hasDerivAt_id t).const_mul k).div_const 12).const_mul thin).const_add
        (-(thin / 3))).const_mul (outward (!σ))))).deriv.trans ?_
    simp
  · cases σ <;> simp [hk, outward, thin] <;> norm_num
  · rw [mem_singleton_iff.1 ht]
    have h : HasDerivAt (fun a : ℝ => g (a, 0, 0)) ((2 : ℝ), (0 : ℝ), (0 : ℝ)) 0 := by
      simp only [hline]
      exact (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (mul_one _)).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))) rfl).unique h

/-- The height of the last leg on the vertical. -/
def tipHeight (t : ℝ) : ℝ :=
  21 / 80 + 17 / 240 * t

theorem flatLeg_tip {t : ℝ} (ht : 4 / 5 ≤ t) (ht' : t ≤ 1) :
    flatLeg 3 t = (0, 0, tipHeight t) := by
  rw [flatLeg_eq_affine ⟨by linarith, ht'⟩ (Or.inl rfl)]
  have hz : DualModel.height 3 t = 1 / 20 + 17 / 60 * t := by
    simp [DualModel.height, isUpper, outward]
  simp only [flatAffine, legAt, turn, hz,
    angle_eq_quarter (show (1 / 5 : ℝ) ≤ 1 / 20 + 17 / 60 * t by linarith),
    radius_eq_abs (show (1 / 4 : ℝ) ≤ |1 / 20 + 17 / 60 * t| by
      rw [abs_of_pos (by linarith)]; linarith),
    abs_of_pos (show (0 : ℝ) < 1 / 20 + 17 / 60 * t by linarith)]
  simp [side, tipHeight]
  ring

/-- **The top of the last leg on either side of the plane.** -/
theorem ribbonSet_tip (up : Bool) (X : C) :
    ribbonSet (sideLeg up 3) (sideFraming up 3) (outward (up == isUpper 3)) X
        (Ico topTime 1) =
      axisSet X (mirrorHeights (!up) (Ico (thin * cubeLevel) (thin / 3))) := by
  have hT : (19 / 20 : ℝ) ≤ topTime := by norm_num [topTime]
  have himg : mirrorHeights (!up) (Ico (thin * cubeLevel) (thin / 3)) =
      (fun t => outward up * (thin * tipHeight t)) '' Ico topTime 1 := by
    have e : (fun t => thin * tipHeight t) '' Ico topTime 1 =
        Ico (thin * cubeLevel) (thin / 3) := by
      rw [image_Ico_eq topTime_mem.2 (by unfold tipHeight; fun_prop)
        fun a _ b _ hab => mul_lt_mul_of_pos_left
          (show tipHeight a < tipHeight b by simp only [tipHeight]; linarith)
          (by norm_num [thin])]
      congr 1 <;> norm_num [tipHeight, topTime, cubeLevel, thin]
    rw [← e, mirrorHeights, image_image, Bool.not_not]
  rw [himg]
  refine ribbonSet_eq_axisSet _ (fun _ => outward up * (thin * (17 / 240))) fun t ht => ?_
  have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
  refine ⟨?_, ?_, ?_, 1, one_pos, 0, ?_⟩
  · rw [sideLeg, flatLeg_tip (by linarith [ht.1]) ht.2.le]
    cases up <;> simp [onSide, outward]
  · have hev : flatLeg 3 =ᶠ[𝓝 t] fun u => (0, 0, tipHeight u) := by
      filter_upwards [eventually_gt_nhds (show (4 / 5 : ℝ) < t by linarith [ht.1]),
        eventually_lt_nhds ht.2] with u hu hu'
      exact flatLeg_tip hu.le hu'.le
    have hd : HasDerivAt (fun u => ((0 : ℝ), (0 : ℝ), tipHeight u)) (0, 0, 17 / 240) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        (((hasDerivAt_id t).const_mul (17 / 240 : ℝ)).const_add (21 / 80) |>.congr_deriv
          (mul_one _)))
    rw [deriv_sideLeg, hev.deriv_eq, hd.deriv]
    cases up <;> simp [onSide, outward]
  · cases up <;> simp [outward, isUpper, thin]
  · rw [sideFraming, (deriv_flatLeg_of_affine hmem (Or.inl rfl)).2,
      legFraming_eq (by linarith [ht.1]), show firstVertex 3 = 0 from rfl,
      show lastVertex 3 = 2 from rfl]
    cases up <;> simp [onSide, flatLinear, vertex, Matrix.cons_val_two] <;> norm_num

/-! ### The straight ribbons of the column -/

theorem columnChart_centre (x : ℝ) {t : ℝ} (h : 1 / 5 + corner ≤ modelHeight t) :
    columnChart (x, axisY, t) =
      ((2 * x - 1) * halfDepth (modelHeight t), 0, thin * profile t) := by
  have hz : 9 / 100 ≤ modelHeight t := le_trans (by norm_num [corner]) h
  simp only [columnChart]
  rw [slant_of_ge (by linarith), skew_of_ge hz, offset_of_ge h, leftEdge_of_ge (by linarith),
    rightEdge_of_ge (by linarith)]
  refine Prod.ext (by simp) (Prod.ext ?_ rfl)
  simp only [axisY]
  norm_num

theorem chartOn_centre (σ : Bool) (x : ℝ) {t : ℝ}
    (h : 1 / 5 + corner ≤ modelHeight (if σ then 1 - t else t)) :
    chartOn σ (x, axisY, t) =
      ((2 * x - 1) * halfDepth (modelHeight (if σ then 1 - t else t)), 0,
        outward (!σ) * (thin * profile (if σ then 1 - t else t))) := by
  have e := columnChart_centre x h
  cases σ <;>
    simp only [chartOn, flipCube, Bool.false_eq_true, if_false, if_true, Bool.not_true,
      Bool.not_false] at e ⊢ <;>
    rw [e] <;> simp [onSide, outward]

theorem modelHeight_outside {t : ℝ} (h : t ≤ 0 ∨ 1 ≤ t) : 1 / 5 + corner < modelHeight t := by
  obtain ⟨-, h₀, h₁, -, -⟩ := profile_values
  have hc : (0 : ℝ) < cubeLevel := by norm_num [cubeLevel]
  have : cubeLevel ≤ |profile t| := by
    rcases h with h | h
    · have := strictMono_profile.monotone h
      exact le_abs.2 (Or.inr (by linarith))
    · have := strictMono_profile.monotone h
      exact le_abs.2 (Or.inl (by linarith))
  simp only [modelHeight, corner]
  simp only [cubeLevel] at this
  linarith

theorem mem_cylinder_shift (X : C) (a : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((axisBoundary X).cylinder.map (shift a)).1 ↔
      z ∈ ribbonSet (fun t => (1 / 2, axisY, t)) (fun _ => (1, 0, 0)) 1 X (Icc a (1 + a)) := by
  have hd : ∀ t, deriv (fun t : ℝ => ((1 / 2 : ℝ), axisY, t)) t = (0, 0, 1) := fun t =>
    ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const t axisY).prodMk (hasDerivAt_id t))).deriv
  have hs : ∀ p, HasFDerivAt (shift a) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := fun p => by
    have e : shift a = fun p => p + ((0 : ℝ), (0 : ℝ), a) := by
      funext p
      simp [shift, Prod.ext_iff]
    rw [e]
    exact (hasFDerivAt_id p).add_const _
  constructor
  · rintro ⟨-, ⟨b, rfl, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨t + a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, w, ?_⟩
    rw [hd]
    simp [(hs _).fderiv, shift, outward]
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨((1 / 2, axisY, t - a), (0, 0, x * outward true), (y * 1, y * 0, w), X),
      ⟨_, rfl, t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩, ?_⟩
    rw [hd]
    simp [(hs _).fderiv, shift, outward]

/-- The height that the chart gives to a height on the centre line of the column. -/
def centreHeight (σ : Bool) (t : ℝ) : ℝ :=
  outward (!σ) * (thin * profile (if σ then 1 - t else t))

/-- A straight ribbon of the column outside the cube. -/
theorem image_centre_ribbon (σ : Bool) (X : C) {I : Set ℝ} (hI : ∀ t ∈ I, t ≤ 0 ∨ 1 ≤ t) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (chartOn σ z.1, fderiv ℝ (chartOn σ) z.1 z.2.1, fderiv ℝ (chartOn σ) z.1 z.2.2.1,
          z.2.2.2)) '' ribbonSet (fun t => (1 / 2, axisY, t)) (fun _ => (1, 0, 0)) 1 X I =
      axisSet X (centreHeight σ '' I) := by
  rw [image_ribbonSet (fun t _ => by fun_prop)
    (fun t _ => (contDiff_chartOn σ).differentiable (by simp) _)]
  refine ribbonSet_eq_axisSet (centreHeight σ)
    (fun t => thin * deriv profile (if σ then 1 - t else t)) fun t ht => ?_
  have hout : (if σ then 1 - t else t) ≤ 0 ∨ 1 ≤ if σ then 1 - t else t := by
    cases σ <;> rcases hI t ht with h | h <;> simp <;>
      first
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)
  have hm := modelHeight_outside hout
  have hpos : (0 : ℝ) < thin * deriv profile (if σ then 1 - t else t) * 1 := by
    rw [mul_one]
    exact mul_pos (by norm_num [thin]) (deriv_profile_pos _)
  refine ⟨?_, ?_, hpos, 2 * halfDepth (modelHeight (if σ then 1 - t else t)), ?_, 0, ?_⟩
  · rw [Function.comp_apply, chartOn_centre σ _ hm.le, centreHeight]
    norm_num
  · have hev : ∀ᶠ u in 𝓝 t, 1 / 5 + corner < modelHeight (if σ then 1 - u else u) := by
      have hc : Continuous fun u : ℝ => modelHeight (if σ then 1 - u else u) := by
        have := contDiff_profile.continuous
        unfold modelHeight
        cases σ <;> simp <;> fun_prop
      exact hc.continuousAt.eventually (eventually_gt_nhds hm)
    have hd : HasDerivAt (centreHeight σ) (thin * deriv profile (if σ then 1 - t else t)) t := by
      have hp := (contDiff_profile.differentiable (by simp) (if σ then 1 - t else t)).hasDerivAt
      change HasDerivAt (fun t => outward (!σ) * (thin * profile (if σ then 1 - t else t))) _ _
      cases σ
      · simpa [outward] using hp.const_mul thin
      · simp only [if_true] at hp ⊢
        have := ((hp.comp t ((hasDerivAt_id t).const_sub (1 : ℝ))).const_mul thin).fun_neg
        simpa [outward, Function.comp_def] using this
    refine (((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      hd)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hev] with u hu
    rw [Function.comp_apply, chartOn_centre σ _ hu.le, centreHeight]
    norm_num
  · linarith [(halfDepth_mem (modelHeight (if σ then 1 - t else t))).1]
  · have hline : HasDerivAt (fun r : ℝ => chartOn σ (r, axisY, t))
        (2 * halfDepth (modelHeight (if σ then 1 - t else t)), (0 : ℝ), (0 : ℝ)) (1 / 2) := by
      simp only [chartOn_centre σ _ hm.le]
      exact ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ)).sub_const 1).mul_const
        _ |>.congr_deriv (by ring)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    exact (((contDiff_chartOn σ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).prodMk ((hasDerivAt_const (1 / 2 : ℝ) axisY).prodMk
        (hasDerivAt_const (1 / 2 : ℝ) t)))).unique hline

/-- **The straight ribbons of the column.** -/
theorem image_cylinders (σ : Bool) (E : Bool → C) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (chartOn σ z.1, fderiv ℝ (chartOn σ) z.1 z.2.1, fderiv ℝ (chartOn σ) z.1 z.2.2.1,
          z.2.2.2)) ''
        {z ∈ ((axisBoundary (E σ)).cylinder.map (shift (-1))).1 ∪
          ((axisBoundary (E !σ)).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} =
      colouredAxis σ E cylinderHeights := by
  have hy := axisY_mem
  have hset : {z ∈ ((axisBoundary (E σ)).cylinder.map (shift (-1))).1 ∪
      ((axisBoundary (E !σ)).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} =
        ribbonSet (fun t => (1 / 2, axisY, t)) (fun _ => (1, 0, 0)) 1 (E σ) (Ioc (-1) 0) ∪
          ribbonSet (fun t => (1 / 2, axisY, t)) (fun _ => (1, 0, 0)) 1 (E !σ) (Ico 1 2) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_cylinder_shift]
    constructor
    · rintro ⟨h, -, hs⟩
      rcases h with ⟨t, ht, r⟩ | ⟨t, ht, r⟩ <;> obtain ⟨a, ha, b, hb, c, rfl⟩ := r
      · exact Or.inl ⟨t, ⟨hs.1, by linarith [ht.2]⟩, a, ha, b, hb, c, rfl⟩
      · exact Or.inr ⟨t, ⟨ht.1, hs.2⟩, a, ha, b, hb, c, rfl⟩
    · have hmem : ∀ t : ℝ, -1 < t → t < 2 → ((1 / 2 : ℝ), axisY, t) ∈ columnSlab := fun t h h' =>
        ⟨⟨⟨by norm_num, by norm_num⟩, hy.1.le, hy.2.le⟩, h, h'⟩
      rintro (⟨t, ht, r⟩ | ⟨t, ht, r⟩) <;> obtain ⟨a, ha, b, hb, c, rfl⟩ := r
      · exact ⟨Or.inl ⟨t, ⟨ht.1.le, by linarith [ht.2]⟩, a, ha, b, hb, c, rfl⟩,
          hmem t ht.1 (by linarith [ht.2])⟩
      · exact ⟨Or.inr ⟨t, ⟨ht.1, by linarith [ht.2]⟩, a, ha, b, hb, c, rfl⟩,
          hmem t (by linarith [ht.1]) ht.2⟩
  have hm : StrictMono fun t => thin * profile t :=
    strictMono_profile.const_mul (by norm_num [thin])
  have hc : Continuous fun t => thin * profile t :=
    continuous_const.mul contDiff_profile.continuous
  obtain ⟨p₁, p₂, p₃, h₂, -⟩ := profile_values
  have hcl : (0 : ℝ) < thin * cubeLevel := by norm_num [thin, cubeLevel]
  have hlow : (fun t => thin * profile t) '' Ioc (-1) 0 =
      Ioc (-(3 * thin * cubeLevel)) (-(thin * cubeLevel)) := by
    rw [image_Ioc_eq (by norm_num) hc.continuousOn (hm.strictMonoOn _), p₁, p₂]
    congr 1 <;> ring
  have hhigh : (fun t => thin * profile t) '' Ico 1 2 = Ico (thin * cubeLevel) slabTop := by
    rw [image_Ico_eq (by norm_num) hc.continuousOn (hm.strictMonoOn _), p₃, slabTop]
  have himg : ∀ I J : Set ℝ, (fun t : ℝ => if σ then 1 - t else t) '' I = J →
      centreHeight σ '' I = mirrorHeights σ ((fun t => thin * profile t) '' J) := by
    rintro I _ rfl
    rw [mirrorHeights, image_image, image_image]
    rfl
  have hflip : (fun t : ℝ => 1 - t) '' Ioc (-1) 0 = Ico 1 2 ∧
      (fun t : ℝ => 1 - t) '' Ico 1 2 = Ioc (-1) 0 := by
    rw [image_const_sub_Ioc, image_const_sub_Ico]
    norm_num
  rw [hset, image_union, image_centre_ribbon σ _ fun t ht => Or.inl ht.2,
    image_centre_ribbon σ _ fun t ht => Or.inr ht.1, cylinderHeights, colouredAxis_union,
    colouredAxis_of_nonpos σ E fun w hw => by linarith [hw.2],
    colouredAxis_of_pos σ E fun w hw => by linarith [hw.1], ← hlow, ← hhigh]
  cases σ
  · have hid : ∀ I : Set ℝ, (fun t : ℝ => if false then 1 - t else t) '' I = I := fun I => by simp
    rw [himg _ _ (hid _), himg _ _ (hid _)]
    rfl
  · rw [himg _ _ (by simpa using hflip.1), himg _ _ (by simpa using hflip.2), union_comm]
    rfl

end DefectTQFT.Pillow

end
