/-
The drawing of the pillow in the cube.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowArcs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontDiagram
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.PillowGraph
import Canon.Lemmas.RibbonGraph.Witness

/-!
# The pillow as a diagram in the cube

The readings of the five arcs and of the two coupons form a diagram between one point and one
point.  Its projection to the plane of the centres is a planar drawing.

## Main definitions

* `DefectTQFT.Pillow.curves`: the planar drawing.

## Main results

* `DefectTQFT.Pillow.exists_diagram`: the diagram over it.
-/

open Set Function Filter CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.Pillow

open DualModel hiding height

/-! ### The boundary, the ribbons and the squares -/

variable {C : Type u}

/-- The boundary of one upward point on the vertical through the barycentre. -/
def axisBoundary (X : C) : Boundary C :=
  Boundary.single (1 / 2, axisY) ⟨⟨by norm_num, by norm_num⟩, axisY_mem⟩ (1, 0) (by simp) X true

/-- The ribbons in the cube. -/
def strand (r : Fin 5) (s : ℝ) : ℝ × ℝ × ℝ :=
  readBack (arc r s)

/-- Their framings, on the side of the viewer. -/
def framing (r : Fin 5) : ℝ → ℝ × ℝ × ℝ :=
  Diagram.frontFraming (deriv (strand r)) fun s => fderiv ℝ readBack (arc r s) (arcFraming r s)

/-- The height of the coupons in the cube. -/
def couponHeight : ℝ :=
  1 / (80 * cubeLevel)

/-- The level of the bottom of the upper coupon. -/
def couponLevel : ℝ :=
  1 / 2 + 19 / (160 * cubeLevel)

/-- The planar drawing of the pillow. -/
def curves : PlanarCurves pillowGraph where
  curve r s := (strand r s).2
  across _ q := (3 / 5 * (q.1 - 1 / 2) * Real.sqrt 2 + 77 / 100) / (6 / 5)
  low := ![1 - couponLevel - couponHeight, couponLevel]
  high _ := couponHeight

/-- The coupon above or below the plane. -/
def couponOf (up : Bool) : Fin 2 :=
  if up then 1 else 0

theorem legs_couponOf (up : Bool) (j : Fin 4) :
    ((arcOfLeg up j, !(up == isUpper j)) : Fin 5 × Bool) ∈
      pillowGraph.legs (couponOf up) (up == isUpper j) := by
  cases up <;> fin_cases j <;> first | exact .head _ | exact .tail _ (.head _)

theorem exists_leg (c : Fin 2) (top : Bool) (b : Fin 5 × Bool) (h : b ∈ pillowGraph.legs c top) :
    ∃ up j, c = couponOf up ∧ top = (up == isUpper j) ∧ b = (arcOfLeg up j, !top) := by
  fin_cases c <;> cases top <;> rcases h with _ | ⟨_, _ | ⟨_, h⟩⟩ <;> first
    | exact ⟨false, 0, rfl, rfl, rfl⟩
    | exact ⟨false, 1, rfl, rfl, rfl⟩
    | exact ⟨false, 2, rfl, rfl, rfl⟩
    | exact ⟨false, 3, rfl, rfl, rfl⟩
    | exact ⟨true, 0, rfl, rfl, rfl⟩
    | exact ⟨true, 1, rfl, rfl, rfl⟩
    | exact ⟨true, 2, rfl, rfl, rfl⟩
    | exact ⟨true, 3, rfl, rfl, rfl⟩
    | cases h

theorem port_eq : ∀ j, port j = ![(2 : ℝ) / 3, 1 / 3, 1 / 3, 2 / 3] j := by
  intro j
  fin_cases j <;> simp [port, side] <;> norm_num

theorem exists_couponOf (c : Fin 2) : ∃ up, c = couponOf up := by
  fin_cases c
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-! ### Readings on the two sides -/

theorem readBack_onSide (up : Bool) (q : ℝ × ℝ × ℝ) :
    readBack (onSide up q) = if up then readBack q else flipCube (readBack q) := by
  cases up
  · exact readBack_negHeight q
  · rfl

theorem square_curves (up : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (q.1, if up then q.2 else 1 - q.2) ∈ unitSquare ∧
      readBack (onSide up (flatAffine (square (q.1, if up then q.2 else 1 - q.2)))) =
        (1 / 2, curves.square (couponOf up) q) := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  have hmem : (q.1, if up then q.2 else 1 - q.2) ∈ unitSquare := by
    refine ⟨h₁, ?_⟩
    cases up <;> simp [h₂, h₃]
  refine ⟨hmem, ?_⟩
  rw [readBack_onSide, (square_room hmem).2.2.2]
  have hG : cubeLevel ≠ 0 := by norm_num [cubeLevel]
  cases up <;>
    simp [flipCube, curves, PlanarCurves.square, couponOf, couponLevel, couponHeight] <;>
    field_simp <;> ring

theorem deriv_flatLeg_of_affine {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : j = 3 ∨ t ≤ 23 / 25) :
    deriv (flatLeg j) t = flatLinear (deriv (leg j) t) ∧
      flatFraming j t = flatLinear (legFraming j t) := by
  have hm := least_face_leg ht h
  refine ⟨?_, fderiv_flatPoint_of_affine _ hm _⟩
  exact (((contDiff_flatPoint _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_leg j).differentiable (by simp) t).hasDerivAt).deriv.trans
    (fderiv_flatPoint_of_affine _ hm _)

/-- A leg starts at its port, vertically. -/
theorem flatLeg_zero (j : Fin 4) :
    flatLeg j 0 = flatAffine (square (port j, level (isUpper j))) ∧
      fderiv ℝ readBack (flatLeg j 0) (deriv (flatLeg j) 0) =
        (0, 0, outward (isUpper j) * (17 / 60) / 4 / (2 * cubeLevel)) := by
  have h0 : flatLeg j 0 = flatAffine (leg j 0) :=
    flatLeg_eq_affine (left_mem_Icc.2 zero_le_one) (Or.inr (by norm_num))
  rw [leg_zero] at h0
  refine ⟨h0, ?_⟩
  have hq : (port j, level (isUpper j)) ∈ unitSquare := by
    refine ⟨?_, by cases isUpper j <;> simp [level]⟩
    fin_cases j <;> norm_num [port, side]
  obtain ⟨-, hv, hz, -⟩ := square_room hq
  rw [h0, (deriv_flatLeg_of_affine (left_mem_Icc.2 zero_le_one) (Or.inr (by norm_num))).1,
    deriv_leg_zero]
  set p := flatAffine (square (port j, level (isUpper j)))
  set z := 4 * p.2.2 - 1 with hzdef
  have hzb : z ∈ Icc (-1 / 20 : ℝ) (1 / 20) := by
    rw [hz]
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hG : 0 ≤ p.2.2 := by linarith [hzb.1]
  have hu : IsUncut 1 p := by
    refine Or.inl ⟨rfl, ?_⟩
    rwa [shear, abs_of_nonneg hG] at hv
  obtain ⟨e₁, e₂, e₃⟩ := deriv_edges_eq (z := z)
    (Or.inr (Or.inl ⟨by linarith [hzb.1], by linarith [hzb.2]⟩))
  rw [fderiv_readBack hG hu]
  simp [readSpeed, flatLinear, ← hzdef, e₁, e₂, e₃,
    deriv_skew_eq (z := z) (Or.inl (by linarith [hzb.2])),
    deriv_offset_eq_one (z := z) ⟨by linarith [hzb.1], by linarith [hzb.2]⟩,
    deriv_halfDepth_eq (z := z) (Or.inr (by linarith [hzb.1]))]
  ring_nf
  simp

/-! ### The ribbons -/

theorem contDiff_strand (r : Fin 5) : ContDiff ℝ ∞ (strand r) :=
  contDiff_readBack.comp (contDiff_arc r).1

theorem deriv_strand (r : Fin 5) (s : ℝ) :
    deriv (strand r) s = fderiv ℝ readBack (arc r s) (deriv (arc r) s) :=
  ((contDiff_readBack.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((contDiff_arc r).1.differentiable (by simp) s).hasDerivAt).deriv

theorem isFrontal_arc (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsFrontal (arc r s) (deriv (arc r) s) (arcFraming r s) := by
  obtain ⟨up, j, t, ht, -, -, -, e₁, e₂, e₃⟩ := arc_cases r hs
  rw [e₁, e₂, e₃]
  refine ((frontal_flatLeg ht).onSide up).smul ?_
  refine mul_ne_zero ?_ ?_
  · cases up == isUpper j <;> norm_num [outward]
  · split_ifs <;> norm_num [topTime]

theorem strand_front (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (strand r) s).2 ≠ 0 ∧
      0 < Diagram.viewerPart (deriv (strand r) s)
        (fderiv ℝ readBack (arc r s) (arcFraming r s)) := by
  rw [deriv_strand]
  exact isFrontal_arc r hs

theorem contDiff_framing (r : Fin 5) : ContDiff ℝ ∞ (framing r) :=
  Diagram.contDiff_frontFraming (contDiff_infty_iff_deriv.1 (contDiff_strand r)).2
    (((contDiff_readBack.fderiv_right (by simp)).comp (contDiff_arc r).1).clm_apply
      (contDiff_arc r).2) fun _ hs => (strand_front r hs).2

/-- The place of a point of a ribbon in the cube. -/
theorem strand_mem (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((strand r s).1, (strand r s).2.1) ∈ openSquare ∧
      ((∀ e, pillowGraph.IsFree (r, e) → s ≠ level e) → (strand r s).2.2 ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨up, j, t, ht, hle, rfl, rfl, e, -, -⟩ := arc_cases r hs
  obtain ⟨hroom, -, hG⟩ := flatLeg_room (j := j) ht
  simp only [strand, e]
  refine ⟨(hroom.onSide up).readBack_mem, fun hfree => ?_⟩
  have hlt : j = 3 → t < topTime := fun hj => by
    refine lt_of_le_of_ne (hle hj) fun htop => ?_
    subst hj htop
    refine hfree up ((isFree_pillowGraph _ _).2 ?_) ?_
    · cases up <;> simp [arcOfLeg]
    · cases up <;> simp [arcTime, level, topTime]
  have hG₁ := (flatLeg_height (j := j) ht).2 hlt
  have hc : (0 : ℝ) < cubeLevel := by norm_num [cubeLevel]
  have hq : (flatLeg j t).2.2 / (2 * cubeLevel) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hq₀ : 0 ≤ (flatLeg j t).2.2 / (2 * cubeLevel) := div_nonneg hG (by positivity)
  rw [readBack_onSide]
  cases up <;> simp [flipCube, readBack_eq] <;> constructor <;> linarith

/-- Equal projections of points of ribbons. -/
theorem strand_injective {r r' : Fin 5} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : (strand r s).2 = (strand r' s').2) : r = r' ∧ s = s' := by
  obtain ⟨up, j, t, ht, -, rfl, rfl, e, -, -⟩ := arc_cases r hs
  obtain ⟨up', j', t', ht', -, rfl, rfl, e', -, -⟩ := arc_cases r' hs'
  rw [strand, strand, e, e'] at h
  obtain ⟨hG, hv⟩ := eq_of_readBack_snd_eq h
  rw [shear_onSide, shear_onSide] at hv
  have h₀ := (flatLeg_room (j := j) ht).2.2
  have h₀' := (flatLeg_room (j := j') ht').2.2
  have hG' : (flatLeg j t).2.2 = (flatLeg j' t').2.2 := by
    cases up <;> cases up' <;> simp [onSide] at hG <;> linarith
  obtain ⟨rfl, rfl⟩ := flatLeg_injective ht ht' hG' hv
  by_cases hup : up = up'
  · subst hup
    exact ⟨rfl, rfl⟩
  have hz : ¬0 < (flatLeg j t).2.2 := by
    cases up <;> cases up' <;> simp [onSide] at hG hup <;> linarith
  have h₁ : ¬(t < 1 ∨ j = 3) := fun h₁ => hz ((flatLeg_height ht).1 h₁)
  rw [not_or, not_lt] at h₁
  obtain rfl := le_antisymm ht.2 h₁.1
  refine ⟨?_, ?_⟩
  · fin_cases j <;> simp [arcOfLeg] at h₁ ⊢
  · simp only [arcTime, h₁.2, if_false]
    split_ifs <;> norm_num

theorem avoids (r : Fin 5) (c : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (h : (strand r s).2 = curves.square c q) :
    ∃ e top, (r, e) ∈ pillowGraph.legs c top ∧ s = level e ∧ q.2 = level top := by
  obtain ⟨up, j, t, ht, -, rfl, rfl, e, -, -⟩ := arc_cases r hs
  obtain ⟨up', rfl⟩ := exists_couponOf c
  obtain ⟨hq', e'⟩ := square_curves up' hq
  rw [show curves.square (couponOf up') q = ((1 / 2 : ℝ), curves.square (couponOf up') q).2
    from rfl,
    ← e', strand, e] at h
  obtain ⟨hG, hv⟩ := eq_of_readBack_snd_eq h
  rw [shear_onSide, shear_onSide] at hv
  obtain ⟨-, -, hz, -⟩ := square_room hq'
  have h₀ := (flatLeg_room (j := j) ht).2.2
  have hpos : 0 < (flatAffine (square (q.1, if up' then q.2 else 1 - q.2))).2.2 := by
    linarith [hq'.2.1]
  obtain rfl : up = up' := by
    cases up <;> cases up' <;> simp [onSide] at hG hpos ⊢ <;> linarith
  have hG' : (flatLeg j t).2.2 =
      (flatAffine (square (q.1, if up then q.2 else 1 - q.2))).2.2 := by
    cases up <;> simp [onSide] at hG ⊢ <;> exact hG
  obtain ⟨rfl, hlev⟩ := flatLeg_eq_square ht hq' hG' hv
  refine ⟨_, _, legs_couponOf up j, ?_, ?_⟩
  · cases up <;> fin_cases j <;> simp [arcTime, isUpper, level, topTime]
  · cases up <;> cases hu : isUpper j <;> simp [hu, level] at hlev ⊢ <;> linarith

/-- At a base a ribbon has the velocity of a leg at the coupon. -/
theorem strand_base (up : Bool) (j : Fin 4) :
    strand (arcOfLeg up j) (level !(up == isUpper j)) =
        readBack (onSide up (flatAffine (square (port j, level (isUpper j))))) ∧
      ∃ k > 0, deriv (strand (arcOfLeg up j)) (level !(up == isUpper j)) =
        (0, 0, outward (up == isUpper j) * k * (outward (isUpper j) * if up then 1 else -1)) := by
  have hs : level (!(up == isUpper j)) ∈ Icc (0 : ℝ) 1 := by
    cases up == isUpper j <;> simp [level]
  obtain ⟨up', j', t, ht, -, hr, htime, e₁, e₂, -⟩ := arc_cases (arcOfLeg up j) hs
  obtain ⟨rfl, rfl, rfl⟩ : up = up' ∧ j = j' ∧ t = 0 := by
    obtain ⟨h₀, h₁⟩ := ht
    cases up <;> cases up' <;> fin_cases j <;> fin_cases j' <;>
      simp [arcOfLeg, arcTime, isUpper, level, topTime] at hr htime ⊢ <;>
      linarith
  obtain ⟨hp, hd⟩ := flatLeg_zero j
  refine ⟨by rw [strand, e₁, hp], (if j = 3 then topTime else 2) * (17 / 60 / 4 / (2 * cubeLevel)),
    ?_, ?_⟩
  · split_ifs <;> norm_num [topTime, cubeLevel]
  · rw [deriv_strand, e₁, e₂, map_smul, fderiv_readBack_onSide, hd, arcRate]
    cases up <;> by_cases h : j = 3 <;> simp [onSide, h] <;> ring

/-- Near a free end a ribbon runs on the centre line, framed towards the viewer. -/
theorem strand_end {b : Fin 5 × Bool} (hb : pillowGraph.IsFree b) :
    strand b.1 (level b.2) = (1 / 2, axisY, level b.2) ∧
      ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), (strand b.1 s).1 = 1 / 2 ∧ (strand b.1 s).2.1 = axisY ∧
        framing b.1 s = (1, 0, 0) := by
  obtain ⟨r, up⟩ := b
  have hup : r = arcOfLeg up 3 := by
    rcases (isFree_pillowGraph r up).1 hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hup
  set time : ℝ → ℝ := fun s => if up then topTime * s else topTime * (1 - s) with htime
  have harc : ∀ s, arc (arcOfLeg up 3) s = onSide up (flatLeg 3 (time s)) ∧
      arcFraming (arcOfLeg up 3) s = onSide up (flatFraming 3 (time s)) := fun s => by
    cases up <;> exact ⟨rfl, rfl⟩
  have hU : ∀ᶠ s in 𝓝 (level up), time s ∈ Icc (19 / 20 : ℝ) 1 := by
    have hc : Continuous time := by cases up <;> simp [htime] <;> fun_prop
    refine hc.continuousAt.eventually (Icc_mem_nhds ?_ ?_) <;>
      cases up <;> norm_num [htime, level, topTime]
  have hrun : ∀ s, time s ∈ Icc (19 / 20 : ℝ) 1 →
      flatLeg 3 (time s) = (0, 0, (flatLeg 3 (time s)).2.2) ∧
        1 / 5 + corner ≤ 4 * (flatLeg 3 (time s)).2.2 - 1 ∧
        flatFraming 3 (time s) = (1, 0, 0) := fun s hs => by
    have ht : time s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    rw [flatLeg_eq_affine ht (Or.inl rfl), flatAffine_height,
      (deriv_flatLeg_of_affine ht (Or.inl rfl)).2, legFraming_eq (by linarith [hs.1])]
    set z := DualModel.height 3 (time s) with hzdef
    have hz : 3 / 10 ≤ z := by
      simp [hzdef, DualModel.height, isUpper, outward]
      linarith [hs.1]
    refine ⟨?_, by norm_num [corner]; linarith, ?_⟩
    · simp only [flatAffine, legAt, turn, angle_eq_quarter (show 1 / 5 ≤ z by linarith),
        radius_eq_abs (show 1 / 4 ≤ |z| by rw [abs_of_pos (by linarith)]; linarith),
        abs_of_pos (show 0 < z by linarith)]
      simp [side]
    · rw [show firstVertex 3 = 0 from rfl, show lastVertex 3 = 2 from rfl]
      simp [flatLinear, vertex, Matrix.cons_val_two]
      norm_num
  have hread : ∀ s, time s ∈ Icc (19 / 20 : ℝ) 1 → strand (arcOfLeg up 3) s =
      (1 / 2, axisY, 1 / 2 + outward up * (flatLeg 3 (time s)).2.2 / (2 * cubeLevel)) :=
    fun s hs => by
    obtain ⟨h₁, h₂, -⟩ := hrun s hs
    have hg : (0 : ℝ) ≤ (flatLeg 3 (time s)).2.2 := by
      linarith [show (0 : ℝ) ≤ corner by norm_num [corner]]
    rw [strand, (harc s).1, h₁]
    cases up <;> simp [onSide, outward] <;>
      (rw [readBack_axis (by simpa [abs_of_nonneg hg] using h₂)]; norm_num)
  refine ⟨?_, ?_⟩
  · rw [hread _ hU.self_of_nhds]
    have : time (level up) = topTime := by cases up <;> simp [htime, level]
    rw [this, flatLeg_top]
    cases up <;> norm_num [level, outward, cubeLevel]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU.eventually_nhds] with s hs hs'
  have h := hread s hs'.self_of_nhds
  refine ⟨by rw [h], by rw [h], ?_⟩
  have hd : (deriv (strand (arcOfLeg up 3)) s).1 = 0 ∧
      (deriv (strand (arcOfLeg up 3)) s).2.1 = 0 := by
    have hev : strand (arcOfLeg up 3) =ᶠ[𝓝 s] fun u => (1 / 2, axisY,
        (strand (arcOfLeg up 3) u).2.2) := hs'.mono fun u hu => by simp only [hread u hu]
    have hsd := (contDiff_strand (arcOfLeg up 3)).differentiable (by simp) s
    obtain ⟨d, hd⟩ : ∃ d, HasDerivAt (fun u => (strand (arcOfLeg up 3) u).2.2) d s :=
      ⟨_, hsd.snd.snd.hasDerivAt⟩
    rw [hev.deriv_eq, ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const s axisY).prodMk hd)).deriv]
    exact ⟨rfl, rfl⟩
  refine Diagram.frontFraming_of_vertical hs hd.1 hd.2 ?_ (strand_front _ hs).2
  obtain ⟨h₁, h₂, h₃⟩ := hrun s hs'.self_of_nhds
  rw [(harc s).1, (harc s).2, fderiv_readBack_onSide, h₁, h₃]
  set g := (flatLeg 3 (time s)).2.2
  have hg : 0 ≤ g := by linarith [show (0 : ℝ) ≤ corner by norm_num [corner]]
  have hz : 9 / 100 ≤ 4 * g - 1 := le_trans (by norm_num [corner]) h₂
  rw [fderiv_readBack (σ := 0) (q := (0, 0, g)) hg
    (Or.inr (Or.inr (show 3 / 40 < 4 * g - 1 by linarith)))]
  cases up <;> simp [onSide, readSpeed, skew_of_ge hz]

theorem deriv_curves (r : Fin 5) (s : ℝ) :
    deriv (curves.curve r) s = (deriv (strand r) s).2 :=
  (show curves.curve r = Prod.snd ∘ strand r from rfl) ▸
    (hasFDerivAt_snd.comp_hasDerivAt s
      ((contDiff_strand r).differentiable (by simp) s).hasDerivAt).deriv

/-! ### The diagram -/

theorem isCentred_axisBoundary (X : C) : (axisBoundary X).IsCentred := by
  rintro a rfl
  exact ⟨rfl, rfl⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem isGood_curves {col : pillowGraph.Colouring C} {X Y : C}
    (h₀ : col.ribbon (0 : Fin 5) = X) (h₄ : col.ribbon (4 : Fin 5) = Y) :
    curves.IsGood col (axisBoundary X) (axisBoundary Y) where
  annular _ := rfl
  contDiff r := (contDiff_strand r).snd
  regular r s hs := by
    rw [show deriv (curves.curve r) s = _ from deriv_curves r s]
    exact (strand_front r hs).1
  injective r r' s hs s' hs' e := strand_injective hs hs' e
  contDiff_across c := by
    show ContDiff ℝ ∞ fun q : ℝ × ℝ => (3 / 5 * (q.1 - 1 / 2) * Real.sqrt 2 + 77 / 100) / (6 / 5)
    fun_prop
  across_increases c q hq := by
    have h : HasFDerivAt (curves.across c)
        ((Real.sqrt 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      refine HasFDerivAt.congr_of_eventuallyEq (f := fun q : ℝ × ℝ =>
        (Real.sqrt 2 / 2) * q.1 + (77 / 100 - 3 / 10 * Real.sqrt 2) / (6 / 5))
        ((hasFDerivAt_fst.const_mul _).add_const _) (Eventually.of_forall fun q => ?_)
      simp [curves]
      ring
    rw [h.fderiv]
    simp
  high_pos c := by norm_num [curves, couponHeight, cubeLevel]
  square_mem c q hq := by
    obtain ⟨up, rfl⟩ := exists_couponOf c
    obtain ⟨hq', e⟩ := square_curves up hq
    have h := ((square_room hq').1.onSide up).readBack_mem
    rw [e] at h
    refine ⟨h.2, ?_⟩
    obtain ⟨-, hq₀, hq₁⟩ := hq
    cases up <;> simp [PlanarCurves.square, curves, couponOf, couponLevel, couponHeight,
      cubeLevel] <;> constructor <;> linarith
  square_injective c c' q hq q' hq' e := by
    have h : (curves.square c q).2 = (curves.square c' q').2 := by rw [e]
    obtain ⟨-, a₀, a₁⟩ := hq
    obtain ⟨-, b₀, b₁⟩ := hq'
    obtain ⟨up, rfl⟩ := exists_couponOf c
    obtain ⟨up', rfl⟩ := exists_couponOf c'
    cases up <;> cases up' <;> first
      | rfl
      | (exfalso
         simp [PlanarCurves.square, curves, couponOf, couponLevel, couponHeight, cubeLevel] at h
         linarith)
  avoids r c s hs q hq e := Pillow.avoids r c hs hq e
  attached c top := by
    refine ⟨[1 / 3, 2 / 3], by simp [List.sortedLT_iff_pairwise]; norm_num,
      by simp; norm_num, ?_⟩
    have key : ∀ up j,
        curves.curve (arcOfLeg up j) (level !(up == isUpper j)) =
            curves.square (couponOf up) (port j, level (up == isUpper j)) ∧
          0 < outward (up == isUpper j) * (-outward (!(up == isUpper j)) *
            (deriv (curves.curve (arcOfLeg up j)) (level !(up == isUpper j))).2) := by
      intro up j
      obtain ⟨hp, k, hk, hd⟩ := strand_base up j
      have hq : (port j, level (up == isUpper j)) ∈ unitSquare := by
        refine ⟨?_, by cases up == isUpper j <;> simp [level]⟩
        fin_cases j <;> norm_num [port, side]
      obtain ⟨-, he⟩ := square_curves up hq
      refine ⟨?_, ?_⟩
      · show (strand _ _).2 = _
        rw [hp]
        rw [show (if up then level (up == isUpper j) else 1 - level (up == isUpper j)) =
          level (isUpper j) by cases up <;> cases isUpper j <;> simp [level]] at he
        rw [he]
      · rw [deriv_curves, hd]
        cases up <;> cases isUpper j <;> simp [outward, hk]
    fin_cases c <;> cases top
    · refine .cons ?_ (.cons ?_ .nil)
      · have h := key false 1
        rw [(port_eq 1).trans (show _ = (1 : ℝ) / 3 by rfl)] at h
        exact h
      · have h := key false 3
        rw [(port_eq 3).trans (show _ = (2 : ℝ) / 3 by rfl)] at h
        exact h
    · refine .cons ?_ (.cons ?_ .nil)
      · have h := key false 2
        rw [(port_eq 2).trans (show _ = (1 : ℝ) / 3 by rfl)] at h
        exact h
      · have h := key false 0
        rw [(port_eq 0).trans (show _ = (2 : ℝ) / 3 by rfl)] at h
        exact h
    · refine .cons ?_ (.cons ?_ .nil)
      · have h := key true 2
        rw [(port_eq 2).trans (show _ = (1 : ℝ) / 3 by rfl)] at h
        exact h
      · have h := key true 0
        rw [(port_eq 0).trans (show _ = (2 : ℝ) / 3 by rfl)] at h
        exact h
    · refine .cons ?_ (.cons ?_ .nil)
      · have h := key true 1
        rw [(port_eq 1).trans (show _ = (1 : ℝ) / 3 by rfl)] at h
        exact h
      · have h := key true 3
        rw [(port_eq 3).trans (show _ = (2 : ℝ) / 3 by rfl)] at h
        exact h
  mem r s hs h := ⟨(strand_mem r hs).1.2, (strand_mem r hs).2 h⟩
  free b hb := by
    obtain ⟨hpt, hev⟩ := strand_end hb
    refine ⟨b.2, ((1 / 2, axisY), (1, 0), bif b.2 then Y else X, true), by cases b.2 <;> rfl, ?_,
      ?_, ?_, hev.mono fun s h => h.2.1⟩
    · obtain ⟨r, e⟩ := b
      rcases (isFree_pillowGraph r e).1 hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h₀, h₄]
    · obtain ⟨r, e⟩ := b
      rcases (isFree_pillowGraph r e).1 hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · show (strand _ _).2 = _
      rw [hpt]
  covered top a ha := by
    obtain rfl : a = ((1 / 2, axisY), (1, 0), bif top then Y else X, true) := by
      cases top <;> exact ha
    refine ⟨((if top then (4 : Fin 5) else (0 : Fin 5) : Fin 5), top), ?_, ?_⟩
    · exact (isFree_pillowGraph _ _).2 (by cases top <;> simp)
    · show (strand _ _).2 = _
      rw [(strand_end (b := ((if top then (4 : Fin 5) else (0 : Fin 5) : Fin 5), top))
        ((isFree_pillowGraph _ _).2 (by cases top <;> simp))).1]

/-- **The pillow is a diagram in the cube, over its planar drawing.** -/
theorem exists_diagram {col : pillowGraph.Colouring C} {X Y : C}
    (h₀ : col.ribbon (0 : Fin 5) = X) (h₄ : col.ribbon (4 : Fin 5) = Y) :
    ∃ D : Diagram (axisBoundary X) (axisBoundary Y), D.shape =
      Shape.mk pillowGraph col strand framing fun c q => (1 / 2, curves.square c q) := by
  refine Diagram.exists_over_planar (isGood_curves h₀ h₄) (isCentred_axisBoundary X)
    (isCentred_axisBoundary Y) strand framing contDiff_strand contDiff_framing (fun _ _ => rfl)
    (fun r s hs => (strand_mem r hs).1.1) (fun r s hs => ⟨?_, ?_⟩) (fun c top b hb => ?_)
    fun b hb => (strand_end hb).2.mono fun s h => ⟨h.1, h.2.2⟩
  · exact Diagram.frontFraming_fst hs (strand_front r hs).2
  · exact Diagram.viewerPart_frontFraming hs (strand_front r hs).2 (strand_front r hs).1
  · obtain ⟨up, j, rfl, rfl, rfl⟩ := exists_leg c top b hb
    obtain ⟨hp, k, -, hd⟩ := strand_base up j
    have hq : (port j, level (isUpper j)) ∈ unitSquare := by
      refine ⟨?_, by cases isUpper j <;> simp [level]⟩
      fin_cases j <;> norm_num [port, side]
    exact ⟨by rw [hp, readBack_onSide, (square_room hq).2.2.2]; cases up <;> rfl, by rw [hd]⟩

end DefectTQFT.Pillow

end
