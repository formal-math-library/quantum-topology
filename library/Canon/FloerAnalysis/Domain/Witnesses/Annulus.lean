/-
The annulus with an arc from one boundary circle to the other and the circle in the middle, and
charts at the ends of the arc and at the crossing.
-/
import Canon.FloerAnalysis.Domain.Witnesses.HalfDisc
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The annulus cut along an arc and a circle

The arc goes from one boundary circle of the annulus to the other and crosses the circle in the
middle once.  The arc alone cuts the annulus into a rectangle, the arc and the circle cut it into
two.

## Main results

* `FloerAnalysis.Annulus.boundary_surface`: the two boundary circles.
* `FloerAnalysis.Annulus.endChart_spec`: the chart onto the half disc at an end of the arc.
* `FloerAnalysis.Annulus.isCrossingChart_middleChart`: the chart at the crossing.
* `FloerAnalysis.Annulus.components_arc`, `FloerAnalysis.Annulus.connectedComponentIn_arc_core`:
  the components of the complements.
-/

open Set Topology

noncomputable section

namespace FloerAnalysis.Annulus

/-- The annulus. -/
abbrev Surface : Type := UnitAddCircle × unitInterval

/-- The arc from one boundary circle to the other. -/
def arc : Set Surface := {p | p.1 = 0}

/-- The circle in the middle. -/
def core : Set Surface := {p | (p.2 : ℝ) = 1 / 2}

/-- The end of the arc on the lower or on the upper boundary circle. -/
def endPoint (upper : Bool) : Surface := (0, if upper then 1 else 0)

/-- The crossing of the arc with the circle in the middle. -/
def crossing : Surface := (0, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The two boundary circles are the boundary of the annulus. -/
theorem boundary_surface : TopManifold.boundary 2 Surface = {p | p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨x, t⟩
  obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_circle (AddCircle.homeomorphCircle one_ne_zero x)
  have h := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (x := x) (y := t)
    ⟨(AddCircle.homeomorphCircle one_ne_zero).toOpenPartialHomeomorph.trans φ, by simpa using hφ⟩
    ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩
  change (x, t) ∈ TopManifold.boundary 2 Surface ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  rfl

/-- The angle in `(-1 / 2, 1 / 2)` off the point `-1 / 2` of the circle. -/
def angleChart : OpenPartialHomeomorph ℝ UnitAddCircle :=
  AddCircle.openPartialHomeomorphCoe 1 (-1 / 2)

/-- The angle of the class of a small number. -/
theorem angleChart_symm_coe {x : ℝ} (hx : |x| < 1) :
    angleChart.symm ((x / 4 : ℝ) : UnitAddCircle) = x / 4 ∧
      ((x / 4 : ℝ) : UnitAddCircle) ∈ angleChart.target := by
  have hs : x / 4 ∈ angleChart.source := by
    rw [abs_lt] at hx
    exact ⟨by linarith, by norm_num; linarith⟩
  exact ⟨angleChart.left_inv hs, angleChart.map_source hs⟩

/-- The class of a small number is zero only for the number zero. -/
theorem coe_div_four_eq_zero_iff {x : ℝ} (hx : |x| < 1) :
    ((x / 4 : ℝ) : UnitAddCircle) = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h0 := (angleChart_symm_coe (x := 0) (by simp)).1
  have h1 := (angleChart_symm_coe hx).1
  rw [h] at h1
  rw [zero_div, AddCircle.coe_zero, h1] at h0
  linarith

section EndChart

/-- The coordinates near the lower end of the arc: twice the height and four times the angle. -/
def lowerCoord (p : Surface) : EuclideanHalfSpace 2 :=
  ⟨!₂[2 * (p.2 : ℝ), 4 * angleChart.symm p.1], by simpa using p.2.2.1⟩

/-- The point with given coordinates near the lower end of the arc. -/
def lowerPoint (v : EuclideanHalfSpace 2) : Surface :=
  (((v.val 1 / 4 : ℝ) : UnitAddCircle), Set.projIcc 0 1 zero_le_one (v.val 0 / 2))

/-- The coordinates of a point of the half disc are small. -/
theorem abs_coord_lt {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 1) (i : Fin 2) : |v i| < 1 :=
  (PiLp.norm_apply_le v i).trans_lt hv

/-- The height of the point with given coordinates. -/
theorem lowerPoint_snd {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1) :
    ((lowerPoint v).2 : ℝ) = v.val 0 / 2 := by
  have h0 := abs_lt.1 (abs_coord_lt hv 0)
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [v.2], by linarith⟩)

/-- The point with given coordinates has these coordinates. -/
theorem lowerCoord_lowerPoint {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1) :
    lowerCoord (lowerPoint v) = v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · change 2 * ((lowerPoint v).2 : ℝ) = v.val 0
    rw [lowerPoint_snd hv]; ring
  · change 4 * angleChart.symm ((v.val 1 / 4 : ℝ) : UnitAddCircle) = v.val 1
    rw [(angleChart_symm_coe (abs_coord_lt hv 1)).1]; ring

/-- The coordinates are continuous where they are used. -/
theorem continuousOn_lowerCoord : ContinuousOn lowerCoord {p | p.1 ∈ angleChart.target} := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).continuousOn
  · exact continuousOn_const.mul (angleChart.continuousOn_symm.comp continuous_fst.continuousOn
      fun _ hp => hp)

/-- The chart onto the half disc at the lower end of the arc. -/
def lowerChart : OpenPartialHomeomorph Surface (EuclideanHalfSpace 2) where
  toFun := lowerCoord
  invFun := lowerPoint
  source := {p | p.1 ∈ angleChart.target} ∩ lowerCoord ⁻¹' {v | ‖v.val‖ < 1}
  target := {v | ‖v.val‖ < 1}
  map_source' _ hp := hp.2
  map_target' v hv := ⟨(angleChart_symm_coe (abs_coord_lt hv 1)).2, by
    rw [mem_preimage, lowerCoord_lowerPoint hv]; exact hv⟩
  left_inv' p hp := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · have h : ((angleChart.symm p.1 : ℝ) : UnitAddCircle) = p.1 := angleChart.right_inv hp.1
      simpa [lowerCoord, lowerPoint] using h
    · rw [lowerPoint_snd hp.2]
      simp [lowerCoord]
  right_inv' v hv := lowerCoord_lowerPoint hv
  open_source := continuousOn_lowerCoord.isOpen_inter_preimage
    (angleChart.open_target.preimage continuous_fst)
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  open_target := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := continuousOn_lowerCoord.mono inter_subset_left
  continuousOn_invFun := by
    have h (i : Fin 2) : Continuous fun v : EuclideanHalfSpace 2 => v.val i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (((AddCircle.continuous_mk' _).comp ((h 1).div_const 4)).prodMk
      (continuous_projIcc.comp ((h 0).div_const 2))).continuousOn

/-- The chart onto the half disc at an end of the arc. -/
def endChart : Bool → OpenPartialHomeomorph Surface (EuclideanHalfSpace 2)
  | false => lowerChart
  | true => ((Homeomorph.refl UnitAddCircle).prodCongr
      unitInterval.symmHomeomorph).toOpenPartialHomeomorph.trans lowerChart

/-- The angle and the height of the point with given coordinates. -/
theorem endChart_symm (upper : Bool) {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1) :
    ((endChart upper).symm v).1 = ((v.val 1 / 4 : ℝ) : UnitAddCircle) ∧
      (((endChart upper).symm v).2 : ℝ) = if upper then 1 - v.val 0 / 2 else v.val 0 / 2 := by
  cases upper
  · exact ⟨rfl, lowerPoint_snd hv⟩
  · exact ⟨rfl, congrArg (1 - ·) (lowerPoint_snd hv)⟩

/-- The chart is centred at the end of the arc, the arc is its axis, and it misses the circle in
the middle. -/
theorem endChart_spec (upper : Bool) {B : Set Surface} (hB : B ⊆ core) :
    (endChart upper).target = {v | ‖v.val‖ < 1} ∧ (endChart upper).symm 0 = endPoint upper ∧
      ∀ v : EuclideanHalfSpace 2, ‖v.val‖ < 1 →
        ((endChart upper).symm v ∈ arc ∪ B ↔ v.val 1 = 0) := by
  refine ⟨by cases upper <;> simp [endChart, lowerChart], ?_, fun v hv => ?_⟩
  · have h := endChart_symm upper HalfDisc.norm_zero_lt
    have h0 : ∀ i, (0 : EuclideanHalfSpace 2).val i = 0 := fun _ => rfl
    refine Prod.ext (h.1.trans (by simp [h0, endPoint])) (Subtype.ext (h.2.trans ?_))
    cases upper <;> simp [h0, endPoint]
  · have h := endChart_symm upper hv
    have h1 : (endChart upper).symm v ∉ B := fun hv' => by
      have h2 := h.2.symm.trans (hB hv')
      have h3 := abs_lt.1 (abs_coord_lt hv 0)
      cases upper <;> simp at h2 <;> linarith
    rw [mem_union, or_iff_left h1, arc, mem_ofPred_eq, h.1,
      coe_div_four_eq_zero_iff (abs_coord_lt hv 1)]

/-- A chart onto the half disc that is centred at a point of the arc is centred at one of its
ends. -/
theorem symm_zero_eq {c : OpenPartialHomeomorph Surface (EuclideanHalfSpace 2)}
    (hc : c.target = {v | ‖v.val‖ < 1}) (h : c.symm 0 ∈ arc) :
    c.symm 0 = endPoint false ∨ c.symm 0 = endPoint true := by
  have hb := HalfDisc.symm_zero_mem_boundary hc
  rw [boundary_surface] at hb
  exact hb.imp (Prod.ext h) (Prod.ext h)

end EndChart

section MiddleChart

/-- The complex coordinate near the crossing of the arc with the circle in the middle. -/
def middleCoord (p : Surface) : ℂ :=
  ⟨4 * ((p.2 : ℝ) - 1 / 2), 4 * angleChart.symm p.1⟩

/-- The point with given coordinate near the crossing. -/
def middlePoint (z : ℂ) : Surface :=
  (((z.im / 4 : ℝ) : UnitAddCircle), Set.projIcc 0 1 zero_le_one (1 / 2 + z.re / 4))

/-- The height of the point with given coordinate. -/
theorem middlePoint_snd {z : ℂ} (hz : ‖z‖ < 1) :
    ((middlePoint z).2 : ℝ) = 1 / 2 + z.re / 4 := by
  have h0 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)

/-- The imaginary part of a point of the disc is small. -/
theorem abs_im_lt {z : ℂ} (hz : ‖z‖ < 1) : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hz

/-- The point with given coordinate has this coordinate. -/
theorem middleCoord_middlePoint {z : ℂ} (hz : ‖z‖ < 1) : middleCoord (middlePoint z) = z := by
  refine Complex.ext ?_ ?_
  · simp only [middleCoord, middlePoint_snd hz]; ring
  · simp only [middleCoord, middlePoint, (angleChart_symm_coe (abs_im_lt hz)).1]; ring

/-- The coordinate is continuous where it is used. -/
theorem continuousOn_middleCoord : ContinuousOn middleCoord {p | p.1 ∈ angleChart.target} := by
  refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (f := fun p : Surface =>
    (4 * ((p.2 : ℝ) - 1 / 2), 4 * angleChart.symm p.1)) (ContinuousOn.prodMk ?_ ?_)
  · exact (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).sub
      continuous_const)).continuousOn
  · exact continuousOn_const.mul (angleChart.continuousOn_symm.comp continuous_fst.continuousOn
      fun _ hp => hp)

/-- The chart onto the unit disc at the crossing. -/
def middleChart : OpenPartialHomeomorph Surface ℂ where
  toFun := middleCoord
  invFun := middlePoint
  source := {p | p.1 ∈ angleChart.target} ∩ middleCoord ⁻¹' Metric.ball 0 1
  target := Metric.ball 0 1
  map_source' _ hp := hp.2
  map_target' z hz := by
    have hz : ‖z‖ < 1 := by simpa using hz
    exact ⟨(angleChart_symm_coe (abs_im_lt hz)).2, by simpa [middleCoord_middlePoint hz] using hz⟩
  left_inv' p hp := by
    have h : ((angleChart.symm p.1 : ℝ) : UnitAddCircle) = p.1 := angleChart.right_inv hp.1
    refine Prod.ext (by simpa [middleCoord, middlePoint] using h) (Subtype.ext ?_)
    rw [middlePoint_snd (by simpa using hp.2)]
    simp only [middleCoord]; ring
  right_inv' z hz := middleCoord_middlePoint (by simpa using hz)
  open_source := continuousOn_middleCoord.isOpen_inter_preimage
    (angleChart.open_target.preimage continuous_fst) Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := continuousOn_middleCoord.mono inter_subset_left
  continuousOn_invFun :=
    (((AddCircle.continuous_mk' _).comp (Complex.continuous_im.div_const 4)).prodMk
      (continuous_projIcc.comp (continuous_const.add
        (Complex.continuous_re.div_const 4)))).continuousOn

/-- The chart at the crossing is a crossing chart of the arc and the circle. -/
theorem isCrossingChart_middleChart :
    Manifold3.IsCrossingChart univ arc core crossing
      ((Homeomorph.Set.univ Surface).toOpenPartialHomeomorph.trans middleChart) := by
  refine ⟨by simp [middleChart], ?_, fun z hz => ?_⟩
  · change middlePoint 0 = crossing
    refine Prod.ext (by simp [middlePoint, crossing]) (Subtype.ext ?_)
    rw [middlePoint_snd (by simp)]
    simp [crossing]
  · have hz : ‖z‖ < 1 := by simpa using hz
    refine ⟨coe_div_four_eq_zero_iff (abs_im_lt hz), ?_⟩
    change ((middlePoint z).2 : ℝ) = 1 / 2 ↔ _
    rw [middlePoint_snd hz]
    constructor <;> intro h <;> linarith

end MiddleChart

section Slab

/-- The part of the annulus off the arc with heights in a given set. -/
def slab (I : Set unitInterval) : Set Surface := {0}ᶜ ×ˢ I

/-- The heights below or above the circle in the middle. -/
def half (upper : Bool) : Set unitInterval :=
  {t | if upper then 1 / 2 < (t : ℝ) else (t : ℝ) < 1 / 2}

/-- The circle without the point zero is an open interval. -/
def circleOff : ↥({0}ᶜ : Set UnitAddCircle) ≃ₜ ↥(Ioo (0 : ℝ) 1) :=
  (Homeomorph.setCongr (by simp [AddCircle.openPartialHomeomorphCoe])).trans
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).toHomeomorphSourceTarget.symm.trans
      (Homeomorph.setCongr (by simp [AddCircle.openPartialHomeomorphCoe])))

/-- A slab over an interval of heights is contractible. -/
theorem contractibleSpace_slab {I : Set unitInterval} (hI : Convex ℝ (Subtype.val '' I))
    (hne : I.Nonempty) : ContractibleSpace ↥(slab I) := by
  have h1 : ContractibleSpace ↥(Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  have h2 : ContractibleSpace ↥(Subtype.val '' I) := hI.contractibleSpace (hne.image _)
  have h3 : ContractibleSpace ↥({0}ᶜ : Set UnitAddCircle) := circleOff.contractibleSpace
  have h4 : ContractibleSpace ↥I :=
    (IsEmbedding.subtypeVal.homeomorphImage I).contractibleSpace
  exact (Homeomorph.Set.prod _ _).contractibleSpace

/-- A slab over an interval of heights is connected. -/
theorem isPreconnected_slab {I : Set unitInterval} (hI : Convex ℝ (Subtype.val '' I)) :
    IsPreconnected (slab I) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa [slab] using isPreconnected_empty
  · have := contractibleSpace_slab hI hne
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- All heights form an interval. -/
theorem convex_univ : Convex ℝ (Subtype.val '' (univ : Set unitInterval)) := by
  rw [image_univ, Subtype.range_coe_subtype]; exact convex_Icc 0 1

/-- The heights on one side of the circle form an interval. -/
theorem convex_half (upper : Bool) : Convex ℝ (Subtype.val '' half upper) := by
  have h : Subtype.val '' half upper =
      Icc (0 : ℝ) 1 ∩ if upper then Ioi (1 / 2) else Iio (1 / 2) := by
    ext x
    cases upper <;> simp [half, and_comm]
  rw [h]
  refine (convex_Icc 0 1).inter ?_
  cases upper
  · exact convex_Iio _
  · exact convex_Ioi _

/-- There are heights on both sides of the circle. -/
theorem half_nonempty (upper : Bool) : (half upper).Nonempty :=
  ⟨if upper then 1 else 0, by cases upper <;> norm_num [half]⟩

/-- The annulus without the arc is a slab. -/
theorem compl_arc : arcᶜ = slab univ := by ext; simp [arc, slab]

/-- The slab over all heights is not empty. -/
theorem slab_univ_nonempty : (slab univ).Nonempty := by
  have := contractibleSpace_slab convex_univ univ_nonempty
  exact nonempty_coe_sort.1 inferInstance

/-- The annulus without the arc has one component. -/
theorem components_arc : connectedComponentIn arcᶜ '' arcᶜ = {slab univ} := by
  have h : ∀ p ∈ slab univ, connectedComponentIn (slab univ) p = slab univ := fun p hp =>
    (isPreconnected_slab convex_univ).connectedComponentIn hp
  rw [compl_arc, image_congr h, slab_univ_nonempty.image_const]

/-- Without the arc and the circle the annulus has two components, one on either side of the
circle. -/
theorem connectedComponentIn_arc_core {p : Surface} {upper : Bool} (hp : p ∈ slab (half upper)) :
    connectedComponentIn (arc ∪ core)ᶜ p = slab (half upper) := by
  have hsub : slab (half upper) ⊆ (arc ∪ core)ᶜ := by
    rintro q ⟨h1, h2⟩ (h | h)
    · exact h1 h
    · rw [core, mem_ofPred_eq] at h
      cases upper <;> simp [half, h] at h2
  refine Subset.antisymm (fun q hq => ?_)
    ((isPreconnected_slab (convex_half upper)).subset_connectedComponentIn hp hsub)
  have hpC := mem_connectedComponentIn (hsub hp)
  have hheight : ContinuousOn (fun r : Surface => (r.2 : ℝ))
      (connectedComponentIn (arc ∪ core)ᶜ p) :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have hne : ∀ r ∈ connectedComponentIn (arc ∪ core)ᶜ p, (r.2 : ℝ) ≠ 1 / 2 := fun r hr h =>
    connectedComponentIn_subset _ _ hr (Or.inr h)
  refine ⟨fun h => connectedComponentIn_subset _ _ hq (Or.inl h), ?_⟩
  have hp2 := hp.2
  by_contra hlt
  cases upper
  · obtain ⟨r, hr, h⟩ := isPreconnected_connectedComponentIn.intermediate_value hpC hq hheight
      (show (1 / 2 : ℝ) ∈ _ from ⟨le_of_lt (by simpa [half] using hp2), by simpa [half] using hlt⟩)
    exact hne r hr h
  · obtain ⟨r, hr, h⟩ := isPreconnected_connectedComponentIn.intermediate_value hq hpC hheight
      (show (1 / 2 : ℝ) ∈ _ from ⟨by simpa [half] using hlt, le_of_lt (by simpa [half] using hp2)⟩)
    exact hne r hr h

/-- A point of the chart at the crossing, off the arc, lies above the circle if its real part is
positive and below it if its real part is negative. -/
theorem middlePoint_mem_slab_iff {z : ℂ} (hz : ‖z‖ < 1) (him : z.im ≠ 0) (upper : Bool) :
    middlePoint z ∈ slab (half upper) ↔ if upper then 0 < z.re else z.re < 0 := by
  rw [slab, mem_prod, half, mem_ofPred_eq, middlePoint_snd hz, and_iff_right
    (show (middlePoint z).1 ∈ ({0}ᶜ : Set UnitAddCircle) from
      fun h => him ((coe_div_four_eq_zero_iff (abs_im_lt hz)).1 h))]
  cases upper
  · simp only [Bool.false_eq_true, if_false]; constructor <;> intro h <;> linarith
  · simp only [if_true]; constructor <;> intro h <;> linarith

/-- A point of the chart at an end of the arc, off the arc, lies on the side of that end. -/
theorem endChart_symm_mem_slab_iff {v : EuclideanHalfSpace 2} (hv : ‖v.val‖ < 1)
    (h1 : v.val 1 ≠ 0) {upper upper' : Bool} :
    (endChart upper).symm v ∈ slab (half upper') ↔ upper = upper' := by
  have h := endChart_symm upper hv
  have h0 := abs_lt.1 (abs_coord_lt hv 0)
  rw [slab, mem_prod, half, mem_ofPred_eq, h.2, and_iff_right
    (show ((endChart upper).symm v).1 ∈ ({0}ᶜ : Set UnitAddCircle) from
      fun h' => h1 ((coe_div_four_eq_zero_iff (abs_coord_lt hv 1)).1 (h.1.symm.trans h')))]
  cases upper <;> cases upper' <;> simp <;> linarith

end Slab

end FloerAnalysis.Annulus

end
