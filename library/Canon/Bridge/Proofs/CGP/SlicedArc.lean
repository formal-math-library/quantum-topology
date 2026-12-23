import Canon.Bridge.Proofs.CGP.SlicedKink

/-!
# The plain arc of a downward colour

The plain arc with both ends on the top whose left end points down is the cup of the upward colour
followed by the crossing and a full twist on the right: the maps of `RibbonGraphB.Kink` carry the
arc, continued by vertical ribbons, to the picture of that expression.

## Main results

* `RibbonDiagramB.OtherBridge.draws_cup_down`: the plain arc shows the composite.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.Kink

open Real

variable {C : Type u} [Category.{v} C]

/-- The framing of a strand in the plane of the arc. -/
abbrev frontFraming : ℝ → ℝ × ℝ × ℝ := fun _ => (1, 0, 0)

/-- A vertical segment over the line of the row. -/
def rowSegment (y τ : ℝ) : ℝ × ℝ × ℝ := (1 / 2, y, τ)

/-- The arc over the centre, in the lower half. -/
def lowArc : ℝ → ℝ × ℝ × ℝ := squeeze false ∘ arc true 0 (1 / 2, 1 / 2)

/-- A segment in the third quarter of the heights. -/
def middleSegment (y : ℝ) : ℝ → ℝ × ℝ × ℝ := squeeze true ∘ squeeze false ∘ rowSegment y

/-- A segment in the last quarter of the heights. -/
def topSegment (y : ℝ) : ℝ → ℝ × ℝ × ℝ := squeeze true ∘ squeeze true ∘ rowSegment y

theorem differentiable_squeeze (b : Bool) : Differentiable ℝ (squeeze b) := fun p =>
  (hasFDerivAt_squeeze b p).differentiableAt

theorem differentiable_segment (y : ℝ) : Differentiable ℝ (rowSegment y) :=
  (differentiable_const _).prodMk ((differentiable_const y).prodMk differentiable_id)

theorem differentiable_lowArc : Differentiable ℝ lowArc :=
  (differentiable_squeeze false).comp ((contDiff_arc _ _ _).differentiable (by simp))

theorem differentiable_middleSegment (y : ℝ) : Differentiable ℝ (middleSegment y) :=
  (differentiable_squeeze true).comp ((differentiable_squeeze false).comp (differentiable_segment y))

theorem differentiable_topSegment (y : ℝ) : Differentiable ℝ (topSegment y) :=
  (differentiable_squeeze true).comp ((differentiable_squeeze true).comp (differentiable_segment y))

theorem middleSegment_apply (y τ : ℝ) : middleSegment y τ = (1 / 2, y, 1 / 2 + τ / 4) := by
  simp [middleSegment, rowSegment, squeeze, level]
  ring

theorem topSegment_apply (y τ : ℝ) : topSegment y τ = (1 / 2, y, 3 / 4 + τ / 4) := by
  simp [topSegment, rowSegment, squeeze, level]
  ring

theorem lowArc_apply (s : ℝ) :
    lowArc s = (1 / 2, 1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2, (1 - arcHeight s) / 2) := by
  simp [lowArc, arc, squeeze, level, outward]
  norm_num

theorem deriv_middleSegment (y τ : ℝ) : deriv (middleSegment y) τ = (0, 0, 1 / 4) := by
  rw [funext (middleSegment_apply y)]
  exact ((hasDerivAt_const τ _).prodMk
    ((hasDerivAt_const τ _).prodMk (((hasDerivAt_id' τ).div_const 4).const_add _))).deriv

theorem deriv_topSegment (y τ : ℝ) : deriv (topSegment y) τ = (0, 0, 1 / 4) := by
  rw [funext (topSegment_apply y)]
  exact ((hasDerivAt_const τ _).prodMk
    ((hasDerivAt_const τ _).prodMk (((hasDerivAt_id' τ).div_const 4).const_add _))).deriv

/-- A retraction to a half of the cube keeps the framing to the front. -/
theorem map_squeeze_front (b : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (σ : ℝ)
    (X : C) : (curveFigure γ frontFraming σ X).map (squeeze b) =
      curveFigure (squeeze b ∘ γ) frontFraming σ X := by
  refine (curveFigureOn_map_squeeze b hγ _ _ _ _).trans ?_
  simp [curveFigure]

/-- The image of a strand in the middle band. -/
theorem map_kinkMap {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (hx : ∀ s, (γ s).1 = 1 / 2)
    (σ : ℝ) (X : C) :
    (curveFigure γ frontFraming σ X).map (kinkMap 1) =
      curveFigure (rollMap 1 ∘ γ) (fun s => fderiv ℝ (kinkMap 1) (γ s) (1, 0, 0)) σ X := by
  refine (curveFigureOn_map (differentiable_kinkMap 1) hγ _ _ _ _).trans ?_
  rw [show kinkMap 1 ∘ γ = rollMap 1 ∘ γ from funext fun s => kinkMap_of_plane 1 (hx s)]
  rfl

theorem rollMap_middle {q : ℝ × ℝ × ℝ} (h : IsMiddle q) :
    rollMap 1 q = (1 / 2 - (q.2.1 - 1 / 2) * sin (rollAngle q.2.2),
      1 / 2 + (q.2.1 - 1 / 2) * cos (rollAngle q.2.2), q.2.2) := by
  have hd : discCut q.1 q.2.1 = 1 := by
    rw [discCut, smoothStep_of_le (by norm_num) (by linarith [h.radius]), sub_zero]
  obtain ⟨x, y, z⟩ := q
  obtain rfl : x = 1 / 2 := h.1
  simp only [rollMap] at hd ⊢
  rw [hd]
  simp [sub_eq_add_neg]

/-- The figure of the lower layer. -/
theorem map_kinkMap_lowArc (σ : ℝ) (X : C) :
    (curveFigure lowArc frontFraming σ X).map (kinkMap 1) =
      curveFigure lowArc frontFraming (-σ) X := by
  have hy : ∀ s, IsMiddle (lowArc s) := fun s => by
    rw [lowArc_apply]
    exact ⟨rfl, by linarith [smoothStep_nonneg (1 / 3) (2 / 3) s],
      by linarith [smoothStep_le_one (1 / 3) (2 / 3) s]⟩
  rw [map_kinkMap differentiable_lowArc fun s => (hy s).1]
  have e := curveFigure_comp_affine_rev (zero_lt_one' ℝ) lowArc frontFraming σ X
  simp only [sub_zero, one_mul] at e
  refine Eq.trans ?_ e
  have hband : ∀ s ∈ Icc (0 : ℝ) 1,
      rollAngle (lowArc s).2.2 = -π ∧ ∀ y, tiltAngle y (lowArc s).2.2 = -π := by
    intro s hs
    have h1 : 1 / 8 ≤ (lowArc s).2.2 := by
      rw [lowArc_apply]
      linarith [arcHeight_le_half s]
    have h2 : (lowArc s).2.2 ≤ 1 / 2 := by
      rw [lowArc_apply]
      linarith [arcHeight_nonneg hs]
    simp [rollAngle, tiltAngle, bandCut_of_ge h1, crossTime_of_le h2,
      twistTime_of_le (by linarith : (lowArc s).2.2 ≤ 3 / 4)]
  refine curveFigure_congr_frame ((differentiable_rollMap 1).comp differentiable_lowArc)
    (differentiable_lowArc.comp (differentiable_id.const_sub 1)) (fun s hs => ?_) σ X
    fun s hs => ⟨1, one_pos, 0, ?_⟩
  · rw [Function.comp_apply, rollMap_middle (hy s), (hband s hs).1, sin_neg, cos_neg, sin_pi,
      cos_pi]
    have hS : smoothStep (1 / 3) (2 / 3) (1 - s) = 1 - smoothStep (1 / 3) (2 / 3) s := by
      have := smoothStep_one_sub (a := 1 / 3) (b := 2 / 3) (by norm_num) s
      norm_num at this
      exact this
    simp only [lowArc_apply, Function.comp_apply, id_eq, arcHeight_one_sub, hS]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
  · rw [one_smul, zero_smul, add_zero, fderiv_kinkMap_normal 1 (hy s)]
    simp only [one_mul, (hband s hs).2, sin_neg, sin_pi, cos_neg, cos_pi, neg_zero, zero_mul,
      zero_smul, add_zero]
    rw [fderiv_rollMap_horizontal 1 (hy s)]
    simp [(hband s hs).1]

/-- The figures of the crossing layer. -/
theorem map_kinkMap_middle (b : Bool) (σ : ℝ) (X : C) :
    (curveFigure (middleSegment (if b then 3 / 4 else 1 / 4)) frontFraming σ X).map (kinkMap 1) =
      ((curveFigure (roundStrand b) roundFraming σ X).map (squeeze false)).map (squeeze true) := by
  set y : ℝ := if b then 3 / 4 else 1 / 4 with hyb
  have hy : ∀ τ, IsMiddle (middleSegment y τ) := fun τ => by
    rw [middleSegment_apply]
    refine ⟨rfl, ?_⟩
    cases b <;> norm_num [hyb]
  have hγ := differentiable_middleSegment y
  have hr : Differentiable ℝ (roundStrand b) :=
    (contDiff_roundStrand b).differentiable (by simp)
  rw [map_kinkMap hγ fun τ => (hy τ).1]
  simp only [curveFigure]
  rw [curveFigureOn_map_squeeze false hr,
    curveFigureOn_map_squeeze true (γ := squeeze false ∘ roundStrand b)
      ((differentiable_squeeze false).comp hr)]
  have hz : ∀ τ ∈ Icc (0 : ℝ) 1, rollAngle (middleSegment y τ).2.2 = arcAngle τ ∧
      cos (tiltAngle y (middleSegment y τ).2.2) = cos (arcAngle τ) ∧
      sin (tiltAngle y (middleSegment y τ).2.2) * (2 * y - 1) = -sin (arcAngle τ) / 2 := by
    intro τ hτ
    rw [middleSegment_apply]
    have h1 : bandCut (1 / 2 + τ / 4) = 1 := bandCut_of_ge (by linarith [hτ.1])
    have h2 : crossTime (1 / 2 + τ / 4) = smoothStep (4 / 9) (5 / 9) τ := by
      rw [crossTime]
      congr 1
      ring
    have h3 : twistTime (1 / 2 + τ / 4) = 0 := twistTime_of_le (by linarith [hτ.2])
    refine ⟨?_, ?_⟩
    · rw [rollAngle, h1, h2, one_mul, arcAngle]
    · rw [tiltAngle, h1, h2, h3, one_mul]
      cases b
      · simp only [hyb, Bool.false_eq_true, if_false,
          smoothStep_of_le (by norm_num : (2 / 5 : ℝ) < 3 / 5) (by norm_num : (1 / 4 : ℝ) ≤ 2 / 5),
          zero_mul, add_zero, ← arcAngle.eq_def]
        exact ⟨by trivial, by ring⟩
      · simp only [hyb, if_true,
          smoothStep_of_ge (by norm_num : (2 / 5 : ℝ) < 3 / 5) (by norm_num : (3 / 5 : ℝ) ≤ 3 / 4),
          one_mul]
        have e : π * (smoothStep (4 / 9) (5 / 9) τ - 1) +
            (2 * π * (0 - 1) - 2 * π * (smoothStep (4 / 9) (5 / 9) τ - 1)) =
              -arcAngle τ - 2 * π := by
          rw [arcAngle]
          ring
        rw [e, cos_sub_two_pi, sin_sub_two_pi, cos_neg, sin_neg]
        exact ⟨by trivial, by ring⟩
  refine curveFigure_congr_frame ((differentiable_rollMap 1).comp hγ)
    ((differentiable_squeeze true).comp ((differentiable_squeeze false).comp hr))
    (fun τ hτ => ?_) σ X fun τ hτ => ?_
  · rw [Function.comp_apply, rollMap_middle (hy τ), (hz τ hτ).1, middleSegment_apply]
    simp only [Function.comp_apply, squeeze, roundStrand, level, Bool.false_eq_true, if_true,
      if_false]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> cases b <;> norm_num [hyb, outward] <;> ring
  · refine ⟨1, one_pos, 4 * sin (tiltAngle y (middleSegment y τ).2.2), ?_⟩
    obtain ⟨ha, hc, hs⟩ := hz τ hτ
    have hyy : (middleSegment y τ).2.1 = y := by rw [middleSegment_apply]
    have hdv : deriv (rollMap 1 ∘ middleSegment y) τ =
        (1 / 4 : ℝ) • fderiv ℝ (rollMap 1) (middleSegment y τ) (0, 0, 1) := by
      rw [fderiv_comp_deriv τ (differentiable_rollMap 1 _) (hγ τ), deriv_middleSegment, ← map_smul]
      simp
    rw [hdv, fderiv_kinkMap_normal 1 (hy τ), smul_smul, one_smul]
    simp only [one_mul, hyy, hs, hc]
    rw [fderiv_rollMap_horizontal 1 (hy τ), one_mul, ha]
    refine Eq.trans ?_ (add_assoc _ _ _).symm
    rw [← add_smul]
    rw [show -sin (tiltAngle y (middleSegment y τ).2.2) +
      4 * sin (tiltAngle y (middleSegment y τ).2.2) * (1 / 4) = 0 by ring, zero_smul, add_zero]
    simp only [roundFraming]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The figures of the layer of the twist. -/
theorem map_kinkMap_top {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) (σ : ℝ) (X : C)
    {ν : ℝ → ℝ × ℝ × ℝ}
    (hν : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ),
      ν τ = (b * cos (tiltAngle y (3 / 4 + τ / 4)),
        b * (sin (tiltAngle y (3 / 4 + τ / 4)) * (2 * y - 1)), 0)) :
    (curveFigure (topSegment y) frontFraming σ X).map (kinkMap 1) =
      ((curveFigure (rowSegment y) ν σ X).map (squeeze true)).map (squeeze true) := by
  have hm : ∀ τ, IsMiddle (topSegment y τ) := fun τ => by
    rw [topSegment_apply]
    exact ⟨rfl, hy⟩
  have hγ := differentiable_topSegment y
  rw [map_kinkMap hγ fun τ => (hm τ).1]
  simp only [curveFigure]
  rw [curveFigureOn_map_squeeze true (differentiable_segment y),
    curveFigureOn_map_squeeze true (γ := squeeze true ∘ rowSegment y)
      ((differentiable_squeeze true).comp (differentiable_segment y))]
  have hz : ∀ τ ∈ Icc (0 : ℝ) 1, rollAngle (topSegment y τ).2.2 = 0 := fun τ hτ => by
    rw [topSegment_apply, rollAngle, crossTime_of_ge (by linarith [hτ.1])]
    ring
  refine curveFigure_congr_frame ((differentiable_rollMap 1).comp hγ) hγ (fun τ hτ => ?_) σ X
    fun τ hτ => ?_
  · exact rollMap_eq_self (by simp [hz τ hτ])
  · obtain ⟨b, hb, e⟩ := hν τ hτ
    refine ⟨b, hb, 4 * b * sin (tiltAngle y (3 / 4 + τ / 4)), ?_⟩
    have hdv : deriv (rollMap 1 ∘ topSegment y) τ =
        (1 / 4 : ℝ) • fderiv ℝ (rollMap 1) (topSegment y τ) (0, 0, 1) := by
      rw [fderiv_comp_deriv τ (differentiable_rollMap 1 _) (hγ τ), deriv_topSegment, ← map_smul]
      simp
    rw [hdv, fderiv_kinkMap_normal 1 (hm τ), smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    simp only [one_mul, topSegment_apply]
    rw [show b * -sin (tiltAngle y (3 / 4 + τ / 4)) +
      4 * b * sin (tiltAngle y (3 / 4 + τ / 4)) * (1 / 4) = 0 by ring, zero_smul, add_zero]
    have hm' : IsMiddle (1 / 2, y, 3 / 4 + τ / 4) := by simpa only [topSegment_apply] using hm τ
    have hz' : rollAngle (3 / 4 + τ / 4) = 0 := by simpa only [topSegment_apply] using hz τ hτ
    rw [fderiv_rollMap_horizontal 1 hm', one_mul, hz', e]
    simp

/-- A strand over the line of the row with vertical tangent lies in the middle band. -/
theorem isPlane_of_mem {γ : ℝ → ℝ × ℝ × ℝ} {σ : ℝ} (hσ : σ ≠ 0) {X : C}
    (hm : ∀ s, IsMiddle (γ s))
    (hT : ∀ s, (deriv γ s).1 = 0 ∧
      (deriv γ s).2.1 + (deriv γ s).2.2 * (2 * (γ s).2.1 - 1) ≠ 0)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (curveFigure γ frontFraming σ X).1) : IsPlane z := by
  obtain ⟨s, -, a, ha, b, hb, e, rfl⟩ := hz
  exact ⟨hm s, deriv γ s, (hT s).1, (hT s).2, ⟨a * σ, mul_ne_zero ha.ne' hσ, rfl⟩, b, hb, e, rfl⟩

theorem tangent_lowArc (s : ℝ) : (deriv lowArc s).1 = 0 ∧
    (deriv lowArc s).2.1 + (deriv lowArc s).2.2 * (2 * (lowArc s).2.1 - 1) ≠ 0 := by
  have h := (hasFDerivAt_squeeze false _).comp_hasDerivAt s
    (hasDerivAt_arc true 0 (1 / 2, 1 / 2) s)
  have e : deriv lowArc s = squeezeL (0 * (1 / 2 : ℝ) * deriv arcBump s,
      deriv (smoothStep (1 / 3) (2 / 3)) s / 2, -(outward true * deriv arcHeight s)) := h.deriv
  rw [e, squeezeL_apply, lowArc_apply]
  refine ⟨by simp, ne_of_gt ?_⟩
  simp only [outward, if_true, one_mul]
  set S := smoothStep (1 / 3) (2 / 3) s
  have hS := deriv_smoothStep_nonneg (by norm_num : (1 / 3 : ℝ) < 2 / 3) s
  rcases lt_trichotomy s (1 / 2) with h1 | h1 | h1
  · have h2 : S < 1 / 2 := smoothStep_third_lt_half h1
    nlinarith [mul_pos (deriv_arcHeight_pos h1) (sub_pos.2 h2)]
  · have h2 : S = 1 / 2 := by
      show smoothStep (1 / 3) (2 / 3) s = 1 / 2
      rw [h1]
      exact smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
    have h3 := deriv_smoothStep_midpoint_pos (a := 1 / 3) (b := 2 / 3) (by norm_num)
    norm_num at h3
    rw [h1, h2]
    linarith
  · have h2 : 1 / 2 < S := by
      have h3 : smoothStep (1 / 3) (2 / 3) (1 - s) < 1 / 2 := smoothStep_third_lt_half (by linarith)
      have h4 := smoothStep_one_sub (a := 1 / 3) (b := 2 / 3) (by norm_num) s
      norm_num at h4
      linarith
    nlinarith [mul_pos (neg_pos.2 (deriv_arcHeight_neg h1)) (sub_pos.2 h2)]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The arc continued by vertical ribbons is carried by the maps to an isotopic diagram. -/
theorem isotopic_kinkMap {A B : Boundary C} (L D : Diagram A B) (V : C)
    (hL : L.figure = curveFigure lowArc frontFraming 1 V ⊔
      ((curveFigure (middleSegment (1 / 4)) frontFraming (-1) V ⊔
          curveFigure (middleSegment (3 / 4)) frontFraming 1 V) ⊔
        (curveFigure (topSegment (1 / 4)) frontFraming (-1) V ⊔
          curveFigure (topSegment (3 / 4)) frontFraming 1 V)))
    (hD : D.figure = L.figure.map (kinkMap 1)) : L.IsotopicB D := by
  have hsnd : L.figure.2 = ∅ := by
    rw [hL]
    simp [curveFigure]
  have hplane : ∀ z ∈ L.figure.1, IsPlane z := by
    intro z hz
    rw [hL] at hz
    simp only [Prod.fst_sup, sup_eq_union, mem_union] at hz
    rcases hz with hz | (hz | hz) | hz | hz
    · refine isPlane_of_mem one_ne_zero (fun s => ?_) tangent_lowArc hz
      rw [lowArc_apply]
      exact ⟨rfl, by linarith [smoothStep_nonneg (1 / 3) (2 / 3) s],
        by linarith [smoothStep_le_one (1 / 3) (2 / 3) s]⟩
    all_goals
      refine isPlane_of_mem (by norm_num) (fun s => ?_) (fun s => ?_) hz
      · simp only [middleSegment_apply, topSegment_apply]
        exact ⟨rfl, by norm_num, by norm_num⟩
      · simp only [deriv_middleSegment, deriv_topSegment, middleSegment_apply, topSegment_apply]
        norm_num
  have hsupp : ∀ p ∈ L.support, IsMiddle p := fun p hp => by
    rw [Diagram.support_eq_image_fst L hsnd] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact (hplane z hz).1
  refine Diagram.isotopic_of_maps_of_no_coupon hsnd contDiff_kinkMap kinkMap_zero
    (fun t p hp => kinkMap_of_notMem t hp) (fun t _ => ⟨?_, ⟨1 / 16, by norm_num, ?_⟩, ?_, ?_⟩) hD
  · exact (injOn_kinkMap t).mono hsupp
  · exact fun p hp => kinkMap_of_height t (hp.imp_right fun h => by linarith)
  · intro p hp hc
    rw [kinkMap_of_plane t (hsupp p hp).1]
    exact rollMap_mem_openCube t ((hsupp p hp).radius.trans_lt (by norm_num)) hc.2
  · exact fun z hz => isPlane_map (hplane z hz) t

end RibbonGraphB.Kink

namespace RibbonDiagramB.OtherBridge

open RibbonGraphB.Kink Real

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

open Canon Canon.SlicedTangle

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over two centre points side by side. -/
theorem cylinder_pair (a b : C × Bool) :
    ((RibbonDiagramB.point a).tensor (RibbonDiagramB.point b)).cylinder =
      curveFigure (rowSegment (1 / 4)) frontFraming (outward a.2) a.1 ⊔
        curveFigure (rowSegment (3 / 4)) frontFraming (outward b.2) b.1 := by
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  simp only [Boundary.tensor, RibbonDiagramB.point, image_singleton, iSup_union, iSup_singleton,
    Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect]
  norm_num
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the arcs of a centre point. -/
theorem arcsFigure_point (top : Bool) (a : C × Bool) :
    Boundary.arcsFigure top 0 (RibbonDiagramB.point a) =
      curveFigure (arc top 0 (1 / 2, 1 / 2)) frontFraming (-outward a.2) a.1 := by
  simp only [Boundary.arcsFigure, RibbonDiagramB.point, iSup_singleton, arcFigure_eq_curveFigure]
  congr 1
  funext s
  simp [arcFraming, frontFraming]

/-- **The plain arc of a downward colour shows the cup, the crossing and the twist.** -/
theorem draws_cup_down (V : C) :
    Draws (genFigure (Generator.cup (V, false) : Generator C (BracketedColour C)))
      (genExpression (Generator.cup (V, false))) := by
  show ∃ D D' : Diagram (boundary (FreeMonoidalCategory.unit (C := C × Bool)))
      (boundary ((FreeMonoidalCategory.of (V, false)).tensor (.of (V, true)))),
    D.figure = Boundary.arcsFigure true 0 (RibbonDiagramB.point (V, false)) ∧
      D'.figure = ((RibbonDiagramB.cup V).comp
        ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp
          ((RibbonDiagramB.id (.of (V, false))).tensor
            (RibbonDiagramB.twist (.of (V, true))))) : RibbonDiagramB C _ _).figure ∧
        D.toHom ℤ = D'.toHom ℤ
  obtain ⟨Dc, hc⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.cup V)
  obtain ⟨Dx, hx⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.crossing (.of (V, true)) (.of (V, false)) : RibbonDiagramB C _ _)
  obtain ⟨Dt, ht⟩ := RibbonDiagramB.isDrawn
    ((RibbonDiagramB.id (.of (V, false))).tensor (RibbonDiagramB.twist (.of (V, true))) :
      RibbonDiagramB C _ _)
  obtain ⟨E, hE, hiso⟩ := exists_roundCrossing V Dx hx
  obtain ⟨U, hU₁, hU₂⟩ := Dx.exists_isStack Dt
  obtain ⟨D', hD'₁, hD'₂⟩ := Dc.exists_isStack U
  obtain ⟨U', hU'₁, hU'₂⟩ := E.exists_isStack Dt
  obtain ⟨D'', hD''₁, hD''₂⟩ := Dc.exists_isStack U'
  have hpush := Boundary.isPush_zero_point _ centre_mem_openSquare V false
  obtain ⟨A, hA⟩ : ∃ A : Diagram (boundary (FreeMonoidalCategory.unit (C := C × Bool)))
      (boundary ((FreeMonoidalCategory.of (V, false)).tensor (.of (V, true)))),
      A.figure = Boundary.arcsFigure true 0 (RibbonDiagramB.point (V, false)) := by
    refine exists_diagram_arcs true (RibbonDiagramB.point (V, false)) hpush _ _ rfl ?_
    show (Boundary.tensor (RibbonDiagramB.point (V, false)) (RibbonDiagramB.point (V, true))).pts =
      (Boundary.tensor (RibbonDiagramB.point (V, false)) (RibbonDiagramB.point (V, false)).dual).pts
    simp only [Boundary.tensor, dual_point_pts, Bool.not_false]
  obtain ⟨I, hI⟩ := exists_diagram_cylinder
    (boundary ((FreeMonoidalCategory.of (V, false)).tensor (.of (V, true))))
  obtain ⟨G, hG₁, hG₂⟩ := I.exists_isStack I
  obtain ⟨L, hL₁, hL₂⟩ := A.exists_isStack G
  refine ⟨A, D', hA, ?_, ?_⟩
  · rw [show D'.figure = Dc.figure.map (squeeze false) ⊔ U.figure.map (squeeze true) from
      Prod.ext hD'₁ hD'₂, show U.figure = Dx.figure.map (squeeze false) ⊔
      Dt.figure.map (squeeze true) from Prod.ext hU₁ hU₂, hc, hx, ht]
    rfl
  · have eA : L.toHom ℤ = A.toHom ℤ := by
      rw [← RibbonCat.stackHom_toHom ℤ ⟨hL₁, hL₂⟩, ← RibbonCat.stackHom_toHom ℤ ⟨hG₁, hG₂⟩,
        ← RibbonCat.idHom_eq ℤ hI, RibbonCat.stackHom_idHom_right,
        RibbonCat.stackHom_idHom_right]
    have eD : D''.toHom ℤ = D'.toHom ℤ := by
      rw [← RibbonCat.stackHom_toHom ℤ ⟨hD''₁, hD''₂⟩, ← RibbonCat.stackHom_toHom ℤ ⟨hD'₁, hD'₂⟩,
        ← RibbonCat.stackHom_toHom ℤ ⟨hU'₁, hU'₂⟩, ← RibbonCat.stackHom_toHom ℤ ⟨hU₁, hU₂⟩,
        Diagram.toHom_eq_of_isomorphic ℤ (Relation.EqvGen.rel _ _ hiso)]
    rw [← eA, ← eD]
    have hLfig : L.figure = curveFigure lowArc frontFraming 1 V ⊔
        ((curveFigure (middleSegment (1 / 4)) frontFraming (-1) V ⊔
            curveFigure (middleSegment (3 / 4)) frontFraming 1 V) ⊔
          (curveFigure (topSegment (1 / 4)) frontFraming (-1) V ⊔
            curveFigure (topSegment (3 / 4)) frontFraming 1 V)) := by
      rw [show L.figure = A.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) from
        Prod.ext hL₁ hL₂, show G.figure = I.figure.map (squeeze false) ⊔
        I.figure.map (squeeze true) from Prod.ext hG₁ hG₂, hA, hI, arcsFigure_point,
        show boundary ((FreeMonoidalCategory.of (V, false)).tensor (.of (V, true))) =
          (RibbonDiagramB.point (V, false)).tensor (RibbonDiagramB.point (V, true)) from rfl, cylinder_pair]
      simp only [Figure.map_sup, outward, Bool.false_eq_true, if_true, if_false, neg_neg]
      have hd := differentiable_squeeze
      have hs := differentiable_segment
      rw [map_squeeze_front _ ((contDiff_arc _ _ _).differentiable (by simp)),
        map_squeeze_front _ (hs _), map_squeeze_front _ (hs _), map_squeeze_front _ (hs _),
        map_squeeze_front _ (hs _), map_squeeze_front _ ((hd _).comp (hs _)),
        map_squeeze_front _ ((hd _).comp (hs _)), map_squeeze_front _ ((hd _).comp (hs _)),
        map_squeeze_front _ ((hd _).comp (hs _))]
      rfl
    refine Diagram.toHom_eq_of_isomorphic ℤ (Relation.EqvGen.rel _ _
      (isotopic_kinkMap L D'' V hLfig ?_))
    rw [hLfig]
    simp only [Figure.map_sup]
    rw [map_kinkMap_lowArc]
    rw [show D''.figure = Dc.figure.map (squeeze false) ⊔ U'.figure.map (squeeze true) from
      Prod.ext hD''₁ hD''₂, show U'.figure = E.figure.map (squeeze false) ⊔
      Dt.figure.map (squeeze true) from Prod.ext hU'₁ hU'₂, hc, hE, ht, iSup_bool_eq]
    simp only [Figure.map_sup]
    refine congrArg₂ (· ⊔ ·) ?_ (congrArg₂ (· ⊔ ·) ?_ ?_)
    · show (Boundary.arcsFigure true 0 (RibbonDiagramB.point (V, true))).map (squeeze false) = _
      rw [arcsFigure_point, map_squeeze_front _ ((contDiff_arc _ _ _).differentiable (by simp))]
      simp [outward, lowArc]
    · have h₀ := map_kinkMap_middle false (-1) V
      have h₁ := map_kinkMap_middle true 1 V
      simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁
      rw [h₀, h₁, sup_comm]
      simp [outward]
    · show (((RibbonDiagramB.point (V, false)).cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
        ((RibbonDiagramB.point (V, true)).tubeFigure Block.fullTurn).map (Block.tube fun _ => Block.rHalf)).map
          (squeeze true)).map (squeeze true) = _
      rw [Boundary.cylinder_eq_iSup_curveFigure,
        Boundary.tubeFigure_eq_iSup_curveFigure _ Block.isResting_fullTurn.1]
      simp only [RibbonDiagramB.point, iSup_singleton, outward, Bool.false_eq_true, if_true, if_false]
      rw [curveFigure, curveFigure, curveFigureOn_map_tube_const _ (by fun_prop),
        curveFigureOn_map_tube_const _ (fun τ => by
          have := Block.isResting_fullTurn.1
          exact ((((Block.contDiff_tube this).comp (contDiff_const.prodMk
            (contDiff_const.prodMk contDiff_id)))).differentiable (by simp)) τ), Figure.map_sup, Figure.map_sup]
      refine congrArg₂ (· ⊔ ·) ((map_kinkMap_top ⟨by norm_num, by norm_num⟩ (-1) V
        (ν := frontFraming) fun τ hτ => ⟨1, one_pos, ?_⟩).trans ?_).symm
        ((map_kinkMap_top ⟨by norm_num, by norm_num⟩ 1 V
          (ν := fun τ => (Block.turnScale τ * cos (Block.turnAngle τ),
            Block.turnScale τ * sin (Block.turnAngle τ) / 2, 0)) fun τ hτ =>
          ⟨Block.turnScale τ, by linarith [(Block.turnScale_mem τ).1], ?_⟩).trans ?_).symm
      · rw [tiltAngle, crossTime_of_ge (by linarith [hτ.1]),
          smoothStep_of_le (by norm_num : (2 / 5 : ℝ) < 3 / 5) (by norm_num)]
        simp [frontFraming]
      · congr 4 <;> funext τ <;>
          simp [rowSegment, Block.tube, Block.lHalf, Block.app_rect, Block.lin_rect, frontFraming]
        norm_num
      · rw [tiltAngle, bandCut_of_ge (by linarith [hτ.1]), crossTime_of_ge (by linarith [hτ.1]),
          smoothStep_of_ge (by norm_num : (2 / 5 : ℝ) < 3 / 5) (by norm_num)]
        have e : twistTime (3 / 4 + τ / 4) = smoothStep (4 / 9) (5 / 9) τ := by
          rw [twistTime]
          congr 1
          ring
        rw [e, show (1 : ℝ) * (π * (1 - 1) + 1 * (2 * π * (smoothStep (4 / 9) (5 / 9) τ - 1) -
          2 * π * (1 - 1))) = Block.turnAngle τ - 2 * π by rw [Block.turnAngle]; ring,
          cos_sub_two_pi, sin_sub_two_pi]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ring
      · congr 4 <;> funext τ <;>
          simp [rowSegment, Block.tube, Block.rHalf, Block.fullTurn_eq_spin, Block.spin,
            Block.app, Block.lin, Block.rect] <;>
          constructor <;> ring

end RibbonDiagramB.OtherBridge

end
