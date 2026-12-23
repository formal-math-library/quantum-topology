/-
Pairs of discs on the axis west of a puncture and the homotopies between their isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.HalfPlane
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.JoiningIso
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Steady
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscFamilies
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturePush
import Mathlib.Topology.CompactOpen

/-!
# Pairs of discs on the axis of a puncture

In the coordinates of an embedded disc the negative reals are the axis west of the centre.  A pair
of discs beside the puncture is axial when the real radii of both discs run along the axis towards
the puncture and the first centre is not nearer to it than the second.  Shrunk discs of axial pairs
lie in a neighbourhood of the axis which is a half plane with the axis as a horizontal line, where
axial pairs are steady; so isotopies through axial pairs with the same ends are homotopic.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.OnAxis`: a point of the axis.
* `FactorizationHomology.Bridge.Puncture.IsAxial`: an axial pair of discs.
* `FactorizationHomology.Bridge.Puncture.axisMap`: the half plane about the axis.

## Main results

* `FactorizationHomology.Bridge.Puncture.homotopic_of_isAxial`.
-/

open Set Metric Topology CategoryTheory
open Canon (SurfaceOrientation DiscEmbeddings DiscConfiguration PlaneDisc planeDiscCentre
  discToPlane IsPlaneOrientationPreservingAt)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1)

/-- The orientation of the surface without the centre of an embedded disc. -/
abbrev punctured : SurfaceOrientation ({d.centrePoint}ᶜ : Set S) :=
  o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl

/-- A point of the axis west of the puncture: in the coordinates of the disc a negative real. -/
def OnAxis (x : ({d.centrePoint}ᶜ : Set S)) : Prop :=
  (x : S) ∈ d.coord.source ∧ (d.coord x).im = 0 ∧ (d.coord x).re < 0

/-- A pair of discs whose real radii run along the axis towards the puncture, the first centre not
nearer to it than the second. -/
def IsAxial (e : DiscEmbeddings (punctured d) 2) : Prop :=
  (∀ (i : Fin 2) (z : PlaneDisc), (z : ℂ).im = 0 → 0 ≤ (z : ℂ).re →
      OnAxis d (e.1 (i, z)) ∧ (d.coord (e.centres i)).re ≤ (d.coord (e.1 (i, z))).re) ∧
    (d.coord (e.centres 0)).re ≤ (d.coord (e.centres 1)).re

/-! ### The half plane about the axis -/

/-- The distance from the puncture of the column at a real part. -/
def axisRadius (X : ℝ) : ℝ :=
  (1 + Real.exp X)⁻¹

/-- The relative height of the row at an imaginary part. -/
def axisSpread (Y : ℝ) : ℝ :=
  (Y - 1) / (1 + |Y - 1|)

theorem axisRadius_pos (X : ℝ) : 0 < axisRadius X :=
  inv_pos.2 (by positivity)

theorem axisRadius_lt_one (X : ℝ) : axisRadius X < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos X))

theorem strictAnti_axisRadius : StrictAnti axisRadius := fun X Y h =>
  inv_strictAnti₀ (by positivity) (add_lt_add_of_le_of_lt le_rfl (Real.exp_lt_exp.2 h))

theorem abs_axisSpread_lt (Y : ℝ) : |axisSpread Y| < 1 := by
  rw [axisSpread, abs_div, abs_of_pos (by positivity : 0 < 1 + |Y - 1|),
    div_lt_one (by positivity)]
  exact lt_one_add _

theorem strictMono_axisSpread : StrictMono axisSpread := fun X Y h => by
  rw [axisSpread, axisSpread, div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt 0 (X - 1) with hX | hX <;> rcases le_or_gt 0 (Y - 1) with hY | hY
  · rw [abs_of_nonneg hX, abs_of_nonneg hY]
    nlinarith
  · linarith
  · rw [abs_of_neg hX, abs_of_nonneg hY]
    nlinarith
  · rw [abs_of_neg hX, abs_of_neg hY]
    nlinarith

/-- The half plane drawn about the axis: columns go to columns, the row at height `1` to the
axis. -/
def axisMap (w : ℂ) : ℂ :=
  ⟨-axisRadius w.re, axisRadius w.re * (1 - axisRadius w.re) * axisSpread w.im⟩

theorem continuous_axisMap : Continuous axisMap := by
  have hr : Continuous fun w : ℂ => axisRadius w.re :=
    (continuous_const.add (Real.continuous_exp.comp Complex.continuous_re)).inv₀
      fun w => (add_pos one_pos (Real.exp_pos _)).ne'
  have hs : Continuous fun w : ℂ => axisSpread w.im :=
    (Complex.continuous_im.sub continuous_const).div
      (continuous_const.add (Complex.continuous_im.sub continuous_const).abs)
      fun w => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne'
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (hr.neg.prodMk ((hr.mul (continuous_const.sub hr)).mul hs))

theorem injective_axisMap : Function.Injective axisMap := fun w v h => by
  have hr : axisRadius w.re = axisRadius v.re := neg_injective (congrArg Complex.re h)
  have hre := strictAnti_axisRadius.injective hr
  have hi : axisRadius w.re * (1 - axisRadius w.re) * axisSpread w.im =
      axisRadius v.re * (1 - axisRadius v.re) * axisSpread v.im := congrArg Complex.im h
  rw [← hr] at hi
  exact Complex.ext hre (strictMono_axisSpread.injective (mul_left_cancel₀
    (mul_pos (axisRadius_pos _) (sub_pos.2 (axisRadius_lt_one _))).ne' hi))

theorem re_axisMap_neg (w : ℂ) : (axisMap w).re < 0 :=
  neg_neg_of_pos (axisRadius_pos _)

theorem axisMap_mem_ball (w : ℂ) : axisMap w ∈ ball (0 : ℂ) 1 := by
  have h0 := axisRadius_pos w.re
  have h1 := axisRadius_lt_one w.re
  obtain ⟨hl, hu⟩ := abs_lt.1 (abs_axisSpread_lt w.im)
  rw [mem_ball_zero_iff]
  have hq : axisSpread w.im ^ 2 ≤ 1 := by nlinarith
  refine (sq_lt_one_iff₀ (norm_nonneg (axisMap w))).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change -axisRadius w.re * -axisRadius w.re +
    axisRadius w.re * (1 - axisRadius w.re) * axisSpread w.im *
      (axisRadius w.re * (1 - axisRadius w.re) * axisSpread w.im) < 1
  nlinarith [mul_le_mul_of_nonneg_left hq
    (sq_nonneg (axisRadius w.re * (1 - axisRadius w.re))), mul_pos h0 (sub_pos.2 h1)]

theorem isPlaneOrientationPreservingAt_axisMap (p : ℂ) :
    IsPlaneOrientationPreservingAt axisMap p := by
  refine Canon.isPlaneOrientationPreservingAt_of_isotopy
    (fun t z => ((1 - t : ℝ) : ℂ) * z + ((t : ℝ) : ℂ) * axisMap z) ?_ (fun t ht => ?_) ?_ ?_ p
  · have := continuous_axisMap
    fun_prop
  · obtain ⟨h₀, h₁⟩ := ht
    rcases h₀.eq_or_lt with rfl | h₀
    · exact fun z w h => by simpa using h
    intro z w h
    obtain ⟨hr, hi⟩ := Complex.ext_iff.1 h
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      at hr hi
    have hmono : StrictMono fun X : ℝ => (1 - t) * X + t * -axisRadius X := fun X Y hXY =>
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hXY.le (by linarith))
        (mul_lt_mul_of_pos_left (neg_lt_neg (strictAnti_axisRadius hXY)) h₀)
    have hre : z.re = w.re := hmono.injective hr
    have hc : 0 < axisRadius w.re * (1 - axisRadius w.re) :=
      mul_pos (axisRadius_pos _) (sub_pos.2 (axisRadius_lt_one _))
    have hmono' : StrictMono fun Y : ℝ =>
        (1 - t) * Y + t * (axisRadius w.re * (1 - axisRadius w.re) * axisSpread Y) :=
      fun X Y hXY => add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hXY.le (by linarith))
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (strictMono_axisSpread hXY) hc) h₀)
    have hz : (axisMap z).im = axisRadius w.re * (1 - axisRadius w.re) * axisSpread z.im := by
      rw [← hre]
      rfl
    rw [hz] at hi
    exact Complex.ext hre (hmono'.injective hi)
  · funext z
    simp
  · funext z
    simp

/-- The axis is in the half plane about it. -/
theorem exists_axisMap_eq {q : ℂ} (hq : ‖q‖ < 1) (him : q.im = 0) (hre : q.re < 0) :
    ∃ w : ℂ, 0 < w.im ∧ axisMap w = q := by
  have h1 : -q.re < 1 := by
    have := (abs_le.1 (Complex.abs_re_le_norm q)).1
    linarith
  have hpos : 0 < (-q.re)⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ (neg_pos.2 hre)).2 h1)
  refine ⟨⟨Real.log ((-q.re)⁻¹ - 1), 1⟩, one_pos, Complex.ext ?_ ?_⟩
  · change -axisRadius _ = q.re
    rw [axisRadius, Real.exp_log hpos, add_sub_cancel, inv_inv, neg_neg]
  · change _ * axisSpread 1 = q.im
    simp [axisSpread, him]

/-! ### Its positive embedding in the surface -/

/-- The coordinate of a point of the half plane. -/
abbrev halfPlaneCoord (x : HalfPlane.Carrier) : ℂ :=
  HalfPlane.pattern.position x

theorem halfPlaneCoord_discMap (z : Canon.gluingDisc 0) :
    halfPlaneCoord (HalfPlane.pattern.discMap z) = z :=
  Canon.GluingPattern.position_discMap _ z

theorem im_halfPlaneCoord_pos (x : HalfPlane.Carrier) : 0 < (halfPlaneCoord x).im := by
  obtain ⟨z, rfl⟩ := HalfPlane.surjective_discMap x
  rw [halfPlaneCoord_discMap]
  exact HalfPlane.im_pos_of_mem z

theorem continuous_halfPlaneCoord : Continuous halfPlaneCoord :=
  continuous_iff_continuousAt.2 fun _ =>
    HalfPlane.pattern.continuousAt_position fun i => i.elim0

theorem isOpen_image_halfPlaneCoord {V : Set HalfPlane.Carrier} (hV : IsOpen V) :
    IsOpen (halfPlaneCoord '' V) := by
  have e : halfPlaneCoord '' V = Subtype.val '' (HalfPlane.pattern.discMap ⁻¹' V) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := HalfPlane.surjective_discMap x
      exact ⟨z, hx, (halfPlaneCoord_discMap z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, halfPlaneCoord_discMap z⟩
  rw [e]
  exact (Canon.isOpen_gluingDisc 0).isOpenMap_subtype_val _
    (hV.preimage HalfPlane.pattern.discMap.continuous)

/-- The half plane about the axis, in the surface without the centre. -/
def axisEmbedding : C(HalfPlane.Carrier, ({d.centrePoint}ᶜ : Set S)) where
  toFun x := ⟨d.coord.symm (axisMap (halfPlaneCoord x)),
    d.coord_symm_ne_centrePoint (axisMap_mem_ball _)
      fun h => (re_axisMap_neg (halfPlaneCoord x)).ne (congrArg Complex.re h)⟩
  continuous_toFun := Continuous.subtype_mk (d.continuousOn_coord_symm.comp_continuous
    (continuous_axisMap.comp continuous_halfPlaneCoord) fun _ => axisMap_mem_ball _) _

omit [T2Space S] in
theorem axisEmbedding_mem_source (x : HalfPlane.Carrier) :
    (axisEmbedding d x : S) ∈ d.coord.source :=
  d.coord.map_target (d.coord_target.symm ▸ axisMap_mem_ball _)

omit [T2Space S] in
theorem coord_axisEmbedding (x : HalfPlane.Carrier) :
    d.coord (axisEmbedding d x) = axisMap (halfPlaneCoord x) :=
  d.coord.right_inv (d.coord_target.symm ▸ axisMap_mem_ball _)

theorem isOpenEmbedding_axisEmbedding : IsOpenEmbedding (axisEmbedding d) := by
  refine .of_continuous_injective_isOpenMap (axisEmbedding d).continuous (fun x y h => ?_)
    fun V hV => ?_
  · refine HalfPlane.pattern.injective_position (injective_axisMap ?_)
    rw [← coord_axisEmbedding d, ← coord_axisEmbedding d, h]
  · have hU : IsOpen ({d.centrePoint}ᶜ : Set S) := isClosed_singleton.isOpen_compl
    rw [hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, ← image_comp,
      show (Subtype.val ∘ axisEmbedding d : HalfPlane.Carrier → S) =
        d.coord.symm ∘ axisMap ∘ halfPlaneCoord from rfl, image_comp, image_comp]
    refine d.coord.symm.isOpen_image_of_subset_source
      (Canon.isOpen_image_of_continuousOn_injOn (isOpen_image_halfPlaneCoord hV)
        continuous_axisMap.continuousOn injective_axisMap.injOn) ?_
    rintro _ ⟨w, -, rfl⟩
    rw [d.coord.symm_source, d.coord_target]
    exact axisMap_mem_ball w

/-- A positive map to the half plane stays positive in the surface. -/
theorem isPositiveAt_axisEmbedding_comp {h : ℂ → HalfPlane.Carrier} {p : ℂ}
    (hh : HalfPlane.orientation.IsPositiveAt h p) :
    (punctured d).IsPositiveAt (fun z => axisEmbedding d (h z)) p := by
  have hs : h p ∈ HalfPlane.pattern.discChart.source := by
    rw [Canon.GluingPattern.discChart, Canon.planeChart_source]
    exact HalfPlane.surjective_discMap (h p)
  have hc : ContinuousAt (fun z => halfPlaneCoord (h z)) p :=
    continuous_halfPlaneCoord.continuousAt.comp hh.2.1
  have hf : IsPlaneOrientationPreservingAt (fun z => halfPlaneCoord (h z)) p := by
    refine (hh.2.2 _ (mem_insert _ _) hs).congr (Filter.Eventually.of_forall fun z => ?_)
    obtain ⟨w, hw⟩ := HalfPlane.surjective_discMap (h z)
    simp only [Function.comp_apply, ← hw, halfPlaneCoord_discMap]
    exact Canon.planeChart_apply _ _ w
  have hg : IsPlaneOrientationPreservingAt (axisMap ∘ fun z => halfPlaneCoord (h z)) p :=
    ((SurfaceOrientation.isPositiveAt_plane continuous_axisMap.continuousAt
      (isPlaneOrientationPreservingAt_axisMap _)).comp hf hc Filter.univ_mem
        continuous_axisMap.continuousOn injective_axisMap.injOn).preserves
  have hk : o.IsPositiveAt (d.coord.symm ∘ (axisMap ∘ fun z => halfPlaneCoord (h z))) p :=
    SurfaceOrientation.IsPositiveAt.comp (h := d.coord.symm)
      (f := axisMap ∘ fun z => halfPlaneCoord (h z))
      (d.isPositiveAt_coord_symm (axisMap_mem_ball _)) hg
      (continuous_axisMap.continuousAt.comp hc) (isOpen_ball.mem_nhds (axisMap_mem_ball _))
      d.continuousOn_coord_symm d.injOn_coord_symm
  exact SurfaceOrientation.isPositiveAt_restrict hk

/-- A map to the half plane which is positive in the surface is positive. -/
theorem isPositiveAt_of_axisEmbedding_comp {h : ℂ → HalfPlane.Carrier} {p : ℂ}
    (hh : (punctured d).IsPositiveAt (fun z => axisEmbedding d (h z)) p) :
    HalfPlane.orientation.IsPositiveAt h p := by
  have : Nonempty (Canon.gluingDisc 0) :=
    ⟨⟨Complex.I, HalfPlane.gluingDisc_zero.symm.subset (show 0 < Complex.I.im by simp)⟩⟩
  have hF : IsOpenEmbedding fun z : Canon.gluingDisc 0 =>
      axisEmbedding d (HalfPlane.pattern.discMap z) :=
    (isOpenEmbedding_axisEmbedding d).comp HalfPlane.pattern.isOpenEmbedding_discMap
  set c := Canon.planeChart (Canon.isOpen_gluingDisc 0) hF
  have hc_apply : ∀ x, c (axisEmbedding d x) = halfPlaneCoord x := fun x => by
    obtain ⟨z, rfl⟩ := HalfPlane.surjective_discMap x
    rw [halfPlaneCoord_discMap]
    exact Canon.planeChart_apply _ hF z
  have hsrc : axisEmbedding d (h p) ∈ c.source := by
    obtain ⟨z, hz⟩ := HalfPlane.surjective_discMap (h p)
    rw [Canon.planeChart_source, ← hz]
    exact ⟨z, rfl⟩
  have hsymm : (punctured d).IsPositiveAt c.symm (c (axisEmbedding d (h p))) := by
    rw [hc_apply]
    have hmem : halfPlaneCoord (h p) ∈ Canon.gluingDisc 0 :=
      HalfPlane.gluingDisc_zero.symm.subset (im_halfPlaneCoord_pos _)
    refine (isPositiveAt_axisEmbedding_comp d
      (HalfPlane.pattern.isPositiveAt_discChart_symm hmem)).congr ?_
    filter_upwards [(Canon.isOpen_gluingDisc 0).eventually_mem hmem] with w hw
    exact (congrArg _ (HalfPlane.pattern.discChart_symm_apply ⟨w, hw⟩)).trans
      (Canon.planeChart_symm_apply _ hF ⟨w, hw⟩).symm
  have hk := SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp hsymm hh hsrc
  have hcont : ContinuousAt h p :=
    (isOpenEmbedding_axisEmbedding d).isInducing.continuousAt_iff.2 hh.2.1
  refine (HalfPlane.pattern.isPositiveAt_discChart_symm_comp (f := fun z => halfPlaneCoord (h z))
    (hk.congr (Filter.Eventually.of_forall fun z => hc_apply (h z)))
    (continuous_halfPlaneCoord.continuousAt.comp hcont)
    (HalfPlane.gluingDisc_zero.symm.subset (im_halfPlaneCoord_pos _))).congr
      (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨w, hw⟩ := HalfPlane.surjective_discMap (h z)
  simp only [Function.comp_apply, ← hw, halfPlaneCoord_discMap]
  exact HalfPlane.pattern.discChart_symm_apply w

variable {r : ℕ}

/-- Discs of the half plane as discs beside the puncture. -/
def axisDiscs : C(DiscEmbeddings HalfPlane.orientation r, DiscEmbeddings (punctured d) r) where
  toFun e := ⟨(axisEmbedding d).comp e.1, (isOpenEmbedding_axisEmbedding d).comp e.2.1,
    fun i z hz => (isPositiveAt_axisEmbedding_comp d (e.2.2 i z hz)).congr
      ((isOpen_ball.eventually_mem hz).mono fun v hv => by
        simp only [discToPlane, dif_pos hv, ContinuousMap.comp_apply])⟩
  continuous_toFun := continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)

/-- A continuous family of discs inside the half plane about the axis comes from one of the half
plane. -/
theorem exists_axisDiscs_eq {X : Type*} [TopologicalSpace X]
    (f : C(X, DiscEmbeddings (punctured d) r))
    (hf : ∀ x q, (f x).1 q ∈ range (axisEmbedding d)) :
    ∃ g : C(X, DiscEmbeddings HalfPlane.orientation r), ∀ x, axisDiscs d (g x) = f x := by
  have hΦ := isOpenEmbedding_axisEmbedding d
  let back : ∀ x, C(Fin r × PlaneDisc, HalfPlane.Carrier) := fun x =>
    ⟨fun q => hΦ.isEmbedding.toHomeomorph.symm ⟨(f x).1 q, hf x q⟩,
      hΦ.isEmbedding.toHomeomorph.symm.continuous.comp ((f x).1.continuous.subtype_mk _)⟩
  have hback : ∀ x, (axisEmbedding d).comp (back x) = (f x).1 := fun x =>
    ContinuousMap.ext fun q =>
      congrArg Subtype.val (hΦ.isEmbedding.toHomeomorph.apply_symm_apply ⟨(f x).1 q, hf x q⟩)
  refine ⟨⟨fun x => ⟨back x, IsOpenEmbedding.of_comp _ hΦ
      (by rw [← ContinuousMap.coe_comp, hback x]; exact (f x).2.1), fun i z hz =>
        isPositiveAt_of_axisEmbedding_comp d (((f x).2.2 i z hz).congr ?_)⟩, ?_⟩,
    fun x => Subtype.ext (hback x)⟩
  · filter_upwards [isOpen_ball.eventually_mem hz] with v hv
    simp only [discToPlane, dif_pos hv]
    exact (ContinuousMap.congr_fun (hback x) (i, ⟨v, hv⟩)).symm
  · refine continuous_induced_rng.2
      ((ContinuousMap.isInducing_postcomp _ hΦ.isInducing).continuous_iff.2 ?_)
    exact (continuous_subtype_val.comp f.continuous).congr fun x => (hback x).symm

/-- An axial pair inside the half plane is steady there. -/
theorem isSteady_of_isAxial {e : DiscEmbeddings HalfPlane.orientation 2}
    (he : IsAxial d (axisDiscs d e)) : IsSteady HalfPlane.pattern e := by
  have key : ∀ x y, (d.coord (axisEmbedding d x)).re ≤ (d.coord (axisEmbedding d y)).re →
      (halfPlaneCoord x).re ≤ (halfPlaneCoord y).re := fun x y h => by
    rw [coord_axisEmbedding, coord_axisEmbedding] at h
    exact strictAnti_axisRadius.le_iff_ge.1 (neg_le_neg_iff.1 h)
  exact ⟨fun i z h₁ h₂ => ⟨im_halfPlaneCoord_pos _, key _ _ (he.1 i z h₁ h₂).2⟩, key _ _ he.2⟩

/-! ### Shrinking and the homotopy -/

omit [T2Space S] in
/-- Points of the axis lie in the half plane about it. -/
theorem mem_range_axisEmbedding {x : ({d.centrePoint}ᶜ : Set S)} (hx : OnAxis d x) :
    x ∈ range (axisEmbedding d) := by
  obtain ⟨w, hw, e⟩ := exists_axisMap_eq (mem_ball_zero_iff.1 (d.coord_mem_ball hx.1)) hx.2.1
    hx.2.2
  have hw' : w ∈ Canon.gluingDisc 0 := HalfPlane.gluingDisc_zero.symm.subset hw
  refine ⟨HalfPlane.pattern.discMap ⟨w, hw'⟩, Subtype.ext ?_⟩
  refine d.coord.injOn (axisEmbedding_mem_source d _) hx.1 ?_
  rw [coord_axisEmbedding, halfPlaneCoord_discMap, e]

/-- Shrinking keeps a pair axial. -/
theorem IsAxial.shrink {e : DiscEmbeddings (punctured d) 2} (he : IsAxial d e) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    IsAxial d ((DiscConfiguration.shrink 2 ρ hρ).precomp e) := by
  have hc : ∀ i, ((DiscConfiguration.shrink 2 ρ hρ).precomp e).centres i = e.centres i := fun i =>
    congrArg e.1 (Prod.ext rfl (Subtype.ext
      (by simp [DiscConfiguration.shrink, DiscConfiguration.toFun, planeDiscCentre])))
  refine ⟨fun i z h₁ h₂ => ?_, by rw [hc, hc]; exact he.2⟩
  rw [hc, DiscConfiguration.precomp_apply]
  exact he.1 i _ (by simp [DiscConfiguration.shrink, h₁])
    (by simpa [DiscConfiguration.shrink, DiscConfiguration.toFun] using mul_nonneg hρ.1.le h₂)

/-- The shrinking of a continuous family, as a homotopy. -/
def shrinking {X : Type*} [TopologicalSpace X] (f : C(X, DiscEmbeddings (punctured d) r)) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : C(I × X, DiscEmbeddings (punctured d) r) where
  toFun q := (DiscConfiguration.shrink r (1 - (q.1 : ℝ) * (1 - ε))
    ⟨by nlinarith [q.1.2.1, q.1.2.2, hε.1, hε.2], by nlinarith [q.1.2.1, hε.2]⟩).precomp (f q.2)
  continuous_toFun := Canon.DiscEmbeddings.continuous_precomp_shrink
    (f.continuous.comp continuous_snd) (by fun_prop) _

theorem shrinking_zero {X : Type*} [TopologicalSpace X] (f : C(X, DiscEmbeddings (punctured d) r))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (x : X) : shrinking d f hε (0, x) = f x :=
  DiscEmbeddings.ext fun i z => by
    simp [shrinking, DiscConfiguration.shrink_apply, Canon.discToPlane_coe]

theorem shrinking_one {X : Type*} [TopologicalSpace X] (f : C(X, DiscEmbeddings (punctured d) r))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (x : X) :
    shrinking d f hε (1, x) = (DiscConfiguration.shrink r ε hε).precomp (f x) :=
  DiscEmbeddings.ext fun i z => by simp [shrinking, DiscConfiguration.shrink_apply]

/-- The shrinking of one family by a factor, as an isotopy. -/
def shrinkPath (a : DiscEmbeddings (punctured d) r) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Path a ((DiscConfiguration.shrink r ε hε).precomp a) :=
  ⟨⟨fun u => shrinking d (ContinuousMap.const Unit a) hε (u, ()),
    (shrinking d _ hε).continuous.comp (continuous_id.prodMk continuous_const)⟩,
    shrinking_zero d _ hε (), shrinking_one d _ hε ()⟩

/-- Shrinking commutes with an isotopy up to homotopy. -/
theorem shrinkPath_square {a b : DiscEmbeddings (punctured d) r} (p : Path a b) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ((shrinkPath d a hε).trans
        (p.map (DiscConfiguration.shrink r ε hε).precomp.continuous)).Homotopic
      (p.trans (shrinkPath d b hε)) := by
  refine homotopic_square
    ((shrinking d p.toContinuousMap hε).comp ⟨Prod.swap, continuous_swap⟩) _ _ _ _
    (fun s => ?_) (fun t => ?_) (fun t => ?_) fun s => ?_
  · exact DiscEmbeddings.ext fun i z => congrArg
      (fun a => ((DiscConfiguration.shrink r _ _).precomp a).1 (i, z)) p.source.symm
  · exact (shrinking_one d p.toContinuousMap hε t).symm
  · exact (shrinking_zero d p.toContinuousMap hε t).symm
  · exact DiscEmbeddings.ext fun i z => congrArg
      (fun a => ((DiscConfiguration.shrink r _ _).precomp a).1 (i, z)) p.target.symm

/-- A compact family with its centres in an open set has, shrunk enough, all its discs there. -/
theorem exists_shrink_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, DiscEmbeddings (punctured d) r))
    {R : Fin r → Set (({d.centrePoint}ᶜ : Set S))} (hR : ∀ i, IsOpen (R i))
    (hf : ∀ x i, (f x).centres i ∈ R i) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ρ (hρ : ρ ∈ Ioc (0 : ℝ) 1), ρ ≤ δ → ∀ x i z,
      ((DiscConfiguration.shrink r ρ hρ).precomp (f x)).1 (i, z) ∈ R i := by
  let T : Set (X × PlaneDisc) := ⋂ i, {q | (f q.1).1 (i, q.2) ∈ R i}
  have hT : IsOpen T := isOpen_iInter_of_finite fun i => (hR i).preimage
    (Canon.DiscEmbeddings.continuous_eval_disc (f.continuous.comp continuous_fst)
      (continuous_const.prodMk continuous_snd))
  have h0 : (univ : Set X) ×ˢ ({planeDiscCentre} : Set PlaneDisc) ⊆ T := by
    rintro ⟨x, z⟩ ⟨-, rfl⟩
    exact mem_iInter.2 fun i => hf x i
  obtain ⟨U, V, -, hV, hU, hV', hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hT h0
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hV planeDiscCentre (singleton_subset_iff.1 hV')
  refine ⟨min η 1, ⟨lt_min hη one_pos, min_le_right _ _⟩, fun ρ hρ hρδ x i z => ?_⟩
  rw [DiscConfiguration.precomp_apply]
  have hmem : ((DiscConfiguration.shrink r ρ hρ).toFun (i, z)).2 ∈ V := by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, planeDiscCentre, dist_zero_right]
    simp only [DiscConfiguration.shrink, DiscConfiguration.toFun, Pi.zero_apply, zero_add,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact (mul_lt_of_lt_one_right hρ.1 (mem_ball_zero_iff.1 z.2)).trans_le
      (hρδ.trans (min_le_left _ _))
  exact mem_iInter.1 (hsub (mk_mem_prod (hU (mem_univ x)) hmem)) i

/-- Homotopic composites with one isotopy come from homotopic isotopies. -/
theorem homotopic_of_trans_right {X : Type*} [TopologicalSpace X] {a b c : X} {p q : Path a b}
    {s : Path b c} (h : (p.trans s).Homotopic (q.trans s)) : p.Homotopic q := by
  let f : (⟨b⟩ : FundamentalGroupoid X) ⟶ ⟨c⟩ := Path.Homotopic.Quotient.mk s
  exact Path.Homotopic.Quotient.exact ((cancel_mono f).1 (show
    (Path.Homotopic.Quotient.mk p : (⟨a⟩ : FundamentalGroupoid X) ⟶ ⟨b⟩) ≫ f =
      (Path.Homotopic.Quotient.mk q : (⟨a⟩ : FundamentalGroupoid X) ⟶ ⟨b⟩) ≫ f from
    Quotient.sound h))

/-- Isotopies through axial pairs with the same ends are homotopic. -/
theorem homotopic_of_isAxial {e e' : DiscEmbeddings (punctured d) 2} (p q : Path e e')
    (hp : ∀ t, IsAxial d (p t)) (hq : ∀ t, IsAxial d (q t)) : p.Homotopic q := by
  have centre_mem : ∀ {a : DiscEmbeddings (punctured d) 2}, IsAxial d a →
      ∀ i, a.centres i ∈ range (axisEmbedding d) := fun ha i =>
    mem_range_axisEmbedding d (ha.1 i planeDiscCentre (by simp [planeDiscCentre])
      (by simp [planeDiscCentre])).1
  have hR : ∀ _ : Fin 2, IsOpen (range (axisEmbedding d)) := fun _ =>
    (isOpenEmbedding_axisEmbedding d).isOpen_range
  obtain ⟨δ, hδ, hδp⟩ := exists_shrink_mem d p.toContinuousMap hR fun t => centre_mem (hp t)
  obtain ⟨δ', hδ', hδq⟩ := exists_shrink_mem d q.toContinuousMap hR fun t => centre_mem (hq t)
  have hε : min δ δ' ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hδ.1 hδ'.1, (min_le_left _ _).trans hδ.2⟩
  set c := (DiscConfiguration.shrink 2 (min δ δ') hε).precomp (o := punctured d)
  have lift : ∀ r : Path e e', (∀ t, IsAxial d (r t)) →
      (∀ t i z, (c (r t)).1 (i, z) ∈ range (axisEmbedding d)) →
      ∀ a b, axisDiscs d a = c e → axisDiscs d b = c e' → ∃ l : Path a b,
        (∀ t, axisDiscs d (l t) = c (r t)) ∧ ∀ t, IsSteady HalfPlane.pattern (l t) := by
    intro r hr hmem a b ha hb
    obtain ⟨g, hg⟩ :=
      exists_axisDiscs_eq d (c.comp r.toContinuousMap) fun t x => hmem t x.1 x.2
    have hinj : Function.Injective (axisDiscs (r := 2) d) := fun x y h => Subtype.ext
      ((ContinuousMap.cancel_left (isOpenEmbedding_axisEmbedding d).injective).1
        (congrArg Subtype.val h))
    refine ⟨⟨g, hinj ?_, hinj ?_⟩, fun t => hg t, fun t => isSteady_of_isAxial d ?_⟩
    · exact ((hg 0).trans (congrArg c r.source)).trans ha.symm
    · exact ((hg 1).trans (congrArg c r.target)).trans hb.symm
    · rw [show axisDiscs d ((⟨g, _, _⟩ : Path a b) t) = c (r t) from hg t]
      exact (hr t).shrink d hε
  obtain ⟨g₀, hg₀⟩ := exists_axisDiscs_eq d (c.comp p.toContinuousMap)
    fun t x => hδp _ hε (min_le_left _ _) t x.1 x.2
  have ha : axisDiscs d (g₀ 0) = c e := (hg₀ 0).trans (congrArg c p.source)
  have hb : axisDiscs d (g₀ 1) = c e' := (hg₀ 1).trans (congrArg c p.target)
  obtain ⟨l, hl, hl'⟩ := lift p hp (fun t => hδp _ hε (min_le_left _ _) t) _ _ ha hb
  obtain ⟨m, hm, hm'⟩ := lift q hq (fun t => hδq _ hε (min_le_right _ _) t) _ _ ha hb
  have hsmall : (p.map c.continuous).Homotopic (q.map c.continuous) := by
    have h := ((homotopic_of_isSteady _ l m hl' hm').map (axisDiscs d)).pathCast ha.symm hb.symm
    convert h using 1
    · exact Path.ext (funext fun t => (hl t).symm)
    · exact Path.ext (funext fun t => (hm t).symm)
  have h₁ := ((shrinkPath_square d p hε).symm.trans
    ((Path.Homotopic.refl (shrinkPath d e hε)).hcomp hsmall)).trans (shrinkPath_square d q hε)
  exact homotopic_of_trans_right h₁

end FactorizationHomology.Bridge.Puncture

end
