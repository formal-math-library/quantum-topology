/-
Tests for lower polyhedra.
-/
import Canon.Knot.LowerPolyhedra
import Canon.Knot.StateSurface.Witnesses.Kink
import Canon.Lemmas.Knot.RoundCircleCut
import Canon.Lemmas.Topology.BallGluing

/-!
# Tests for `Knot.lowerPolyhedra`

The round circle has no crossing: both its regions below the plane lie over innermost discs, and
it has no lower polyhedron.  The figure-eight curve with one crossing has a lower region, the one
about the vertical line under the crossing, and none inside its two cans.  Every diagram
with a crossing has a lower polyhedron, and none of the figure-eight curve reaches the middle of a
can.  In the exterior of the
round circle cut along the hemisphere the closed-up preimage of a quarter below the plane is one
closed end of the cylinder, a 3-ball with one copy only of each point of the surface.  Of the sides
of a level plane above a knot only the one holding the knot is a region; of an upright wall
through a knot the positive side is one.  In general
lower polyhedra are closed, lie on the lower side of the plane and contain what lies over a region
from which an undercrossing is seen.
-/

namespace Knot.LowerPolyhedraSanity

open Metric Set
open scoped Manifold

open RoundCircleCut (S3 Cylinder bowl isAllAStateSurface_bowl isExteriorAdaptedTo_exterior
  isCutAlongSurface_cutMap cutMap point coe_point_snd quarter preimage_quarter_neg
  preimage_quarter_pos)

/-- No region of the round circle sees an undercrossing. -/
theorem lowerRegions_roundCircle : lowerRegions unknot bowl = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro C ⟨p, -, ⟨q, hq, hneg, -⟩, -⟩
  obtain ⟨-, φ, a, b, -, -, hflat, -⟩ := isAllAStateSurface_bowl
  exact hneg.ne (hflat q hq fun x => absurd x.2 (by simp [Diagram.Example.roundPlane_crossings]))

/-- **The round circle has no lower polyhedron**: its regions lie over innermost discs. -/
theorem lowerPolyhedra_roundCircle :
    lowerPolyhedra isAllAStateSurface_bowl isExteriorAdaptedTo_exterior isCutAlongSurface_cutMap =
      ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro P ⟨C, hC, -⟩
  rwa [lowerRegions_roundCircle] at hC

/-- Over the quarter below the plane behind the hemisphere lies, closed up, the closed end of the
cylinder up to the plane. -/
theorem pieceOver_quarter_neg :
    pieceOver cutMap (quarter (-1)) = univ ×ˢ {t : unitInterval | (t : ℝ) ≤ 1 / 4} := by
  rw [pieceOver, preimage_quarter_neg, closure_prod_eq, closure_univ,
    Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  congr 1
  rw [show (Subtype.val : unitInterval → ℝ) '' {t | (t : ℝ) ∈ Ioo (0 : ℝ) (1 / 4)} = Ioo 0 (1 / 4)
    from image_preimage_eq_of_subset fun x hx =>
      ⟨⟨x, hx.1.le, hx.2.le.trans (by norm_num)⟩, rfl⟩, closure_Ioo (by norm_num)]
  ext t
  exact and_iff_right t.2.1

/-- It holds one copy only of a point of the surface, and nothing above the plane. -/
theorem point_mem_pieceOver_quarter_neg :
    point 0 ∈ pieceOver cutMap (quarter (-1)) ∧ point 1 ∉ pieceOver cutMap (quarter (-1)) ∧
      point (1 / 2) ∉ pieceOver cutMap (quarter (-1)) := by
  rw [pieceOver_quarter_neg]
  refine ⟨⟨mem_univ _, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [mem_ofPred_eq, coe_point_snd (by norm_num)]
    norm_num
  all_goals
    have h' := h.2
    rw [mem_ofPred_eq, coe_point_snd (by norm_num)] at h'
    norm_num at h'

/-- A slab of the cylinder is a closed 3-ball. -/
theorem nonempty_slab_homeomorph_ball {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    Nonempty ({p : Cylinder | (p.2 : ℝ) ∈ Icc a b} ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let f : {p : Cylinder | (p.2 : ℝ) ∈ Icc a b} → ℂ × ℝ :=
    Prod.map Subtype.val Subtype.val ∘ Subtype.val
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal).comp
      Topology.IsEmbedding.subtypeVal
  have hrange : range f = closedBall (0 : ℂ) 1 ×ˢ Icc a b := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨⟨w, s⟩, hs⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨w.2, hs⟩
    · rintro ⟨hz, ht⟩
      exact ⟨⟨(⟨z, hz⟩, ⟨t, ha.trans ht.1, ht.2.trans hb⟩), ht⟩, rfl⟩
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq
    (show Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc a b))
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact ⟨(0, (a + b) / 2), ball_subset_interior_closedBall (mem_ball_self one_pos),
        by constructor <;> linarith⟩)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans e⟩

/-- It is a closed 3-ball. -/
theorem ball_pieceOver_quarter_neg :
    Nonempty (↥(pieceOver cutMap (quarter (-1))) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [pieceOver_quarter_neg]
  obtain ⟨e⟩ := nonempty_slab_homeomorph_ball (a := 0) (b := 1 / 4) (by norm_num) le_rfl
    (by norm_num)
  exact ⟨(Homeomorph.setCongr (ext fun p => by simp [p.2.2.1])).trans e⟩

open Diagram in
/-- A point under the crossing of the figure-eight curve. -/
noncomputable abbrev deep : EuclideanSpace ℝ (Fin 3) :=
  PlaneDiagram.lift (StateKink.chart (0, 0)) (-5)

open Diagram Diagram.PlaneDiagram in
/-- The undercrossing point of the figure-eight curve is on it, below the plane and above
`-5`. -/
theorem under_facts :
    lift (StateKink.chart (0, 0)) (StateKink.under 0) ∈ StateKink.link.carrier ∧
      StateKink.under 0 < 0 ∧ -5 < StateKink.under 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hab, hL⟩ := StateKink.isCrossingBox
  refine ⟨(hL.ge (Or.inr ⟨0, by norm_num, rfl⟩)).1, (hab 0 (by norm_num)).2, ?_⟩
  simp only [StateKink.under, StateKink.height]
  have h1 : ∀ x : ℝ, expNegInvGlue x ≤ 1 := fun x => by
    rw [expNegInvGlue]
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
  linarith [h1 (-Real.cos (0 / 4) - StateKink.C), h1 (-(-Real.cos (0 / 4)) - StateKink.C),
    expNegInvGlue.nonneg (-Real.cos (0 / 4) - StateKink.C)]

open Diagram Diagram.PlaneDiagram in
/-- **The figure-eight curve has a lower region**, which holds the line under the crossing. -/
theorem exists_lowerRegion_kink :
    ∃ C ∈ lowerRegions StateKink.link StateKink.surface, stereoInv deep ∈ C := by
  obtain ⟨hqL, hneg, h5⟩ := under_facts
  set c := StateKink.chart (0, 0)
  have hc : Continuous fun z => stereoInv (lift c z) := continuous_stereoInv.comp (by
    unfold lift
    fun_prop)
  set R := (fun z => stereoInv (lift c z)) '' Iio (StateKink.under 0)
  have hR : R ⊆ stereoInv '' {q | q 2 < 0} \ stereoInv '' StateKink.surface := by
    rintro _ ⟨z, (hz : z < _), rfl⟩
    refine ⟨⟨_, by simp [lift]; linarith, rfl⟩, fun ⟨w, hw, e⟩ => ?_⟩
    rw [stereoInv_injective e] at hw
    rcases hw with hw | hw
    · obtain ⟨j, u, e'⟩ := mem_iUnion.1 hw
      have e0 := congrArg (· 0) e'
      have := StateKink.c_le_dist' u
      have := StateKink.c_pos
      fin_cases j <;> simp [StateKink.disc, StateKink.sign, c, StateKink.chart, lift] at e0 <;>
        linarith
    · obtain ⟨s, hs, u, hu, e'⟩ := hw
      obtain ⟨e₁, e₂⟩ : c = StateKink.chart ((1 - u) * s, -(u * s)) ∧
          z = (1 - u) * StateKink.over s + u * StateKink.under (-s) := by
        constructor
        · have := congrArg vertProj e'
          ext i; fin_cases i <;> [skip; skip]
          · simpa [lift, vertProj] using congrArg (· 0) e'
          · simpa [lift, vertProj] using congrArg (· 1) e'
        · simpa [lift] using congrArg (· 2) e'
      obtain ⟨s1, s2⟩ := hs
      have hm : ((1 - u) * s, -(u * s)) ∈ square :=
        ⟨⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩,
          by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj
        (StateKink.isCrossingBox.2.2.1 (show ((0 : ℝ), (0 : ℝ)) ∈ square from
          ⟨by norm_num, by norm_num⟩) hm e₁)
      obtain rfl : s = 0 := by nlinarith
      have hab := StateKink.isCrossingBox.2.2.2.2.2.2.2.2.2.2.1 0 (by norm_num)
      rw [neg_zero] at e₂
      nlinarith [hu.1, hu.2, hab.1, hab.2]
  have hd : stereoInv deep ∈ R := ⟨-5, h5, rfl⟩
  have hsub : R ⊆ connectedComponentIn _ (stereoInv deep) :=
    (isPreconnected_Iio.image _ hc.continuousOn).subset_connectedComponentIn hd hR
  refine ⟨_, ⟨_, hR hd, ⟨_, hqL, by simpa [lift] using hneg, closure_mono hsub
    (image_closure_subset_closure_image hc (mem_image_of_mem _ ?_))⟩, rfl⟩, hsub hd⟩
  rw [closure_Iio]
  exact self_mem_Iic

/-- In every exterior of the figure-eight curve cut along its surface there is a lower
polyhedron, which holds what lies over the point under the crossing. -/
theorem exists_lowerPolyhedra_kink {E : Set S3}
    (hE : Diagram.StateKink.link.toSphere.IsExteriorAdaptedTo
      (stereoInv '' Diagram.StateKink.surface) E)
    {X : Type*} [TopologicalSpace X] {π : X → E}
    (hπ : Manifold3.IsCutAlongSurface
      (Subtype.val ⁻¹' (stereoInv '' Diagram.StateKink.surface)) π) :
    ∃ P ∈ lowerPolyhedra Diagram.StateKink.isAllAStateSurface hE hπ,
      ∀ x, (π x : S3) = stereoInv deep → x ∈ P := by
  obtain ⟨C, hC, hd⟩ := exists_lowerRegion_kink
  exact ⟨_, ⟨C, hC, rfl⟩, fun x hx => subset_closure
    (show (π x : S3) ∈ C from hx ▸ hd)⟩

open Diagram Diagram.PlaneDiagram in
/-- **A can holds no lower region**: under the middle of each lobe, above its disc, no
undercrossing is seen. -/
theorem cup_notMem_lowerRegions (j : Fin 2) :
    ∀ C ∈ lowerRegions StateKink.link StateKink.surface,
      stereoInv (StateKink.disc j ⟨0, mem_closedBall_self zero_le_one⟩ +
        lift 0 (1 / 2)) ∉ C := by
  rintro C ⟨p, -, ⟨q, hq, hneg, hqC⟩, rfl⟩ hcup
  set z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  classical
  set f : ℂ → ℂ := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then StateKink.planar j ⟨z, hz⟩ else 0 with hf
  have hfz : ∀ z : closedBall (0 : ℂ) 1, f z = StateKink.planar j z := fun z => by
    simp only [hf, dif_pos z.2]
  have hfc : ContinuousOn f (closedBall 0 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h := StateKink.continuous_disc j
    have h0 : Continuous fun z => StateKink.disc j z 0 :=
      (continuous_apply (0 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp h)
    have h1 : Continuous fun z => StateKink.disc j z 1 :=
      (continuous_apply (1 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp h)
    have : Continuous fun z => ((StateKink.disc j z 0 : ℝ) : ℂ) + (StateKink.disc j z 1 : ℝ) *
        Complex.I :=
      (Complex.continuous_ofReal.comp h0).add
        ((Complex.continuous_ofReal.comp h1).mul continuous_const)
    exact this.congr fun z => ((hfz z).trans (Complex.ext
      (by simp [StateKink.planar, StateKink.disc])
      (by simp [StateKink.planar, StateKink.disc]))).symm
  obtain ⟨Φ, hΦ⟩ := StateKink.exists_homeomorph_extend hfc fun a ha b hb h => by
    rw [show f a = StateKink.planar j ⟨a, ha⟩ from hfz ⟨a, ha⟩,
      show f b = StateKink.planar j ⟨b, hb⟩ from hfz ⟨b, hb⟩] at h
    exact congrArg Subtype.val (StateKink.planar_injective j (congrArg Complex.re h)
      (congrArg Complex.im h))
  set ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun P =>
    P 2 + 1 - ‖Φ.symm ((P 0 : ℝ) + (P 1 : ℝ) * Complex.I)‖ ^ 2
  have hψ : Continuous ψ := by fun_prop
  have hψF : ∀ P, P 2 < 0 → P ∉ StateKink.surface → ψ P ≠ 0 := fun P hP hPF h => hPF (by
    set w := Φ.symm ((P 0 : ℝ) + (P 1 : ℝ) * Complex.I) with hw
    have hw2 : ‖w‖ ^ 2 = P 2 + 1 := by simp only [ψ, ← hw] at h; linarith
    have hwm : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by
      nlinarith [norm_nonneg w])
    have hpl : StateKink.planar j ⟨w, hwm⟩ = (P 0 : ℝ) + (P 1 : ℝ) * Complex.I := by
      rw [← hfz, ← hΦ hwm, hw, Φ.apply_symm_apply]
    have h0 := congrArg Complex.re hpl
    have h1 := congrArg Complex.im hpl
    simp [StateKink.planar] at h0 h1
    refine Or.inl (mem_iUnion.2 ⟨j, ⟨w, hwm⟩, ?_⟩)
    ext i
    fin_cases i <;> simp [StateKink.disc, h0, h1, hw2])
  set Un := stereoInv '' {P | P 2 < 0 ∧ ψ P < 0}
  set Up := stereoInv '' {P | P 2 < 0 ∧ 0 < ψ P}
  have h2 : Continuous fun P : EuclideanSpace ℝ (Fin 3) => P 2 := PiLp.continuous_apply 2 _ 2
  have ho : IsOpen Un ∧ IsOpen Up := ⟨isOpenEmbedding_stereoInv.isOpenMap _
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt hψ continuous_const)),
    isOpenEmbedding_stereoInv.isOpenMap _
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt continuous_const hψ))⟩
  have hdisj : Disjoint Un Up := disjoint_left.2 (by
    rintro _ ⟨P, ⟨-, h⟩, rfl⟩ ⟨P', ⟨-, h'⟩, e⟩
    rw [stereoInv_injective e] at h'
    linarith)
  have hcover : stereoInv '' {q | q 2 < 0} \ stereoInv '' StateKink.surface ⊆ Un ∪ Up := by
    rintro _ ⟨⟨P, hP, rfl⟩, hPF⟩
    rcases (hψF P hP fun h => hPF (mem_image_of_mem _ h)).lt_or_gt with h | h
    exacts [Or.inl ⟨P, ⟨hP, h⟩, rfl⟩, Or.inr ⟨P, ⟨hP, h⟩, rfl⟩]
  have hz0 : ψ (StateKink.disc j z₀ + lift 0 (1 / 2)) = 1 / 2 := by
    have he : Φ.symm (StateKink.planar j z₀) = 0 := by
      rw [← hfz, ← hΦ z₀.2, Φ.symm_apply_apply]
    rw [show StateKink.planar j z₀ = ((StateKink.disc j z₀ + lift 0 (1 / 2)) 0 : ℝ) +
      ((StateKink.disc j z₀ + lift 0 (1 / 2)) 1 : ℝ) * Complex.I from
      Complex.ext (by simp [StateKink.planar, StateKink.disc, lift])
        (by simp [StateKink.planar, StateKink.disc, lift])] at he
    simp only [ψ, he]
    simp [StateKink.disc, lift, z₀]
  rcases isPreconnected_connectedComponentIn.subset_or_subset ho.1 ho.2 hdisj
    ((connectedComponentIn_subset _ p).trans hcover) with h | h
  · obtain ⟨P, ⟨-, hP⟩, e⟩ := h hcup
    rw [stereoInv_injective e, hz0] at hP
    norm_num at hP
  · have hq' : stereoInv q ∈ closure (stereoInv '' {P | 0 ≤ ψ P}) :=
      closure_mono (h.trans (image_mono fun P hP => hP.2.le)) hqC
    have hq'' : q ∈ closure {P | 0 ≤ ψ P} := by
      rw [isOpenEmbedding_stereoInv.isInducing.closure_eq_preimage_closure_image]
      exact hq'
    have h0 : 0 ≤ ψ q := (isClosed_le continuous_const hψ).closure_subset hq''
    have hbox : vertProj q ∈ StateKink.chart '' square := by
      obtain ⟨t, rfl⟩ := StateKink.carrier_link.subset hq
      refine StateKink.mem_chart_of_abs_sin_le (le_of_not_gt fun hs => hneg.ne ?_)
      refine StateKink.height_eq_zero (abs_le_of_sq_le_sq ?_ StateKink.C_pos.le)
      nlinarith [Real.sin_sq_add_cos_sq t, StateKink.c_sq_add_C_sq, sq_abs (Real.sin t),
        StateKink.c_pos]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hab, hL⟩ := StateKink.isCrossingBox
    rcases hL.subset (show q ∈ StateKink.link.carrier ∩ vertProj ⁻¹' (StateKink.chart '' square)
        from ⟨hq, hbox⟩) with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have : 0 ≤ StateKink.over s := by
        rcases hs.1.eq_or_lt with rfl | h1
        · exact (StateKink.isCrossingBox.2.2.2.2.2.2.1).ge
        rcases hs.2.eq_or_lt with rfl | h2
        · exact (StateKink.isCrossingBox.2.2.2.2.2.2.2.1).ge
        exact (hab s ⟨h1, h2⟩).1.le
      simp [lift] at hneg
      linarith
    simp [lift] at hneg
    set w := Φ.symm (((lift (StateKink.chart (0, s)) (StateKink.under s)) 0 : ℝ) +
      ((lift (StateKink.chart (0, s)) (StateKink.under s)) 1 : ℝ) * Complex.I) with hw
    have hwn : 1 < ‖w‖ := by
      by_contra! hle
      have hwm : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hle
      have hpl := (hfz ⟨w, hwm⟩).symm.trans (hΦ hwm).symm
      replace hpl := hpl.trans (Φ.apply_symm_apply _)
      have he := congrArg Complex.re hpl
      simp only [StateKink.planar, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] at he
      simp [lift, StateKink.chart] at he
      have hsin : |Real.sin (-s / 4)| < StateKink.c := by
        rcases hs with ⟨s1, s2⟩
        have : |-s / 4| < 1 / 4 := by
          rw [abs_lt]
          rcases eq_or_ne s 1 with rfl | h1
          · exact absurd hneg (by rw [StateKink.isCrossingBox.2.2.2.2.2.2.2.2.2.1]; norm_num)
          rcases eq_or_ne s (-1) with rfl | h2
          · exact absurd hneg (by rw [StateKink.isCrossingBox.2.2.2.2.2.2.2.2.1]; norm_num)
          constructor <;> [linarith [lt_of_le_of_ne s2 h1]; linarith [lt_of_le_of_ne s1 h2.symm]]
        rw [StateKink.c, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_gt_three])]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [abs_nonneg (-s / 4), Real.pi_gt_three])
          (by linarith [Real.pi_gt_three]) this
      have hd := StateKink.c_le_dist' ⟨w, hwm⟩
      have hc := StateKink.c_pos
      obtain ⟨a1, a2⟩ := abs_lt.1 hsin
      fin_cases j <;> simp [StateKink.sign] at he <;> rw [← he] at a1 a2 <;> linarith
    simp only [ψ, ← hw] at h0
    simp [lift] at h0
    nlinarith

/-- **A level plane over a knot.**  The knot lies between the heights `-6` and `-4`.  Of the two
sides of the plane of height `-2` below the projection plane only the lower one is a region. -/
theorem lowerRegions_level :
    lowerRegions (kinkKnot (-5)) {q | q 2 = -2} = {stereoInv '' {q | q 2 < -2}} := by
  set F : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 = -2}
  set A : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < -2}
  set B : Set (EuclideanSpace ℝ (Fin 3)) := {q | -2 < q 2 ∧ q 2 < 0}
  have h2 : Continuous fun P : EuclideanSpace ℝ (Fin 3) => P 2 := PiLp.continuous_apply 2 _ 2
  have hA : IsOpen A := isOpen_lt h2 continuous_const
  have hB : IsOpen B := (isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)
  have hS : stereoInv '' {q | q 2 < 0} \ stereoInv '' F = stereoInv '' A ∪ stereoInv '' B := by
    rw [← image_sdiff stereoInv_injective, ← image_union]
    congr 1
    ext q
    simp only [F, A, B, mem_sdiff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h, h'⟩
      exact (lt_or_gt_of_ne h').imp_right fun h'' => ⟨h'', h⟩
    · rintro (h | ⟨h, h'⟩) <;> constructor <;> (try intro e) <;> linarith
  have hdisj : Disjoint (stereoInv '' A) (stereoInv '' B) :=
    disjoint_image_of_injective stereoInv_injective
      (disjoint_left.2 fun q (h : q 2 < -2) h' => lt_asymm h h'.1)
  have hconn : IsPreconnected (stereoInv '' A) :=
    (convex_halfSpace_lt (𝕜 := ℝ) ⟨fun x y => rfl, fun c x => rfl⟩ (-2)).isPreconnected.image _
      continuous_stereoInv.continuousOn
  have hcomp : ∀ p ∈ stereoInv '' A,
      connectedComponentIn (stereoInv '' A ∪ stereoInv '' B) p = stereoInv '' A := fun p hp =>
    ((isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpenEmbedding_stereoInv.isOpenMap _ hA) (isOpenEmbedding_stereoInv.isOpenMap _ hB) hdisj
      (connectedComponentIn_subset _ _) ⟨p, mem_connectedComponentIn (Or.inl hp), hp⟩)).antisymm
      (hconn.subset_connectedComponentIn hp subset_union_left)
  refine ext fun C => ⟨?_, ?_⟩
  · rintro ⟨p, hp, ⟨q, hq, -, hqC⟩, rfl⟩
    rw [hS] at hp hqC ⊢
    rcases hp with hp | hp
    · exact hcomp p hp
    have hsub := isPreconnected_connectedComponentIn.subset_right_of_subset_union
      (isOpenEmbedding_stereoInv.isOpenMap _ hA) (isOpenEmbedding_stereoInv.isOpenMap _ hB) hdisj
      (connectedComponentIn_subset _ p) ⟨p, mem_connectedComponentIn (Or.inr hp), hp⟩
    have hqB : q ∈ closure B := by
      rw [isOpenEmbedding_stereoInv.isInducing.closure_eq_preimage_closure_image]
      exact closure_mono hsub hqC
    have h1 : -2 ≤ q 2 := (isClosed_le continuous_const h2).closure_subset
      (closure_mono (show B ⊆ {P | -2 ≤ P 2} from fun P h => le_of_lt h.1) hqB)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    rw [kinkKnot_apply_two] at h1
    linarith [Real.cos_le_one t]
  · rintro rfl
    have hq : kinkKnot (-5) 0 0 ∈ A := by
      show kinkKnot (-5) 0 0 2 < -2
      rw [kinkKnot_apply_two, Real.cos_zero]
      norm_num
    refine ⟨stereoInv (kinkKnot (-5) 0 0), ?_, ⟨_, mem_iUnion.2 ⟨0, 0, rfl⟩, ?_, ?_⟩, ?_⟩
    · rw [hS]
      exact Or.inl (mem_image_of_mem _ hq)
    · exact lt_trans (b := (-2 : ℝ)) hq (by norm_num)
    · rw [hS, hcomp _ (mem_image_of_mem _ hq)]
      exact subset_closure (mem_image_of_mem _ hq)
    · rw [hS, hcomp _ (mem_image_of_mem _ hq)]

/-- **An upright wall.**  The side on which the first coordinate is positive is a region. -/
theorem mem_lowerRegions_wall :
    stereoInv '' {q : EuclideanSpace ℝ (Fin 3) | q 2 < 0 ∧ 0 < q 0} ∈
      lowerRegions (kinkKnot (-5)) {q | q 0 = 0} := by
  have h0 : Continuous fun P : EuclideanSpace ℝ (Fin 3) => P 0 := PiLp.continuous_apply 2 _ 0
  have h2 : Continuous fun P : EuclideanSpace ℝ (Fin 3) => P 2 := PiLp.continuous_apply 2 _ 2
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0 ∧ 0 < q 0}
  set R : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0 ∧ q 0 < 0}
  have hQ : IsOpen Q := (isOpen_lt h2 continuous_const).inter (isOpen_lt continuous_const h0)
  have hR : IsOpen R := (isOpen_lt h2 continuous_const).inter (isOpen_lt h0 continuous_const)
  have hS : stereoInv '' {q | q 2 < 0} \ stereoInv '' {q : EuclideanSpace ℝ (Fin 3) | q 0 = 0} =
      stereoInv '' Q ∪ stereoInv '' R := by
    rw [← image_sdiff stereoInv_injective, ← image_union]
    congr 1
    ext q
    simp only [Q, R, mem_sdiff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h, h'⟩
      exact (lt_or_gt_of_ne h').symm.imp (⟨h, ·⟩) (⟨h, ·⟩)
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [⟨h, h'.ne'⟩, ⟨h, h'.ne⟩]
  have hconn : IsPreconnected (stereoInv '' Q) :=
    (((convex_halfSpace_lt (𝕜 := ℝ) (f := fun q : EuclideanSpace ℝ (Fin 3) => q 2)
        ⟨fun x y => rfl, fun c x => rfl⟩ 0).inter
      (convex_halfSpace_gt (𝕜 := ℝ) (f := fun q : EuclideanSpace ℝ (Fin 3) => q 0)
        ⟨fun x y => rfl, fun c x => rfl⟩ 0)).isPreconnected).image _
      continuous_stereoInv.continuousOn
  have hq : kinkKnot (-5) 0 (Real.pi / 2) ∈ Q := by
    constructor
    · rw [kinkKnot_apply_two, Real.cos_pi_div_two]
      norm_num
    · rw [kinkKnot_apply_zero, Real.sin_pi_div_two]
      norm_num
  set p := stereoInv (kinkKnot (-5) 0 (Real.pi / 2))
  have hp : p ∈ stereoInv '' Q := mem_image_of_mem _ hq
  have hcomp : connectedComponentIn (stereoInv '' Q ∪ stereoInv '' R) p = stereoInv '' Q :=
    ((isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpenEmbedding_stereoInv.isOpenMap _ hQ) (isOpenEmbedding_stereoInv.isOpenMap _ hR)
      (disjoint_image_of_injective stereoInv_injective
        (disjoint_left.2 fun q h h' => lt_asymm h.2 h'.2))
      (connectedComponentIn_subset _ _) ⟨p, mem_connectedComponentIn (Or.inl hp), hp⟩)).antisymm
      (hconn.subset_connectedComponentIn hp subset_union_left)
  refine ⟨p, ?_, ⟨_, mem_iUnion.2 ⟨0, _, rfl⟩, hq.1, ?_⟩, ?_⟩
  · rw [hS]
    exact Or.inl hp
  · rw [hS, hcomp]
    exact subset_closure hp
  · rw [hS, hcomp]

variable {n : ℕ} {D : Diagram.PlaneDiagram n}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F)
  {E : Set S3} (hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E)
  {X : Type*} [TopologicalSpace X] {π : X → E}
  (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π)

theorem isClosed_of_mem {P : Set X} (hP : P ∈ lowerPolyhedra hF hE hπ) : IsClosed P := by
  obtain ⟨C, ⟨p, -, -, rfl⟩, rfl⟩ := hP
  exact isClosed_closure

/-- A lower polyhedron lies over the closed lower side of the plane. -/
theorem coord_two_nonpos {P : Set X} (hP : P ∈ lowerPolyhedra hF hE hπ) {x : X} (hx : x ∈ P) :
    (π x : S3).1 2 ≤ 0 := by
  obtain ⟨C, ⟨p, -, -, rfl⟩, rfl⟩ := hP
  have hc : Continuous fun x => (π x : S3).1 2 := by
    have := hπ.2.2.1
    fun_prop
  refine closure_minimal (fun y hy => ?_) (isClosed_le hc continuous_const) hx
  have h : (π y : S3) ∈ stereoInv '' {q | q 2 < 0} := (connectedComponentIn_subset _ _ hy).1
  rw [RoundCircleCut.stereoInv_image_below] at h
  exact le_of_lt (α := ℝ) h

/-- What lies over a region below the plane from which an undercrossing is seen is covered. -/
theorem exists_mem_of_below {x : X}
    (hx : (π x : S3) ∈ stereoInv '' {q | q 2 < 0} \ stereoInv '' F) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ L.carrier) (hneg : q 2 < 0) {T : Set S3} (hT : IsPreconnected T)
    (hTF : T ⊆ stereoInv '' {q | q 2 < 0} \ stereoInv '' F) (hxT : (π x : S3) ∈ T)
    (hqT : stereoInv q ∈ closure T) :
    ∃ P ∈ lowerPolyhedra hF hE hπ, x ∈ P :=
  ⟨_, ⟨_, ⟨_, hx, ⟨q, hq, hneg, closure_mono (hT.subset_connectedComponentIn hxT hTF) hqT⟩, rfl⟩,
    rfl⟩,
    subset_closure (mem_connectedComponentIn hx)⟩

open Diagram Diagram.PlaneDiagram in
/-- A short segment just under an undercrossing misses the surface. -/
theorem exists_segment_under_crossing {n : ℕ} {D : PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F) (x : D.crossings) :
    ∃ q ∈ L.carrier, ∃ d > 0, q 2 < 0 ∧
      ∀ z ∈ Ioo (q 2 - d) (q 2), lift (vertProj q) z ∉ F := by
  obtain ⟨-, φ, a, b, hbox, hdisj, -, m, Δ, hemb, -, -, -, -, hband, rfl⟩ := hF
  obtain ⟨-, -, hinj, -, -, -, -, -, -, -, hab, hcap⟩ := hbox x
  obtain ⟨ha, hb⟩ := hab 0 (by norm_num)
  set c := φ x (0, 0)
  have hproj : vertProj (lift c (b x 0)) = c := by ext i; fin_cases i <;> simp [vertProj, lift]
  have hz : lift c (b x 0) 2 = b x 0 := by simp [lift]
  have hqband : lift c (b x 0) ∈ band (φ x) (a x) (b x) :=
    ⟨0, by norm_num, 1, by norm_num, by simp [c]⟩
  have hqΔ : lift c (b x 0) ∈ (⋃ j, range (Δ j))ᶜ := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨w, -, e⟩ := hband j x ⟨hj, hqband⟩
    have := congrArg (· 2) e
    simp [lift] at this
    linarith
  have hcl : IsClosed (⋃ j, range (Δ j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (hemb j).continuous).isClosed
  have hc : Continuous fun z => lift c z := by
    unfold lift
    fun_prop
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto (b x 0)).eventually (hcl.isOpen_compl.mem_nhds hqΔ))
  refine ⟨lift c (b x 0), (hcap.ge (Or.inr ⟨0, by norm_num, rfl⟩)).1, d, hd, hz ▸ hb, ?_⟩
  rw [hz, hproj]
  rintro z ⟨hz1, hz2⟩ (h | h)
  · exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) h
  obtain ⟨y, s, hs, u, hu, e⟩ := mem_iUnion.1 h
  have e₁ : c = φ y ((1 - u) * s, -(u * s)) := by
    ext i
    fin_cases i
    · simpa [lift] using congrArg (· 0) e
    · simpa [lift] using congrArg (· 1) e
  have e₂ : z = (1 - u) * a y s + u * b y (-s) := by simpa [lift] using congrArg (· 2) e
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨u1, u2⟩ := hu
  have hm : ((1 - u) * s, -(u * s)) ∈ square :=
    ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ square := ⟨by norm_num, by norm_num⟩
  obtain rfl : y = x := by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) ⟨_, hm, rfl⟩ ⟨_, h0, e₁⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h0 hm e₁)
  obtain rfl : s = 0 := by nlinarith
  rw [neg_zero] at e₂
  nlinarith

open Diagram in
/-- **A diagram with a crossing has a lower polyhedron**, for every state surface, exterior and
cut: the region seen from just under the crossing gives one. -/
theorem lowerPolyhedra_nonempty {n : ℕ} {D : PlaneDiagram n} (x : D.crossings)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : D.IsAllAStateSurface L F) {E : Set S3}
    (hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) {X : Type*} [TopologicalSpace X]
    {π : X → E} (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' F)) π) :
    (lowerPolyhedra hF hE hπ).Nonempty := by
  obtain ⟨q, hq, d, hd, hneg, hseg⟩ := exists_segment_under_crossing hF x
  have hqe : PlaneDiagram.lift (vertProj q) (q 2) = q := by
    ext i; fin_cases i <;> simp [vertProj, PlaneDiagram.lift]
  set f : ℝ → S3 := fun z => stereoInv (PlaneDiagram.lift (vertProj q) z)
  have hf : Continuous f := continuous_stereoInv.comp (by
    unfold PlaneDiagram.lift
    fun_prop)
  have hT : f '' Ioo (q 2 - d) (q 2) ⊆ stereoInv '' {q | q 2 < 0} \ stereoInv '' F := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨_, ?_, rfl⟩, fun ⟨w, hw, e⟩ => hseg z hz (stereoInv_injective e ▸ hw)⟩
    simp [PlaneDiagram.lift]
    linarith [hz.2]
  have hp : f (q 2 - d / 2) ∈ f '' Ioo (q 2 - d) (q 2) :=
    mem_image_of_mem f ⟨by linarith, by linarith⟩
  have hcl : q 2 ∈ closure (Ioo (q 2 - d) (q 2)) := by
    rw [closure_Ioo (by linarith : q 2 - d ≠ q 2)]
    exact ⟨by linarith, le_rfl⟩
  refine ⟨_, _, ⟨_, hT hp, ⟨q, hq, hneg, closure_mono
    ((isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn hp hT) ?_⟩, rfl⟩, rfl⟩
  simpa only [f, hqe] using image_closure_subset_closure_image hf (mem_image_of_mem f hcl)

open Diagram Diagram.PlaneDiagram in
/-- **Over the middle of a can of the figure-eight curve there is no lower polyhedron.** -/
theorem cup_notMem_lowerPolyhedra (j : Fin 2) {E : Set S3}
    (hE : StateKink.link.toSphere.IsExteriorAdaptedTo (stereoInv '' StateKink.surface) E)
    {X : Type*} [TopologicalSpace X] {π : X → E}
    (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (stereoInv '' StateKink.surface)) π)
    {x : X} (hcup : (π x : S3) = stereoInv (StateKink.disc j ⟨0, mem_closedBall_self zero_le_one⟩ +
      lift 0 (1 / 2))) :
    ∀ P ∈ lowerPolyhedra StateKink.isAllAStateSurface hE hπ, x ∉ P := by
  set z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hU : (π x : S3) ∈ stereoInv '' {q | q 2 < 0} \ stereoInv '' StateKink.surface := by
    have hlt : StateKink.c < StateKink.dist' z₀ := lt_of_le_of_ne (StateKink.c_le_dist' z₀)
      fun h => by simpa [z₀] using StateKink.norm_eq_one_of_dist'_eq h.symm
    rw [hcup]
    refine ⟨⟨_, ?_, rfl⟩, fun ⟨w, hw, e⟩ => ?_⟩
    · simp [StateKink.disc, lift, z₀]
      norm_num
    rw [stereoInv_injective e] at hw
    rcases hw with hw | ⟨s, hs, u, hu, e'⟩
    · obtain ⟨k, v, e'⟩ := mem_iUnion.1 hw
      have e0 := congrArg (· 0) e'
      have e1 := congrArg (· 1) e'
      have e2 := congrArg (· 2) e'
      have := StateKink.c_pos
      have := StateKink.c_le_dist' v
      obtain rfl : k = j := by
        by_contra hk
        fin_cases j <;> fin_cases k <;>
          simp [StateKink.disc, StateKink.sign, lift] at e0 hk ⊢ <;> linarith
      obtain rfl : v = z₀ := StateKink.planar_injective k
        (by simpa [StateKink.disc, lift] using e0) (by simpa [StateKink.disc, lift] using e1)
      simp [StateKink.disc, lift, z₀] at e2
    · have e0 := congrArg (|· 0|) e'
      simp [StateKink.disc, StateKink.chart, lift] at e0
      have hsin : |Real.sin (s / 4)| ≤ StateKink.c := StateKink.abs_sin_le (by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
      have hpos := StateKink.c_pos.trans hlt
      rw [show ((1 - u) * s + u * s) / 4 = s / 4 by ring] at e0
      fin_cases j <;> simp [StateKink.sign, abs_of_pos hpos] at e0 <;> linarith
  rintro P ⟨C, hC, rfl⟩ hxP
  refine cup_notMem_lowerRegions j C hC (hcup ▸ ?_)
  have hcl : (π x : S3) ∈ closure C := by
    have hc : Continuous fun x => (π x : S3) := continuous_subtype_val.comp hπ.2.2.1
    exact hc.closure_preimage_subset _ hxP
  obtain ⟨p, hp, -, rfl⟩ := hC
  exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)).subset_connectedComponentIn
    (subset_insert _ _ (mem_connectedComponentIn hp))
    (insert_subset hU (connectedComponentIn_subset _ _)) (mem_insert _ _)

end Knot.LowerPolyhedraSanity
