/-
Smoothness on the blown-up pairs of points near the diagonal, checked in one chart.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# The blown-up two-point space in one chart

A change of charts lifts to the coordinates of nearby pairs by Hadamard quotients, so a form on
the pairs in one chart is smooth on the blown-up pairs as soon as it extends smoothly in the
coordinates of nearby pairs of that chart.

## Main results

* `BVBFV.exists_transitionExtension`: a change of charts extended across the wall.
* `BVBFV.isSmoothOnTwoPointsIn_of_chart`: the criterion.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- A change of charts agrees near a point with a map smooth everywhere. -/
theorem exists_transitionExtension {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W] (x₁ x₀ : W)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : a ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target)
    (hs : (extChartAt (𝓡∂ (n + 1)) x₁).symm a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∃ (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ),
      0 < r ∧ ContDiff ℝ ∞ G ∧ ∀ b ∈ Metric.ball a r ∩ range (𝓡∂ (n + 1)),
        b ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target ∧
        (extChartAt (𝓡∂ (n + 1)) x₁).symm b ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
        G b = extChartAt (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₁).symm b) ∧
        fderiv ℝ G b = tangentCoordChange (𝓡∂ (n + 1)) x₁ x₀
          ((extChartAt (𝓡∂ (n + 1)) x₁).symm b) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₁
  set ψ := extChartAt I x₀
  have hrange : range I = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  have har : a ∈ range I := extChartAt_target_subset_range x₁ ha
  have hN : φ.target ∩ φ.symm ⁻¹' ψ.source ∈ 𝓝[range I] a := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin_of_mem ha) ?_
    exact ((continuousOn_extChartAt_symm x₁ a ha).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem ha)).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source x₀).mem_nhds hs)
  obtain ⟨U, hU, haU, hUsub⟩ := mem_nhdsWithin.1 hN
  have hg : ContDiffOn ℝ ∞ (ψ ∘ φ.symm) (U ∩ {y | 0 ≤ y 0}) := by
    intro y hy
    rw [← hrange] at hy ⊢
    have hsrc : y ∈ (φ.symm ≫ ψ).source := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      exact hUsub hy
    exact (contDiffWithinAt_ext_coord_change x₀ x₁ hsrc).mono inter_subset_right
  obtain ⟨g, O, hO, haO, hgc, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (x := a) hg (hU.mem_nhds haU)
  obtain ⟨G, hG, hGg⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := g) (p := a)
    (eventually_of_mem (hO.mem_nhds haO) fun y hy => hgc.contDiffAt (hO.mem_nhds hy))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (hU.mem_nhds haU) (hO.mem_nhds haO)) hGg)
  refine ⟨G, r, hr, hG, fun b hb => ?_⟩
  obtain ⟨hbt, hbs⟩ := hUsub ⟨(hsub hb.1).1.1, hb.2⟩
  have hev : G =ᶠ[𝓝[range I] b] ψ ∘ φ.symm := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hb.1)] with y hy hy'
    rw [(hsub hy').2]
    exact hgeq y (hsub hy').1.2 (by rw [hrange] at hy; exact hy)
  refine ⟨hbt, hbs, hev.self_of_nhdsWithin hb.2, ?_⟩
  have hd := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₁) (y := x₀)
    (z := φ.symm b) ⟨φ.map_target hbt, hbs⟩
  rw [φ.right_inv hbt] at hd
  rw [← ((hG.differentiable (by simp)) b).fderivWithin (I.uniqueDiffOn b hb.2),
    hev.fderivWithin_eq_of_mem hb.2, hd.fderivWithin (I.uniqueDiffOn b hb.2)]

variable {P : PolarisedManifold n} {q : ℕ}

/-- The forms read in two product charts differ by the change of charts. -/
theorem formInChartB_prod_eq (η : P.PairForm q) (x₁ x₀ : P.M)
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz₁ : z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target)
    (hz₂ : z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target)
    (hs₁ : (extChartAt (𝓡∂ (n + 1)) x₁).symm z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hs₂ : (extChartAt (𝓡∂ (n + 1)) x₁).symm z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hG : ContDiff ℝ ∞ G)
    (hev : ∀ᶠ b in 𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] z,
      G b.1 = extChartAt (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₁).symm b.1) ∧
      G b.2 = extChartAt (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₁).symm b.2)) :
    Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₁, x₁) η z =
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
        (Prod.map G G z)).compContinuousLinearMap (fderiv ℝ (Prod.map G G) z) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hzt : z ∈ (extChartAt II (x₁, x₁)).target := by
    rw [extChartAt_prod]
    exact ⟨hz₁, hz₂⟩
  have hzr : z ∈ range II := extChartAt_target_subset_range _ hzt
  set x := (extChartAt II (x₁, x₁)).symm z with hx
  have hxs₁ : x ∈ (extChartAt II (x₁, x₁)).source := (extChartAt II (x₁, x₁)).map_target hzt
  have hxs₀ : x ∈ (extChartAt II (x₀, x₀)).source := by
    rw [hx, extChartAt_prod, extChartAt_prod]
    exact ⟨hs₁, hs₂⟩
  have hmap : Prod.map G G =ᶠ[𝓝[range II] z]
      extChartAt II (x₀, x₀) ∘ (extChartAt II (x₁, x₁)).symm := by
    filter_upwards [hev] with b hb
    rw [extChartAt_prod, extChartAt_prod]
    exact Prod.ext hb.1 hb.2
  have hd := hasFDerivWithinAt_tangentCoordChange (I := II) (x := (x₁, x₁)) (y := (x₀, x₀))
    (z := x) ⟨hxs₁, hxs₀⟩
  rw [hx, (extChartAt II (x₁, x₁)).right_inv hzt] at hd
  have hfd : fderiv ℝ (Prod.map G G) z = tangentCoordChange II (x₁, x₁) (x₀, x₀) x := by
    have hGG : ContDiff ℝ ∞ (Prod.map G G) :=
      (hG.comp contDiff_fst).prodMk (hG.comp contDiff_snd)
    rw [← (hGG.differentiable (by simp) z).fderivWithin (II.uniqueDiffOn z hzr)]
    exact (hmap.fderivWithin_eq_of_mem hzr).trans (hd.fderivWithin (II.uniqueDiffOn z hzr))
  have hpt : (extChartAt II (x₀, x₀)).symm (Prod.map G G z) = x := by
    rw [hmap.self_of_nhdsWithin hzr, Function.comp_apply, ← hx,
      (extChartAt II (x₀, x₀)).left_inv hxs₀]
  ext v
  show η x (fun i => tangentCoordChange II (x₁, x₁) x x (v i)) =
    η ((extChartAt II (x₀, x₀)).symm (Prod.map G G z)) (fun i =>
      tangentCoordChange II (x₀, x₀) ((extChartAt II (x₀, x₀)).symm (Prod.map G G z))
        ((extChartAt II (x₀, x₀)).symm (Prod.map G G z)) (fderiv ℝ (Prod.map G G) z (v i)))
  rw [hpt, hfd]
  refine congrArg (η x) (funext fun i => (tangentCoordChange_comp (I := II)
    ⟨⟨hxs₁, hxs₀⟩, mem_extChartAt_source x⟩).symm)

/-- The vertical line through a point of the boundary hyperplane. -/
theorem horizontalLift_mem_range (h : EuclideanSpace ℝ (Fin n)) :
    horizontalLift n h ∈ range (𝓡∂ (n + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  show 0 ≤ horizontalLift n h 0
  rw [horizontalLift_apply_zero]

/-- The projection is left inverse to the inclusion on the hyperplane. -/
theorem horizontalLift_horizontalProj {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v 0 = 0) :
    horizontalLift n (horizontalProj n v) = v := by
  have := horizontalLift_add_vertical v
  rwa [hv, zero_smul, add_zero] at this

variable {O : Set (P.M × P.M)} {η : P.PairForm q} {x₁ x₀ : P.M}

/-- The data of a lift of the change of charts to nearby pairs near `c₀`. -/
theorem exists_nearbyLift
    (hsrc : ∀ z ∈ O, z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
      z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    {c₀ : NearbyPair n} (hc₀ : c₀ ∈ regionDomain P O x₁) (h0 : c₀.2.1 * c₀.2.2.2.1 = 0) :
    ∃ (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (R : NearbyPair n → NearbyPair n) (U : Set (NearbyPair n)),
      IsOpen U ∧ c₀ ∈ U ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ R ∧
      (∀ c ∈ U, nearbyPairMap (R c) = Prod.map G G (nearbyPairMap c)) ∧
      ∀ c ∈ U ∩ regionDomain P O x₁, R c ∈ regionDomain P O x₀ ∧
        (0 < c.2.1 → 0 < c.2.2.2.1 → 0 < (R c).2.1 ∧ 0 < (R c).2.2.2.1) ∧
        ∀ᶠ b in 𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] nearbyPairMap c,
          G b.1 = extChartAt (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₁).symm b.1) ∧
          G b.2 = extChartAt (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₁).symm b.2) := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨⟨ht₀, hr₀, hw₀, hp₀, -, hor₀, ha, hb⟩, hO₀⟩ := hc₀
  set a := (nearbyPairMap c₀).1 with haDef
  have hab : (nearbyPairMap c₀).2 = a := by
    rw [haDef, nearbyPairMap_sub, h0, zero_smul, add_zero]
  obtain ⟨G, δ, hδ, hG, hval⟩ := exists_transitionExtension x₁ x₀ ha (hsrc _ hO₀).1
  obtain ⟨Hq, W, hH, hWo, haW, hHq, hH0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => G p.2)
    (a := a) (Eventually.of_forall fun p => (hG.comp contDiff_snd).contDiffAt)
  have hN : ContDiff ℝ ∞ (nearbyPairMap (n := n)) := contDiff_nearbyPairMap
  have hl : ContDiff ℝ ∞ fun c : NearbyPair n => horizontalLift n c.1 :=
    (horizontalLift n).contDiff.comp contDiff_fst
  -- the velocities of the images
  set p' : NearbyPair n → EuclideanSpace ℝ (Fin (n + 1)) := fun c =>
    Hq (horizontalLift n c.1, c.2.1, c.2.2.1) with hp'
  set w' : NearbyPair n → EuclideanSpace ℝ (Fin (n + 1)) := fun c =>
    Hq ((nearbyPairMap c).1, c.2.1 * c.2.2.2.1, c.2.2.2.2) with hw'
  have hp's : ContDiff ℝ ∞ p' :=
    hH.comp (hl.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))
  have hw's : ContDiff ℝ ∞ w' := hH.comp ((contDiff_fst.comp hN).prodMk
    ((contDiff_snd.fst.mul contDiff_snd.snd.snd.fst).prodMk contDiff_snd.snd.snd.snd))
  set V : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball a δ ∩ {b | (b, b) ∈ W}
  have hVo : IsOpen V :=
    Metric.isOpen_ball.inter (hWo.preimage (continuous_id.prodMk continuous_id))
  have haV : a ∈ V := ⟨Metric.mem_ball_self hδ, haW⟩
  set U₁ : Set (NearbyPair n) := {c | (nearbyPairMap c).1 ∈ V} ∩
    {c | (nearbyPairMap c).2 ∈ V} ∩ {c | ((nearbyPairMap c).1, (nearbyPairMap c).2) ∈ W}
  have hU₁o : IsOpen U₁ := ((hVo.preimage (continuous_fst.comp hN.continuous)).inter
    (hVo.preimage (continuous_snd.comp hN.continuous))).inter (hWo.preimage hN.continuous)
  have hc₀U₁ : c₀ ∈ U₁ := by
    refine ⟨⟨haV, ?_⟩, ?_⟩
    · show (nearbyPairMap c₀).2 ∈ V
      rwa [hab]
    · show ((nearbyPairMap c₀).1, (nearbyPairMap c₀).2) ∈ W
      rwa [hab]
  have hsub : ∀ c : NearbyPair n, (nearbyPairMap c).2 =
      (nearbyPairMap c).1 + (c.2.1 * c.2.2.2.1) • c.2.2.2.2 := fun c => by
    rw [nearbyPairMap_sub, smul_neg, neg_add_cancel_right]
  -- the second point is reached by the velocity
  have hsecond : ∀ c ∈ U₁, (c.2.1 * c.2.2.2.1) • w' c =
      G (nearbyPairMap c).2 - G (nearbyPairMap c).1 := fun c hc => by
    have h := hHq (nearbyPairMap c).1 (c.2.1 * c.2.2.2.1) c.2.2.2.2 hc.1.1.2
      (by rw [← hsub]; exact hc.2)
    rwa [← hsub] at h
  have hinj : ∀ b ∈ Metric.ball a δ ∩ range I, Function.Injective (fderiv ℝ G b) := by
    intro b hb v v' hvv
    obtain ⟨hbt, hbs, -, hbd⟩ := hval b hb
    rw [hbd] at hvv
    have hbs₁ := (extChartAt I x₁).map_target hbt
    have h := congrArg (tangentCoordChange I x₀ x₁ ((extChartAt I x₁).symm b)) hvv
    rwa [tangentCoordChange_comp ⟨⟨hbs₁, hbs⟩, hbs₁⟩,
      tangentCoordChange_comp ⟨⟨hbs₁, hbs⟩, hbs₁⟩, tangentCoordChange_self hbs₁,
      tangentCoordChange_self hbs₁] at h
  have haR : a ∈ range I := extChartAt_target_subset_range x₁ ha
  have hw'₀ : w' c₀ ≠ 0 := by
    have h : w' c₀ = fderiv ℝ G a c₀.2.2.2.2 := by
      simp only [hw', h0]
      exact hH0 _ _ haW
    rw [h]
    exact fun h' => hw₀ (hinj a ⟨haV.1, haR⟩ (h'.trans (map_zero _).symm))
  -- the images in the target, over the same pair
  have himage : ∀ c ∈ U₁ ∩ regionDomain P O x₁,
      (∀ᶠ b in 𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))] nearbyPairMap c,
        G b.1 = extChartAt I x₀ ((extChartAt I x₁).symm b.1) ∧
        G b.2 = extChartAt I x₀ ((extChartAt I x₁).symm b.2)) ∧
      G (nearbyPairMap c).1 ∈ (extChartAt I x₀).target ∧
      G (nearbyPairMap c).2 ∈ (extChartAt I x₀).target ∧
      ((extChartAt I x₀).symm (G (nearbyPairMap c).1),
        (extChartAt I x₀).symm (G (nearbyPairMap c).2)) ∈ O := by
    rintro c ⟨hc, hcd, hcO⟩
    have h1 := hval _ ⟨hc.1.1.1, extChartAt_target_subset_range x₁ hcd.2.2.2.2.2.2.1⟩
    have h2 := hval _ ⟨hc.1.2.1, extChartAt_target_subset_range x₁ hcd.2.2.2.2.2.2.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          (show nearbyPairMap c ∈ Metric.ball a δ ×ˢ Metric.ball a δ from
            ⟨hc.1.1.1, hc.1.2.1⟩))] with b hbr hb
      rw [ModelWithCorners.range_prod] at hbr
      exact ⟨(hval _ ⟨hb.1, hbr.1⟩).2.2.1, (hval _ ⟨hb.2, hbr.2⟩).2.2.1⟩
    · rw [h1.2.2.1]
      exact (extChartAt I x₀).map_source h1.2.1
    · rw [h2.2.2.1]
      exact (extChartAt I x₀).map_source h2.2.1
    · rw [h1.2.2.1, h2.2.2.1, (extChartAt I x₀).left_inv h1.2.1,
        (extChartAt I x₀).left_inv h2.2.1]
      exact hcO
  have hnonneg : ∀ b ∈ (extChartAt I x₀).target, 0 ≤ b 0 := fun b hb => by
    have := extChartAt_target_subset_range x₀ hb
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hUw : IsOpen {c | w' c ≠ 0} := isOpen_ne_fun hw's.continuous continuous_const
  by_cases htz : c₀.2.1 = 0
  · -- the points meet on the boundary
    set R : NearbyPair n → NearbyPair n := fun c =>
      (horizontalProj n (G (horizontalLift n c.1)), c.2.1, p' c, c.2.2.2.1, w' c) with hR
    set U₂ : Set (NearbyPair n) := {c | horizontalLift n c.1 ∈ V} ∩
      {c | (horizontalLift n c.1, (nearbyPairMap c).1) ∈ W}
    have hU₂o : IsOpen U₂ := (hVo.preimage hl.continuous).inter
      (hWo.preimage (hl.continuous.prodMk (continuous_fst.comp hN.continuous)))
    have hbase : horizontalLift n c₀.1 = a := by
      simp [haDef, nearbyPairMap_eq, htz]
    have hfirst : ∀ c ∈ U₂, G (horizontalLift n c.1) 0 = 0 ∧
        c.2.1 • p' c = G (nearbyPairMap c).1 - G (horizontalLift n c.1) := by
      intro c hc
      obtain ⟨ht', hs', hGe, -⟩ := hval _ ⟨hc.1.1, horizontalLift_mem_range c.1⟩
      refine ⟨?_, ?_⟩
      · rw [hGe]
        refine (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hs').1
          ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
            ((extChartAt I x₁).map_target ht')).2 ?_)
        rw [(extChartAt I x₁).right_inv ht', horizontalLift_apply_zero]
      · have e : (nearbyPairMap c).1 = horizontalLift n c.1 + c.2.1 • c.2.2.1 := by
          rw [nearbyPairMap_eq]
        have h := hHq (horizontalLift n c.1) c.2.1 c.2.2.1 hc.1.2 (by rw [← e]; exact hc.2)
        rwa [← e] at h
    have hU₃ : IsOpen {c : NearbyPair n | 0 < p' c 0 ∨ 0 < c.2.2.2.1} :=
      (isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp hp's.continuous)).union
        (isOpen_lt continuous_const continuous_snd.snd.snd.fst)
    have hbd : ∀ c ∈ U₂, (extChartAt I x₁).symm (horizontalLift n c.1) ∈ I.boundary P.M ∧
        (extChartAt I x₁).symm (horizontalLift n c.1) ∈
          (chartAt (EuclideanHalfSpace (n + 1)) x₁).source ∧
        (extChartAt I x₁).symm (horizontalLift n c.1) ∈
          (chartAt (EuclideanHalfSpace (n + 1)) x₀).source ∧
        fderiv ℝ G (horizontalLift n c.1) = tangentCoordChange I x₁ x₀
          ((extChartAt I x₁).symm (horizontalLift n c.1)) := by
      intro c hc
      obtain ⟨ht', hs', -, hD⟩ := hval _ ⟨hc.1.1, horizontalLift_mem_range c.1⟩
      refine ⟨Manifold.BoundaryChartChange.symm_mem_boundary ht' (horizontalLift_apply_zero _),
        ?_, ?_, hD⟩
      · rw [← extChartAt_source (I := I)]
        exact (extChartAt I x₁).map_target ht'
      · rw [← extChartAt_source (I := I)]
        exact hs'
    have hc₀U₂ : c₀ ∈ U₂ := by
      refine ⟨?_, ?_⟩
      · show horizontalLift n c₀.1 ∈ V
        rwa [hbase]
      · show (horizontalLift n c₀.1, (nearbyPairMap c₀).1) ∈ W
        rwa [hbase]
    have hc₀U₃ : 0 < p' c₀ 0 ∨ 0 < c₀.2.2.2.1 := by
      rcases hor₀ with hp | hr
      · left
        obtain ⟨b1, b2, b3, b4⟩ := hbd c₀ hc₀U₂
        simp only [hp', htz]
        rw [hH0 _ _ (show (horizontalLift n c₀.1, horizontalLift n c₀.1) ∈ W from hc₀U₂.1.2),
          show (fun w => G w) = G from rfl, b4, ← horizontalLift_add_vertical c₀.2.2.1, map_add,
          map_smul, PiLp.add_apply, PiLp.smul_apply,
          Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_eq_zero b2 b3 b1
            (horizontalLift_apply_zero _), zero_add, smul_eq_mul]
        exact mul_pos hp
          (Manifold.BoundaryChartChange.tangentCoordChange_single_zero_pos b2 b3 b1)
      · exact Or.inr hr
    refine ⟨G, R, U₁ ∩ U₂ ∩ {c | w' c ≠ 0} ∩ {c | 0 < p' c 0 ∨ 0 < c.2.2.2.1},
      ((hU₁o.inter hU₂o).inter hUw).inter hU₃,
      ⟨⟨⟨hc₀U₁, hc₀U₂⟩, hw'₀⟩, hc₀U₃⟩, hG,
      ((horizontalProj n).contDiff.comp (hG.comp hl)).prodMk (contDiff_snd.fst.prodMk
        (hp's.prodMk (contDiff_snd.snd.snd.fst.prodMk hw's))), fun c hc => ?_,
      fun c hc => ?_⟩
    · obtain ⟨hG0, hp'c⟩ := hfirst c hc.1.1.2
      have e1 : G (horizontalLift n c.1) + c.2.1 • p' c = G (nearbyPairMap c).1 := by
        rw [hp'c, add_sub_cancel]
      rw [nearbyPairMap_eq (R c)]
      simp only [hR, horizontalLift_horizontalProj hG0, smul_add, smul_smul, ← add_assoc, e1,
        hsecond c hc.1.1.1, add_sub_cancel, Prod.map]
    · obtain ⟨hev, hT1, hT2, hmem⟩ := himage c ⟨hc.1.1.1.1, hc.2⟩
      obtain ⟨hG0, hp'c⟩ := hfirst c hc.1.1.1.2
      obtain ⟨⟨ht, hr, -, hp, hq, -, -, -⟩, -⟩ := hc.2
      have e1 : G (horizontalLift n c.1) + c.2.1 • p' c = G (nearbyPairMap c).1 := by
        rw [hp'c, add_sub_cancel]
      have e : nearbyPairMap (R c) = (G (nearbyPairMap c).1, G (nearbyPairMap c).2) := by
        rw [nearbyPairMap_eq (R c)]
        simp only [hR, horizontalLift_horizontalProj hG0, smul_add, smul_smul, ← add_assoc, e1,
          hsecond c hc.1.1.1.1, add_sub_cancel]
      -- the heights, also at scale zero
      have hheights : 0 ≤ p' c 0 ∧ 0 ≤ (p' c + c.2.2.2.1 • w' c) 0 := by
        rcases eq_or_lt_of_le ht with h | h
        · obtain ⟨b1, b2, b3, b4⟩ := hbd c hc.1.1.1.2
          have hX : (nearbyPairMap c).1 = horizontalLift n c.1 := by
            simp [nearbyPairMap_eq, ← h]
          have hWd : (horizontalLift n c.1, horizontalLift n c.1) ∈ W := hc.1.1.1.2.1.2
          have ep : p' c = fderiv ℝ G (horizontalLift n c.1) c.2.2.1 := by
            simp only [hp', ← h]
            exact hH0 _ _ hWd
          have ew : w' c = fderiv ℝ G (horizontalLift n c.1) c.2.2.2.2 := by
            simp only [hw', ← h, zero_mul, hX]
            exact hH0 _ _ hWd
          rw [ep, ew, ← map_smul, ← map_add, b4]
          exact ⟨Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_nonneg b2 b3 b1 hp,
            Manifold.BoundaryChartChange.tangentCoordChange_apply_zero_nonneg b2 b3 b1 hq⟩
        · have k1 : 0 ≤ c.2.1 * p' c 0 := by
            have := hnonneg _ hT1
            rw [← e1] at this
            simpa [hG0] using this
          have k2 : 0 ≤ c.2.1 * (p' c + c.2.2.2.1 • w' c) 0 := by
            have := hnonneg _ hT2
            rw [show G (nearbyPairMap c).2 = G (horizontalLift n c.1) +
              c.2.1 • (p' c + c.2.2.2.1 • w' c) by
                rw [smul_add, smul_smul, hsecond c hc.1.1.1.1, ← add_assoc, e1,
                  add_sub_cancel]] at this
            simpa [hG0, mul_add] using this
          exact ⟨nonneg_of_mul_nonneg_right k1 h, nonneg_of_mul_nonneg_right k2 h⟩
      refine ⟨⟨⟨ht, hr, hc.1.1.2, hheights.1, hheights.2, hc.1.2, ?_, ?_⟩, ?_⟩,
        fun h h' => ⟨h, h'⟩, hev⟩
      · rw [e]; exact hT1
      · rw [e]; exact hT2
      · show nearbyPoints P x₀ (R c) ∈ O
        rw [nearbyPoints, e]
        exact hmem
  · -- the points meet in the interior
    have hr0 : c₀.2.2.2.1 = 0 := (mul_eq_zero.1 h0).resolve_left htz
    have hp0 : 0 < c₀.2.2.1 0 := hor₀.resolve_right (by simp [hr0])
    have ha0 : 0 < a 0 := by
      rw [haDef, nearbyPairMap_eq]
      show 0 < (horizontalLift n c₀.1 + c₀.2.1 • c₀.2.2.1) 0
      simpa [horizontalLift_apply_zero] using
        mul_pos (lt_of_le_of_ne ht₀ (Ne.symm htz)) hp0
    set R : NearbyPair n → NearbyPair n := fun c =>
      (horizontalProj n (G (nearbyPairMap c).1), 1,
        G (nearbyPairMap c).1 0 • EuclideanSpace.single 0 1, c.2.1 * c.2.2.2.1, w' c) with hR
    have hG1 : ContDiff ℝ ∞ fun c : NearbyPair n => G (nearbyPairMap c).1 :=
      hG.comp (contDiff_fst.comp hN)
    have hG10 : ContDiff ℝ ∞ fun c : NearbyPair n => G (nearbyPairMap c).1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp hG1
    have hUp : IsOpen {c : NearbyPair n | 0 < G (nearbyPairMap c).1 0} :=
      isOpen_lt continuous_const hG10.continuous
    have hc₀p : 0 < G a 0 := by
      obtain ⟨-, hs', hGe, -⟩ := hval a ⟨Metric.mem_ball_self hδ, haR⟩
      rw [hGe]
      refine lt_of_le_of_ne (hnonneg _ ((extChartAt I x₀).map_source hs')) fun h => ?_
      have hb := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hs').2 h.symm
      have := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        ((extChartAt I x₁).map_target ha)).1 hb
      rw [(extChartAt I x₁).right_inv ha] at this
      exact ha0.ne' this
    have hmap : ∀ c ∈ U₁, nearbyPairMap (R c) =
        (G (nearbyPairMap c).1, G (nearbyPairMap c).2) := fun c hc => by
      rw [nearbyPairMap_eq (R c)]
      simp only [hR, one_smul, horizontalLift_add_vertical, ← add_assoc, hsecond c hc,
        add_sub_cancel]
    refine ⟨G, R, U₁ ∩ {c | w' c ≠ 0} ∩ {c | 0 < G (nearbyPairMap c).1 0},
      (hU₁o.inter hUw).inter hUp, ⟨⟨hc₀U₁, hw'₀⟩, hc₀p⟩, hG,
      ((horizontalProj n).contDiff.comp hG1).prodMk (contDiff_const.prodMk
        ((hG10.smul contDiff_const).prodMk
          ((contDiff_snd.fst.mul contDiff_snd.snd.snd.fst).prodMk hw's))),
      fun c hc => hmap c hc.1.1, fun c hc => ?_⟩
    obtain ⟨hev, hT1, hT2, hmem⟩ := himage c ⟨hc.1.1.1, hc.2⟩
    obtain ⟨⟨ht, hr, -, -, -, -, -, -⟩, -⟩ := hc.2
    have e := hmap c hc.1.1.1
    have hp1 : (G (nearbyPairMap c).1 0 •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0 =
          G (nearbyPairMap c).1 0 := by simp
    refine ⟨⟨⟨zero_le_one, mul_nonneg ht hr, hc.1.1.2, ?_, ?_, Or.inl ?_, ?_, ?_⟩, ?_⟩,
      fun h h' => ⟨one_pos, mul_pos h h'⟩, hev⟩
    · show 0 ≤ (G (nearbyPairMap c).1 0 •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0
      rw [hp1]
      exact hnonneg _ hT1
    · show 0 ≤ (G (nearbyPairMap c).1 0 • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin (n + 1))) + (c.2.1 * c.2.2.2.1) • w' c) 0
      rw [hsecond c hc.1.1.1]
      simpa using hnonneg _ hT2
    · show 0 < (G (nearbyPairMap c).1 0 •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0
      rw [hp1]
      exact hc.1.2
    · rw [e]; exact hT1
    · rw [e]; exact hT2
    · show nearbyPoints P x₀ (R c) ∈ O
      rw [nearbyPoints, e]
      exact hmem

/-- **The criterion in one chart.** -/
theorem isSmoothOnTwoPointsIn_of_chart (hO : IsOpen O)
    (hsrc : ∀ z ∈ O, z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
      z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hoff : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (O ∩ {z | z.1 ≠ z.2}) η)
    {F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F (regionDomain P O x₀))
    (hFe : ∀ c ∈ regionDomain P O x₀, 0 < c.2.1 → 0 < c.2.2.2.1 →
      F c = nearbyReading P x₀ η c) :
    IsSmoothOnTwoPointsIn P O η := by
  refine ⟨hoff, fun x₁ => ?_⟩
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set D := regionDomain P O x₁
  have hext : ∀ c₀ ∈ D, ∃ U, IsOpen U ∧ c₀ ∈ U ∧
      ∃ L : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ, ContDiffOn ℝ ∞ L (U ∩ D) ∧
        ∀ c ∈ U ∩ D, 0 < c.2.1 → 0 < c.2.2.2.1 → L c = nearbyReading P x₁ η c := by
    intro c₀ hc₀
    by_cases h0 : c₀.2.1 * c₀.2.2.2.1 = 0
    swap
    · refine ⟨{c | c.2.1 * c.2.2.2.1 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, h0,
        nearbyReading P x₁ η, fun c hc => ?_, fun c _ _ _ => rfl⟩
      have hpt : nearbyPoints P x₁ c ∈ O ∩ {z | z.1 ≠ z.2} :=
        ⟨hc.2.2, nearbyPoints_fst_ne_snd hc.2.1
          (lt_of_le_of_ne hc.2.1.1 (Ne.symm (left_ne_zero_of_mul hc.1)))
          (lt_of_le_of_ne hc.2.1.2.1 (Ne.symm (right_ne_zero_of_mul hc.1)))⟩
      have hz := Manifold.contDiffWithinAt_formInChart (I := II) (η := η) (x₁, x₁)
        (nearbyPairMap_mem_target hc.2.1)
        (hoff _ (by rw [extChartAt_prod_symm_nearbyPairMap]; exact hpt))
      exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt
        ((hz.comp c contDiff_nearbyPairMap.contDiffWithinAt fun d hd =>
          extChartAt_target_subset_range _ (nearbyPairMap_mem_target hd.2.1)).prodMk
          (contDiff_nearbyPairMap.fderiv_right (by simp)).contDiffWithinAt)
    obtain ⟨G, R, U, hUo, hcU, hG, hR, hmap, hU⟩ := exists_nearbyLift hsrc hc₀ h0
    refine ⟨U, hUo, hcU, fun c => (F (R c)).compContinuousLinearMap (fderiv ℝ R c),
      Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hF.comp hR.contDiffOn fun c hc => (hU c hc).1).prodMk
          (hR.fderiv_right (by simp)).contDiffOn), fun c hc ht hr => ?_⟩
    obtain ⟨hRc, hRpos, hev⟩ := hU c hc
    obtain ⟨hr1, hr2⟩ := hRpos ht hr
    have hGG : ContDiff ℝ ∞ (Prod.map G G) :=
      (hG.comp contDiff_fst).prodMk (hG.comp contDiff_snd)
    have hcomp : nearbyPairMap ∘ R =ᶠ[𝓝 c] Prod.map G G ∘ nearbyPairMap :=
      eventually_of_mem (hUo.mem_nhds hc.1) fun d hd => hmap d hd
    have hder := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (contDiff_nearbyPairMap.differentiable (by simp) _)
        (hR.differentiable (by simp) c),
      fderiv_comp _ (hGG.differentiable (by simp) _)
        (contDiff_nearbyPairMap.differentiable (by simp) c)] at hder
    have hsrc' := hsrc _ hc.2.2
    show (F (R c)).compContinuousLinearMap (fderiv ℝ R c) = _
    rw [hFe _ hRc hr1 hr2, nearbyReading, nearbyReading,
      formInChartB_prod_eq η x₁ x₀ hc.2.1.2.2.2.2.2.2.1 hc.2.1.2.2.2.2.2.2.2 hsrc'.1 hsrc'.2 hG
        hev, hmap c hc.1]
    ext v
    exact congrArg (Manifold.formInChartB II (x₀, x₀) η (Prod.map G G (nearbyPairMap c)))
      (funext fun i => DFunLike.congr_fun hder (v i))
  exact exists_extension_of_local x₁ hext hO

end BVBFV
