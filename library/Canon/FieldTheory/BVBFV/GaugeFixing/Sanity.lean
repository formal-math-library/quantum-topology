import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.FieldTheory.BVBFV.Models.Disc.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Lagrangian
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.DualBases
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.MirrorPeriods
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Opposite
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SymmetrySign
import Canon.Lemmas.Manifold.BoundaryKernel.SphereSwap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tests for propagators and gauge fixings

Every polarised manifold has a gauge fixing.  In dimension `d` the transpose of a propagator times
`(-1) ^ d` is a propagator for the exchanged representations, and the integral of a propagator over
small spheres of second points tends to `(-1) ^ d`, so that no propagator is smooth at the diagonal.
With the whole boundary in the `A`-representation its differential has integral `-1` over first
points.

The propagator is the kernel of an operator `K`, and the forms fixed by `K d` or by `K* d` are a
Lagrangian: their own orthogonal among the fields orthogonal to the representatives.  On a closed
manifold a closed smooth form may be subtracted from the propagator.  In dimension one this does not
change the Lagrangian, which depends on the representatives alone.

On the disc with its circle in the `A`-representation the propagator is the angle form corrected by
a rotation form: with the second point at the centre it is `(1 - r ^ 2) dθ / 2π`, which vanishes
along the circle, and its differential is `-1 / π` times the area form of the first point.

On the interval the propagators are `H (x - y)`, `H (x - y) - x` and `y - [x ≤ y]`.  The first is
the kernel of the integration from the `A`-end, a contraction of the forms.  The step is smooth on
the two-point space; `1 / (x - y)` and `1 / (x + y)` are not, as the first is unbounded at the
diagonal and the second where both points meet the boundary.  The root of the distance and the
propagator glued from two intervals are not smooth either, the second because of its corners at the
seam, nor is a function that jumps at the pair of the two ends alone.  The zero form, the negative
of the propagator, its transpose and a step without the correction for residual fields fail one
condition each.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace BVBFV.GaugeFixingSanity

open Manifold IntervalForms IntervalModel IntervalPropagator

/-- A point of the middle of the segment. -/
def middle (s : Set Ends) : (interval s).M :=
  show unitInterval from ⟨1 / 2, by norm_num, by norm_num⟩

/-- The middle is an interior point. -/
theorem isInteriorPoint_middle (s : Set Ends) :
    (𝓡∂ (0 + 1)).IsInteriorPoint (middle s) := by
  obtain ⟨-, -, hrange, -, -⟩ := (interval s).isBoundary
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
  have h' : middle s ∈ range (interval s).incl := hrange.symm ▸ h
  obtain ⟨z | z, hz⟩ := h'
  · have h2 := congrArg (fun x : unitInterval => (x : ℝ)) hz
    change (0 : ℝ) = 1 / 2 at h2
    norm_num at h2
  · have h2 := congrArg (fun x : unitInterval => (x : ℝ)) hz
    change (1 : ℝ) = 1 / 2 at h2
    norm_num at h2

/-! ### The two-point space -/

/-- The step plus an affine function is smooth on the two-point space. -/
theorem isSmoothOnTwoPoints_step (s : Set Ends) :
    IsSmoothOnTwoPoints (interval s) (kernel s 0 0 0) :=
  isSmoothOnTwoPoints_kernel s 0 0 0

/-- The parameters of two points meeting at the diagonal in the interior. -/
def toDiagonal (r : ℝ) : NearbyPair 0 :=
  (0, 1, EuclideanSpace.single 0 (1 / 4), r, EuclideanSpace.single 0 1)

/-- The parameters of two points meeting at the left end. -/
def toCorner (r : ℝ) : NearbyPair 0 :=
  (0, r, EuclideanSpace.single 0 1, 1, EuclideanSpace.single 0 1)

/-- The coordinates near the left end lie in the chart. -/
theorem mem_target_zero {u : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ u 0) (h1 : u 0 < 1) :
    u ∈ (extChartAt (𝓡∂ 1) (0 : unitInterval)).target := by
  simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top
    (show ((0 : unitInterval) : ℝ) < 1 from zero_lt_one)]
  simp [IccLeftChart, modelWithCornersEuclideanHalfSpace, h0, h1]

/-- A function which is as large as the inverse of a scale has no extension to it. -/
theorem not_isSmoothOnTwoPoints_of_inv {s : Set Ends} {f : unitInterval × unitInterval → ℝ}
    {c : ℝ → NearbyPair 0} (hc : Continuous c)
    (hdom : ∀ r ∈ Icc (0 : ℝ) (1 / 4), c r ∈ nearbyPairDomain (interval s) (0 : unitInterval))
    (hpos : ∀ r : ℝ, 0 < r → 0 < (c r).2.1 ∧ 0 < (c r).2.2.2.1) {k : ℝ} (hk : k ≠ 0)
    (hf : ∀ r : ℝ, 0 < r → ∀ x : unitInterval × unitInterval,
      (x.1 : ℝ) = (nearbyPairMap (c r)).1 0 → (x.2 : ℝ) = (nearbyPairMap (c r)).2 0 →
        r * f x = k) :
    ¬ IsSmoothOnTwoPoints (interval s) (pairFun f) := by
  intro h
  obtain ⟨F, hF, hFc⟩ := h.2 (0 : unitInterval)
  obtain ⟨δ, β, -, hone, hval⟩ := exists_chart_affine 0
  obtain ⟨rfl, rfl⟩ := hone zero_lt_one
  have hg : ContinuousOn (fun r => r * F (c r) ![]) (Icc (0 : ℝ) (1 / 4)) :=
    continuousOn_id.mul (((ContinuousAlternatingMap.apply ℝ (NearbyPair 0) ℝ
      (![] : Fin 0 → NearbyPair 0)).continuous.comp_continuousOn
        (hF.continuousOn.comp hc.continuousOn hdom)))
  have hconst : ∀ r ∈ Ioc (0 : ℝ) (1 / 4), r * F (c r) ![] = k := by
    intro r hr
    have hd := hdom r (Ioc_subset_Icc_self hr)
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hd
    rw [hFc (c r) (hdom r (Ioc_subset_Icc_self hr)) (hpos r hr.1).1 (hpos r hr.1).2]
    refine hf r hr.1 ((extChartAt (𝓡∂ 1) (0 : unitInterval)).symm (nearbyPairMap (c r)).1,
      (extChartAt (𝓡∂ 1) (0 : unitInterval)).symm (nearbyPairMap (c r)).2) ?_ ?_
    · exact (hval _ h1).trans (by rw [zero_add, one_mul])
    · exact (hval _ h2).trans (by rw [zero_add, one_mul])
  have hlim := (hg 0 ⟨le_rfl, by norm_num⟩).mono_left
    (nhdsWithin_mono 0 (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1 / 4)))
  have hev : (fun r => r * F (c r) ![]) =ᶠ[𝓝[Ioc (0 : ℝ) (1 / 4)] 0] fun _ => k :=
    eventually_nhdsWithin_of_forall hconst
  have : (𝓝[Ioc (0 : ℝ) (1 / 4)] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot (by norm_num)
  have h0 : (0 : ℝ) * F (c 0) ![] = k :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  exact hk (h0.symm.trans (zero_mul _))

/-- **A singularity at the diagonal is not smooth on the two-point space.** -/
theorem not_isSmoothOnTwoPoints_reciprocal (s : Set Ends) :
    ¬ IsSmoothOnTwoPoints (interval s) (pairFun fun x => 1 / ((x.1 : ℝ) - x.2)) := by
  refine not_isSmoothOnTwoPoints_of_inv (c := toDiagonal) (k := -1) ?_ (fun r hr => ?_)
    (fun r hr => ⟨one_pos, hr⟩) (by norm_num) (fun r hr x h1 h2 => ?_)
  · exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.prodMk continuous_const)))
  · obtain ⟨h0, h4⟩ := hr
    refine ⟨zero_le_one, h0, ?_, ?_, ?_, Or.inl ?_, mem_target_zero ?_ ?_,
      mem_target_zero ?_ ?_⟩ <;>
      simp [toDiagonal, nearbyPairMap] <;> linarith
  · rw [IntervalPropagator.nearbyPairMap_fst] at h1
    rw [IntervalPropagator.nearbyPairMap_snd] at h2
    simp [toDiagonal] at h1 h2
    show r * (1 / ((x.1 : ℝ) - x.2)) = -1
    rw [h1, h2]
    field_simp
    ring

/-- **A singularity where both points meet the boundary is not smooth on the two-point space.** -/
theorem not_isSmoothOnTwoPoints_corner (s : Set Ends) :
    ¬ IsSmoothOnTwoPoints (interval s) (pairFun fun x => 1 / ((x.1 : ℝ) + x.2)) := by
  refine not_isSmoothOnTwoPoints_of_inv (c := toCorner) (k := 1 / 3) ?_ (fun r hr => ?_)
    (fun r hr => ⟨hr, one_pos⟩) (by norm_num) (fun r hr x h1 h2 => ?_)
  · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
  · obtain ⟨h0, h4⟩ := hr
    refine ⟨h0, zero_le_one, ?_, ?_, ?_, Or.inl ?_, mem_target_zero ?_ ?_,
      mem_target_zero ?_ ?_⟩ <;>
      simp [toCorner, nearbyPairMap] <;> linarith
  · rw [IntervalPropagator.nearbyPairMap_fst] at h1
    rw [IntervalPropagator.nearbyPairMap_snd] at h2
    simp [toCorner] at h1 h2
    show r * (1 / ((x.1 : ℝ) + x.2)) = 1 / 3
    rw [h1, h2]
    field_simp
    ring

/-- At the points `1 / 4` and `1 / 4 + r` a function smooth on the two-point space extends smoothly
to `r = 0`. -/
theorem exists_extension_toDiagonal {s : Set Ends} {f : unitInterval × unitInterval → ℝ}
    (h : IsSmoothOnTwoPoints (interval s) (pairFun f)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc 0 (1 / 4)) ∧
      ∀ r ∈ Ioc (0 : ℝ) (1 / 4), ∀ x : unitInterval × unitInterval,
        (x.1 : ℝ) = 1 / 4 → (x.2 : ℝ) = 1 / 4 + r → g r = f x := by
  obtain ⟨F, hF, hFc⟩ := h.2 (0 : unitInterval)
  obtain ⟨δ, β, -, hone, hval⟩ := exists_chart_affine 0
  obtain ⟨rfl, rfl⟩ := hone zero_lt_one
  have hdom : ∀ r ∈ Icc (0 : ℝ) (1 / 4),
      toDiagonal r ∈ nearbyPairDomain (interval s) (0 : unitInterval) := fun r hr => by
    obtain ⟨h0, h4⟩ := hr
    refine ⟨zero_le_one, h0, ?_, ?_, ?_, Or.inl ?_, mem_target_zero ?_ ?_,
      mem_target_zero ?_ ?_⟩ <;>
      simp [toDiagonal, nearbyPairMap] <;> linarith
  have hc : ContDiff ℝ ∞ toDiagonal := contDiff_const.prodMk (contDiff_const.prodMk
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  refine ⟨fun r => F (toDiagonal r) ![], (ContinuousAlternatingMap.apply ℝ (NearbyPair 0) ℝ
      (![] : Fin 0 → NearbyPair 0)).contDiff.comp_contDiffOn (hF.comp hc.contDiffOn hdom),
    fun r hr x h1 h2 => ?_⟩
  have hd := hdom r (Ioc_subset_Icc_self hr)
  show F (toDiagonal r) ![] = f x
  rw [hFc _ hd one_pos hr.1]
  obtain ⟨-, -, -, -, -, -, m1, m2⟩ := hd
  refine congrArg f (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · refine (hval _ m1).trans ?_
    rw [zero_add, one_mul, IntervalPropagator.nearbyPairMap_fst, h1]
    simp [toDiagonal]
  · refine (hval _ m2).trans ?_
    rw [zero_add, one_mul, IntervalPropagator.nearbyPairMap_snd, h2]
    simp [toDiagonal]

/-- **The root of the distance is continuous and not smooth on the two-point space.** -/
theorem not_isSmoothOnTwoPoints_sqrt (s : Set Ends) :
    ¬ IsSmoothOnTwoPoints (interval s) (pairFun fun x => √|(x.1 : ℝ) - x.2|) := by
  intro h
  obtain ⟨g, hg, hval⟩ := exists_extension_toDiagonal h
  have hroot : ∀ r ∈ Ioc (0 : ℝ) (1 / 4), g r = √r := fun r hr => by
    rw [hval r hr (⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 4 + r, by linarith [hr.1],
      by linarith [hr.2]⟩) rfl rfl]
    show √|(1 / 4 : ℝ) - (1 / 4 + r)| = √r
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hr.1]
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have hne : (𝓝[Ioc (0 : ℝ) (1 / 4)] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot (by norm_num)
  have h0 : g 0 = 0 := by
    refine tendsto_nhds_unique ((hg.continuousOn 0 hmem).mono_left
      (nhdsWithin_mono 0 Ioc_subset_Icc_self)) ?_
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun r hr => (hroot r hr).symm) ?_
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hd := (hg.differentiableOn (by simp) 0 hmem).hasDerivWithinAt
  have h1 := hd.mul hd
  have h2 : HasDerivWithinAt (fun r : ℝ => r) 0 (Icc (0 : ℝ) (1 / 4)) 0 := by
    refine (h1.congr_deriv (by simp [h0])).congr (fun r hr => ?_) (by simp [h0])
    rcases hr.1.eq_or_lt with h | h
    · simp [← h, h0]
    · simp [hroot r ⟨h, hr.2⟩, Real.mul_self_sqrt h.le]
  exact zero_ne_one (((uniqueDiffOn_Icc (by norm_num)) 0 hmem).eq_deriv _ h2
    (hasDerivWithinAt_id _ _))

/-- A function smooth on the two-point space is smooth in the first point, the second being the
left end. -/
theorem contDiffOn_first {s : Set Ends} {f : unitInterval × unitInterval → ℝ}
    (h : IsSmoothOnTwoPoints (interval s) (pairFun f)) {g : ℝ → ℝ}
    (hg : ∀ x : unitInterval, 0 < (x : ℝ) → f (x, 0) = g x) : ContDiffOn ℝ ∞ g (Ioo 0 1) := by
  obtain ⟨δ, β, -, hone, hval⟩ := exists_chart_affine 0
  obtain ⟨rfl, rfl⟩ := hone zero_lt_one
  set e := extChartAt (𝓡∂ 1) (0 : unitInterval)
  set γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun t => (t • EuclideanSpace.single 0 1, 0)
  have hγ : ContDiff ℝ ∞ γ := (contDiff_id.smul contDiff_const).prodMk contDiff_const
  have hsymm : ∀ t, (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((0 : unitInterval), (0 : unitInterval))).symm
      (γ t) = (e.symm (γ t).1, e.symm (γ t).2) := fun t => by
    rw [extChartAt_prod]
    rfl
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, (γ t).1 ∈ e.target ∧ (γ t).2 ∈ e.target ∧
      ((e.symm (γ t).1 : unitInterval) : ℝ) = t ∧ e.symm (γ t).2 = 0 := fun t ht => by
    have h1 : (γ t).1 ∈ e.target := mem_target_zero (by simp [γ, ht.1.le]) (by simp [γ, ht.2])
    have h2 : (γ t).2 ∈ e.target := mem_target_zero (by simp [γ]) (by simp [γ])
    exact ⟨h1, h2, (hval _ h1).trans (by simp [γ]), Subtype.ext ((hval _ h2).trans (by simp [γ]))⟩
  refine (((ContinuousAlternatingMap.apply ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ
    (![] : Fin 0 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).contDiff.comp_contDiffOn
      (h.1 ((0 : unitInterval), (0 : unitInterval)))).comp hγ.contDiffOn fun t ht => ?_).congr
        fun t ht => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hpt t ht
    refine ⟨?_, ?_⟩
    · show γ t ∈ (extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((0 : unitInterval), (0 : unitInterval))).target
      rw [extChartAt_prod]
      exact ⟨h1, h2⟩
    · show ((extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((0 : unitInterval), (0 : unitInterval))).symm
        (γ t)).1 ≠ _
      rw [hsymm]
      show e.symm (γ t).1 ≠ e.symm (γ t).2
      rw [h4]
      exact fun h' => ht.1.ne' (h3.symm.trans (congrArg Subtype.val h'))
  · obtain ⟨-, -, h3, h4⟩ := hpt t ht
    show g t = f ((extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((0 : unitInterval), (0 : unitInterval))).symm
        (γ t))
    rw [hsymm, h4, hg _ (by rw [h3]; exact ht.1), h3]

/-- The propagator that the circle gets from two intervals with equal ends, glued at `0` and at
`1 / 2`, as a function on the cut circle. -/
def gluedKernel (x : unitInterval × unitInterval) : ℝ :=
  (if (x.2 : ℝ) < x.1 then 1 else 0) - min (2 * (x.1 : ℝ)) 1 + max (2 * (x.2 : ℝ)) 1 - 1

/-- **The glued propagator has corners where a point meets the seam, and is not smooth.** -/
theorem not_isSmoothOnTwoPoints_glued (s : Set Ends) :
    ¬ IsSmoothOnTwoPoints (interval s) (pairFun gluedKernel) := by
  intro h
  have h1 := contDiffOn_first h (g := fun t => 1 - min (2 * t) 1) fun x hx => by
    simp [gluedKernel, hx]
  have h2 : DifferentiableAt ℝ (fun t : ℝ => 1 - min (2 * t) 1) (1 / 2) :=
    (h1.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 2 * t - 1 + 2 * (1 - min (2 * t) 1)) (1 / 2) :=
    ((differentiableAt_id.const_mul 2).sub_const 1).add (h2.const_mul 2)
  refine not_differentiableAt_abs_zero ((DifferentiableAt.comp (0 : ℝ) (f := fun t => (t + 1) / 2)
    (by simpa using h3) ((differentiableAt_id.add_const 1).div_const 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
  show |t| = 2 * ((t + 1) / 2) - 1 + 2 * (1 - min (2 * ((t + 1) / 2)) 1)
  rcases le_total t 0 with h | h
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
    ring

/-- A function smooth on the two-point space is continuous at every pair of distinct points. -/
theorem continuousAt_of_isSmoothOnTwoPoints {s : Set Ends} {f : unitInterval × unitInterval → ℝ}
    (h : IsSmoothOnTwoPoints (interval s) (pairFun f)) {x : unitInterval × unitInterval}
    (hx : x.1 ≠ x.2) : ContinuousAt f x := by
  set e := extChartAt ((𝓡∂ 1).prod (𝓡∂ 1)) x
  have hU : e.source ∩ {y | y.1 ≠ y.2} ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hx)
  have h1 := ((h.1 x).continuousOn).comp ((continuousOn_extChartAt x).mono inter_subset_left)
    (s := e.source ∩ {y | y.1 ≠ y.2}) fun y hy => ⟨e.map_source hy.1, by
      show (e.symm (e y)).1 ≠ (e.symm (e y)).2
      rw [e.left_inv hy.1]
      exact hy.2⟩
  refine (ContinuousAt.comp (ContinuousAlternatingMap.apply ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ
    (![] : Fin 0 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).continuous.continuousAt
      (h1.continuousAt hU)).congr ?_
  filter_upwards [hU] with y hy
  exact congrArg f (e.left_inv hy.1)

/-- **A jump at one pair of points is not smooth, even if they lie in no common chart:** the
function that is `1` when the first point is the right end and the second the left end, and `0`
elsewhere. -/
theorem not_isSmoothOnTwoPoints_single (s : Set Ends) :
    ¬ IsSmoothOnTwoPoints (interval s)
      (pairFun fun x => if (x.1 : ℝ) = 1 ∧ (x.2 : ℝ) = 0 then 1 else 0) := by
  intro h
  have h1 : ContinuousAt (fun u : unitInterval => if (u : ℝ) = 0 then (1 : ℝ) else 0) 0 :=
    (ContinuousAt.comp (f := fun u : unitInterval => (unitInterval.symm u, (0 : unitInterval)))
      (x := 0) (by
        simpa using continuousAt_of_isSmoothOnTwoPoints h (x := (1, 0)) one_ne_zero)
      (by fun_prop)).congr (Eventually.of_forall fun u => by simp)
  refine zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (h1.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) |>.trans (if_pos rfl))
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (if_neg fun h0 => hu (Subtype.ext h0)).symm

/-! ### Propagators in every dimension -/

/-- **Every polarised manifold has a gauge fixing.** -/
theorem exists_gaugeFixing {n : ℕ} (P : PolarisedManifold n) : Nonempty (GaugeFixing P) :=
  BVBFV.nonempty_gaugeFixing P

/-- **The dual bases in the definition of a propagator do not matter:** its differential is the sum
over any two bases that are dual for the integral. -/
theorem extDeriv_eq_sum_of_dual {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
    {r : Fin (n + 2) → ℕ} {eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)}
    {eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p))}
    (hd : ∀ p i j, P.wedgeIntegral (G.repB _ (eB p i)).1.1 (G.repA _ (eA p j)).1.1 =
      if i = j then 1 else 0) {x : P.M × P.M} (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.propagator x w =
      ∑ p : Fin (n + 2), (-1) ^ (n + (n + 1) * (p : ℕ)) * ∑ i,
        crossValue ((G.repA _ (eA p i)).1.1 x.1) ((G.repB _ (eB p i)).1.1 x.2) w :=
  G.isPropagator.extDeriv_eq_sum G.classA_repA G.classB_repB hd hx w

/-- **The transpose of a propagator times `(-1) ^ d` is a propagator for the exchanged
representations.** -/
theorem exists_opposite {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) :
    ∃ G' : GaugeFixing P.opposite, G'.repA = G.repB ∧ ∀ x w,
      G'.propagator x w = (-1) ^ (n + 1) * G.propagator x.swap fun i => ((w i).2, (w i).1) :=
  ⟨G.opposite, rfl, fun x w =>
    congrArg ((-1) ^ (n + 1) * ·) (FieldTheoryResults.BVBFV.transposeForm_apply G.propagator x w)⟩

/-- **Over small spheres of second points about a first one the integral tends to `(-1) ^ d`.** -/
theorem tendsto_integral_second {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    Tendsto (fun r => chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun u => (spherePair P x r u).swap) G.propagator)) (𝓝[>] 0) (𝓝 ((-1) ^ (n + 1))) := by
  obtain ⟨δ, hδ, hball, F, hF, hFη⟩ := G.isPropagator.1.exists_continuousOn_extension hx
  have hone := G.isPropagator.2.2.2.2 x hx
  have hs : chartSign P x ≠ 0 := fun h => by
    simp [h] at hone
  have hfirst := (hone.const_mul (chartSign P x)⁻¹).congr' (Eventually.of_forall fun r =>
    inv_mul_cancel_left₀ hs _)
  rw [mul_one] at hfirst
  have h := (BoundaryKernel.tendsto_integral_sphere_swap hδ hball
    (fun z hz => G.isPropagator.1.contDiffWithinAt z hz) hF hFη hfirst).const_mul (chartSign P x)
  rwa [show chartSign P x * ((-1 : ℝ) ^ (n + 1) * (chartSign P x)⁻¹) = (-1) ^ (n + 1) by
    field_simp] at h

/-- **With the boundary in the `A`-representation the differential of a propagator has integral
`-1` over first points.** -/
theorem integral_extDeriv_first {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P)
    (hP : P.aPart = univ) {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y)
    {χ : P.PairForm (n + 1)} (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hd : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.propagator z = χ z) :
    Manifold.integral (𝓡∂ (n + 1)) P.orientation
      (Manifold.pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, y)) χ) =
      -1 := by
  have h := G.isPropagator.integral_slice_fst hy hχ hd
  have h0 : Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun z => (P.incl z, y))
      G.propagator = 0 := by
    funext z
    have hzy : P.incl z ≠ y := fun h' => disjoint_left.1
      ((𝓡∂ (n + 1)).disjoint_interior_boundary (M := P.M)) hy
      (show y ∈ (𝓡∂ (n + 1)).boundary P.M from P.isBoundary.2.2.1 ▸ ⟨z, h'⟩)
    have hs : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ (n + 1))) ∞ fun z : P.N => (z, y) :=
      contMDiff_id.prodMk contMDiff_const
    rw [show (fun z => (P.incl z, y)) = Prod.map P.incl id ∘ fun z : P.N => (z, y) from rfl,
      pullback_comp ((P.smooth_incl.prodMap contMDiff_id).mdifferentiable (by simp))
        (hs.mdifferentiable (by simp))]
    exact BoundaryKernel.pullback_eq_zero_apply
      (G.isPropagator.pullback_fst_eq_zero (hP ▸ mem_univ z) y hzy)
  have h1 : Manifold.integral (𝓡 n) P.boundaryOrientation
      (0 : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
    simpa using LocalCohomology.integral_smul_form P.boundaryOrientation (0 : ℝ)
      (0 : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ) finrank_euclideanSpace_fin.symm
  rw [h0, h1] at h
  linarith

/-- **No propagator is the restriction of a form that is smooth at the diagonal.** -/
theorem not_contDiffAt_diagonal {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    ¬ ∃ D : P.PairForm n,
      ContDiffAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) D)
        (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x)) ∧
      ∀ z : P.M × P.M, z.1 ≠ z.2 → D z = G.propagator z := by
  rintro ⟨D, hD, h⟩
  have h1 := G.isPropagator.eq_neg_one_pow hx (c := 0) hD fun z hz w => by
    rw [h z hz, zero_mul, sub_zero]
  exact pow_ne_zero _ (by norm_num) h1.symm

/-! ### The disc -/

section Lagrangian

variable {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) {p q : ℕ}

/-- The integral of `π₁*b ∧ η ∧ π₂*a` over the pairs of distinct points, for the propagator `η`: up
to a sign it is the integral of `b ∧ K a`, where `K` is the operator on forms whose kernel is
`η`. -/
def kernelIntegral (b : P.PointForm q) (a : P.PointForm p) : ℂ :=
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let π : Fin 2 → ConfigurationVector n 2 0 →L[ℝ] E := fun v =>
    (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
  let b' : P.M → E [⋀^Fin q]→L[ℝ] ℝ := b
  let η : P.M × P.M → (E × E) [⋀^Fin n]→L[ℝ] ℝ := G.propagator
  let a' : P.M → E [⋀^Fin p]→L[ℝ] ℝ := a
  configurationIntegral (k := 2) (m := 0) P.orientation P.boundaryOrientation fun x _ w =>
    wedgeValue [⟨q, (b' (x 0)).compContinuousLinearMap (π 0)⟩,
      ⟨n, (η (x 0, x 1)).compContinuousLinearMap ((π 0).prod (π 1))⟩,
      ⟨p, (a' (x 1)).compContinuousLinearMap (π 1)⟩] w

/-- The forms fixed by `K d` are the forms `a` vanishing on `∂₁M` with `∫ b ∧ K d a = ∫ b ∧ a` for
the forms `b` vanishing on `∂₂M`. -/
theorem mem_fixedA_iff {a : P.PointForm p} : a ∈ G.fixedA p ↔
    a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p ∧ ∀ q, p + q = n + 1 →
      ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
        (-1) ^ ((n + 1) * p) * kernelIntegral G b (extDeriv (𝓡∂ (n + 1)) a) =
          P.wedgeIntegral b a :=
  Iff.rfl

/-- The forms fixed by `K* d`, likewise. -/
theorem mem_fixedB_iff {b : P.PointForm q} : b ∈ G.fixedB q ↔
    b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q ∧ ∀ p, p + q = n + 1 →
      ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
        -(-1) ^ (n * p) * kernelIntegral G (extDeriv (𝓡∂ (n + 1)) b) a = P.wedgeIntegral b a :=
  Iff.rfl

/-- **The Lagrangian of a gauge fixing.**  Let `K` be the operator whose kernel is the propagator.
Among the fields orthogonal to the representatives, the forms `b` with `K* d b = b` are those
orthogonal to all `a` with `K d a = a`, and conversely. -/
theorem isLagrangian_fixedForms (hpq : p + q = n + 1) :
    (∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
      (∀ x, P.wedgeIntegral b (G.repA p x).1.1 = 0) →
        (b ∈ G.fixedB q ↔ ∀ a ∈ G.fixedA p, P.wedgeIntegral b a = 0)) ∧
    ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
      (∀ y, P.wedgeIntegral (G.repB q y).1.1 a = 0) →
        (a ∈ G.fixedA p ↔ ∀ b ∈ G.fixedB q, P.wedgeIntegral b a = 0) :=
  ⟨fun _ hb h => ⟨fun h' _ => GaugeFixing.wedgeIntegral_fixedB_fixedA hpq h',
    GaugeFixing.mem_fixedB hpq hb h⟩, fun _ ha h => ⟨fun h' _ hb =>
      GaugeFixing.wedgeIntegral_fixedB_fixedA hpq hb h', GaugeFixing.mem_fixedA hpq ha h⟩⟩

/-- The Lagrangian is orthogonal to the representatives. -/
theorem fixedForms_orthogonal (hpq : p + q = n + 1) :
    (∀ a ∈ G.fixedA p, ∀ y, P.wedgeIntegral (G.repB q y).1.1 a = 0) ∧
      ∀ b ∈ G.fixedB q, ∀ x, P.wedgeIntegral b (G.repA p x).1.1 = 0 :=
  ⟨fun _ => GaugeFixing.wedgeIntegral_repB_fixedA hpq,
    fun _ => GaugeFixing.wedgeIntegral_fixedB_repA hpq⟩

/-- **Two gauge fixings of a one-dimensional manifold with the same representatives have the same
Lagrangian**, whatever their propagators. -/
theorem fixedForms_eq_of_dim_one {P : PolarisedManifold 0} {G G' : GaugeFixing P}
    (hA : G.repA = G'.repA) (hB : G.repB = G'.repB) (p : ℕ) :
    G.fixedA p = G'.fixedA p ∧ G.fixedB p = G'.fixedB p :=
  ⟨GaugeFixing.fixedA_eq_of_dim_one hA hB p, GaugeFixing.fixedB_eq_of_dim_one hA hB p⟩

/-- On a closed manifold a closed smooth form subtracted from the propagator gives another gauge
fixing with the same representatives. -/
theorem exists_gaugeFixing_sub [IsEmpty P.N] {γ : P.PairForm n}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ)
    (hd : extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ = 0) :
    ∃ G' : GaugeFixing P, G'.repA = G.repA ∧ G'.repB = G.repB ∧
      G'.propagator = G.propagator - γ := by
  obtain ⟨hη, -, -, ⟨r, eA, eB, hdual, hdη⟩, hlim⟩ := G.isPropagator
  refine ⟨{ G with
    propagator := G.propagator - γ
    isPropagator := ⟨hη.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ),
      fun z => isEmptyElim z, fun z => isEmptyElim z, ⟨r, eA, eB, hdual, fun x hx w => ?_⟩,
      fun y hy => tendsto_integral_spherePair_sub hη hγ hy (hlim y hy)⟩ }, rfl, rfl, rfl⟩
  have hoff : G.propagator ∈ LocalCohomology.smoothFormsOn (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      LocalCohomology.unrestricted {q : P.M × P.M | q.1 ≠ q.2} n :=
    fun q hq => ⟨hη.contDiffWithinAt q hq, trivial⟩
  refine (DFunLike.congr_fun ?_ w).trans (hdη x hx w)
  rw [LocalCohomology.extDeriv_sub_apply hoff
    (LocalCohomology.IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _) hx, hd, Pi.zero_apply,
    sub_zero]

/-- **A constant subtracted from the propagator of a circle** gives another gauge fixing with the
same Lagrangian. -/
theorem exists_sub_constant {P : PolarisedManifold 0} [IsEmpty P.N] (G : GaugeFixing P) (c : ℝ) :
    ∃ G' : GaugeFixing P, (∀ x w, G'.propagator x w = G.propagator x w - c) ∧
      ∀ p, G'.fixedA p = G.fixedA p ∧ G'.fixedB p = G.fixedB p := by
  obtain ⟨G', hA, hB, h⟩ := exists_gaugeFixing_sub G (isSmoothForm_constOfIsEmpty_const c)
    (extDeriv_constOfIsEmpty_const c)
  exact ⟨G', fun x w => by rw [h]; rfl, fixedForms_eq_of_dim_one hA hB⟩

end Lagrangian

section Disc

open ClosedDisc (disc point gap)
open scoped ComplexConjugate Real

/-- **On the disc with its circle in the `A`-representation** the angle form of Kontsevich, less the
rotation form of the first point, is a propagator. -/
theorem isPropagator_disc :
    ∃ (repA : ∀ p, disc.cohomologyA p →ₗ[ℝ] disc.closedA p)
      (repB : ∀ p, disc.cohomologyB p →ₗ[ℝ] disc.closedB p),
      IsPropagator disc repA repB ClosedDisc.kernel :=
  ⟨_, _, ClosedDisc.gauge.isPropagator⟩

/-- With the second point fixed at the centre it is `(1 - r ^ 2) dθ / 2π` in polar coordinates. -/
theorem disc_propagator_centre {x y : ClosedBall (1 + 1)} (hx : point x ≠ 0) (hy : point y = 0)
    (w : Fin 1 → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x, y)) (hw : (w 0).2 = 0) :
    ClosedDisc.kernel (x, y) w = (2 * π)⁻¹ * ((1 - ‖point x‖ ^ 2) / ‖point x‖ ^ 2 *
      (conj (point x) * mvfderiv (𝓡∂ (1 + 1)) point x (w 0).1).im) := by
  have h0 : mvfderiv (𝓡∂ (1 + 1)) point y (w 0).2 = 0 := (congrArg _ hw).trans (map_zero _)
  refine (ClosedDisc.kernel_apply _ _).trans (congrArg ((2 * π)⁻¹ * ·) ?_)
  set z := point x
  set v := mvfderiv (𝓡∂ (1 + 1)) point x (w 0).1
  show ((gap (z, point y))⁻¹ * fderiv ℝ gap (z, point y) (v, _)).im - (conj z * v).im = _
  rw [ClosedDisc.fderiv_gap, h0, hy]
  have hz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  have h1 : (z⁻¹ * v).im = (conj z * v).im / ‖z‖ ^ 2 := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mul_right_comm, mul_comm,
      Complex.im_ofReal_mul, inv_mul_eq_div]
  have h2 : (gap (z, 0))⁻¹ * ((0 - v) * (1 - z * conj 0) - (0 - z) * (v * conj 0 + z * conj 0)) =
      z⁻¹ * v := by
    rw [gap, map_zero, mul_zero, sub_zero, mul_one, zero_sub, inv_neg]
    ring
  refine (congrArg (fun t : ℂ => t.im - (conj z * v).im) h2).trans ?_
  rw [h1]
  field_simp

/-- Its differential is `-1 / π` times the area form of the first point. -/
theorem extDeriv_disc {x : disc.M × disc.M} (hx : x.1 ≠ x.2)
    (w : Fin 2 → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x) :
    Manifold.extDeriv ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) ClosedDisc.gauge.propagator x w =
      -(π⁻¹ * (conj (mvfderiv (𝓡∂ (1 + 1)) point x.1 (w 0).1) *
        mvfderiv (𝓡∂ (1 + 1)) point x.1 (w 1).1).im) :=
  (ClosedDisc.extDeriv_kernel hx w).trans (congrArg Neg.neg (ClosedDisc.area_apply x.1 _))

end Disc

/-! ### Propagators on the interval -/

/-- **The mixed polarisation has the propagator `H (x - y)`, without residual fields.** -/
theorem isPropagator_mixed :
    IsPropagator (interval leftEnd) (fun _ => 0) (fun _ => 0) (kernel leftEnd 0 0 0) :=
  mixedGauge.isPropagator

/-- **Two `A`-ends have the propagator `H (x - y) - x`.** -/
theorem isPropagator_twoA :
    ∃ (repA : ∀ p, (interval univ).cohomologyA p →ₗ[ℝ] (interval univ).closedA p)
      (repB : ∀ p, (interval univ).cohomologyB p →ₗ[ℝ] (interval univ).closedB p),
      IsPropagator (interval univ) repA repB (kernel univ (-1) 0 0) :=
  ⟨gaugeA.repA, gaugeA.repB, gaugeA.isPropagator⟩

/-- Its differential is `-dx`. -/
theorem extDeriv_twoA {x : unitInterval × unitInterval} (hx : x.1 ≠ x.2)
    (v : Fin 1 → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x) :
    Manifold.extDeriv ((𝓡∂ 1).prod (𝓡∂ 1)) gaugeA.propagator x v = -dt x.1 ![(v 0).1] := by
  refine (extDeriv_pairFun_stepAffine (-1) 0 0 hx v).trans ?_
  ring

/-- **Every polarisation of the interval has a gauge fixing.** -/
theorem nonempty_gaugeFixing :
    Nonempty (GaugeFixing (interval leftEnd)) ∧ Nonempty (GaugeFixing (interval univ)) ∧
      Nonempty (GaugeFixing (interval ∅)) :=
  ⟨⟨mixedGauge⟩, ⟨gaugeA⟩, ⟨gauge⟩⟩

/-- The values of the mixed propagator at the two pairs of ends. -/
theorem mixed_values : mixedGauge.propagator ((1 : unitInterval), (0 : unitInterval)) ![] = 1 ∧
    mixedGauge.propagator ((0 : unitInterval), (1 : unitInterval)) ![] = 0 := by
  constructor
  · show stepAffine 0 0 0 ((1 : unitInterval), (0 : unitInterval)) = 1
    simp [stepAffine]
  · show stepAffine 0 0 0 ((0 : unitInterval), (1 : unitInterval)) = 0
    simp [stepAffine]

/-- **The contraction whose kernel is the propagator** is integration from the `A`-end for the mixed
polarisation.  So the gauge-fixing subspace is that of the functions which vanish there. -/
theorem integral_propagator (f : ℝ → ℝ) (x : unitInterval) :
    ∫ y in Icc (0 : ℝ) 1, mixedGauge.propagator (x, projIcc 0 1 zero_le_one y) ![] * f y =
      ∫ y in (0 : ℝ)..x, f y := by
  have h : ∀ y ∈ Icc (0 : ℝ) 1, mixedGauge.propagator (x, projIcc 0 1 zero_le_one y) ![] * f y =
      (Iio (x : ℝ)).indicator f y := fun y hy => by
    show stepAffine 0 0 0 (x, projIcc 0 1 zero_le_one y) * f y = _
    rw [projIcc_of_mem _ hy]
    simp [stepAffine, indicator]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc h,
    MeasureTheory.setIntegral_indicator measurableSet_Iio,
    intervalIntegral.integral_of_le x.2.1, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    show Icc (0 : ℝ) 1 ∩ Iio (x : ℝ) = Ico 0 (x : ℝ) from Set.ext fun y =>
      ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.le.trans x.2.2⟩, hy.2⟩⟩,
    MeasureTheory.integral_Ico_eq_integral_Ioo]

/-- A propagator vanishes when the first point is on the `A`-part. -/
theorem propagator_vanishes_left (G : GaugeFixing (interval leftEnd)) (y : unitInterval)
    (hy : y ≠ 0) : G.propagator ((0 : unitInterval), y) ![] = 0 := by
  have h := G.isPropagator.2.1 (Sum.inl 0) ⟨0, rfl⟩ y (fun h => hy h.symm) ![] ![]
  exact (congrArg _ (funext fun i => i.elim0)).trans h

/-- The representatives of a gauge fixing determine the classes. -/
theorem rep_injective {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) (p : ℕ) :
    Function.Injective (G.repA p) ∧ Function.Injective (G.repB p) :=
  ⟨fun x y h => by rw [← G.classA_repA p x, h, G.classA_repA],
    fun x y h => by rw [← G.classB_repB p x, h, G.classB_repB]⟩

/-- A representative of the class of `dt` proportional to `dt` is `dt` itself. -/
theorem twoA_rep_dt (G : GaugeFixing (interval univ)) (c : ℝ)
    (h : G.repA 1 ((interval univ).classA 1 (closedDt univ)) = c • closedDt univ) : c = 1 := by
  refine (bijective_smul_classDt (s := (univ : Set Ends)) rfl).1 ?_
  refine ((map_smul ((interval univ).classA 1) c (closedDt univ)).symm.trans
    ((congrArg ((interval univ).classA 1) h).symm.trans (G.classA_repA 1 _))).trans ?_
  exact (one_smul ℝ _).symm

/-- **The zero form is not a propagator: the normalisation fails.** -/
theorem not_isPropagator_zero
    (repA : ∀ p, (interval leftEnd).cohomologyA p →ₗ[ℝ] (interval leftEnd).closedA p)
    (repB : ∀ p, (interval leftEnd).cohomologyB p →ₗ[ℝ] (interval leftEnd).closedB p) :
    ¬ IsPropagator (interval leftEnd) repA repB 0 := fun h => by
  have h1 := h.2.2.2.2 _ (isInteriorPoint_middle leftEnd)
  have h2 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := h1.congr fun r => ?_
  · exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)
  · rw [integral_sphereZero]
    show chartSign _ _ * ((0 : ℝ) - 0) = 0
    rw [sub_zero, mul_zero]

/-- **The negative of the mixed propagator is not one.** -/
theorem not_isPropagator_neg
    (repA : ∀ p, (interval leftEnd).cohomologyA p →ₗ[ℝ] (interval leftEnd).closedA p)
    (repB : ∀ p, (interval leftEnd).cohomologyB p →ₗ[ℝ] (interval leftEnd).closedB p) :
    ¬ IsPropagator (interval leftEnd) repA repB (-mixedGauge.propagator) := fun h => by
  have h1 := h.2.2.2.2 _ (isInteriorPoint_middle leftEnd)
  have h0 := (mixedGauge.isPropagator.2.2.2.2 _ (isInteriorPoint_middle leftEnd)).neg
  have h3 := tendsto_nhds_unique h1 (h0.congr fun r => ?_)
  · norm_num at h3
  · rw [integral_sphereZero, integral_sphereZero]
    refine (mul_neg _ _).symm.trans (congrArg (chartSign _ _ * ·) ?_)
    exact (neg_sub _ _).trans (neg_sub_neg _ _).symm

/-- The transposed step is not a propagator: it is `1` where the first point is the left end. -/
theorem not_isPropagator_transpose
    (repA : ∀ p, (interval leftEnd).cohomologyA p →ₗ[ℝ] (interval leftEnd).closedA p)
    (repB : ∀ p, (interval leftEnd).cohomologyB p →ₗ[ℝ] (interval leftEnd).closedB p) :
    ¬ IsPropagator (interval leftEnd) repA repB
      (pairFun fun x => stepAffine 0 0 0 (x.2, x.1)) := fun h => by
  have h1 := h.2.1 (Sum.inl 0) ⟨0, rfl⟩ (1 : unitInterval) (show (0 : unitInterval) ≠ 1 from
    fun h => zero_ne_one (congrArg Subtype.val h)) ![] ![]
  change stepAffine 0 0 0 ((1 : unitInterval), (0 : unitInterval)) = 0 at h1
  simp [stepAffine] at h1

/-- With two `A`-ends the step needs the correction by the residual fields. -/
theorem not_isPropagator_twoA_step
    (repA : ∀ p, (interval univ).cohomologyA p →ₗ[ℝ] (interval univ).closedA p)
    (repB : ∀ p, (interval univ).cohomologyB p →ₗ[ℝ] (interval univ).closedB p) :
    ¬ IsPropagator (interval univ) repA repB (kernel univ 0 0 0) := fun h => by
  have h1 := h.2.1 (Sum.inr 0) trivial (0 : unitInterval) (show (1 : unitInterval) ≠ 0 from
    fun h => one_ne_zero (congrArg Subtype.val h)) ![] ![]
  change stepAffine 0 0 0 ((1 : unitInterval), (0 : unitInterval)) = 0 at h1
  simp [stepAffine] at h1

/-- **With two `B`-ends the propagator `H (x - y) + y - 1` cannot be raised by a constant**: it
would not vanish where the second point is an end. -/
theorem not_isPropagator_raised
    (repA : ∀ p, (interval ∅).cohomologyA p →ₗ[ℝ] (interval ∅).closedA p)
    (repB : ∀ p, (interval ∅).cohomologyB p →ₗ[ℝ] (interval ∅).closedB p) :
    ¬ IsPropagator (interval ∅) repA repB (pairFun (stepAffine 0 1 0)) := fun h => by
  have h1 := h.2.2.1 (Sum.inr 0) (notMem_empty _) (0 : unitInterval) (show (0 : unitInterval) ≠ 1
    from fun h => zero_ne_one (congrArg Subtype.val h)) ![] ![]
  change stepAffine 0 1 0 ((0 : unitInterval), (1 : unitInterval)) = 0 at h1
  norm_num [stepAffine] at h1

end BVBFV.GaugeFixingSanity

end
