/-
The cyclic branched cover of a knot by the roots of a function that cuts it out.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Knot.TameOfTube
import Canon.Topology.Knot.BranchedCover
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The root cover of a knot

Let `g` cut out a knot `K` on the 3-sphere.  The points `(x, w)` with `‖x‖ = 1` and `wⁿ = g x`
form a submersive level set in `ℝ⁴ × ℂ`, and `(x, w) ↦ x` is the `n`-fold cyclic covering
branched along `K`: a loop off the knot lifts to a loop exactly when the winding number of the
phase of `g` along it is a multiple of `n`, and this winding number is the abelianisation.

* `Knot.CutOut.rootCover`, `Knot.CutOut.proj`: the space and the projection.
* `Knot.CutOut.isSubmersiveLevelSet_rootCover`: it is cut out transversally.
* `Knot.CutOut.branchChart`: coordinates in which the projection is `(z, t) ↦ (zⁿ, t)`.
* `Knot.CutOut.mem_kerModPow_iff`: divisibility in the abelianisation is that of the winding
  number.
* `Knot.CutOut.isCyclicBranchedCoveringOverKnot_proj`: the covering property.
-/

open Set Metric Filter Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Knot.CutOut

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : CutOut K) (n : ℕ)

/-- The equations of the root cover. -/
def rootEq (q : EuclideanSpace ℝ (Fin 4) × ℂ) : ℝ × ℂ := (‖q.1‖ ^ 2 - 1, q.2 ^ n - C.g q.1)

/-- The root cover: the pairs of a point `x` of the sphere and an `n`-th root of `g x`. -/
def rootCover : Set (EuclideanSpace ℝ (Fin 4) × ℂ) := {q | C.rootEq n q = 0}

/-- Membership in the root cover. -/
theorem mem_rootCover {q : EuclideanSpace ℝ (Fin 4) × ℂ} :
    q ∈ C.rootCover n ↔ q.1 ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧ q.2 ^ n = C.g q.1 := by
  simp only [rootCover, mem_ofPred_eq, rootEq, Prod.mk_eq_zero, sub_eq_zero,
    mem_sphere_zero_iff_norm]
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The projection of the root cover to the sphere. -/
def proj (q : C.rootCover n) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨q.1.1,
    ((C.mem_rootCover n).1 q.2).1⟩

/-- The root of a point of the root cover is an `n`-th root of `g`. -/
theorem snd_pow (q : C.rootCover n) : q.1.2 ^ n = C.g (C.proj n q) :=
  ((C.mem_rootCover n).1 q.2).2

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (C.proj n) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- The source and the target of the equations have dimensions six and three. -/
theorem finrank_rootEq :
    finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℂ) = 3 + finrank ℝ (ℝ × ℂ) := by
  simp [Complex.finrank_real_complex]

variable [NeZero n]

/-- A point of the root cover lies over the knot when its root vanishes. -/
theorem proj_mem_carrier_iff (q : C.rootCover n) : C.proj n q ∈ K.carrier ↔ q.1.2 = 0 := by
  rw [← C.zero_iff, ← C.snd_pow, pow_eq_zero_iff (NeZero.ne n)]

/-- **The root cover is cut out transversally.** -/
theorem isSubmersiveLevelSet_rootCover :
    Manifold.IsSubmersiveLevelSet (C.rootCover n) (C.rootEq n) where
  mem_iff _ := Iff.rfl
  contDiff := ((contDiff_fst.norm_sq ℝ).sub contDiff_const).prodMk
    ((contDiff_snd.pow n).sub (C.contDiff.comp contDiff_fst))
  surjective_fderiv := by
    rintro ⟨x, w⟩ hq
    obtain ⟨hx, hw⟩ := (C.mem_rootCover n).1 hq
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have h1 : HasFDerivAt (C.rootEq n)
        (((2 • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ _ ℂ)).prod
          ((((n : ℂ) * w ^ (n - 1)) • ContinuousLinearMap.snd ℝ _ ℂ) -
            (fderiv ℝ C.g x).comp (ContinuousLinearMap.fst ℝ _ ℂ))) (x, w) := by
      have hA : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => ‖q.1‖ ^ 2 - 1)
          ((2 • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ _ ℂ)) (x, w) :=
        ((hasFDerivAt_fst (p := (x, w))).norm_sq).sub_const 1
      have hB : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => q.2 ^ n)
          (((n : ℂ) * w ^ (n - 1)) • ContinuousLinearMap.snd ℝ _ ℂ) (x, w) :=
        (((hasDerivAt_pow n w).hasFDerivAt.restrictScalars ℝ).comp (x, w)
          (hasFDerivAt_snd (p := (x, w)))).congr_fderiv (by ext v <;> simp [mul_comm])
      exact hA.prodMk (hB.sub (((C.contDiff.differentiable (by simp)) x).hasFDerivAt.comp (x, w)
        (hasFDerivAt_fst (p := (x, w)))))
    rw [h1.fderiv]
    rintro ⟨a, z⟩
    by_cases hw0 : w = 0
    · have hxK : (⟨x, hx⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ K.carrier := by
        rw [← C.zero_iff]
        show C.g x = 0
        rw [← hw, hw0, zero_pow (NeZero.ne n)]
      obtain ⟨v, hv, hvz⟩ := C.exists_fderiv_eq hxK (-(z + fderiv ℝ C.g x ((a / 2) • x)))
      refine ⟨((a / 2) • x + v, 0), Prod.ext ?_ ?_⟩
      · simp [inner_add_right, hv, inner_smul_right, hn]
        ring
      · simp [map_add, map_smul, show fderiv ℝ C.g x v = _ from hvz]
    · have hne : (n : ℂ) * w ^ (n - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) (pow_ne_zero _ hw0)
      refine ⟨((a / 2) • x, (z + fderiv ℝ C.g x ((a / 2) • x)) / ((n : ℂ) * w ^ (n - 1))),
        Prod.ext ?_ ?_⟩
      · simp [hn]
        ring
      · simp [mul_div_cancel₀ _ hne]

/-- The root cover is compact. -/
instance compactSpace_rootCover : CompactSpace (C.rootCover n) := by
  refine isCompact_iff_compactSpace.1 ?_
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).exists_bound_of_continuousOn
    C.contDiff.continuous.continuousOn
  refine ((isCompact_sphere 0 1).prod (isCompact_closedBall (0 : ℂ) (max 1 B))).of_isClosed_subset
    (isClosed_eq (C.isSubmersiveLevelSet_rootCover n).contDiff.continuous continuous_const)
    fun q hq => ?_
  obtain ⟨h1, h2⟩ := (C.mem_rootCover n).1 hq
  refine ⟨h1, mem_closedBall_zero_iff.2 ?_⟩
  rcases le_total ‖q.2‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans (le_self_pow₀ h (NeZero.ne n)) ?_
    rw [← norm_pow, h2]
    exact hB _ h1

/-- The fibres of the projection are finite. -/
theorem finite_fiber (y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : (C.proj n ⁻¹' {y}).Finite :=
    by
  refine Set.Finite.of_finite_image (f := fun q : C.rootCover n => q.1.2) ?_ ?_
  · refine ((Polynomial.nthRoots n (C.g y)).toFinset.finite_toSet).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    simp only [SetLike.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (NeZero.ne n))]
    rw [C.snd_pow, show C.proj n q = y from hq]
  · intro q hq q' hq' h
    exact Subtype.ext (Prod.ext
      (congrArg Subtype.val ((show C.proj n q = y from hq).trans
        (show C.proj n q' = y from hq').symm)) h)

/-- Off the knot the projection is a covering. -/
theorem isCoveringMapOn_proj : IsCoveringMapOn (C.proj n) K.carrierᶜ := by
  intro y hy
  have hgy : C.g y ≠ 0 := fun h => hy ((C.zero_iff y).1 h)
  have hcov := BranchedCover.isEvenlyCovered_pullback_fst (g := fun x : (sphere (0 :
      EuclideanSpace ℝ (Fin 4)) 1) => C.g x)
    (C.contDiff.continuous.comp continuous_subtype_val)
    (isCoveringMapOn_npow n (Nat.cast_ne_zero.2 (NeZero.ne n)) (C.g y) hgy)
  let φ : C.rootCover n ≃ₜ {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × ℂ // C.g x.1
      = x.2 ^ n} :=
    { toFun := fun q => ⟨(C.proj n q, q.1.2), (C.snd_pow n q).symm⟩
      invFun := fun x => ⟨((x.1.1 : EuclideanSpace ℝ (Fin 4)), x.1.2),
        (C.mem_rootCover n).2 ⟨x.1.1.2, x.2.symm⟩⟩
      left_inv := fun q => rfl
      right_inv := fun x => rfl
      continuous_toFun := ((C.continuous_proj n).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  exact (hcov.comp_homeomorph φ).to_isEvenlyCovered_preimage

/-- The scale of the branch charts, an `n`-th root of four. -/
def chartScale : ℝ := (4 : ℝ) ^ ((n : ℝ)⁻¹)

/-- The `n`-th power of the scale is four. -/
theorem chartScale_pow : chartScale n ^ n = 4 :=
    Real.rpow_inv_natCast_pow (by norm_num) (NeZero.ne n)

omit [NeZero n] in
/-- The scale is positive. -/
theorem chartScale_pos : 0 < chartScale n := Real.rpow_pos_of_pos (by norm_num) _

/-- The model map `(z, s) ↦ (zⁿ, s)` preserves the branching cylinder. -/
theorem pow_mem_branchingCylinder {q : ℂ × ℝ} (hq : q ∈ branchingCylinder) :
    (q.1 ^ n, q.2) ∈ branchingCylinder := by
  obtain ⟨h1, h2⟩ := mem_branchingCylinder.1 hq
  exact mem_branchingCylinder.2
    ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (NeZero.ne n), h2⟩

/-- The point of the root cover with the coordinates `(z, s)`. -/
theorem chartInv_mem (t₀ : ℝ) {q : ℂ × ℝ} (hq : q ∈ branchingCylinder) :
    (((C.baseChart t₀).invFun (q.1 ^ n, q.2) : EuclideanSpace ℝ (Fin 4)),
      q.1 / (chartScale n : ℂ)) ∈ C.rootCover n := by
  refine (C.mem_rootCover n).2 ⟨Subtype.coe_prop _, ?_⟩
  have hmem := pow_mem_branchingCylinder n hq
  have h : (4 : ℂ) * C.g ((C.baseChart t₀).invFun (q.1 ^ n, q.2)) = q.1 ^ n := by
    rw [← C.baseChart_fst t₀]
    exact congrArg Prod.fst ((C.baseChart t₀).right_inv' hmem)
  rw [div_pow, ← Complex.ofReal_pow, chartScale_pow]
  push_cast
  linear_combination (-1 / 4 : ℂ) * h

open Classical in
/-- The chart of the root cover over `baseChart t₀`, in which the projection is
`(z, t) ↦ (zⁿ, t)`. -/
def branchChart (t₀ : ℝ) : OpenPartialHomeomorph (C.rootCover n) (ℂ × ℝ) where
  toFun q := ((chartScale n : ℂ) * q.1.2, (C.baseChart t₀ (C.proj n q)).2)
  invFun q := if hq : q ∈ branchingCylinder then ⟨_, C.chartInv_mem n t₀ hq⟩
    else ⟨_, C.chartInv_mem n t₀ zero_mem_branchingCylinder⟩
  source := C.proj n ⁻¹' (C.baseChart t₀).source
  target := branchingCylinder
  map_source' q hq := by
    obtain ⟨h1, h2⟩ := mem_branchingCylinder.1 ((C.baseChart t₀).map_source' hq)
    refine mem_branchingCylinder.2 ⟨?_, h2⟩
    change ‖4 * C.g (C.proj n q)‖ < 1 at h1
    refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).1 ?_
    rw [← norm_pow, mul_pow, C.snd_pow, ← Complex.ofReal_pow, chartScale_pow]
    exact_mod_cast h1
  map_target' q hq := by
    simp only [mem_preimage, dif_pos hq]
    exact (C.baseChart t₀).map_target' (pow_mem_branchingCylinder n hq)
  left_inv' q hq := by
    have h1 := (C.baseChart t₀).map_source' hq
    have h2 : ((chartScale n : ℂ) * q.1.2, (C.baseChart t₀ (C.proj n q)).2) ∈
        branchingCylinder := by
      refine mem_branchingCylinder.2 ⟨?_, (mem_branchingCylinder.1 h1).2⟩
      refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).1 ?_
      rw [← norm_pow, mul_pow, C.snd_pow, ← Complex.ofReal_pow, chartScale_pow]
      exact_mod_cast (mem_branchingCylinder.1 h1).1
    simp only [dif_pos h2]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have h3 : ((chartScale n : ℂ) * q.1.2) ^ n = (C.baseChart t₀ (C.proj n q)).1 := by
        rw [mul_pow, C.snd_pow, ← Complex.ofReal_pow, chartScale_pow, C.baseChart_fst]
        norm_num
      show ((C.baseChart t₀).invFun (((chartScale n : ℂ) * q.1.2) ^ n, _) :
        EuclideanSpace ℝ (Fin 4)) = q.1.1
      rw [h3]
      exact congrArg Subtype.val ((C.baseChart t₀).left_inv' hq)
    · show (chartScale n : ℂ) * q.1.2 / (chartScale n : ℂ) = q.1.2
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (chartScale_pos n).ne')
  right_inv' q hq := by
    simp only [dif_pos hq]
    refine Prod.ext ?_ ?_
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (chartScale_pos n).ne')
    · exact (congrArg Prod.snd
        ((C.baseChart t₀).right_inv' (pow_mem_branchingCylinder n hq)) :)
  open_source := (C.baseChart t₀).open_source.preimage (C.continuous_proj n)
  open_target := isOpen_branchingCylinder
  continuousOn_toFun := ((continuous_const.mul (continuous_snd.comp
    continuous_subtype_val)).continuousOn).prodMk (continuous_snd.comp_continuousOn
      (((C.baseChart t₀).contMDiffOn_toFun.continuousOn).comp (C.continuous_proj n).continuousOn
        fun _ h => h))
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun q : ℂ × ℝ =>
        (((C.baseChart t₀).invFun (q.1 ^ n, q.2) : EuclideanSpace ℝ (Fin 4)),
          q.1 / (chartScale n : ℂ))) branchingCylinder := by
      refine (continuous_subtype_val.comp_continuousOn
        ((C.baseChart t₀).contMDiffOn_invFun.continuousOn.comp
          ((continuous_fst.pow n).prodMk continuous_snd).continuousOn
          fun q hq => pow_mem_branchingCylinder n hq)).prodMk
        (continuous_fst.div_const _).continuousOn
    refine h1.congr fun q hq => ?_
    simp [Function.comp, dif_pos hq]

/-- In a branch chart the projection is `(z, t) ↦ (zⁿ, t)`. -/
theorem baseChart_proj (t₀ : ℝ) (q : C.rootCover n) :
    C.baseChart t₀ (C.proj n q) =
      ((C.branchChart n t₀ q).1 ^ n, (C.branchChart n t₀ q).2) := by
  refine Prod.ext ?_ rfl
  show _ = ((chartScale n : ℂ) * q.1.2) ^ n
  rw [C.baseChart_fst, mul_pow, C.snd_pow, ← Complex.ofReal_pow, chartScale_pow]
  norm_num

/-- Every point over the knot is the origin of a branch chart. -/
theorem exists_branchChart {q : C.rootCover n} (hq : C.proj n q ∈ K.carrier) :
    ∃ t₀, q ∈ (C.branchChart n t₀).source ∧ C.branchChart n t₀ q = (0, 0) := by
  obtain ⟨t₀, ht⟩ := C.exists_eq_core hq
  obtain ⟨h1, h2⟩ := C.core_mem_baseChart_source t₀
  rw [ht] at h1 h2
  refine ⟨t₀, h1, Prod.ext ?_ ?_⟩
  · show (chartScale n : ℂ) * q.1.2 = 0
    rw [(C.proj_mem_carrier_iff n q).1 hq, mul_zero]
  · show (C.baseChart t₀ (C.proj n q)).2 = 0
    rw [h2]

/-- The complement of the axis in a small cylinder is connected. -/
theorem isConnected_cylinder_diff {r : ℝ} (hr : 0 < r) :
    IsConnected (((ball (0 : ℂ) r) \ {0}) ×ˢ Ioo (-r) r) := by
  refine IsConnected.prod ?_ (isConnected_Ioo (by linarith))
  have himg : (ball (0 : ℂ) r) \ {0} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨s, θ⟩, ⟨hs, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Complex.norm_exp, abs_of_pos hs.1, hs.2]
      · simp [hs.1.ne', Complex.exp_ne_zero]
  rw [himg]
  exact ((isConnected_Ioo hr).prod isConnected_univ).image _ (by fun_prop)

/-- Over the knot the root cover has connected punctured neighbourhoods. -/
theorem hasBasis_nhds {x : C.rootCover n} (hx : C.proj n x ∈ K.carrier) :
    (𝓝 x).HasBasis (fun V : Set (C.rootCover n) =>
      IsOpen V ∧ x ∈ V ∧ IsConnected (V ∩ C.proj n ⁻¹' K.carrierᶜ)) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hxV, _⟩, hVN⟩ =>
    mem_of_superset (hV.mem_nhds hxV) hVN⟩⟩
  obtain ⟨t₀, hxs, hx0⟩ := C.exists_branchChart n hx
  set e := C.branchChart n t₀
  have hN' : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 ((0 : ℂ), (0 : ℝ)) := by
    rw [← hx0]
    refine inter_mem (e.open_target.mem_nhds (e.map_source hxs))
      ((e.continuousAt_symm (e.map_source hxs)).preimage_mem_nhds ?_)
    rwa [e.left_inv hxs]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN'
  set W : Set (ℂ × ℝ) := ball 0 r ×ˢ Ioo (-r) r
  have hWsub : W ⊆ e.target ∩ e.symm ⁻¹' N := fun q hq => hball <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hq.1, hq.2⟩
  refine ⟨e.source ∩ e ⁻¹' W, ⟨e.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo),
    ⟨hxs, by rw [mem_preimage, hx0]; exact ⟨mem_ball_self hr, by linarith, hr⟩⟩, ?_⟩,
    fun y hy => ?_⟩
  · have heq : (e.source ∩ e ⁻¹' W) ∩ C.proj n ⁻¹' K.carrierᶜ =
        e.symm '' (((ball (0 : ℂ) r) \ {0}) ×ˢ Ioo (-r) r) := by
      have hiff : ∀ y, C.proj n y ∈ K.carrier ↔ (e y).1 = 0 := fun y => by
        rw [C.proj_mem_carrier_iff]
        show _ ↔ (chartScale n : ℂ) * y.1.2 = 0
        simp [(chartScale_pos n).ne']
      ext y
      constructor
      · rintro ⟨⟨hy, hyW⟩, hyK⟩
        exact ⟨e y, ⟨⟨hyW.1, fun h => hyK ((hiff y).2 h)⟩, hyW.2⟩, e.left_inv hy⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hqt := (hWsub ⟨hq1.1, hq2⟩).1
        refine ⟨⟨e.map_target hqt, ?_⟩, fun h => hq1.2 ?_⟩
        · rw [mem_preimage, e.right_inv hqt]
          exact ⟨hq1.1, hq2⟩
        · have := (hiff _).1 h
          rwa [e.right_inv hqt] at this
    rw [heq]
    exact (isConnected_cylinder_diff hr).image _
      (e.continuousOn_symm.mono fun q hq => (hWsub ⟨hq.1.1, hq.2⟩).1)
  · have := (hWsub hy.2).2
    rwa [mem_preimage, e.left_inv hy.1] at this

/-- The points off the knot are dense. -/
theorem dense_preimage_compl : Dense (C.proj n ⁻¹' K.carrierᶜ) := by
  intro x
  by_cases hx : C.proj n x ∈ K.carrier
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨V, ⟨-, -, hc⟩, hVN⟩ := (C.hasBasis_nhds n hx).mem_iff.1 hN
    obtain ⟨y, hy⟩ := hc.nonempty
    exact ⟨y, hVN hy.1, hy.2⟩
  · exact subset_closure hx

/-- The winding number of the phase on the group of the knot. -/
def windingHom (x : K.complement) :
    FundamentalGroup K.complement x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (C.u x)).toMonoidHom.comp (FundamentalGroup.map C.u x)

omit [NeZero n] in
/-- **Divisibility in the abelianised group of the knot is that of the winding number.** -/
theorem mem_kerModPow_iff (x : K.complement) (a : FundamentalGroup K.complement x) :
    a ∈ Abelianization.kerModPow _ n ↔ (n : ℤ) ∣ (C.windingHom x a).toAdd := by
  obtain ⟨ψ, -, hψk, hψm⟩ := K.exists_monoidHom_meridian x
  obtain ⟨g₁, hg₁⟩ := K.exists_isMeridian_at 0 x
  have hw₁ : C.windingHom x g₁ = Multiplicative.ofAdd 1 := C.winding x g₁ hg₁
  constructor
  · rintro ⟨b, hb⟩
    have h := congrArg (Abelianization.lift (C.windingHom x)) hb
    simp only [powMonoidHom_apply, map_pow, Abelianization.lift_apply_of] at h
    exact ⟨(Abelianization.lift (C.windingHom x) b).toAdd, by rw [← h, toAdd_pow, nsmul_eq_mul]⟩
  · rintro ⟨j, hj⟩
    refine ⟨Abelianization.of (g₁ ^ j), ?_⟩
    rw [powMonoidHom_apply, ← map_pow]
    refine (QuotientGroup.eq.2 ?_)
    -- both have the same class in the abelianisation
    set c := ((g₁ ^ j) ^ n)⁻¹ * a
    have hc : C.windingHom x c = 1 := by
      apply Multiplicative.toAdd.injective
      simp only [c, map_mul, map_inv, map_pow, map_zpow, hw₁, toAdd_mul, toAdd_inv, toAdd_pow,
        toAdd_zpow, toAdd_ofAdd, toAdd_one, hj]
      simp
    rw [← hψk, MonoidHom.mem_ker]
    set m : ℤ := Multiplicative.toAdd (ψ c) 0
    have hψc : ψ c = ψ (g₁ ^ m) := by
      apply Multiplicative.toAdd.injective
      funext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [map_zpow, hψm 0 g₁ hg₁, toAdd_zpow]
      simp [m]
    have h1 : c⁻¹ * g₁ ^ m ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hψc, inv_mul_cancel]
    have h2 := MonoidHom.mem_ker.1 ((hψk ▸ Abelianization.commutator_subset_ker (C.windingHom x) :
      ψ.ker ≤ (C.windingHom x).ker) h1)
    rw [map_mul, map_inv, hc, inv_one, one_mul, map_zpow, hw₁] at h2
    have hm : m = 0 := by
      have := congrArg Multiplicative.toAdd h2
      simpa using this
    rw [hψc, hm, zpow_zero, map_one]

/-- The value of `g` off the knot from its absolute value and a lift of its phase. -/
theorem norm_mul_exp_eq {x : K.complement} {θ : ℝ} (hθ : Circle.exp θ = C.u x) :
    (‖C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ : ℂ) * Complex.exp (θ * Complex.I)
        = C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rw [← Circle.coe_exp, hθ, C.phase]
  refine mul_div_cancel₀ _ ?_
  rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
  intro h
  exact x.2 ((C.zero_iff _).1 h)

/-- A point of the root cover off the knot, as a point of the preimage of the complement. -/
def offKnot (x : K.complement) (w : ℂ) (hw : w ^ n = C.g (x : (sphere (0 :
    EuclideanSpace ℝ (Fin 4)) 1))) :
    ↥(C.proj n ⁻¹' K.carrierᶜ) :=
  ⟨⟨((x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), w), (C.mem_rootCover n).2 ⟨x.1.2, hw⟩⟩, x.2⟩

/-- **Lifting paths.**  Along a path off the knot, a root turns by the `n`-th part of the change
of a lift of the phase. -/
theorem exists_path_lift {x y : K.complement} (γ : Path x y) (Γ : C(unitInterval, ℝ))
    (hΓ : ∀ s, Circle.exp (Γ s) = C.u (γ s)) (w : ℂ) (hw : w ^ n = C.g (x : (sphere (0 :
        EuclideanSpace ℝ (Fin 4)) 1))) :
    ∃ (w' : ℂ) (hw' : w' ^ n = C.g (y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (δ : Path (C.offKnot n x w hw) (C.offKnot n y w' hw')),
      (∀ s, C.proj n (δ s).1 = (γ s : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) ∧
      w' = ((‖C.g (y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ / ‖C.g (x : (sphere (0 :
          EuclideanSpace ℝ (Fin 4)) 1))‖) ^ (n : ℝ)⁻¹ : ℝ) *
        Complex.exp (((Γ 1 - Γ 0) / n : ℝ) * Complex.I) * w := by
  have hx0 : ‖C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h => x.2 ((C.zero_iff _).1 h)
  let r : unitInterval → ℂ := fun s =>
    (((‖C.g (γ s : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ / ‖C.g (x : (sphere (0 :
        EuclideanSpace ℝ (Fin 4)) 1))‖) ^ (n : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (((Γ s - Γ 0) / n : ℝ) * Complex.I) * w
  have hrc : Continuous r := by
    have h1 : Continuous fun s => ‖C.g (γ s : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖
        / ‖C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ :=
      ((C.contDiff.continuous.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp γ.continuous))).norm).div_const _
    exact ((Complex.continuous_ofReal.comp (h1.rpow_const fun s => Or.inr (by positivity))).mul
      ((Complex.continuous_ofReal.comp ((Γ.continuous.sub continuous_const).div_const _)).mul
        continuous_const).cexp).mul continuous_const
  have hr : ∀ s, r s ^ n = C.g (γ s : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    intro s
    simp only [r, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      Real.rpow_inv_natCast_pow (div_nonneg (norm_nonneg _) (norm_nonneg _)) (NeZero.ne n), hw]
    have h0 : Circle.exp (Γ 0) = C.u x := by rw [hΓ, γ.source]
    have hgs := C.norm_mul_exp_eq (hΓ s)
    have hgx := C.norm_mul_exp_eq h0
    generalize ‖C.g (γ s : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ = a at hgs ⊢
    generalize ‖C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ = b at hgx hx0 ⊢
    rw [← hgs, ← hgx]
    have hxC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    push_cast
    rw [show (n : ℂ) * (((Γ s : ℂ) - Γ 0) / n * Complex.I) =
      (Γ s : ℂ) * Complex.I - (Γ 0 : ℂ) * Complex.I by field_simp, Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  refine ⟨r 1, by rw [hr 1, γ.target],
    { toFun := fun s => C.offKnot n (γ s) (r s) (hr s)
      continuous_toFun := (Continuous.subtype_mk ((continuous_subtype_val.comp
        (continuous_subtype_val.comp γ.continuous)).prodMk hrc) _).subtype_mk _
      source' := ?_
      target' := ?_ }, fun s => rfl, ?_⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext (by simp [offKnot]) ?_))
    simp [offKnot, r, div_self hx0]
  · exact Subtype.ext (Subtype.ext (Prod.ext (by simp [offKnot]) rfl))
  · simp [r]

/-- The winding number under a loop of the root cover off the knot is a multiple of `n`. -/
theorem exists_winding_eq {q : ↥(C.proj n ⁻¹' K.carrierᶜ)} (δ : Path q q) {x : K.complement}
    (γ : Path x x) (hγ : ∀ s, (γ s : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        = C.proj n (δ s).1) :
    ∃ j : ℤ, Circle.fundamentalGroupEquiv (C.u x)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map C.u.continuous))) =
        Multiplicative.ofAdd ((n : ℤ) * j) := by
  have hne : ∀ s, (δ s).1.1.2 ≠ 0 := fun s h =>
    (δ s).2 ((C.proj_mem_carrier_iff n _).2 h)
  let v : C(unitInterval, Circle) := ⟨fun s => ⟨(δ s).1.1.2 / ‖(δ s).1.1.2‖,
    mem_sphere_zero_iff_norm.2 (by simp [hne s])⟩, by
    have hc : Continuous fun s => (δ s).1.1.2 := continuous_snd.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp δ.continuous))
    exact (hc.div (Complex.continuous_ofReal.comp hc.norm)
      fun s => by simpa using hne s).subtype_mk _⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (v 0)
  obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts v θ₀ hθ₀.symm
  have hθ' : ∀ s, Circle.exp (θ s) = v s := congrFun hθ
  have hv : v 1 = v 0 := Subtype.ext (congrArg
    (fun p : ↥(C.proj n ⁻¹' K.carrierᶜ) => p.1.1.2 / (‖p.1.1.2‖ : ℂ))
    (δ.target.trans δ.source.symm))
  obtain ⟨j, hj⟩ : ∃ j : ℤ, θ 1 = θ 0 + j * (2 * π) :=
    Circle.exp_eq_exp.1 (by rw [hθ', hθ', hv])
  let Γ : C(unitInterval, ℝ) := ⟨fun s => n * θ s, continuous_const.mul θ.continuous⟩
  have hΓ : ∀ s, Circle.exp (Γ s) = C.u (γ s) := fun s => by
    refine Circle.ext (Eq.trans ?_ (C.phase _).symm)
    rw [hγ, ← C.snd_pow, norm_pow, Complex.ofReal_pow, ← div_pow, Circle.coe_exp,
      show ((Γ s : ℝ) : ℂ) * Complex.I = (n : ℂ) * (θ s * Complex.I) by simp [Γ]; ring,
      Complex.exp_nat_mul, ← Circle.coe_exp, hθ']
    rfl
  exact ⟨j, (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map C.u.continuous) Γ hΓ _).2
    (by simp [Γ, hj]; ring)⟩

/-- Loops lift to loops exactly when the winding number is a multiple of `n`. -/
theorem range_map_proj (q : ↥(C.proj n ⁻¹' K.carrierᶜ)) :
    (FundamentalGroup.map
      ⟨K.carrierᶜ.restrictPreimage (C.proj n), (C.continuous_proj n).restrictPreimage⟩ q).range =
      Abelianization.kerModPow _ n := by
  ext a
  refine Iff.trans ?_ (C.mem_kerModPow_iff n (K.carrierᶜ.restrictPreimage (C.proj n) q) a).symm
  constructor
  · rintro ⟨b, rfl⟩
    induction b using Quotient.inductionOn with
    | _ δ =>
      obtain ⟨j, hj⟩ := C.exists_winding_eq n δ
        (δ.map (C.continuous_proj n).restrictPreimage) fun s => rfl
      exact ⟨j, congrArg Multiplicative.toAdd hj⟩
  · rintro ⟨j, hj⟩
    induction a using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (C.u (K.carrierᶜ.restrictPreimage (C.proj n) q))
      obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
        ((γ.map C.u.continuous).toContinuousMap) θ₀ (by simpa using hθ₀.symm)
      have hΓ' : ∀ s, Circle.exp (Γ s) = C.u (γ s) := congrFun hΓ
      have hchange : Γ 1 = Γ 0 + ((n : ℤ) * j : ℤ) * (2 * π) := by
        refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map C.u.continuous) Γ hΓ' _).1 ?_
        apply Multiplicative.toAdd.injective
        rw [toAdd_ofAdd, ← hj]
        rfl
      obtain ⟨w', hw', δ, hδ, hw'eq⟩ := C.exists_path_lift n γ Γ hΓ' q.1.1.2 (C.snd_pow n q.1)
      have hend : w' = q.1.1.2 := by
        rw [hw'eq, hchange]
        show ((((‖C.g (C.proj n q.1)‖ / ‖C.g (C.proj n q.1)‖) ^ (n : ℝ)⁻¹ : ℝ)) : ℂ) * _ * _ = _
        have hx0 : ‖C.g (C.proj n q.1)‖ ≠ 0 :=
          norm_ne_zero_iff.2 fun h => q.2 ((C.zero_iff _).1 h)
        rw [div_self hx0, Real.one_rpow, Complex.ofReal_one, one_mul]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
        have : (((Γ 0 + ((n : ℤ) * j : ℤ) * (2 * π) - Γ 0) / n : ℝ) : ℂ) * Complex.I =
            (j : ℂ) * (2 * π * Complex.I) := by
          push_cast
          field_simp
          ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      subst hend
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
      exact congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
        (Path.ext (funext fun s => Subtype.ext (hδ s)))

/-- The root cover is connected off the knot. -/
theorem isConnected_preimage_compl : IsConnected (C.proj n ⁻¹' K.carrierᶜ) := by
  have hpc : PathConnectedSpace K.complement := K.pathConnectedSpace_complement_sphere
  obtain ⟨x₀⟩ := (inferInstance : Nonempty K.complement)
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (C.g (x₀ : (sphere (0 :
      EuclideanSpace ℝ (Fin 4)) 1)))
    (Nat.pos_of_ne_zero (NeZero.ne n))
  refine isConnected_iff_connectedSpace.2 ?_
  suffices h : ∀ q : ↥(C.proj n ⁻¹' K.carrierᶜ), Joined (C.offKnot n x₀ w₀ hw₀) q by
    have : PathConnectedSpace ↥(C.proj n ⁻¹' K.carrierᶜ) :=
      ⟨⟨C.offKnot n x₀ w₀ hw₀⟩, fun a b => (h a).symm.trans (h b)⟩
    infer_instance
  intro q
  set x : K.complement := ⟨C.proj n q.1, q.2⟩ with hx
  -- some point over `x` is joined to the base point
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (C.u x₀)
  let γ := hpc.somePath x₀ x
  obtain ⟨Γ, hΓ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ((γ.map C.u.continuous).toContinuousMap) θ₀ (by simpa using hθ₀.symm)
  obtain ⟨w₁, hw₁, δ, -, -⟩ := C.exists_path_lift n γ Γ (congrFun hΓ) w₀ hw₀
  -- a power of a meridian joins it to `q`
  have hne : w₁ ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne n)] at hw₁
    exact x.2 ((C.zero_iff _).1 hw₁.symm)
  have hq : q.1.1.2 ^ n = C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := C.snd_pow n q.1
  have hdiv : (q.1.1.2 / w₁) ^ n = 1 := by
    rw [div_pow, hq, hw₁, div_self]
    exact fun h => x.2 ((C.zero_iff _).1 h)
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one hdiv
  obtain ⟨g₁, hg₁⟩ := K.exists_isMeridian_at 0 x
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath (g₁ ^ (i : ℤ)))
  obtain ⟨φ₀, hφ₀⟩ := Circle.exp_surjective (C.u x)
  obtain ⟨Φ, hΦ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ((ℓ.map C.u.continuous).toContinuousMap) φ₀ (by simpa using hφ₀.symm)
  have hΦ' : ∀ s, Circle.exp (Φ s) = C.u (ℓ s) := congrFun hΦ
  have hchange : Φ 1 = Φ 0 + (i : ℤ) * (2 * π) := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (ℓ.map C.u.continuous) Φ hΦ' _).1 ?_
    show C.windingHom x (FundamentalGroup.fromPath ⟦ℓ⟧) = _
    rw [hℓ]
    show C.windingHom x (g₁ ^ (i : ℤ)) = _
    rw [map_zpow, show C.windingHom x g₁ = Multiplicative.ofAdd 1 from C.winding x g₁ hg₁]
    apply Multiplicative.toAdd.injective
    simp
  obtain ⟨w₂, hw₂, δ', -, hw₂eq⟩ := C.exists_path_lift n ℓ Φ hΦ' w₁ hw₁
  have hend : w₂ = q.1.1.2 := by
    have hx0 : ‖C.g (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))‖ ≠ 0 :=
      norm_ne_zero_iff.2 fun h => x.2 ((C.zero_iff _).1 h)
    have hexp : Complex.exp ((((Φ 1 - Φ 0) / n : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * π * Complex.I / n) ^ i := by
      rw [hchange, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hw₂eq, hexp, hi, div_self hx0, Real.one_rpow, Complex.ofReal_one, one_mul,
      div_mul_cancel₀ _ hne]
  subst hend
  exact ⟨δ.trans δ'⟩

/-- Every point of the sphere has a root over it. -/
theorem surjective_proj : Function.Surjective (C.proj n) := fun x => by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (C.g x) (NeZero.pos n)
  exact ⟨⟨(x, w), (C.mem_rootCover n).2 ⟨x.2, hw⟩⟩, rfl⟩

include C in
/-- A knot that a function cuts out is tame. -/
theorem isTame_carrier : IsTame K.carrier := by
  refine IsTame.of_isEmbedding (ν := fun p => C.T.solidTorusMap 0 (p.2, p.1))
    ((C.T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp
      (Homeomorph.prodComm _ _).isEmbedding) ?_
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact (C.apply_mem_carrier_iff _ _).2 hw
  · intro hx
    obtain ⟨t, rfl⟩ := C.exists_eq_core hx
    exact ⟨(Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩), rfl,
      C.T.solidTorusMap_exp 0 _ t⟩

/-- **The root cover is the cyclic branched covering over the knot.** -/
theorem isCyclicBranchedCoveringOverKnot_proj :
    IsCyclicBranchedCoveringOverKnot K.carrier n (C.proj n) where
  toIsBranchedCoveringOverLink := by
    let _ := (C.isSubmersiveLevelSet_rootCover n).chartedSpace finrank_rootEq
    have : LocallyConnectedSpace (C.rootCover n) :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    exact BranchedCover.isBranchedCoveringOverLink_of_finite ⟨1, K, rfl⟩
      (C.continuous_proj n) (C.surjective_proj n) (C.finite_fiber n) (C.isCoveringMapOn_proj n)
      fun _ hx => C.hasBasis_nhds n hx
  isTame := C.isTame_carrier
  isConnected_preimage_compl := C.isConnected_preimage_compl n
  range_map := C.range_map_proj n

end Knot.CutOut
