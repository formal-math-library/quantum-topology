/-
A half-ball chart on the top of a cylinder and the collar of the top squeezed at its centre.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The top of a cylinder around a disc

For a disc `i` of a surface `X` the top collar of `X × [0, 1]` gives a chart `topChart i` of the
half space at the centre of the disc on the top.  The collar of the top minus that centre is
squeezed in proportion to the distance from the centre, so that in the chart it stays where the
gauge is the horizontal distance and goes to such a collar under reversal of the radius.

## Main definitions

* `Canon.BoundaryJoin.topChart`, `Canon.BoundaryJoin.discWeight`,
  `Canon.BoundaryJoin.squeezedCollar`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

variable {X : ClosedOrientedManifold 2} {o : ManifoldOrientation (𝓡 2) X.carrier}
  {i : Plane → X.carrier}

/-- The cylinder on a surface. -/
abbrev Cyl (X : ClosedOrientedManifold 2) : Type := X.carrier × Icc (0 : ℝ) 1

/-- The chart of the half space on the top of the cylinder over a disc. -/
def topChart (i : Plane → X.carrier) : Half → Cyl X :=
  cylinderCollarTop X.carrier ∘ Prod.map i id

theorem isOpenEmbedding_topChart (hi : IsOrientedDisc o i) : IsOpenEmbedding (topChart i) :=
  isOpenEmbedding_cylinderCollarTop.comp (hi.isOpenEmbedding.prodMap IsOpenEmbedding.id)

theorem isLocalDiffeomorph_topChart (hi : IsOrientedDisc o i) :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (topChart i) :=
  isLocalDiffeomorph_cylinderCollarTop.comp (hi.isLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)

/-- The chart is above the middle of the cylinder. -/
theorem half_lt_topChart (i : Plane → X.carrier) (p : Half) :
    1 / 2 < ((topChart i p).2 : ℝ) :=
  (range_cylinderCollarTop (M := X.carrier)).subset (mem_range_self (Prod.map i id p))

theorem cylinderCollarBot_ne_topChart (i : Plane → X.carrier) (p : X.Collar) (q : Half) :
    cylinderCollarBot X.carrier p ≠ topChart i q := fun e =>
  disjoint_left.1 disjoint_range_cylinderCollar (mem_range_self p) ⟨Prod.map i id q, e.symm⟩

/-- The chart carries the orientation of the half space to the reversed one of the cylinder. -/
theorem preservesOrientationAt_topChart (hi : IsOrientedDisc o i) (p : Half) :
    PreservesOrientationAt halfOrientation (-(o.prod (ManifoldOrientation.Icc 0 1)))
      (topChart i) p := by
  have h₁ : PreservesOrientationAt halfOrientation (o.prod (ManifoldOrientation.halfSpace 1))
      (Prod.map i id) p :=
    (hi.preservesOrientationAt p.1).prodMap (preservesOrientationAt_id p.2)
      ((hi.isLocalDiffeomorph p.1).mdifferentiableAt (by simp)) mdifferentiableAt_id
  have hd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) intervalCollar :=
    contMDiff_intervalCollar.mdifferentiable (by simp)
  have hf : IsOrientationPreserving (ManifoldOrientation.halfSpace 1) (-ManifoldOrientation.Icc 0 1)
      (intervalFlip ∘ intervalCollar) :=
    isOrientationReversing_intervalFlip.comp isOrientationPreserving_intervalCollar
      (intervalFlip.mdifferentiable (by simp)) hd
  have h₂ : PreservesOrientationAt (o.prod (ManifoldOrientation.halfSpace 1))
      (-(o.prod (ManifoldOrientation.Icc 0 1))) (cylinderCollarTop X.carrier)
      (Prod.map i id p) := by
    rw [ManifoldOrientation.neg_prod_right]
    exact ((isOrientationPreserving_id o).prodMap hf mdifferentiable_id
      ((intervalFlip.mdifferentiable (by simp)).comp hd)) _
  exact h₂.comp h₁ (isLocalDiffeomorph_cylinderCollarTop.mdifferentiable (by simp) _)
    (((hi.isLocalDiffeomorph p.1).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)

theorem isCompact_gauge_le (c : ℝ) : IsCompact {p : Half | gauge (toSpace p) ≤ c} := by
  have hc : IsCompact {v : Plane × ℝ | gauge v ≤ c ∧ 0 ≤ v.2} := by
    refine (isCompact_closedBall (0 : Plane × ℝ) (4 * c)).of_isClosed_subset
      ((isClosed_le continuous_gauge continuous_const).inter
        (isClosed_le continuous_const continuous_snd)) fun v hv => ?_
    have h := sqrt_sqLen_le v
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    constructor
    · linarith [hv.1, (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg v.2)) :
        ‖v.1‖ ≤ √(sqLen v))]
    · rw [Real.norm_eq_abs]
      linarith [hv.1, (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖v.1‖)) :
        |v.2| ≤ √(sqLen v))]
  have e : {p : Half | gauge (toSpace p) ≤ c} =
      (fun v : Plane × ℝ => (v.1, halfLineMk v.2)) '' {v | gauge v ≤ c ∧ 0 ≤ v.2} := by
    ext p
    constructor
    · exact fun hp => ⟨toSpace p, ⟨hp, halfLineCoord_nonneg _⟩,
        Prod.ext rfl (halfLineMk_coord _)⟩
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      show gauge (v.1, halfLineCoord (halfLineMk v.2)) ≤ c
      rwa [halfLineCoord_mk, max_eq_left hv']
  rw [e]
  exact hc.image (continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd))

theorem isClosed_topChart_image (hi : IsOrientedDisc o i) (c : ℝ) :
    IsClosed (topChart i '' {p | gauge (toSpace p) ≤ c}) :=
  ((isCompact_gauge_le c).image (isOpenEmbedding_topChart hi).continuous).isClosed

/-! ### The weight -/

/-- The weight: the distance from the centre up to `1`, the constant `1` from `2` on. -/
def weight (r : ℝ) : ℝ :=
  r + Real.smoothTransition (r - 1) * (1 - r)

theorem weight_of_le {r : ℝ} (h : r ≤ 1) : weight r = r := by
  rw [weight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem weight_of_two_le {r : ℝ} (h : 2 ≤ r) : weight r = 1 := by
  rw [weight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem weight_pos {r : ℝ} (h : 0 < r) : 0 < weight r := by
  rcases le_or_gt r 1 with h' | h'
  · rwa [weight_of_le h']
  · have := Real.smoothTransition.le_one (r - 1)
    rw [weight]
    nlinarith

theorem weight_le (r : ℝ) : weight r ≤ r := by
  rcases le_or_gt r 1 with h' | h'
  · rw [weight_of_le h']
  · have := Real.smoothTransition.nonneg (r - 1)
    rw [weight]
    nlinarith

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))

open Classical in
/-- The weight of the distance from the centre of a disc, `1` outside the disc. -/
def discWeight (i : Plane → X.carrier) (a : X.carrier) : ℝ :=
  if a ∈ range i then weight ‖invFun i a‖ else 1

theorem discWeight_apply (hi : IsOrientedDisc o i) (v : Plane) :
    discWeight i (i v) = weight ‖v‖ := by
  rw [discWeight, if_pos (mem_range_self v),
    leftInverse_invFun hi.isOpenEmbedding.injective v]

theorem discWeight_of_notMem (hi : IsOrientedDisc o i) {a : X.carrier}
    (ha : a ∉ i '' closedBall 0 2) : discWeight i a = 1 := by
  by_cases h : a ∈ range i
  · obtain ⟨v, rfl⟩ := h
    rw [discWeight_apply hi, weight_of_two_le]
    exact (not_le.1 fun hv => ha ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩).le
  · rw [discWeight, if_neg h]

theorem discWeight_pos (hi : IsOrientedDisc o i) {a : X.carrier} (ha : a ≠ i 0) :
    0 < discWeight i a := by
  by_cases h : a ∈ range i
  · obtain ⟨v, rfl⟩ := h
    rw [discWeight_apply hi]
    exact weight_pos (norm_pos_iff.2 fun h => ha (h ▸ rfl))
  · rw [discWeight, if_neg h]
    exact one_pos

theorem contMDiffOn_discWeight (hi : IsOrientedDisc o i) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (discWeight i) {i 0}ᶜ := by
  intro a ha
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases h : a ∈ range i
  · obtain ⟨v, rfl⟩ := h
    have hv : v ≠ 0 := fun h => ha (h ▸ rfl)
    refine ((hi.isLocalDiffeomorph v).contMDiffAt_comp_iff_o (h := discWeight i)).1 ?_
    have e : discWeight i ∘ i = fun w => weight ‖w‖ := funext (discWeight_apply hi)
    rw [e]
    exact ((contDiff_weight.contDiffAt).comp v (contDiffAt_norm ℝ hv)).contMDiffAt
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((isCompact_closedBall (0 : Plane) 2).image
      hi.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨v, _, e⟩ => h ⟨v, e⟩] with b hb using discWeight_of_notMem hi hb

/-! ### The squeezed collar -/

/-- Multiplication of the height by the weight of the foot, away from the centre. -/
def squeeze (hi : IsOrientedDisc o i) :
    PartialDiffeomorph (collarModel 2) (collarModel 2) X.Collar X.Collar ∞ where
  toFun p := (p.1, halfLineMk (discWeight i p.1 * halfLineCoord p.2))
  invFun p := (p.1, halfLineMk (halfLineCoord p.2 / discWeight i p.1))
  source := {p | p.1 ≠ i 0}
  target := {p | p.1 ≠ i 0}
  map_source' _ h := h
  map_target' _ h := h
  left_inv' p hp := by
    have h := discWeight_pos hi hp
    refine Prod.ext rfl (halfLineCoord_injective ?_)
    simp only [halfLineCoord_mk, max_eq_left (mul_nonneg h.le (halfLineCoord_nonneg p.2)),
      mul_div_cancel_left₀ _ h.ne', max_eq_left (halfLineCoord_nonneg p.2)]
  right_inv' p hp := by
    have h := discWeight_pos hi hp
    refine Prod.ext rfl (halfLineCoord_injective ?_)
    simp only [halfLineCoord_mk, max_eq_left (div_nonneg (halfLineCoord_nonneg p.2) h.le),
      mul_div_cancel₀ _ h.ne', max_eq_left (halfLineCoord_nonneg p.2)]
  open_source := isOpen_compl_singleton.preimage continuous_fst
  open_target := isOpen_compl_singleton.preimage continuous_fst
  contMDiffOn_toFun :=
    contMDiffOn_fst.prodMk (contMDiffOn_halfLineMk.comp
      (((contMDiffOn_discWeight hi).comp contMDiffOn_fst fun _ h => h).mul
        (contMDiff_halfLineCoord.comp contMDiff_snd).contMDiffOn)
      fun p hp => mul_nonneg (discWeight_pos hi hp).le (halfLineCoord_nonneg _))
  contMDiffOn_invFun :=
    contMDiffOn_fst.prodMk (contMDiffOn_halfLineMk.comp
      ((contMDiff_halfLineCoord.comp contMDiff_snd).contMDiffOn.div₀
        ((contMDiffOn_discWeight hi).comp contMDiffOn_fst fun _ h => h)
        fun p hp => (discWeight_pos hi hp).ne')
      fun p hp => div_nonneg (halfLineCoord_nonneg _) (discWeight_pos hi hp).le)

theorem squeeze_apply (hi : IsOrientedDisc o i) (p : X.Collar) :
    squeeze hi p = (p.1, halfLineMk (discWeight i p.1 * halfLineCoord p.2)) :=
  rfl

theorem squeeze_eventuallyEq_id (hi : IsOrientedDisc o i) {p : X.Collar}
    (hp : p.1 ∉ i '' closedBall 0 2) :
    (fun q : X.Collar => squeeze hi q) =ᶠ[𝓝 p] id := by
  filter_upwards [(((isCompact_closedBall (0 : Plane) 2).image
    hi.isOpenEmbedding.continuous).isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hp]
    with q hq
  rw [squeeze_apply, discWeight_of_notMem hi hq, one_mul, halfLineMk_coord]
  rfl

theorem preservesOrientationAt_squeeze (hi : IsOrientedDisc o i) {p : X.Collar}
    (hp : p.1 ≠ i 0) :
    PreservesOrientationAt X.collarOrientation X.collarOrientation
      (fun q : X.Collar => squeeze hi q) p := by
  have key : ∀ q : X.Collar, q.1 ∉ i '' closedBall 0 2 → PreservesOrientationAt
      X.collarOrientation X.collarOrientation (fun q : X.Collar => squeeze hi q) q :=
    fun q hq => (preservesOrientationAt_id q).congr (squeeze_eventuallyEq_id hi hq)
  by_cases h : p.1 ∈ range i
  swap
  · exact key p fun ⟨v, _, e⟩ => h ⟨v, e⟩
  obtain ⟨v, hv⟩ := h
  have hv0 : v ≠ 0 := fun h => hp (by rw [← hv, h])
  set S : Set X.Collar := (i '' {0}ᶜ) ×ˢ (univ : Set (EuclideanHalfSpace 1))
  have hsrc : ∀ q ∈ S, q ∈ (squeeze hi).source := by
    rintro q ⟨⟨w, hw, e⟩, -⟩ (he : q.1 = i 0)
    exact hw (hi.isOpenEmbedding.injective (e.trans he))
  have hS : IsPreconnected S := by
    refine ((isPathConnected_compl_singleton_of_one_lt_rank ?_ (0 : Plane)).isConnected
      |>.isPreconnected.image _ hi.isOpenEmbedding.continuous.continuousOn).prod ?_
    · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    · have e : (univ : Set (EuclideanHalfSpace 1)) = halfLineMk '' univ :=
        (eq_univ_of_forall fun x => ⟨_, mem_univ _, halfLineMk_coord x⟩ :
          halfLineMk '' univ = univ).symm
      rw [e]
      exact isPreconnected_univ.image _ continuous_halfLineMk.continuousOn
  set w : Plane := EuclideanSpace.single 0 3
  have hw : ‖w‖ = 3 := by simp [w]
  refine PreservesOrientationAt.of_isPreconnected hS
    (fun q hq => ((squeeze hi).contMDiffOn_toFun.contMDiffAt
      ((squeeze hi).open_source.mem_nhds (hsrc q hq))).of_le (by simp))
    (fun q hq => bijective_differential (I := collarModel 2) (J := collarModel 2)
      (⟨squeeze hi, hsrc q hq, fun _ _ => rfl⟩ :
        IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
          (fun q : X.Collar => squeeze hi q) q) (by simp))
    (x := ((i w, p.2) : X.Collar))
    ⟨⟨w, fun h => by rw [mem_singleton_iff] at h; rw [h, norm_zero] at hw; norm_num at hw,
      rfl⟩, mem_univ _⟩
    (key _ ?_) ⟨⟨v, hv0, hv⟩, mem_univ _⟩
  rintro ⟨u, hu, e⟩
  rw [mem_closedBall_zero_iff, hi.isOpenEmbedding.injective e, hw] at hu
  norm_num at hu

/-- The collar of the top squeezed at the centre of the disc. -/
def squeezedCollar (i : Plane → X.carrier) (p : X.Collar) : Cyl X :=
  cylinderCollarTop X.carrier
    (p.1, halfLineMk (discWeight i p.1 * halfLineCoord (shrinkCoord (1 / 4) p.2)))

theorem squeezedCollar_eq_comp (hi : IsOrientedDisc o i) :
    squeezedCollar i = cylinderCollarTop X.carrier ∘ (fun q : X.Collar => squeeze hi q) ∘
      Prod.map id (shrinkCoord (1 / 4)) :=
  rfl

theorem squeezedCollar_zero (i : Plane → X.carrier) (a : X.carrier) :
    squeezedCollar i (a, 0) = cylinderCollarTop X.carrier (a, 0) := by
  rw [squeezedCollar, shrinkCoord_zero (by norm_num), halfLineCoord_zero, mul_zero,
    halfLineMk_of_nonpos le_rfl]

theorem squeezedCollar_apply_disc (hi : IsOrientedDisc o i) (v : Plane)
    (z : EuclideanHalfSpace 1) :
    squeezedCollar i (i v, z) =
      topChart i (v, halfLineMk (weight ‖v‖ * halfLineCoord (shrinkCoord (1 / 4) z))) := by
  rw [squeezedCollar, discWeight_apply hi]
  rfl

theorem injOn_squeezedCollar (hi : IsOrientedDisc o i) :
    InjOn (squeezedCollar i) {p | p.1 ≠ i 0} := fun p hp q hq e => by
  rw [squeezedCollar_eq_comp hi] at e
  have h := (squeeze hi).injOn (x₁ := Prod.map id (shrinkCoord (1 / 4)) p)
    (x₂ := Prod.map id (shrinkCoord (1 / 4)) q) hp hq (cylinderCollarTop_injective e)
  exact (injective_id.prodMap (shrinkCoord_injective (by norm_num))) h

theorem isLocalDiffeomorphAt_squeezedCollar (hi : IsOrientedDisc o i) {p : X.Collar}
    (hp : p.1 ≠ i 0) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (squeezedCollar i) p := by
  rw [squeezedCollar_eq_comp hi]
  exact ((((Diffeomorph.refl (𝓡 2) X.carrier ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorph_shrinkCoord (by norm_num : (0 : ℝ) < 1 / 4) p.2)).comp _ _
    (⟨squeeze hi, hp, fun _ _ => rfl⟩ : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
      (fun q : X.Collar => squeeze hi q) (Prod.map id (shrinkCoord (1 / 4)) p))).comp _ _
    (isLocalDiffeomorph_cylinderCollarTop _)

theorem preservesOrientationAt_squeezedCollar (hi : IsOrientedDisc o i) {p : X.Collar}
    (hp : p.1 ≠ i 0) :
    PreservesOrientationAt X.collarOrientation (-X.cylinderOrientation) (squeezedCollar i) p := by
  have hδ : (0 : ℝ) < 1 / 4 := by norm_num
  have hs : MDifferentiableAt (collarModel 2) (collarModel 2)
      (fun q : X.Collar => squeeze hi q) (Prod.map id (shrinkCoord (1 / 4)) p) :=
    (squeeze hi).mdifferentiableAt (by simp) hp
  have hm : MDifferentiableAt (collarModel 2) (collarModel 2)
      (Prod.map id (shrinkCoord (1 / 4)) : X.Collar → X.Collar) p :=
    mdifferentiableAt_id.prodMap
      ((isLocalDiffeomorph_shrinkCoord hδ p.2).mdifferentiableAt (by simp))
  have h₁ := (preservesOrientationAt_squeeze hi (p := Prod.map id (shrinkCoord (1 / 4)) p) hp).comp
    ((isOrientationPreserving_id X.orientation).prodMap (isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)) p) hs hm
  rw [squeezedCollar_eq_comp hi]
  exact PreservesOrientationAt.comp (Bordism.isOrientationReversing_cylinderCollarTop X _) h₁
    (isLocalDiffeomorph_cylinderCollarTop.mdifferentiable (by simp) _) (hs.comp p hm)

/-- The squeezed collar stays where the gauge is the horizontal distance. -/
theorem gauge_squeezed (v : Plane) (z : EuclideanHalfSpace 1) :
    gauge (toSpace (v, halfLineMk (weight ‖v‖ * halfLineCoord (shrinkCoord (1 / 4) z)))) = ‖v‖ := by
  have hw : 0 ≤ weight ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [weight_of_le zero_le_one]
    · exact (weight_pos (norm_pos_iff.2 hv)).le
  refine gauge_of_flat ?_
  show |halfLineCoord (halfLineMk _)| ≤ ‖v‖ / 2
  have h₀ := halfLineCoord_nonneg (shrinkCoord (1 / 4) z)
  rw [halfLineCoord_mk, max_eq_left (mul_nonneg hw h₀), abs_of_nonneg (mul_nonneg hw h₀)]
  calc weight ‖v‖ * halfLineCoord (shrinkCoord (1 / 4) z) ≤ ‖v‖ * (1 / 4) :=
        mul_le_mul (weight_le _) (halfLineCoord_shrinkCoord_lt (by norm_num) z).le h₀
          (norm_nonneg v)
    _ ≤ ‖v‖ / 2 := by linarith [norm_nonneg v]

/-- Reversal of the radius keeps the squeezed collars. -/
theorem flipHalf_squeezed {v : Plane} (hv : v ≠ 0) (hv' : ‖v‖ < 1) (z : EuclideanHalfSpace 1) :
    flipHalf (v, halfLineMk (weight ‖v‖ * halfLineCoord (shrinkCoord (1 / 4) z))) =
      (((1 - ‖v‖) / ‖v‖) • v, halfLineMk (weight ‖((1 - ‖v‖) / ‖v‖) • v‖ *
        halfLineCoord (shrinkCoord (1 / 4) z))) := by
  have hr := norm_pos_iff.2 hv
  have h₀ := halfLineCoord_nonneg (shrinkCoord (1 / 4) z)
  have hn : ‖((1 - ‖v‖) / ‖v‖) • v‖ = 1 - ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hr.le), div_mul_cancel₀ _ hr.ne']
  rw [flipHalf, flip, gauge_squeezed, hn, weight_of_le hv'.le,
    weight_of_le (by linarith : 1 - ‖v‖ ≤ 1)]
  refine Prod.ext rfl (congrArg halfLineMk ?_)
  show (1 - ‖v‖) / ‖v‖ * halfLineCoord (halfLineMk (‖v‖ * _)) = _
  rw [halfLineCoord_mk, max_eq_left (mul_nonneg hr.le h₀), ← mul_assoc, div_mul_cancel₀ _ hr.ne']

end Canon.BoundaryJoin

end
