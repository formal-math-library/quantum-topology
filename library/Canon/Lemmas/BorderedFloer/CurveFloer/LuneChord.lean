/-
Chords of an immersed bigon: the pieces of the preimage of the axis.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneTurning
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.SeparatedMap

/-!
# Chords of an immersed bigon

For an immersion of the model bigon that takes the lower side into the axis and whose upper side
crosses the axis transversally, the rest of the preimage of the axis consists of chords with both
ends on the upper side. A chord is parametrised by the place on the axis of its image.

## Main definitions

* `BorderedFloer.CurveFloer.IsAxisLens`: the immersions considered.
* `BorderedFloer.CurveFloer.axisField`: the vector sent to the unit vector of the axis.
* `BorderedFloer.CurveFloer.IsChord`: chords.

## Main results

* `BorderedFloer.CurveFloer.IsAxisLens.exists_chord`: each interior crossing ends a chord.
* `BorderedFloer.CurveFloer.IsChord.eq_of_meet`: two chords that meet are the same.
* `BorderedFloer.CurveFloer.IsAxisLens.finite_crossTimes`: the crossings are finite in number.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The Jacobian determinant of a map of the plane. -/
def planeJacobian (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  cross (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))

/-- The vector at a point that the derivative sends to the unit vector of the axis. -/
def axisField (f : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((fderiv ℝ f z (0, 1)).2 / planeJacobian f z, -(fderiv ℝ f z (1, 0)).2 / planeJacobian f z)

/-- An immersion of the model bigon with its lower side on the axis and its upper side transverse
to the axis. -/
structure IsAxisLens (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth. -/
  smooth : ContDiff ℝ ∞ f
  /-- The map is an immersion that preserves the orientation. -/
  jacobian_pos : ∀ z ∈ lens, 0 < planeJacobian f z
  /-- The lower side lies on the axis. -/
  lower : ∀ u ∈ Icc (-1 : ℝ) 1, (f (u, -lensHeight u)).2 = 0
  /-- The upper side crosses the axis transversally. -/
  transverse : ∀ u ∈ Icc (-1 : ℝ) 1, (f (upperPoint u)).2 = 0 →
    (fderiv ℝ f (upperPoint u) (sideDirection u)).2 ≠ 0

/-- The parameters at which the upper side meets the axis. -/
def crossTimes (f : ℝ × ℝ → ℝ × ℝ) : Set ℝ :=
  {u | u ∈ Icc (-1 : ℝ) 1 ∧ (f (upperPoint u)).2 = 0}

/-- A continuous lift of a part of the axis to the model bigon. -/
def IsAxisLift (f : ℝ × ℝ → ℝ × ℝ) (S : Set ℝ) (g : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn g S ∧ ∀ x ∈ S, g x ∈ lens ∧ f (g x) = (x, 0)

/-- A chord: a lift of a segment of the axis that runs inside the model bigon between two interior
points of its upper side. -/
structure IsChord (f : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) (g : ℝ → ℝ × ℝ) : Prop where
  /-- The segment is not a point. -/
  lt : a < b
  /-- The chord is a lift of the segment. -/
  lift : IsAxisLift f (Icc a b) g
  /-- The chord runs inside. -/
  inside : ∀ x ∈ Ioo a b, |(g x).2| < lensHeight (g x).1
  /-- The first end is on the upper side. -/
  left : ∃ p ∈ Ioo (-1 : ℝ) 1, g a = upperPoint p
  /-- The last end is on the upper side. -/
  right : ∃ q ∈ Ioo (-1 : ℝ) 1, g b = upperPoint q

/-- A linear map of the plane multiplies determinants by its determinant. -/
theorem cross_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v w : ℝ × ℝ) :
    cross (L v) (L w) = cross (L (1, 0)) (L (0, 1)) * cross v w := by
  have h : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [h v, h w]
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Points of the model bigon have their first coordinate between `-1` and `1`. -/
theorem fst_mem_Icc_of_mem_lens {z : ℝ × ℝ} (hz : z ∈ lens) : z.1 ∈ Icc (-1 : ℝ) 1 := by
  have h : 0 ≤ lensHeight z.1 := (abs_nonneg _).trans hz
  simp only [lensHeight] at h
  constructor <;> nlinarith

/-- The model bigon is compact. -/
theorem isCompact_lens : IsCompact lens := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (s := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ?_ fun z hz => ⟨fst_mem_Icc_of_mem_lens hz, ?_⟩
  · exact isClosed_le continuous_snd.abs (by unfold lensHeight; fun_prop)
  · have : |z.2| ≤ lensHeight z.1 := hz
    simp only [lensHeight] at this
    exact abs_le.1 (by nlinarith)

/-- The lower side lies in the model bigon. -/
theorem lowerPoint_mem_lens {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ((u, -lensHeight u) : ℝ × ℝ) ∈ lens := by
  have := upperPoint_mem_lens hu
  simpa [lens, upperPoint, abs_neg] using this

/-- A point of the model bigon that is not inside is on one of the two sides. -/
theorem eq_or_eq_of_mem_lens {z : ℝ × ℝ} (hz : z ∈ lens) (h : ¬ |z.2| < lensHeight z.1) :
    z = upperPoint z.1 ∨ z = (z.1, -lensHeight z.1) := by
  have he : |z.2| = lensHeight z.1 := le_antisymm hz (not_lt.1 h)
  rcases abs_choice z.2 with h2 | h2 <;> rw [h2] at he
  · exact Or.inl (Prod.ext rfl he)
  · exact Or.inr (Prod.ext rfl (by linarith))

/-- The derivative of the height of the upper side. -/
theorem hasDerivAt_lensHeight (u : ℝ) : HasDerivAt lensHeight (-u) u := by
  have := ((hasDerivAt_pow 2 u).const_sub 1).div_const 2
  exact this.congr_deriv (by push_cast; ring)

/-- The derivative of the upper side. -/
theorem hasDerivAt_upperPoint (u : ℝ) : HasDerivAt upperPoint (sideDirection u) u :=
  (hasDerivAt_id u).prodMk (hasDerivAt_lensHeight u)

/-- Where the Jacobian is positive the derivative is invertible. -/
theorem exists_fderiv_equiv {f : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hw : 0 < planeJacobian f w) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ f w := by
  have hinj : Function.Injective (fderiv ℝ f w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : fderiv ℝ f w v = 0 := hv
    have h1 := cross_map (fderiv ℝ f w) v (1, 0)
    have h2 := cross_map (fderiv ℝ f w) v (0, 1)
    rw [hv'] at h1 h2
    simp only [cross, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_zero, mul_zero, mul_one,
      zero_sub] at h1 h2
    change 0 = planeJacobian f w * _ at h1 h2
    refine Prod.ext ?_ ?_
    · simpa [hw.ne'] using h2.symm
    · simpa [hw.ne'] using h1.symm
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj rfl).toContinuousLinearEquiv, by ext <;> rfl⟩

namespace IsAxisLens

variable {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAxisLens f)
include hf

/-- The derivative exists everywhere. -/
theorem hasFDerivAt (z : ℝ × ℝ) : HasFDerivAt f (fderiv ℝ f z) z :=
  (hf.smooth.differentiable (by simp) z).hasFDerivAt

/-- The derivative applied to a fixed vector varies continuously. -/
theorem continuous_fderiv_apply (v : ℝ × ℝ) : Continuous fun z => fderiv ℝ f z v :=
  (hf.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The Jacobian is continuous. -/
theorem continuous_planeJacobian : Continuous (planeJacobian f) := by
  have h1 := hf.continuous_fderiv_apply (1, 0)
  have h2 := hf.continuous_fderiv_apply (0, 1)
  show Continuous fun z => cross (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))
  simp only [cross]
  fun_prop

omit hf in
/-- The derivative sends the axis field to the unit vector of the axis. -/
theorem fderiv_axisField {z : ℝ × ℝ} (hz : 0 < planeJacobian f z) :
    fderiv ℝ f z (axisField f z) = (1, 0) := by
  set L := fderiv ℝ f z
  have h : axisField f z = (planeJacobian f z)⁻¹ • ((L (0, 1)).2 • ((1, 0) : ℝ × ℝ) -
      (L (1, 0)).2 • ((0, 1) : ℝ × ℝ)) := by
    simp [axisField, L, div_eq_inv_mul]
  rw [h, map_smul, map_sub, map_smul, map_smul]
  have hj : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 = planeJacobian f z := rfl
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    linear_combination hj
  · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring

omit hf in
/-- The second coordinate of the image of a vector is its determinant with the axis field times
the Jacobian. -/
theorem snd_fderiv {z : ℝ × ℝ} (hz : 0 < planeJacobian f z) (v : ℝ × ℝ) :
    (fderiv ℝ f z v).2 = planeJacobian f z * cross (axisField f z) v := by
  rw [planeJacobian, ← cross_map, fderiv_axisField hz]
  simp [cross]

/-- The axis field is continuous where the Jacobian is positive. -/
theorem continuousOn_axisField : ContinuousOn (axisField f) {z | 0 < planeJacobian f z} :=
  ((hf.continuous_fderiv_apply (0, 1)).snd.continuousOn.div hf.continuous_planeJacobian.continuousOn
      fun _ hz => ne_of_gt hz).prodMk
    ((hf.continuous_fderiv_apply (1, 0)).snd.neg.continuousOn.div
      hf.continuous_planeJacobian.continuousOn fun _ hz => ne_of_gt hz)

/-- Near a point of the model bigon the map has an inverse, along which the axis lifts with the
axis field as velocity. -/
theorem exists_local_inverse {z : ℝ × ℝ} (hz : z ∈ lens) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), ⇑e = f ∧ z ∈ e.source ∧
      (∀ w ∈ e.source, 0 < planeJacobian f w) ∧
      ∀ x : ℝ, (x, (0 : ℝ)) ∈ e.target →
        HasDerivAt (fun x => e.symm (x, 0)) (axisField f (e.symm (x, 0))) x := by
  obtain ⟨L, hL⟩ := exists_fderiv_equiv (hf.jacobian_pos z hz)
  have hd : HasFDerivAt f (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := hL ▸ hf.hasFDerivAt z
  set e₀ := hf.smooth.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  have hU : IsOpen {w | 0 < planeJacobian f w} :=
    isOpen_lt continuous_const hf.continuous_planeJacobian
  refine ⟨e₀.restrOpen _ hU, rfl,
    ⟨hf.smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hd _, hf.jacobian_pos z hz⟩,
    fun w hw => hw.2, fun x hx => ?_⟩
  set e := e₀.restrOpen _ hU
  have hw : 0 < planeJacobian f (e.symm (x, 0)) := (e.map_target hx).2
  obtain ⟨M, hM⟩ := exists_fderiv_equiv hw
  have hMd : HasFDerivAt f (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) (e.symm (x, 0)) := hM ▸ hf.hasFDerivAt _
  have := (e.hasFDerivAt_symm hx (f' := M) (by exact hMd)).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
  refine this.congr_deriv (M.injective ?_)
  rw [ContinuousLinearEquiv.coe_coe, M.apply_symm_apply, ← M.coe_coe, hM, fderiv_axisField hw]

/-- A lift of the axis has the axis field as velocity. -/
theorem hasDerivWithinAt_lift {S : Set ℝ} {g : ℝ → ℝ × ℝ} (hg : IsAxisLift f S g) {x : ℝ}
    (hx : x ∈ S) : HasDerivWithinAt g (axisField f (g x)) S x := by
  obtain ⟨e, hef, hsrc, -, hder⟩ := hf.exists_local_inverse (hg.2 x hx).1
  have hxe : e (g x) = (x, 0) := by rw [hef, (hg.2 x hx).2]
  have hq : e.symm (x, 0) = g x := by rw [← hxe, e.left_inv hsrc]
  have := (hder x (hxe ▸ e.map_source hsrc)).hasDerivWithinAt (s := S)
  rw [hq] at this
  refine this.congr_of_eventuallyEq ?_ hq.symm
  filter_upwards [(hg.1 x hx).eventually_mem (e.open_source.mem_nhds hsrc),
    self_mem_nhdsWithin] with y hy hyS
  rw [← (hg.2 y hyS).2, ← hef, e.left_inv hy]

/-- Two lifts over a connected set that agree at one point agree. -/
theorem eqOn_lift {S : Set ℝ} (hS : IsPreconnected S) {g g' : ℝ → ℝ × ℝ}
    (hg : ContinuousOn g S) (hg' : ContinuousOn g' S)
    (hU : ∀ x ∈ S, 0 < planeJacobian f (g x)) (hU' : ∀ x ∈ S, 0 < planeJacobian f (g' x))
    (h : EqOn (f ∘ g) (f ∘ g') S) {x : ℝ} (hx : x ∈ S) (he : g x = g' x) : EqOn g g' S := by
  classical
  have hU₀ : IsOpen {w | 0 < planeJacobian f w} :=
    isOpen_lt continuous_const hf.continuous_planeJacobian
  let U := {w : ℝ × ℝ // 0 < planeJacobian f w}
  have hinj : IsLocallyInjective fun w : U => f w.1 := by
    intro w
    obtain ⟨L, hL'⟩ := exists_fderiv_equiv w.2
    have hL : HasFDerivAt f (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) w.1 := hL' ▸ hf.hasFDerivAt w.1
    set e := hf.smooth.contDiffAt.toOpenPartialHomeomorph f hL (by simp)
    exact ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val,
      hf.smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp),
      fun a ha b hb hab => Subtype.ext (e.injOn ha hb hab)⟩
  let lift : (ℝ → ℝ × ℝ) → ℝ → U := fun k t =>
    if ht : 0 < planeJacobian f (k t) then ⟨k t, ht⟩ else ⟨g x, hU x hx⟩
  have hval : ∀ (k : ℝ → ℝ × ℝ), (∀ t ∈ S, 0 < planeJacobian f (k t)) →
      EqOn (fun t => (lift k t).1) k S := fun k hk t ht => by simp [lift, dif_pos (hk t ht)]
  have hcont : ∀ (k : ℝ → ℝ × ℝ), (∀ t ∈ S, 0 < planeJacobian f (k t)) → ContinuousOn k S →
      ContinuousOn (lift k) S := fun k hk hk' =>
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hk'.congr (hval k hk))
  have := (T2Space.isSeparatedMap (X := U) fun w => f w.1).eqOn_of_comp_eqOn hinj hS
    (hcont g hU hg) (hcont g' hU' hg') (fun t ht => by
      show f (lift g t).1 = f (lift g' t).1
      have h1 : (lift g t).1 = g t := hval g hU ht
      have h2 : (lift g' t).1 = g' t := hval g' hU' ht
      rw [h1, h2]
      exact h ht) hx
    (Subtype.ext ((hval g hU hx).trans (he.trans (hval g' hU' hx).symm)))
  exact fun t ht => (hval g hU ht).symm.trans
    ((congrArg Subtype.val (this ht)).trans (hval g' hU' ht))

/-- Two lifts of segments of the axis that agree at one point agree on the common segment. -/
theorem eqOn_axisLift {S : Set ℝ} (hS : IsPreconnected S) {g g' : ℝ → ℝ × ℝ}
    (hg : IsAxisLift f S g) (hg' : IsAxisLift f S g') {x : ℝ} (hx : x ∈ S) (he : g x = g' x) :
    EqOn g g' S :=
  hf.eqOn_lift hS hg.1 hg'.1 (fun t ht => hf.jacobian_pos _ (hg.2 t ht).1)
    (fun t ht => hf.jacobian_pos _ (hg'.2 t ht).1)
    (fun t ht => (hg.2 t ht).2.trans (hg'.2 t ht).2.symm) hx he

/-- The axis field at a crossing is not along the upper side. -/
theorem cross_axisField_ne {p : ℝ} (hp : p ∈ crossTimes f) :
    cross (sideDirection p) (axisField f (upperPoint p)) ≠ 0 := by
  intro h
  refine hf.transverse p hp.1 hp.2 ?_
  rw [snd_fderiv (hf.jacobian_pos _ (upperPoint_mem_lens hp.1))]
  simp only [cross] at h ⊢
  linear_combination (-planeJacobian f (upperPoint p)) * h

omit hf in
/-- The derivative along a path of the height of the upper side over it. -/
theorem hasDerivWithinAt_depth {g : ℝ → ℝ × ℝ} {g' : ℝ × ℝ} {S : Set ℝ} {x : ℝ}
    (hg : HasDerivWithinAt g g' S x) :
    HasDerivWithinAt (fun y => lensHeight (g y).1 - (g y).2)
      (-cross (sideDirection (g x).1) g') S x :=
  (((hasDerivAt_lensHeight _).comp_hasDerivWithinAt x
      hg.hasFDerivWithinAt.fst.hasDerivWithinAt).sub
    hg.hasFDerivWithinAt.snd.hasDerivWithinAt).congr_deriv (by
      simp [cross, sideDirection]; ring)

/-- A chord reaches its last end from inside, so it leaves the bigon there. -/
theorem cross_right {a b : ℝ} {g : ℝ → ℝ × ℝ} (h : IsChord f a b g) {q : ℝ}
    (hq : g b = upperPoint q) : 0 < cross (sideDirection q) (axisField f (upperPoint q)) := by
  have hbm : b ∈ Icc a b := ⟨h.lt.le, le_rfl⟩
  have hqI : q ∈ Icc (-1 : ℝ) 1 := by
    simpa [hq, upperPoint] using fst_mem_Icc_of_mem_lens (h.lift.2 b hbm).1
  have hq' : q ∈ crossTimes f := ⟨hqI, by rw [← hq, (h.lift.2 b hbm).2]⟩
  refine lt_of_le_of_ne ?_ (hf.cross_axisField_ne hq').symm
  have hd := hasDerivWithinAt_depth (hf.hasDerivWithinAt_lift h.lift hbm)
  rw [hq] at hd
  have hd' : HasDerivWithinAt (fun y => lensHeight (g y).1 - (g y).2)
      (-cross (sideDirection q) (axisField f (upperPoint q))) (Iio b) b :=
    hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT h.lt)
  by_contra hneg
  rw [not_le] at hneg
  have hev : ∀ᶠ y in 𝓝[<] b, (0 : ℝ) < slope (fun y => lensHeight (g y).1 - (g y).2) b y :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hd' |>.eventually
      (eventually_gt_nhds (by linarith))
  obtain ⟨y, hy, hy'⟩ := (hev.and (Ioo_mem_nhdsLT h.lt)).exists
  rw [slope_def_field, hq, div_pos_iff] at hy
  have := (abs_lt.1 (h.inside y hy')).2
  simp only [upperPoint, sub_self, sub_zero] at hy
  rcases hy with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [hy'.2]

/-- A chord starts at its first end into the bigon. -/
theorem cross_left {a b : ℝ} {g : ℝ → ℝ × ℝ} (h : IsChord f a b g) {p : ℝ}
    (hp : g a = upperPoint p) : cross (sideDirection p) (axisField f (upperPoint p)) < 0 := by
  have ham : a ∈ Icc a b := ⟨le_rfl, h.lt.le⟩
  have hpI : p ∈ Icc (-1 : ℝ) 1 := by
    simpa [hp, upperPoint] using fst_mem_Icc_of_mem_lens (h.lift.2 a ham).1
  have hp' : p ∈ crossTimes f := ⟨hpI, by rw [← hp, (h.lift.2 a ham).2]⟩
  refine lt_of_le_of_ne ?_ (hf.cross_axisField_ne hp')
  have hd := hasDerivWithinAt_depth (hf.hasDerivWithinAt_lift h.lift ham)
  rw [hp] at hd
  have hd' : HasDerivWithinAt (fun y => lensHeight (g y).1 - (g y).2)
      (-cross (sideDirection p) (axisField f (upperPoint p))) (Ioi a) a :=
    hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT h.lt)
  by_contra hpos
  rw [not_le] at hpos
  have hev : ∀ᶠ y in 𝓝[>] a, slope (fun y => lensHeight (g y).1 - (g y).2) a y < (0 : ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd' |>.eventually
      (eventually_lt_nhds (by linarith))
  obtain ⟨y, hy, hy'⟩ := (hev.and (Ioo_mem_nhdsGT h.lt)).exists
  rw [slope_def_field, hp, div_neg_iff] at hy
  have := (abs_lt.1 (h.inside y hy')).2
  simp only [upperPoint, sub_self, sub_zero] at hy
  rcases hy with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [hy'.1]

end IsAxisLens

/-- A chord has no interior point on the upper side. -/
theorem IsChord.eq_or_eq {f : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} {g : ℝ → ℝ × ℝ} (h : IsChord f a b g)
    {x p : ℝ} (hx : x ∈ Icc a b) (hp : g x = upperPoint p) : x = a ∨ x = b := by
  by_contra hne
  simp only [not_or] at hne
  have := h.inside x ⟨hx.1.lt_of_ne' hne.1, hx.2.lt_of_ne hne.2⟩
  rw [hp] at this
  exact (lt_irrefl _) ((le_abs_self _).trans_lt this)

/-- Two chords that meet are the same. -/
theorem IsChord.eq_of_meet {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAxisLens f) {a b a' b' : ℝ}
    {g g' : ℝ → ℝ × ℝ} (h : IsChord f a b g) (h' : IsChord f a' b' g') {s s' : ℝ}
    (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a' b') (he : g s = g' s') :
    a = a' ∧ b = b' ∧ EqOn g g' (Icc a b) := by
  have hss : s = s' := by
    have := (h.lift.2 s hs).2
    rw [he, (h'.lift.2 s' hs').2] at this
    exact ((Prod.mk.injEq _ _ _ _).mp this).1.symm
  subst hss
  have agree : EqOn g g' (Icc a b ∩ Icc a' b') :=
    hf.eqOn_axisLift (ordConnected_Icc.inter ordConnected_Icc).isPreconnected
      ⟨h.lift.1.mono inter_subset_left, fun x hx => h.lift.2 x hx.1⟩
      ⟨h'.lift.1.mono inter_subset_right, fun x hx => h'.lift.2 x hx.2⟩ ⟨hs, hs'⟩ he
  have key : ∀ {a b a' b' : ℝ} {g g' : ℝ → ℝ × ℝ}, IsChord f a b g → IsChord f a' b' g' →
      EqOn g g' (Icc a b ∩ Icc a' b') → s ∈ Icc a b → s ∈ Icc a' b' →
      ¬ a < a' ∧ ¬ b' < b := by
    intro a b a' b' g g' h h' agree hs hs'
    constructor
    · intro hlt
      have hm : a' ∈ Icc a b ∩ Icc a' b' :=
        ⟨⟨hlt.le, hs'.1.trans hs.2⟩, le_rfl, h'.lt.le⟩
      obtain ⟨p, -, hp⟩ := h'.left
      have hp' : g a' = upperPoint p := (agree hm).trans hp
      rcases h.eq_or_eq hm.1 hp' with h1 | h1
      · exact hlt.ne' h1
      · exact (hf.cross_left h' hp).not_gt (hf.cross_right h (h1 ▸ hp'))
    · intro hlt
      have hm : b' ∈ Icc a b ∩ Icc a' b' :=
        ⟨⟨hs.1.trans hs'.2, hlt.le⟩, h'.lt.le, le_rfl⟩
      obtain ⟨p, -, hp⟩ := h'.right
      have hp' : g b' = upperPoint p := (agree hm).trans hp
      rcases h.eq_or_eq hm.1 hp' with h1 | h1
      · exact (hf.cross_right h' hp).not_gt (hf.cross_left h (h1 ▸ hp'))
      · exact hlt.ne h1
  obtain ⟨k1, k2⟩ := key h h' agree hs hs'
  obtain ⟨k3, k4⟩ := key h' h (fun x hx => (agree ⟨hx.2, hx.1⟩).symm) hs' hs
  have ha : a = a' := le_antisymm (not_lt.1 k3) (not_lt.1 k1)
  have hb : b = b' := le_antisymm (not_lt.1 k2) (not_lt.1 k4)
  exact ⟨ha, hb, fun x hx => agree ⟨hx, ha ▸ hb ▸ hx⟩⟩

namespace IsAxisLens

variable {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAxisLens f)
include hf

/-- Turning the plane by a half turn gives an immersion of the same kind. -/
theorem neg : IsAxisLens fun z => -f z := by
  refine ⟨hf.smooth.neg, fun z hz => ?_, fun u hu => by simp [hf.lower u hu], fun u hu h => ?_⟩
  · simpa [planeJacobian, cross, fderiv_fun_neg] using hf.jacobian_pos z hz
  · simpa [fderiv_fun_neg] using hf.transverse u hu (by simpa using h)

omit hf in
/-- Turning the plane by a half turn reverses the axis field. -/
theorem axisField_neg (z : ℝ × ℝ) : axisField (fun z => -f z) z = -axisField f z := by
  simp [axisField, planeJacobian, cross, fderiv_fun_neg, neg_div]

/-- From a crossing at which the axis field points into the bigon a chord starts. -/
theorem exists_chord_of_cross_neg {p : ℝ} (hp : p ∈ crossTimes f) (hpI : p ∈ Ioo (-1 : ℝ) 1)
    (hdir : cross (sideDirection p) (axisField f (upperPoint p)) < 0) :
    ∃ a b g, IsChord f a b g ∧ g a = upperPoint p := by
  classical
  set x₀ := (f (upperPoint p)).1 with hx₀
  have hf₀ : f (upperPoint p) = (x₀, 0) := Prod.ext rfl hp.2
  let inner : ℝ × ℝ → Prop := fun z => |z.2| < lensHeight z.1
  set S : Set ℝ := {T | x₀ < T ∧ ∃ g, IsAxisLift f (Icc x₀ T) g ∧ g x₀ = upperPoint p ∧
    ∀ x ∈ Ioc x₀ T, inner (g x)}
  -- the lift starts
  obtain ⟨e, hef, hsrc, -, hder⟩ := hf.exists_local_inverse (upperPoint_mem_lens hp.1)
  have he₀ : e (upperPoint p) = (x₀, 0) := by rw [hef, hf₀]
  have hq₀ : e.symm (x₀, 0) = upperPoint p := by rw [← he₀, e.left_inv hsrc]
  have hq := hder x₀ (he₀ ▸ e.map_source hsrc)
  rw [hq₀] at hq
  have hS : S.Nonempty := by
    have hline : Continuous fun x : ℝ => ((x, 0) : ℝ × ℝ) := by fun_prop
    have htar : ∀ᶠ x in 𝓝 x₀, ((x, 0) : ℝ × ℝ) ∈ e.target :=
      hline.continuousAt.eventually_mem (e.open_target.mem_nhds (he₀ ▸ e.map_source hsrc))
    have hlow : ∀ᶠ x in 𝓝 x₀, -lensHeight (e.symm (x, 0)).1 < (e.symm (x, 0)).2 := by
      have hh : 0 < lensHeight p := by
        simp only [lensHeight]
        nlinarith [hpI.1, hpI.2]
      have hcont := (hasDerivAt_lensHeight _).continuousAt.comp (f := fun x => (e.symm (x, 0)).1)
        hq.continuousAt.fst
      refine hcont.neg.eventually_lt hq.continuousAt.snd ?_
      simp [hq₀, upperPoint]
      linarith
    have hup : ∀ᶠ x in 𝓝[>] x₀, (e.symm (x, 0)).2 < lensHeight (e.symm (x, 0)).1 := by
      have hd := hasDerivWithinAt_depth (hq.hasDerivWithinAt (s := Ioi x₀))
      rw [hq₀] at hd
      have hev := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd |>.eventually
        (eventually_gt_nhds (show (0 : ℝ) < -cross (sideDirection (upperPoint p).1)
          (axisField f (upperPoint p)) by simpa [upperPoint] using hdir))
      filter_upwards [hev, self_mem_nhdsWithin] with x hx (hx' : x₀ < x)
      rw [slope_def_field, div_pos_iff] at hx
      rcases hx with ⟨h1, -⟩ | ⟨-, h2⟩
      · simp only [hq₀, upperPoint, sub_self, sub_zero] at h1
        linarith
      · linarith
    obtain ⟨T, hT, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      ((hup.and (nhdsWithin_le_nhds (htar.and hlow))))
    refine ⟨T, hT, fun x => e.symm (x, 0), ⟨?_, fun x hx => ?_⟩, hq₀, fun x hx => ?_⟩
    · refine e.continuousOn_symm.comp hline.continuousOn fun x hx => ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact he₀ ▸ e.map_source hsrc
      · exact (hsub ⟨hlt, hx.2⟩).2.1
    · rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · show e.symm (x₀, 0) ∈ lens ∧ f (e.symm (x₀, 0)) = (x₀, 0)
        rw [hq₀]
        exact ⟨upperPoint_mem_lens hp.1, hf₀⟩
      · obtain ⟨h1, h2, h3⟩ := hsub ⟨hlt, hx.2⟩
        exact ⟨(abs_lt.2 ⟨h3, h1⟩).le, by rw [← hef, e.right_inv h2]⟩
    · exact abs_lt.2 ⟨(hsub hx).2.2, (hsub hx).1⟩
  -- the lifts stop
  have hbdd : BddAbove S := by
    obtain ⟨C, hC⟩ := (isCompact_lens.image (continuous_fst.comp hf.smooth.continuous)).bddAbove
    refine ⟨C, fun T hT => ?_⟩
    obtain ⟨hlt, g, hg, -, -⟩ := hT
    have := hC ⟨g T, (hg.2 T ⟨hlt.le, le_rfl⟩).1, rfl⟩
    simpa [(hg.2 T ⟨hlt.le, le_rfl⟩).2] using this
  set T₀ := sSup S with hT₀
  have hx₀T : x₀ < T₀ := by
    obtain ⟨T, hT⟩ := hS
    exact hT.1.trans_le (le_csSup hbdd hT)
  have hget : ∀ x, x < T₀ → ∃ T ∈ S, x < T := fun x hx => exists_lt_of_lt_csSup hS hx
  choose T hTS hTx using hget
  choose g hg hgp hgi using fun x hx => (hTS x hx).2
  let G : ℝ → ℝ × ℝ := fun x => if hx : x < T₀ then g x hx x else 0
  have hG : ∀ y (hy : y < T₀), EqOn G (g y hy) (Icc x₀ (T y hy) ∩ Iio T₀) := by
    rintro y hy x ⟨hx, hx'⟩
    simp only [G, dif_pos (show x < T₀ from hx')]
    refine hf.eqOn_axisLift isPreconnected_Icc (g := g x hx') (g' := g y hy)
      (S := Icc x₀ (min (T x hx') (T y hy)))
      ⟨(hg x hx').1.mono (Icc_subset_Icc_right (min_le_left _ _)), fun t ht =>
        (hg x hx').2 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
      ⟨(hg y hy).1.mono (Icc_subset_Icc_right (min_le_right _ _)), fun t ht =>
        (hg y hy).2 t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩
      (x := x₀) ⟨le_rfl, le_min (hTS x hx').1.le (hTS y hy).1.le⟩
      ((hgp x hx').trans (hgp y hy).symm) ⟨hx.1, le_min (hTx x hx').le hx.2⟩
  have hGl : IsAxisLift f (Ico x₀ T₀) G := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · refine (((hg x hx.2).1 x ⟨hx.1, (hTx x hx.2).le⟩).mono
        (inter_subset_left (t := Iio T₀))).congr (hG x hx.2)
        (hG x hx.2 ⟨⟨hx.1, (hTx x hx.2).le⟩, hx.2⟩) |>.mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hTx x hx.2)), self_mem_nhdsWithin]
        with t ht ht'
      exact ⟨⟨ht'.1, le_of_lt ht⟩, ht'.2⟩
    · simp only [G, dif_pos hx.2]
      exact (hg x hx.2).2 x ⟨hx.1, (hTx x hx.2).le⟩
  have hGi : ∀ x ∈ Ioo x₀ T₀, inner (G x) := fun x hx => by
    simp only [G, dif_pos hx.2]
    exact hgi x hx.2 x ⟨hx.1, (hTx x hx.2).le⟩
  have hGp : G x₀ = upperPoint p := by simp only [G, dif_pos hx₀T]; exact hgp x₀ hx₀T
  -- a limit at the supremum
  obtain ⟨z, hz, hzc⟩ := isCompact_lens.exists_mapClusterPt (u := G) (f := 𝓝[<] T₀) (by
    rw [le_principal_iff, mem_map]
    filter_upwards [Ioo_mem_nhdsLT hx₀T] with x hx using (hGl.2 x ⟨hx.1.le, hx.2⟩).1)
  have hfz : f z = (T₀, 0) := by
    have hlim : Tendsto (f ∘ G) (𝓝[<] T₀) (𝓝 (T₀, 0)) := by
      refine ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hx₀T] with x hx using (hGl.2 x ⟨hx.1.le, hx.2⟩).2.symm
    exact eq_of_nhds_neBot <|
      (hzc.continuousAt_comp hf.smooth.continuous.continuousAt).neBot.mono (inf_le_inf_left _ hlim)
  obtain ⟨k, hkf, hksrc, hkjac, hkder⟩ := hf.exists_local_inverse hz
  have hkz : k z = (T₀, 0) := by rw [hkf, hfz]
  have hqz : k.symm (T₀, 0) = z := by rw [← hkz, k.left_inv hksrc]
  have hqd := hkder T₀ (hkz ▸ k.map_source hksrc)
  have htar : ∀ᶠ x in 𝓝 T₀, ((x, 0) : ℝ × ℝ) ∈ k.target :=
    (show Continuous fun x : ℝ => ((x, 0) : ℝ × ℝ) by fun_prop).continuousAt.eventually_mem
      (k.open_target.mem_nhds (hkz ▸ k.map_source hksrc))
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem htar (Ioi_mem_nhds hx₀T))
  set q : ℝ → ℝ × ℝ := fun x => k.symm (x, 0) with hqdef
  have hqon : ContinuousOn q (Ioo l r) :=
    k.continuousOn_symm.comp (by fun_prop) fun x hx => (hlr hx).1
  have hjoin : EqOn G q (Ioo l T₀) := by
    obtain ⟨x, hxs, hx⟩ := ((mapClusterPt_iff_frequently.1 hzc _
      (k.open_source.mem_nhds hksrc)).and_eventually (Ioo_mem_nhdsLT hl)).exists
    have hsub : Ioo l T₀ ⊆ Ico x₀ T₀ := fun y hy =>
      ⟨le_of_lt (hlr ⟨hy.1, hy.2.trans hr⟩).2, hy.2⟩
    refine hf.eqOn_lift isPreconnected_Ioo (hGl.1.mono hsub)
      (hqon.mono (Ioo_subset_Ioo_right hr.le)) (fun y hy => hf.jacobian_pos _ (hGl.2 y (hsub hy)).1)
      (fun y hy => hkjac _ (k.map_target (hlr ⟨hy.1, hy.2.trans hr⟩).1)) (fun y hy => ?_) hx ?_
    · rw [Function.comp_apply, Function.comp_apply, (hGl.2 y (hsub hy)).2, hqdef, ← hkf,
        k.right_inv (hlr ⟨hy.1, hy.2.trans hr⟩).1]
    · show G x = k.symm (x, 0)
      rw [← (hGl.2 x (hsub hx)).2, ← hkf, k.left_inv hxs]
  let H : ℝ → ℝ × ℝ := fun x => if x < T₀ then G x else q x
  have hHq : EqOn H q (Ioo l r) := fun x hx => by
    rcases lt_or_ge x T₀ with h | h
    · simp only [H, if_pos h]; exact hjoin ⟨hx.1, h⟩
    · simp only [H, if_neg h.not_gt]
  have hHG : EqOn H G (Iio T₀) := fun x hx => by simp only [H, if_pos (show x < T₀ from hx)]
  have hHc : ∀ T', T' < r → ContinuousOn H (Icc x₀ T') := by
    intro T' hT' x hx
    rcases lt_or_ge x T₀ with h | h
    · refine ((hGl.1 x ⟨hx.1, h⟩).congr (fun y hy => hHG hy.2) (hHG h)).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h), self_mem_nhdsWithin] with y hy hy'
      exact ⟨hy'.1, hy⟩
    · have hxI : x ∈ Ioo l r := ⟨hl.trans_le h, hx.2.trans_lt hT'⟩
      exact (((hqon x hxI).congr hHq (hHq hxI)).continuousAt
        (isOpen_Ioo.mem_nhds hxI)).continuousWithinAt
  have hHl : ∀ x ∈ Ico x₀ T₀, H x ∈ lens ∧ f (H x) = (x, 0) := fun x hx => by
    rw [hHG hx.2]; exact hGl.2 x hx
  have hHz : H T₀ = z := by simp only [H, lt_irrefl, if_false]; exact hqz
  have hHp : H x₀ = upperPoint p := (hHG hx₀T).trans hGp
  -- the limit is not inside
  have hnot : ¬ inner z := by
    intro hzi
    have hev : ∀ᶠ x in 𝓝 T₀, inner (q x) ∧ x ∈ Ioo l r := by
      refine (ContinuousAt.eventually_lt ?_ ?_ ?_).and (Ioo_mem_nhds hl hr)
      · exact hqd.continuousAt.snd.abs
      · exact (hasDerivAt_lensHeight _).continuousAt.comp (f := fun x => (q x).1)
          hqd.continuousAt.fst
      · simpa [hqdef, hqz] using hzi
    obtain ⟨T', hT', hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds hev)
    have hT'S : T' ∈ S := by
      have hmem : ∀ x ∈ Icc T₀ T', inner (q x) ∧ x ∈ Ioo l r := fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · refine ⟨?_, hl, hr⟩
          show inner (k.symm (T₀, 0))
          rwa [hqz]
        · exact hsub ⟨hlt, hx.2⟩
      refine ⟨hx₀T.trans hT', H, ⟨hHc T' (hmem T' ⟨le_of_lt hT', le_rfl⟩).2.2, fun x hx => ?_⟩,
        hHp, fun x hx => ?_⟩
      · rcases lt_or_ge x T₀ with h | h
        · exact hHl x ⟨hx.1, h⟩
        · obtain ⟨h1, h2⟩ := hmem x ⟨h, hx.2⟩
          rw [hHq h2]
          exact ⟨le_of_lt h1, by rw [hqdef, ← hkf, k.right_inv (hlr h2).1]⟩
      · rcases lt_or_ge x T₀ with h | h
        · rw [hHG h]; exact hGi x ⟨hx.1, h⟩
        · obtain ⟨h1, h2⟩ := hmem x ⟨h, hx.2⟩
          rw [hHq h2]; exact h1
    exact (le_csSup hbdd hT'S).not_gt hT'
  -- it is not on the lower side
  have hlower : z ≠ (z.1, -lensHeight z.1) := by
    intro hzl
    set u := z.1 with hu
    have huI : u ∈ Icc (-1 : ℝ) 1 := fst_mem_Icc_of_mem_lens hz
    have hℓ : HasDerivAt (fun w => ((w, -lensHeight w) : ℝ × ℝ)) (1, u) u :=
      (hasDerivAt_id u).prodMk ((hasDerivAt_lensHeight u).neg.congr_deriv (neg_neg u))
    have hℓf : HasDerivAt (fun w => f (w, -lensHeight w)) (fderiv ℝ f z (1, u)) u := by
      have h : HasFDerivAt f (fderiv ℝ f z) (u, -lensHeight u) := hzl ▸ hf.hasFDerivAt z
      exact h.comp_hasDerivAt u hℓ
    set d := (fderiv ℝ f z (1, u)).1 with hd
    have hzero : (fderiv ℝ f z (1, u)).2 = 0 :=
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) u huI).eq_deriv _
        (hℓf.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)).hasDerivWithinAt
        ((hasDerivWithinAt_const u _ (0 : ℝ)).congr hf.lower (hf.lower u huI))
    have hcx : cross (axisField f z) (1, u) = 0 := by
      have := snd_fderiv (hf.jacobian_pos z hz) (1, u)
      rw [hzero] at this
      simpa [(hf.jacobian_pos z hz).ne'] using this.symm
    have hX : (axisField f z).1 * d = 1 := by
      have h1 : axisField f z = (axisField f z).1 • ((1 : ℝ), u) := by
        refine Prod.ext (by simp) ?_
        simp only [cross] at hcx
        simp only [Prod.smul_snd, smul_eq_mul]
        linarith
      have h2 := congrArg (fun v => (fderiv ℝ f z v).1) h1
      rw [map_smul, fderiv_axisField (hf.jacobian_pos z hz)] at h2
      simpa [d] using h2.symm
    have hψ : HasDerivAt (fun w => (f (w, -lensHeight w)).1) d u :=
      hℓf.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp [d])
    have hψu : (f (u, -lensHeight u)).1 = T₀ := by rw [← hzl, hfz]
    -- a point of the lower side just behind the limit
    have behind : ∀ᶠ w in 𝓝 u, w ∈ Icc (-1 : ℝ) 1 → ¬ (f (w, -lensHeight w)).1 < T₀ := by
      have h1 : ∀ᶠ w in 𝓝 u, (w, -lensHeight w) ∈ k.source :=
        hℓ.continuousAt.eventually_mem (k.open_source.mem_nhds (by rw [← hzl]; exact hksrc))
      have h2 : ∀ᶠ w in 𝓝 u, (f (w, -lensHeight w)).1 ∈ Ioo l r :=
        hψ.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hψu]; exact ⟨hl, hr⟩))
      filter_upwards [h1, h2] with w hw hw' hwI hlt
      set x := (f (w, -lensHeight w)).1
      have hx : x ∈ Ioo x₀ T₀ := ⟨(hlr hw').2, hlt⟩
      have he : G x = (w, -lensHeight w) := by
        rw [hjoin ⟨hw'.1, hlt⟩, hqdef]
        show k.symm (x, 0) = _
        rw [show ((x, 0) : ℝ × ℝ) = k (w, -lensHeight w) by
          rw [hkf]; exact Prod.ext rfl (hf.lower w hwI).symm, k.left_inv hw]
      have := hGi x hx
      simp only [inner, he, abs_neg] at this
      exact (le_abs_self _).not_gt this
    have hd0 : d ≠ 0 := fun h => by simp [h] at hX
    have stay : ∀ᶠ x in 𝓝[<] T₀, (q x).1 ∈ Icc (-1 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT hl] with x hx
      rw [← hjoin hx]
      exact fst_mem_Icc_of_mem_lens (hGl.2 x ⟨le_of_lt (hlr ⟨hx.1, hx.2.trans hr⟩).2, hx.2⟩).1
    have hq1 : HasDerivWithinAt (fun x => (q x).1) (axisField f z).1 (Iio T₀) T₀ := by
      exact (hqd.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp [hqz])).hasDerivWithinAt
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · rcases huI.2.lt_or_eq with hlt | he1
      · obtain ⟨w, hw, hw'⟩ := (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
          (hψ.hasDerivWithinAt (s := Ioi u))).eventually (eventually_lt_nhds hneg) |>.and
          ((behind.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt))).exists
        refine hw'.1 ⟨huI.1.trans hw'.2.1.le, hw'.2.2.le⟩ ?_
        rw [slope_def_field, div_neg_iff] at hw
        rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [hw'.2.1]
        · linarith
      · have hn : (axisField f z).1 < 0 := by nlinarith
        obtain ⟨x, hx, hx', hx''⟩ := (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
          hq1).eventually (eventually_lt_nhds hn) |>.and (stay.and self_mem_nhdsWithin)).exists
        rw [slope_def_field, div_neg_iff] at hx
        have hqT : (q T₀).1 = 1 := by rw [hqdef]; simp [hqz, ← hu, he1]
        rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith [hx'.2]
        · linarith [show x < T₀ from hx'']
    · rcases huI.1.lt_or_eq with hlt | he1
      · obtain ⟨w, hw, hw'⟩ := (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
          (hψ.hasDerivWithinAt (s := Iio u))).eventually (eventually_gt_nhds hpos) |>.and
          ((behind.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hlt))).exists
        refine hw'.1 ⟨hw'.2.1.le, hw'.2.2.le.trans huI.2⟩ ?_
        rw [slope_def_field, div_pos_iff] at hw
        rcases hw with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [hw'.2.2]
        · linarith
      · have hn : 0 < (axisField f z).1 := by nlinarith
        obtain ⟨x, hx, hx', hx''⟩ := (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
          hq1).eventually (eventually_gt_nhds hn) |>.and (stay.and self_mem_nhdsWithin)).exists
        rw [slope_def_field, div_pos_iff] at hx
        have hqT : (q T₀).1 = -1 := by rw [hqdef]; simp [hqz, ← hu, ← he1]
        rcases hx with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [show x < T₀ from hx'']
        · linarith [hx'.1]
  have hzu := (eq_or_eq_of_mem_lens hz hnot).resolve_right hlower
  refine ⟨x₀, T₀, H, ⟨hx₀T, ⟨hHc T₀ hr, fun x hx => ?_⟩, fun x hx => by
    rw [hHG hx.2]; exact hGi x hx, ⟨p, hpI, hHp⟩, z.1, ⟨?_, ?_⟩, by rw [hHz]; exact hzu⟩, hHp⟩
  · rcases lt_or_eq_of_le hx.2 with h | rfl
    · exact hHl x ⟨hx.1, h⟩
    · rw [hHz]; exact ⟨hz, hfz⟩
  all_goals
    refine lt_of_le_of_ne ?_ fun h => hlower (hzu.trans ?_)
  · exact (fst_mem_Icc_of_mem_lens hz).1
  · simp [upperPoint, ← h, lensHeight]
  · exact (fst_mem_Icc_of_mem_lens hz).2
  · simp [upperPoint, h, lensHeight]

/-- Every interior crossing of the upper side with the axis is an end of a chord. -/
theorem exists_chord {p : ℝ} (hp : p ∈ crossTimes f) (hpI : p ∈ Ioo (-1 : ℝ) 1) :
    ∃ a b g, IsChord f a b g ∧ (g a = upperPoint p ∨ g b = upperPoint p) := by
  rcases lt_or_gt_of_ne (hf.cross_axisField_ne hp) with h | h
  · obtain ⟨a, b, g, hg, hga⟩ := hf.exists_chord_of_cross_neg hp hpI h
    exact ⟨a, b, g, hg, Or.inl hga⟩
  · obtain ⟨a, b, g, hg, hga⟩ := hf.neg.exists_chord_of_cross_neg (f := fun z => -f z) (p := p)
      ⟨hp.1, by simp [hp.2]⟩ hpI (by
        rw [axisField_neg]
        simp only [cross, Prod.fst_neg, Prod.snd_neg] at h ⊢
        linarith)
    refine ⟨-b, -a, fun x => g (-x), ⟨by linarith [hg.lt], ⟨?_, fun x hx => ?_⟩,
      fun x hx => hg.inside (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      by simpa using hg.right, by simpa using hg.left⟩, Or.inr (by simpa using hga)⟩
    · exact hg.lift.1.comp continuous_neg.continuousOn fun x hx =>
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · obtain ⟨h1, h2⟩ := hg.lift.2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact ⟨h1, by simpa using congrArg Neg.neg h2⟩

/-- The upper side meets the axis finitely often. -/
theorem finite_crossTimes : (crossTimes f).Finite := by
  have hc : Continuous fun u => (f (upperPoint u)).2 :=
    (hf.smooth.continuous.comp (continuous_iff_continuousAt.2 fun u =>
      (hasDerivAt_upperPoint u).continuousAt)).snd
  have hK : IsCompact (crossTimes f) :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  refine hK.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  intro u hu
  rw [← disjoint_iff, disjoint_principal_right]
  have hd : HasDerivAt (fun w => (f (upperPoint w)).2)
      (fderiv ℝ f (upperPoint u) (sideDirection u)).2 u :=
    ((hf.hasFDerivAt (upperPoint u)).comp_hasDerivAt u
      (hasDerivAt_upperPoint u)).hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)
  filter_upwards [hd.eventually_ne (c := 0) (hf.transverse u hu.1 hu.2)] with w hw hwc
  exact hw hwc.2

end IsAxisLens

end BorderedFloer.CurveFloer

end
