/-
Closed disoriented one-manifolds of every type.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.GluedCurve

/-!
# The realisation of types of closed disoriented one-manifolds

Around each mark of a type there is a line, with the fringe at its positive side.  These lines,
glued at their ends along the intervals, are a closed disoriented one-manifold of this type.

## Main result

* `ClarkMorrisonWalker.DisorientedCurve.exists_hasType`: every type is the type of a closed
  disoriented one-manifold.
-/

open Set Function Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

section Time

/-- The time on a line around the source of an interval. -/
def startTime (b : Bool) (t : ℝ) : ℝ := endSign b * (t * (1 - t)⁻¹)

/-- The time on a line around the sink of an interval. -/
def finishTime (b : Bool) (t : ℝ) : ℝ := endSign b * ((1 - t) * t⁻¹)

theorem hasDerivAt_startTime (b : Bool) {t : ℝ} (ht : t ≠ 1) :
    HasDerivAt (startTime b) (endSign b * ((1 - t) ^ 2)⁻¹) t := by
  have h0 : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  have h1 := (hasDerivAt_id t).mul (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).inv h0)
  refine (h1.const_mul (endSign b)).congr_deriv ?_
  congr 1
  simp only [id, Pi.inv_apply, Pi.sub_apply]
  field_simp
  ring

theorem hasDerivAt_finishTime (b : Bool) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (finishTime b) (endSign b * -(t ^ 2)⁻¹) t := by
  have h1 := ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul ((hasDerivAt_id t).inv ht)
  refine (h1.const_mul (endSign b)).congr_deriv ?_
  congr 1
  simp only [id, Pi.inv_apply, Pi.sub_apply]
  field_simp
  ring

end Time

namespace GluedLines

variable {S : DisorientedSmoothing} (G : GluedLines S.interval S.Circle)

/-- The interval that starts at the side `i.2` of the source `i.1`. -/
def interval (i : S.Source × Bool) (t : ℝ) : G.carrier :=
  if t < 1 then G.fst (i.1, startTime i.2 t) else G.snd ((S.interval i).1, 0)

theorem interval_of_lt (i : S.Source × Bool) {t : ℝ} (ht : t < 1) :
    G.interval i t = G.fst (i.1, startTime i.2 t) := if_pos ht

theorem interval_of_pos (i : S.Source × Bool) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    G.interval i t = G.snd ((S.interval i).1, finishTime (S.interval i).2 t) := by
  rcases ht'.lt_or_eq with h | rfl
  · have hr : 0 < t * (1 - t)⁻¹ := mul_pos ht (inv_pos.2 (sub_pos.2 h))
    rw [interval_of_lt G i h, G.fst_eq_snd_iff]
    refine ⟨mul_ne_zero (endSign_ne_zero _) hr.ne', (acrossEnd_endSign _ i hr).trans ?_⟩
    rw [mul_inv, inv_inv, mul_comm t⁻¹]
    rfl
  · simp [interval, finishTime]

theorem eventually_interval_start (i : S.Source × Bool) {t : ℝ} (ht : t < 1) :
    ∀ᶠ s in 𝓝[Icc 0 1] t, G.interval i s = G.fst (i.1, startTime i.2 s) :=
  nhdsWithin_le_nhds ((gt_mem_nhds ht).mono fun _ => G.interval_of_lt i)

theorem eventually_interval_finish (i : S.Source × Bool) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ s in 𝓝[Icc 0 1] t,
      G.interval i s = G.snd ((S.interval i).1, finishTime (S.interval i).2 s) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds ht)] with s hs hs'
  exact G.interval_of_pos i hs' hs.2

theorem contMDiffOn_interval (i : S.Source × Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (G.interval i) (Icc 0 1) := by
  intro t ht
  by_cases h : t < 1
  · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ (G.eventually_interval_start i h)
      (G.interval_of_lt i h)
    have h1 : ContDiffAt ℝ ∞ (startTime i.2) t := contDiffAt_const.mul
      (contDiffAt_id.mul ((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 h.ne')))
    exact ((G.isLocalDiffeomorph_fst i.1).contMDiff.contMDiffAt.comp t
      h1.contMDiffAt).contMDiffWithinAt
  · have h0 : 0 < t := one_pos.trans_le (not_lt.1 h)
    refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ (G.eventually_interval_finish i h0)
      (G.interval_of_pos i h0 ht.2)
    have h1 : ContDiffAt ℝ ∞ (finishTime (S.interval i).2) t := contDiffAt_const.mul
      ((contDiffAt_const.sub contDiffAt_id).mul (contDiffAt_id.inv h0.ne'))
    exact ((G.isLocalDiffeomorph_snd (S.interval i).1).contMDiff.contMDiffAt.comp t
      h1.contMDiffAt).contMDiffWithinAt

theorem velocity_start (i : S.Source × Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    @Eq (EuclideanSpace ℝ (Fin 1)) (G.curve.velocity (G.interval i) t)
      ((endSign i.2 * ((1 - t) ^ 2)⁻¹) •
        lineVelocity (fun u => G.fst (i.1, u)) (startTime i.2 t)) :=
  mfderivWithin_retime ⟨ht.1, ht.2.le⟩ (uniqueDiffOn_Icc one_pos t ⟨ht.1, ht.2.le⟩)
    (G.isLocalDiffeomorph_fst i.1) (hasDerivAt_startTime i.2 ht.2.ne)
    (G.eventually_interval_start i ht.2)

theorem velocity_inner (i : S.Source × Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    @Eq (EuclideanSpace ℝ (Fin 1)) (G.curve.velocity (G.interval i) t)
      (((1 - t) ^ 2)⁻¹ • G.direction (G.interval i t)) := by
  have hr : 0 < t * (1 - t)⁻¹ := mul_pos ht.1 (inv_pos.2 (sub_pos.2 ht.2))
  have h1 : (if 0 ≤ startTime i.2 t then (1 : ℝ) else -1) = endSign i.2 := by
    rw [startTime]
    cases i.2
    · simp [endSign, hr]
    · simp [endSign, hr.le]
  have h2 : endSign i.2 * endSign i.2 = 1 := by cases i.2 <;> norm_num [endSign]
  refine (G.velocity_start i (Ioo_subset_Ico_self ht)).trans ?_
  rw [G.interval_of_lt i ht.2, G.direction_fst, h1, smul_smul, mul_comm]

theorem velocity_zero (i : S.Source × Bool) :
    @Eq (EuclideanSpace ℝ (Fin 1)) (G.curve.velocity (G.interval i) 0)
      ((endSign i.2 * 1) • G.direction (G.interval i 0)) := by
  have h1 : startTime i.2 0 = 0 := by simp [startTime]
  refine (G.velocity_start i (left_mem_Ico.2 one_pos)).trans ?_
  rw [G.interval_of_lt i one_pos, G.direction_fst, h1]
  simp

theorem velocity_one (i : S.Source × Bool) :
    @Eq (EuclideanSpace ℝ (Fin 1)) (G.curve.velocity (G.interval i) 1)
      (-((endSign (S.interval i).2 * 1) • G.direction (G.interval i 1))) := by
  have h := mfderivWithin_retime (right_mem_Icc.2 zero_le_one)
    (uniqueDiffOn_Icc one_pos 1 (right_mem_Icc.2 zero_le_one))
    (G.isLocalDiffeomorph_snd (S.interval i).1) (hasDerivAt_finishTime (S.interval i).2 one_ne_zero)
    (G.eventually_interval_finish i one_pos)
  refine h.trans ?_
  rw [show G.interval i 1 = _ from if_neg (lt_irrefl 1), G.direction_snd,
    show finishTime (S.interval i).2 1 = 0 by simp [finishTime]]
  simp

theorem interval_notMem_marks (i : S.Source × Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.interval i t ∉ G.marks := fun h => by
  rw [G.interval_of_lt i ht.2] at h
  exact mul_ne_zero (endSign_ne_zero _) (mul_pos ht.1 (inv_pos.2 (sub_pos.2 ht.2))).ne'
    ((G.fst_mem_marks_iff _).1 h)

theorem interval_injective {i i' : S.Source × Bool} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : G.interval i t = G.interval i' t') : i = i' ∧ t = t' := by
  have hr : 0 < t * (1 - t)⁻¹ := mul_pos ht.1 (inv_pos.2 (sub_pos.2 ht.2))
  have hr' : 0 < t' * (1 - t')⁻¹ := mul_pos ht'.1 (inv_pos.2 (sub_pos.2 ht'.2))
  rw [G.interval_of_lt i ht.2, G.interval_of_lt i' ht'.2] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (G.injective_fst h)
  replace h2 : endSign i.2 * (t * (1 - t)⁻¹) = endSign i'.2 * (t' * (1 - t')⁻¹) := h2
  have h3 : i.2 = i'.2 := by
    have h4 := endSign_mul_pos_iff i.2 hr
    rw [h2, endSign_mul_pos_iff _ hr'] at h4
    exact (Bool.eq_iff_iff.2 h4).symm
  refine ⟨Prod.ext h1 h3, ?_⟩
  rw [h3] at h2
  have h4 := mul_left_cancel₀ (endSign_ne_zero _) h2
  have h5 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
  have h6 : 1 - t' ≠ 0 := (sub_pos.2 ht'.2).ne'
  field_simp at h4
  linarith

theorem exists_interval_eq {p : S.Source × ℝ} (hp : p.2 ≠ 0) :
    ∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, G.interval i t = G.fst p := by
  have h0 : 0 < |p.2| := abs_pos.2 hp
  have h1 : 0 < 1 + |p.2| := by positivity
  have h2 : |p.2| * (1 + |p.2|)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one h1]
    linarith
  refine ⟨(p.1, decide (0 < p.2)), |p.2| * (1 + |p.2|)⁻¹, ⟨by positivity, h2⟩, ?_⟩
  rw [G.interval_of_lt _ h2]
  refine congrArg G.fst (Prod.ext rfl ?_)
  show endSign _ * _ = _
  have h3 : |p.2| * (1 + |p.2|)⁻¹ * (1 - |p.2| * (1 + |p.2|)⁻¹)⁻¹ = |p.2| := by
    have h4 : 1 - |p.2| * (1 + |p.2|)⁻¹ = (1 + |p.2|)⁻¹ := by
      field_simp
      ring
    rw [h4, inv_inv]
    field_simp
  rw [h3, endSign_mul_abs]

/-- The parametrisation of the glued lines. -/
def parametrisation : G.curve.Parametrisation S where
  mark := Sum.elim (fun a => G.fst (a, 0)) fun b => G.snd (b, 0)
  circle c z := G.circle (c, z)
  interval := G.interval
  contMDiff_circle c := (G.isLocalDiffeomorph_circle c).contMDiff
  contMDiffOn_interval := G.contMDiffOn_interval
  interval_zero i := (G.interval_of_lt i one_pos).trans
    (congrArg (fun u => G.fst (i.1, u)) (by simp [startTime]))
  interval_one i := if_neg (lt_irrefl 1)
  bijective := by
    constructor
    · have hc : ∀ r (i : S.Source × Bool) (t : Ioo (0 : ℝ) 1), G.circle r ≠ G.interval i t :=
        fun r i t h => G.fst_ne_circle _ r (h.trans (G.interval_of_lt i t.2.2)).symm
      rintro (m | ⟨c, z⟩ | ⟨i, t⟩) (m' | ⟨c', z'⟩ | ⟨i', t'⟩) h
      · exact congrArg _ (G.injective_marks h)
      · exact absurd ⟨m, h⟩ (G.circle_notMem_marks (c', z'))
      · exact absurd ⟨m, h⟩ (G.interval_notMem_marks i' t'.2)
      · exact absurd ⟨m', h.symm⟩ (G.circle_notMem_marks (c, z))
      · exact congrArg _ (congrArg _ (G.injective_circle h))
      · exact absurd h (hc _ i' t')
      · exact absurd ⟨m', h.symm⟩ (G.interval_notMem_marks i t.2)
      · exact absurd h.symm (hc _ i t)
      · obtain ⟨rfl, h2⟩ := G.interval_injective t.2 t'.2 h
        rw [Subtype.ext h2]
    · intro x
      obtain ⟨p, rfl⟩ | ⟨b, rfl⟩ | ⟨r, rfl⟩ := G.cover x
      · by_cases hp : p.2 = 0
        · exact ⟨.inl (.inl p.1), congrArg (fun u => G.fst (p.1, u)) hp.symm⟩
        · obtain ⟨i, t, ht, h⟩ := G.exists_interval_eq hp
          exact ⟨.inr (.inr (i, ⟨t, ht⟩)), h⟩
      · exact ⟨.inl (.inr b), rfl⟩
      · exact ⟨.inr (.inl r), rfl⟩
  isPositive_circle c t := by
    have h := G.isPositive_curve (G.circle_notMem_marks (c, Circle.exp t)) one_pos
    rw [one_smul, G.direction_circle] at h
    exact h
  isPositive_interval i t ht := by
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => G.curve.IsPositive (G.interval i t) v)
      (G.velocity_inner i ht)).mpr
        (G.isPositive_curve (G.interval_notMem_marks i ht) (inv_pos.2 (pow_pos (sub_pos.2 ht.2) 2)))
  pointsToSide_start i := by
    have h1 : G.interval i 0 ∈ G.marks := by
      rw [G.interval_of_lt i one_pos]
      exact (G.fst_mem_marks_iff _).2 (by simp [startTime])
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 1) =>
      G.curve.PointsToSide (G.interval i 0) v i.2) (G.velocity_zero i)).mpr
        (G.pointsToSide_curve h1 i.2 one_pos)
  pointsToSide_finish i := by
    have h1 : G.interval i 1 ∈ G.marks := by
      rw [show G.interval i 1 = _ from if_neg (lt_irrefl 1)]
      exact (G.snd_mem_marks_iff _).2 rfl
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 1) =>
      G.curve.PointsToSide (G.interval i 1) v (S.interval i).2)
        (neg_eq_iff_eq_neg.2 (G.velocity_one i))).mpr (G.pointsToSide_curve h1 _ one_pos)

end GluedLines

/-- **Every type is the type of a closed disoriented one-manifold.** -/
theorem DisorientedCurve.exists_hasType (S : DisorientedSmoothing) :
    ∃ X : DisorientedCurve, X.HasType S := by
  obtain ⟨G⟩ := nonempty_gluedLines S.interval S.Circle
  exact ⟨G.curve, ⟨G.parametrisation⟩⟩

end ClarkMorrisonWalker
