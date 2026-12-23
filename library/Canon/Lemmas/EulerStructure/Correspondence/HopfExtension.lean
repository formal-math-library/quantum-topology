/-
Removing the zeros of a map whose signs add up to zero.
-/
import Canon.Lemmas.EulerStructure.Correspondence.FramePath
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.UrysohnsLemma

/-!
# Removing zeros of algebraic number zero

Two zeros of a map of a finite-dimensional space to itself, at which the derivatives are invertible
with determinants of opposite signs, can be removed by changing the map near the segment between
them, when it has no other zeros there.  Near the segment the map is deformed to a model, given by
frames along the segment, which is nowhere a positive multiple of its direction off the segment.
Removing the closest pairs one after the other, one gets Hopf's theorem: when the signs of the zeros
in a ball add up to zero, they can all be removed by a change away from the boundary.

## Main results

* `EulerVect.exists_cancel`: the removal of two zeros.
* `EulerVect.exists_forall_ne_zero`: the zeros in a convex open set.
* `EulerVect.exists_forall_ne_zero_closedBall`: the zeros in a ball.
-/

open Set Module Filter Metric
open scoped Topology

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of a continuous family of linear maps and a function vanishing at a point is
differentiable there when the function is. -/
theorem hasFDerivAt_clm_apply {c : E → E →L[ℝ] E} {u : E → E} {u' : E →L[ℝ] E} {p : E}
    (hc : ContinuousAt c p) (hu : HasFDerivAt u u' p) (hp : u p = 0) :
    HasFDerivAt (fun x => c x (u x)) ((c p).comp u') p := by
  have h1 : (fun x => (c x - c p) (u x)) =o[𝓝 p] fun x => x - p := by
    have h2 : (fun x => c x - c p) =o[𝓝 p] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hc)
    have h3 : u =O[𝓝 p] fun x => x - p := by simpa [hp] using hu.isBigO_sub
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans_isLittleO
      ((h2.norm_left.mul_isBigO h3.norm_norm).trans_isBigO (by simpa using
        (Asymptotics.isBigO_refl _ _).norm_left))
    rw [one_mul, norm_mul, norm_norm, norm_norm]
    exact (c x - c p).le_opNorm (u x)
  have h4 : (fun x => c p (u x - u p - u' (x - p))) =o[𝓝 p] fun x => x - p :=
    (ContinuousLinearMap.isBigO_comp (c p) _ _).trans_isLittleO hu.isLittleO
  refine HasFDerivAt.of_isLittleO ((h1.add h4).congr_left fun x => ?_)
  simp [hp]

/-- Near a common zero of two maps with the same invertible derivative, the segments between their
values do not contain `0`. -/
theorem eventually_segment_ne_zero [FiniteDimensional ℝ E] {F P : E → E} {A : E →L[ℝ] E} {p : E}
    (hF : HasFDerivAt F A p) (hP : HasFDerivAt P A p) (hF0 : F p = 0) (hP0 : P p = 0)
    (hA : A.det ≠ 0) :
    ∀ᶠ x in 𝓝 p, ∀ β ∈ Icc (0 : ℝ) 1, (1 - β) • F x + β • P x = 0 → x = p := by
  obtain ⟨K, hK, hanti⟩ := (A : E →ₗ[ℝ] E).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (LinearMap.equivOfDetNeZero _ hA).injective)
  have hK' : 0 < (K : ℝ) := hK
  have hbound : ∀ v : E, ‖v‖ ≤ K * ‖A v‖ := fun v => by
    simpa using hanti.le_mul_dist v 0
  filter_upwards [hF.isLittleO.def (show 0 < (2 * K : ℝ)⁻¹ by positivity),
    hP.isLittleO.def (show 0 < (2 * K : ℝ)⁻¹ by positivity)] with x h1 h2 β hβ h3
  rw [hF0, sub_zero] at h1
  rw [hP0, sub_zero] at h2
  have h4 : A (x - p) = -((1 - β) • (F x - A (x - p)) + β • (P x - A (x - p))) := by
    have : (1 - β) • (F x - A (x - p)) + β • (P x - A (x - p)) =
        ((1 - β) • F x + β • P x) - A (x - p) := by module
    rw [this, h3, zero_sub, neg_neg]
  have h5 : ‖A (x - p)‖ ≤ (2 * K : ℝ)⁻¹ * ‖x - p‖ := by
    rw [h4, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ.1, Real.norm_of_nonneg (sub_nonneg.2 hβ.2)]
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hβ.2)
    have := mul_le_mul_of_nonneg_left h2 hβ.1
    linarith
  have h6 := (hbound (x - p)).trans (mul_le_mul_of_nonneg_left h5 hK'.le)
  have h7 : (K : ℝ) * ((2 * K : ℝ)⁻¹ * ‖x - p‖) = ‖x - p‖ / 2 := by
    field_simp
  rw [h7] at h6
  have h8 := norm_nonneg (x - p)
  exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

/-- Near a point where two continuous maps have the same nonzero value, the segments between their
values do not contain `0`. -/
theorem eventually_segment_ne_zero_of_eq {F P : E → E} {z : E} (hF : ContinuousAt F z)
    (hP : ContinuousAt P z) (hFP : F z = P z) (hz : F z ≠ 0) :
    ∀ᶠ x in 𝓝 z, ∀ β ∈ Icc (0 : ℝ) 1, (1 - β) • F x + β • P x ≠ 0 := by
  have hz' : 0 < ‖F z‖ := norm_pos_iff.2 hz
  filter_upwards [hF (Metric.ball_mem_nhds _ hz'), hP (Metric.ball_mem_nhds _ (hFP ▸ hz'))]
    with x h1 h2 β hβ h3
  rw [← hFP] at h2
  have h4 := (convex_ball (F z) ‖F z‖) h1 h2 (sub_nonneg.2 hβ.2) hβ.1 (by ring)
  rw [h3, Metric.mem_ball, dist_zero_left] at h4
  exact lt_irrefl _ h4

/-- A path in a vector space with two zeros, divided by the distance from them. -/
theorem exists_eq_min_smul {f : ℝ → E} (hf : Continuous f) {a b : E} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (ha : HasDerivAt f a 0) (hb : HasDerivAt f b 1) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = a ∧ u 1 = -b ∧ ∀ t, f t = min t (1 - t) • u t := by
  refine ⟨fun t => if t ≤ 1 / 2 then dslope f 0 t else -dslope f 1 t, ?_, ?_, ?_, fun t => ?_⟩
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht => ?_
    · exact continuousOn_univ.1 ((continuousOn_dslope univ_mem).2
        ⟨hf.continuousOn, ha.differentiableAt⟩)
    · exact (continuousOn_univ.1 ((continuousOn_dslope univ_mem).2
        ⟨hf.continuousOn, hb.differentiableAt⟩)).neg
    · obtain rfl : t = 1 / 2 := ht
      have h2 := sub_smul_dslope f 0 (1 / 2)
      have h3 := sub_smul_dslope f 1 (1 / 2)
      rw [h0] at h2
      rw [h1, ← h2] at h3
      have h4 : (1 / 2 : ℝ) • (dslope f 0 (1 / 2) + dslope f 1 (1 / 2)) = 0 := by
        have : (1 / 2 : ℝ) • (dslope f 0 (1 / 2) + dslope f 1 (1 / 2)) =
          (1 / 2 - 0 : ℝ) • dslope f 0 (1 / 2) - (1 / 2 - 1 : ℝ) • dslope f 1 (1 / 2) := by module
        rw [this, h3]
        simp
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h4).resolve_left (by norm_num))
  · simp [ha.deriv]
  · simp only
    rw [if_neg (by norm_num), dslope_same, hb.deriv]
  · by_cases ht : t ≤ 1 / 2
    · simp only [if_pos ht]
      rw [min_eq_left (by linarith)]
      simpa [h0] using (sub_smul_dslope f 0 t).symm
    · simp only [if_neg ht]
      rw [min_eq_right (by linarith), smul_neg, ← neg_smul, neg_sub]
      simp [h1]

variable [FiniteDimensional ℝ E]

/-- A model of a map near the segment between two zeros, with invertible derivatives of opposite
orientation: the model has the same values on the segment and the same derivatives at its ends,
and it is a positive multiple of a continuous field of directions on the segment only. -/
theorem exists_segmentModel {F : E → E} (hF : Continuous F) {p e : E} {A B : E →L[ℝ] E}
    (hA : HasFDerivAt F A p) (hB : HasFDerivAt F B (p + e)) (hp : F p = 0) (hq : F (p + e) = 0)
    (hAB : A.det * B.det < 0)
    (hseg : ∀ x ∈ segment ℝ p (p + e), F x = 0 → x = p ∨ x = p + e) :
    ∃ P w : E → E, Continuous P ∧ Continuous w ∧ HasFDerivAt P A p ∧ HasFDerivAt P B (p + e) ∧
      (∀ x ∈ segment ℝ p (p + e), F x = P x) ∧
      ∀ x, ∀ c > (0 : ℝ), P x = c • w x → x ∈ segment ℝ p (p + e) ∧ c < 1 := by
  have hA0 : A.det ≠ 0 := left_ne_zero_of_mul hAB.ne
  have hB0 : B.det ≠ 0 := right_ne_zero_of_mul hAB.ne
  have he : e ≠ 0 := by
    rintro rfl
    rw [add_zero] at hB
    rw [hA.unique hB] at hAB
    exact absurd hAB (not_lt.2 (mul_self_nonneg _))
  have hinj : ∀ {C : E →L[ℝ] E}, C.det ≠ 0 → ∀ {v : E}, C v = 0 → v = 0 := fun hC v hv =>
    (LinearMap.equivOfDetNeZero _ hC).injective (by simpa using hv)
  have hmem : ∀ x, x ∈ segment ℝ p (p + e) ↔ ∃ t ∈ Icc (0 : ℝ) 1, p + t • e = x := fun x => by
    rw [segment_eq_image']
    simp
  -- a coordinate along the segment
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ e = 1 := by
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ e (norm_ne_zero_iff.2 he)
    exact ⟨‖e‖⁻¹ • φ, by simp [hφ, norm_ne_zero_iff.2 he]⟩
  -- the values on the segment, divided by the distance from its ends
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  obtain ⟨u, huc, hu0, hu1, hlu⟩ := exists_eq_min_smul (f := fun t : ℝ => F (p + t • e))
    (by fun_prop) (by simp [hp]) (by simp [hq])
    (HasFDerivAt.comp_hasDerivAt (l := F) (l' := A) 0 (by simpa using hA) (hline 0))
    (HasFDerivAt.comp_hasDerivAt (l := F) (l' := B) 1 (by simpa using hB) (hline 1))
  have hune : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ 0 := fun t ht h0 => by
    rcases hseg _ ((hmem _).2 ⟨t, ht, rfl⟩) (by rw [hlu, h0, smul_zero]) with h | h
    · obtain rfl : t = 0 := (smul_eq_zero.1 (add_eq_left.1 h)).resolve_right he
      exact he (hinj hA0 (hu0 ▸ h0))
    · have h2 : (t - 1) • e = 0 := by
        rw [sub_smul, one_smul, add_left_cancel h, sub_self]
      obtain rfl : t = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right he)
      exact he (hinj hB0 (neg_eq_zero.1 (hu1 ▸ h0)))
  -- frames along the segment, which agree with the derivatives at the ends up to a reflection
  set r : E →L[ℝ] E := ((2 : ℝ) • ℓ).smulRight e - ContinuousLinearMap.id ℝ E with hr
  have hre : ∀ v, r v = (2 * ℓ v) • e - v := fun v => by simp [hr]
  have hrr : (A.comp r).comp r = A := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, hre]
    congr 1
    simp only [map_sub, map_smul, hℓ, smul_eq_mul, mul_one]
    module
  have hdet : 0 < (A.comp r).det * (-B).det := by
    have h1 : (A.comp r).det = A.det * r.det := LinearMap.det_comp _ _
    have h2 : (-B).det = (-1) ^ finrank ℝ E * B.det := by
      rw [← neg_one_smul ℝ B]
      exact LinearMap.det_smul _ _
    have h3 : r.det = (-1) ^ finrank ℝ E * (-1) := by
      have h4 : r.toLinearMap =
          (-1 : ℝ) • LinearMap.transvection ℓ.toLinearMap ((-2 : ℝ) • e) := by
        ext v
        simp only [LinearMap.smul_apply, LinearMap.transvection.apply]
        show r v = (-1 : ℝ) • (v + ℓ v • (-2 : ℝ) • e)
        rw [hre]
        module
      show LinearMap.det r.toLinearMap = _
      rw [h4, LinearMap.det_smul, LinearMap.transvection.det]
      congr 1
      show 1 + ℓ ((-2 : ℝ) • e) = -1
      rw [map_smul, hℓ]
      norm_num
    have h5 : ((-1 : ℝ) ^ finrank ℝ E) * (-1) ^ finrank ℝ E = 1 := by
      rw [← mul_pow]
      simp
    have h6 : A.det * ((-1) ^ finrank ℝ E * -1) * ((-1) ^ finrank ℝ E * B.det) =
        -(A.det * B.det) := by linear_combination (-(A.det * B.det)) * h5
    rw [h1, h2, h3, h6]
    exact neg_pos.2 hAB
  obtain ⟨g, hg, hg0, hg1, hgdet, hgu⟩ := exists_framePath huc.continuousOn hune
    (e := e) (A := A.comp r) (B := -B) (by
      rw [hu0]
      show A (r e) = A e
      rw [hre, hℓ]
      congr 1
      module) (by rw [hu1]; rfl) hdet
  -- the model
  set τ : E → ℝ := fun x => ℓ (x - p) with hτ
  have hτc : Continuous τ := by fun_prop
  have hτe : ∀ t : ℝ, τ (p + t • e) = t := fun t => by simp [hτ, hℓ]
  have hτp : τ p = 0 := by simp [hτ]
  have hτq : τ (p + e) = 1 := by simp [hτ, hℓ]
  set S : E → E := fun x => min (τ x) (1 - τ x) • e - (x - p - τ x • e) with hS
  have hSp : HasFDerivAt S r p := by
    have h1 : HasFDerivAt (fun x => r (x - p)) r p := by
      have := r.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
      rwa [ContinuousLinearMap.comp_id] at this
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hτc.continuousAt.eventually (gt_mem_nhds (show τ p < 1 / 2 by
      rw [hτp]; norm_num))] with x hx
    simp only [hS, hre]
    rw [min_eq_left (by linarith)]
    module
  have hSq : HasFDerivAt S (-ContinuousLinearMap.id ℝ E) (p + e) := by
    have h1 : HasFDerivAt (fun x => -(x - (p + e))) (-ContinuousLinearMap.id ℝ E) (p + e) :=
      ((hasFDerivAt_id (p + e)).sub_const (p + e)).neg
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hτc.continuousAt.eventually (lt_mem_nhds (show 1 / 2 < τ (p + e) by
      rw [hτq]; norm_num))] with x hx
    simp only [hS]
    rw [min_eq_right (by linarith)]
    module
  refine ⟨fun x => g (τ x) (S x), fun x => g (τ x) e, (hg.comp hτc).clm_apply (by fun_prop),
    (hg.comp hτc).clm_apply continuous_const, ?_, ?_, fun x hx => ?_, fun x c hc hx => ?_⟩
  · have := hasFDerivAt_clm_apply (c := fun x => g (τ x)) (hg.comp hτc).continuousAt hSp
      (by simp [hS, hτp])
    rwa [hτp, hg0, hrr] at this
  · have := hasFDerivAt_clm_apply (c := fun x => g (τ x)) (hg.comp hτc).continuousAt hSq
      (by simp [hS, hτq])
    rw [hτq, hg1] at this
    convert this using 1
    ext v
    simp
  · obtain ⟨t, ht, rfl⟩ := (hmem x).1 hx
    have h1 : S (p + t • e) = min t (1 - t) • e := by
      simp only [hS, hτe]
      simp
    simp only [h1, hτe, map_smul, hgu t ht]
    exact hlu t
  · have h5 : S x = c • e := by
      refine sub_eq_zero.1 (hinj (hgdet (τ x)) ?_)
      rw [map_sub, map_smul, sub_eq_zero]
      exact hx
    have h6 : min (τ x) (1 - τ x) = c := by
      have := congrArg ℓ h5
      simp only [hS, map_sub, map_smul, hℓ, smul_eq_mul, mul_one] at this
      have h7 : ℓ x - ℓ p = τ x := by simp [hτ]
      linarith
    have h8 : τ x ∈ Ioo (0 : ℝ) 1 := by
      have := lt_min_iff.1 (hc.trans_eq h6.symm)
      exact ⟨this.1, by linarith [this.2]⟩
    have h9 : p + τ x • e = x := by
      have h10 : x - p - τ x • e = min (τ x) (1 - τ x) • e - S x := by
        simp only [hS]
        abel
      rw [h5, h6, sub_self, sub_sub, sub_eq_zero] at h10
      exact h10.symm
    exact ⟨(hmem x).2 ⟨τ x, ⟨h8.1.le, h8.2.le⟩, h9⟩, h6 ▸ (min_le_left _ _).trans_lt h8.2⟩

/-- **Two zeros of opposite signs cancel.**  Two zeros of a map, with invertible derivatives of
opposite orientation and no other zero on the segment between them, are removed by a change of the
map near the segment. -/
theorem exists_cancel {F : E → E} (hF : Continuous F) {p q : E} {A B : E →L[ℝ] E}
    (hA : HasFDerivAt F A p) (hB : HasFDerivAt F B q) (hp : F p = 0) (hq : F q = 0)
    (hAB : A.det * B.det < 0) (hseg : ∀ x ∈ segment ℝ p q, F x = 0 → x = p ∨ x = q) {O : Set E}
    (hO : IsOpen O) (hpqO : segment ℝ p q ⊆ O) :
    ∃ (F' : E → E) (K : Set E), Continuous F' ∧ IsCompact K ∧ K ⊆ O ∧ p ∈ K ∧ q ∈ K ∧
      (∀ x ∉ K, F' x = F x) ∧ ∀ x ∈ K, F' x ≠ 0 := by
  obtain ⟨P, w, hPc, hwc, hPA, hPB, hPF, hPw⟩ : ∃ P w : E → E, Continuous P ∧ Continuous w ∧
      HasFDerivAt P A p ∧ HasFDerivAt P B q ∧ (∀ x ∈ segment ℝ p q, F x = P x) ∧
      ∀ x, ∀ c > (0 : ℝ), P x = c • w x → x ∈ segment ℝ p q ∧ c < 1 := by
    obtain ⟨e, rfl⟩ : ∃ e, q = p + e := ⟨q - p, by abel⟩
    exact exists_segmentModel hF hA hB hp hq hAB hseg
  have hpK : p ∈ segment ℝ p q := left_mem_segment _ _ _
  have hqK : q ∈ segment ℝ p q := right_mem_segment _ _ _
  have hnear : ∀ z ∈ segment ℝ p q, ∀ᶠ x in 𝓝 z, ∀ β ∈ Icc (0 : ℝ) 1,
      (1 - β) • F x + β • P x = 0 → x = p ∨ x = q := fun z hz => by
    by_cases h0 : F z = 0
    · rcases hseg _ hz h0 with rfl | rfl
      · filter_upwards [eventually_segment_ne_zero hA hPA hp (hPF z hz ▸ hp)
          (left_ne_zero_of_mul hAB.ne)] with x hx β hβ h1 using .inl (hx β hβ h1)
      · filter_upwards [eventually_segment_ne_zero hB hPB hq (hPF z hz ▸ hq)
          (right_ne_zero_of_mul hAB.ne)] with x hx β hβ h1 using .inr (hx β hβ h1)
    · filter_upwards [eventually_segment_ne_zero_of_eq hF.continuousAt hPc.continuousAt
        (hPF z hz) h0] with x hx β hβ h1 using absurd h1 (hx β hβ)
  -- the change, in a compact neighbourhood of the segment
  have hcomp : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨K, hK, hsegK, hKO⟩ := exists_compact_between hcomp
    (hO.inter (isOpen_interior (s := {x | ∀ β ∈ Icc (0 : ℝ) 1,
      (1 - β) • F x + β • P x = 0 → x = p ∨ x = q})))
    fun z hz => ⟨hpqO hz, mem_interior_iff_mem_nhds.2 (hnear z hz)⟩
  obtain ⟨h, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := K)).isClosed_compl hcomp.isClosed
    (disjoint_compl_left_iff_subset.2 hsegK)
  refine ⟨fun x => (1 - min 1 (2 * h x)) • F x + min 1 (2 * h x) • P x -
    max 0 (2 * h x - 1) • w x, K, ?_, hK, fun x hx => (hKO hx).1,
    interior_subset (hsegK hpK), interior_subset (hsegK hqK), fun x hx => ?_, fun x hx h2 => ?_⟩
  · have := h.continuous
    fun_prop
  · have : h x = 0 := h0 fun hx' => hx (interior_subset hx')
    simp [this]
  · rcases le_or_gt (h x) (1 / 2) with hx2 | hx2
    · have h3 : max 0 (2 * h x - 1) = 0 := max_eq_left (by linarith)
      simp only [h3, zero_smul, sub_zero] at h2
      have h5 : h x = 1 := by
        rcases interior_subset (hKO hx).2 _ ⟨le_min zero_le_one (by linarith [(h01 x).1]),
          min_le_left _ _⟩ h2 with rfl | rfl
        · exact h1 hpK
        · exact h1 hqK
      linarith
    · have h3 : max 0 (2 * h x - 1) = 2 * h x - 1 := max_eq_right (by linarith)
      have h4 : min 1 (2 * h x) = 1 := min_eq_left (by linarith)
      simp only [h3, h4, sub_self, zero_smul, zero_add, one_smul] at h2
      obtain ⟨h5, h6⟩ := hPw x _ (by linarith) (sub_eq_zero.1 h2)
      have h7 : h x = 1 := h1 h5
      linarith

/-- Zeros in a convex open set, with invertible derivatives whose signs add up to zero, are removed
by a change of the map in a compact subset. -/
theorem exists_forall_ne_zero {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (Z : Finset E)
    {F : E → E} (hF : Continuous F) (hZΩ : ∀ z ∈ Z, z ∈ Ω) (hZ : ∀ x ∈ Ω, F x = 0 ↔ x ∈ Z)
    (hd : ∀ z ∈ Z, DifferentiableAt ℝ F z) (hdet : ∀ z ∈ Z, (fderiv ℝ F z).det ≠ 0)
    (hsum : ∑ z ∈ Z, (SignType.sign (fderiv ℝ F z).det : ℤ) = 0) :
    ∃ (F' : E → E) (K : Set E), Continuous F' ∧ IsCompact K ∧ K ⊆ Ω ∧ (∀ x ∉ K, F' x = F x) ∧
      ∀ x ∈ Ω, F' x ≠ 0 := by
  classical
  induction hn : Z.card using Nat.strong_induction_on generalizing Z F with
  | _ n ih =>
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact ⟨F, ∅, hF, isCompact_empty, empty_subset _, fun _ _ => rfl, fun x hx h => by
        simpa using (hZ x hx).1 h⟩
    have hsign : ∀ a : ℝ, a ≠ 0 → (SignType.sign a : ℤ) = 1 ∧ 0 < a ∨
        (SignType.sign a : ℤ) = -1 ∧ a < 0 := fun a ha => by
      rcases lt_or_gt_of_ne ha with h | h
      · exact .inr ⟨by simp [sign_neg h], h⟩
      · exact .inl ⟨by simp [sign_pos h], h⟩
    have hne : ∀ z ∈ Z, (SignType.sign (fderiv ℝ F z).det : ℤ) ≠ 0 := fun z hz => by
      rcases hsign _ (hdet z hz) with h | h <;> simp [h.1]
    obtain ⟨p₀, hp₀, hp₀'⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hsum
      ⟨z₀, hz₀, hne z₀ hz₀⟩
    obtain ⟨q₀, hq₀, hq₀'⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
      (fun z => -(SignType.sign (fderiv ℝ F z).det : ℤ))
      (by rw [Finset.sum_neg_distrib, hsum, neg_zero]) ⟨z₀, hz₀, neg_ne_zero.2 (hne z₀ hz₀)⟩
    -- the closest pair of zeros of opposite signs
    obtain ⟨⟨p, q⟩, hpq, hmin⟩ := Finset.exists_min_image ((Z ×ˢ Z).filter fun z =>
      0 < (fderiv ℝ F z.1).det ∧ (fderiv ℝ F z.2).det < 0) (fun z => dist z.1 z.2)
      ⟨(p₀, q₀), by
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hp₀, hq₀⟩, ?_, ?_⟩
        · rcases hsign _ (hdet p₀ hp₀) with h | h
          · exact h.2
          · rw [h.1] at hp₀'
            norm_num at hp₀'
        · rcases hsign _ (hdet q₀ hq₀) with h | h
          · rw [h.1] at hq₀'
            norm_num at hq₀'
          · exact h.2⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hpq hmin
    obtain ⟨⟨hpZ, hqZ⟩, hp, hq⟩ := hpq
    have hsegΩ : segment ℝ p q ⊆ Ω := hΩc.segment_subset (hZΩ p hpZ) (hZΩ q hqZ)
    have hseg : ∀ x ∈ segment ℝ p q, x ∈ Z → x = p ∨ x = q := fun x hx hxZ => by
      by_contra! h
      have hd := dist_add_dist_of_mem_segment hx
      have h1 := dist_pos.2 h.1
      have h2 := dist_pos.2 h.2
      rw [dist_comm x p] at h1
      rcases lt_or_gt_of_ne (hdet x hxZ) with h3 | h3
      · have := hmin (p, x) ⟨⟨hpZ, hxZ⟩, hp, h3⟩
        simp only at this
        linarith
      · have := hmin (x, q) ⟨⟨hxZ, hqZ⟩, h3, hq⟩
        simp only at this
        linarith
    have hpq : q ≠ p := by
      rintro rfl
      exact lt_asymm hp hq
    obtain ⟨F₁, K₁, hF₁, hK₁, hK₁O, hpK, hqK, heq, hne₁⟩ := exists_cancel hF (hd p hpZ).hasFDerivAt
      (hd q hqZ).hasFDerivAt ((hZ p (hZΩ p hpZ)).2 hpZ) ((hZ q (hZΩ q hqZ)).2 hqZ)
      (mul_neg_of_pos_of_neg hp hq) (fun x hx h => hseg x hx ((hZ x (hsegΩ hx)).1 h))
      (hΩ.inter ((Z.erase p).erase q).finite_toSet.isClosed.isOpen_compl) fun x hx =>
        ⟨hsegΩ hx, fun h => by
          have h1 := Finset.mem_erase.1 (Finset.mem_coe.1 h)
          have h2 := Finset.mem_erase.1 h1.2
          exact (hseg x hx h2.2).elim h2.1 h1.1⟩
    have hmem : ∀ z ∈ (Z.erase p).erase q, z ∈ Z ∧ z ∉ K₁ := fun z hz =>
      ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz), fun h => (hK₁O h).2 hz⟩
    have hloc : ∀ z ∈ (Z.erase p).erase q, F₁ =ᶠ[𝓝 z] F := fun z hz =>
      Filter.mem_of_superset (hK₁.isClosed.isOpen_compl.mem_nhds (hmem z hz).2) heq
    have hqZ' : q ∈ Z.erase p := Finset.mem_erase.2 ⟨hpq, hqZ⟩
    have hcard : ((Z.erase p).erase q).card < n := by
      rw [← hn]
      exact (Finset.card_erase_lt_of_mem hqZ').trans (Finset.card_erase_lt_of_mem hpZ)
    have hZ₁ : ∀ x ∈ Ω, F₁ x = 0 ↔ x ∈ (Z.erase p).erase q := fun x hx => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hxK : x ∉ K₁ := fun hx' => hne₁ x hx' h
        exact Finset.mem_erase.2 ⟨fun h' => hxK (h' ▸ hqK), Finset.mem_erase.2
          ⟨fun h' => hxK (h' ▸ hpK), (hZ x hx).1 (by rw [← heq x hxK, h])⟩⟩
      · rw [heq x (hmem x h).2]
        exact (hZ x hx).2 (hmem x h).1
    have hsum₁ : ∑ z ∈ (Z.erase p).erase q, (SignType.sign (fderiv ℝ F₁ z).det : ℤ) = 0 := by
      rw [Finset.sum_congr rfl fun z hz => by rw [(hloc z hz).fderiv_eq]]
      have h1 := Finset.add_sum_erase Z
        (fun z => (SignType.sign (fderiv ℝ F z).det : ℤ)) hpZ
      have h2 := Finset.add_sum_erase (Z.erase p)
        (fun z => (SignType.sign (fderiv ℝ F z).det : ℤ)) hqZ'
      simp only [sign_pos hp, sign_neg hq] at h1 h2
      rw [hsum, ← h2] at h1
      simpa using h1
    obtain ⟨F', K, hF', hK, hKΩ, heq', hne'⟩ := ih _ hcard ((Z.erase p).erase q) hF₁
      (fun z hz => hZΩ z (hmem z hz).1) hZ₁
      (fun z hz => (hd z (hmem z hz).1).congr_of_eventuallyEq (hloc z hz))
      (fun z hz => by
        rw [(hloc z hz).fderiv_eq]
        exact hdet z (hmem z hz).1) hsum₁ rfl
    exact ⟨F', K₁ ∪ K, hF', hK₁.union hK, union_subset (fun x hx => (hK₁O hx).1) hKΩ,
      fun x hx => (heq' x fun h => hx (.inr h)).trans (heq x fun h => hx (.inl h)), hne'⟩

/-- **Hopf's extension theorem.**  A map of a closed ball without zeros on the boundary, whose zeros
have invertible derivatives with signs adding up to zero, can be changed away from the boundary so
as to have no zeros. -/
theorem exists_forall_ne_zero_closedBall {c : E} {r : ℝ} (hr : 0 < r) {F : E → E}
    (hF : ContinuousOn F (closedBall c r)) (hS : ∀ x ∈ sphere c r, F x ≠ 0)
    (hd : ∀ x ∈ ball c r, F x = 0 → DifferentiableAt ℝ F x ∧ (fderiv ℝ F x).det ≠ 0)
    (hsum : ∑ᶠ x ∈ ball c r ∩ F ⁻¹' {0}, (SignType.sign (fderiv ℝ F x).det : ℤ) = 0) :
    ∃ F' : E → E, ContinuousOn F' (closedBall c r) ∧ (∀ x ∈ closedBall c r, F' x ≠ 0) ∧
      ∃ K ⊆ ball c r, IsCompact K ∧ ∀ x ∉ K, F' x = F x := by
  classical
  -- the map is extended to the space along the retraction onto the ball
  set ρ : E → E := fun x => c + (r / max r ‖x - c‖) • (x - c) with hρ
  have hmax : ∀ x : E, 0 < max r ‖x - c‖ := fun x => lt_max_of_lt_left hr
  have hρc : Continuous ρ := by
    have : Continuous fun x : E => r / max r ‖x - c‖ :=
      continuous_const.div (by fun_prop) fun x => (hmax x).ne'
    fun_prop
  have hρm : ∀ x, ρ x ∈ closedBall c r := fun x => by
    rw [mem_closedBall, dist_eq_norm]
    simp only [hρ, add_sub_cancel_left, norm_smul]
    rw [Real.norm_of_nonneg (div_nonneg hr.le (hmax x).le), div_mul_eq_mul_div,
      div_le_iff₀ (hmax x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hρe : ∀ x ∈ closedBall c r, ρ x = x := fun x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx
    simp [hρ, max_eq_left hx, hr.ne']
  set F₀ : E → E := fun x => F (ρ x) with hF₀
  have hF₀c : Continuous F₀ := hF.comp_continuous hρc hρm
  have hF₀e : ∀ x ∈ closedBall c r, F₀ x = F x := fun x hx => by simp only [hF₀, hρe x hx]
  have hloc : ∀ x ∈ ball c r, F₀ =ᶠ[𝓝 x] F := fun x hx =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy => hF₀e y (ball_subset_closedBall hy)
  -- there are finitely many zeros
  have hfin : (ball c r ∩ F ⁻¹' {0}).Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall c r) (inter_subset_left.trans ball_subset_closedBall)
    have hx0 : F x = 0 := by
      rw [← hF₀e x hx]
      refine (isClosed_singleton.preimage hF₀c).closure_subset_iff.2 (fun y hy => ?_)
        (mem_closure_iff_clusterPt.2 hacc.clusterPt)
      exact (hF₀e y (ball_subset_closedBall hy.1)).trans hy.2
    have hxb : x ∈ ball c r := by
      rcases (mem_closedBall.1 hx).lt_or_eq with h | h
      · exact h
      · exact absurd hx0 (hS x h)
    have h1 := (hd x hxb hx0).1.hasFDerivAt.eventually_ne (c := 0)
      ((LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot.2
        (LinearMap.equivOfDetNeZero _ (hd x hxb hx0).2).injective)).imp fun _ h => h.2)
    obtain ⟨y, ⟨hy, hy'⟩, hy''⟩ := ((accPt_iff_frequently.1 hacc).and_eventually
      (eventually_nhdsWithin_iff.1 h1)).exists
    exact hy'' hy hy'.2
  obtain ⟨F', K, hF', hK, hKb, heq, hne⟩ := exists_forall_ne_zero isOpen_ball (convex_ball c r)
    hfin.toFinset hF₀c (fun z hz => (hfin.mem_toFinset.1 hz).1)
    (fun x hx => by
      rw [hfin.mem_toFinset, hF₀e x (ball_subset_closedBall hx)]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩)
    (fun z hz => by
      rw [hfin.mem_toFinset] at hz
      exact (hd z hz.1 hz.2).1.congr_of_eventuallyEq (hloc z hz.1))
    (fun z hz => by
      rw [hfin.mem_toFinset] at hz
      rw [(hloc z hz.1).fderiv_eq]
      exact (hd z hz.1 hz.2).2)
    (by
      rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun z hz => by
        rw [(hloc z (hfin.mem_toFinset.1 hz).1).fderiv_eq])
  have hF'e : ∀ x ∈ closedBall c r, (if x ∈ K then F' x else F x) = F' x := fun x hx => by
    split_ifs with h
    · rfl
    · rw [heq x h, hF₀e x hx]
  refine ⟨fun x => if x ∈ K then F' x else F x, hF'.continuousOn.congr hF'e, fun x hx => ?_, K, hKb,
    hK, fun x hx => if_neg hx⟩
  show (if x ∈ K then F' x else F x) ≠ 0
  rw [hF'e x hx]
  rcases (mem_closedBall.1 hx).lt_or_eq with h | h
  · exact hne x h
  · rw [heq x fun h' => absurd (mem_ball.1 (hKb h')) (not_lt.2 h.ge), hF₀e x hx]
    exact hS x h

end EulerVect
