/-
Radial profiles for moving the necks of connected sums.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Shrinking the neck of a connected sum

There are an embedding `σ` of space into the ball of radius `2`, the identity near the origin, and
an injective local diffeomorphism `ρ` of space without the origin onto the outside of the ball of
radius `1 / 2`, the identity outside the ball of radius `2`, such that `ρ ∘ σ` commutes with the
inversion in the unit sphere.

## Main results

* `Manifold.exists_neckShrink`.
-/

open Set Function Metric Filter Module EuclideanGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- The inversion in the unit sphere scales a vector by the inverse square of its norm. -/
theorem inversion_eq_div_sq_smul (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 x = (1 / ‖x‖) ^ 2 • x := by
  rw [Manifold.inversion_zero_one, one_div, inv_pow]

/-- The radial map with the radial function `f`. -/
def radialProfile (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (f ‖x‖ / ‖x‖) • x

/-- The norm of the radial map is the radial function of the norm. -/
theorem norm_radialProfile {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hf : 0 ≤ f ‖x‖) : ‖radialProfile f x‖ = f ‖x‖ := by
  rw [radialProfile, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

/-- An increasing positive radial function gives an injective radial map. -/
theorem injOn_radialProfile {f : ℝ → ℝ} (hf : StrictMonoOn f (Ioi 0))
    (hpos : ∀ t, 0 < t → 0 < f t) :
    InjOn (radialProfile (n := n) f) {0}ᶜ := by
  intro x (hx : x ≠ 0) y (hy : y ≠ 0) h
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  have hn := congrArg norm h
  rw [norm_radialProfile hx (hpos _ hx').le, norm_radialProfile hy (hpos _ hy').le] at hn
  have e := hf.injOn hx' hy' hn
  simp only [radialProfile, e] at h
  exact smul_right_injective _ (div_ne_zero (hpos _ hy').ne' hy'.ne') h

/-- A vector is reached when its norm is a value of the radial function. -/
theorem mem_image_radialProfile {f : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (ht : 0 < t) (hy : y ≠ 0) (h : f t = ‖y‖) :
    ∃ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ = t ∧ radialProfile f x = y := by
  have hy' := norm_pos_iff.2 hy
  have hn : ‖(t / ‖y‖) • y‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy'.ne']
  refine ⟨(t / ‖y‖) • y, hn, ?_⟩
  rw [radialProfile, hn, h, smul_smul, div_mul_div_cancel₀ ht.ne', div_self hy'.ne', one_smul]

/-- The radial map is a local diffeomorphism where the radial function has positive derivative. -/
theorem isLocalDiffeomorphAt_radialProfile {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hxU : ‖x‖ ∈ U)
    (hd : 0 < deriv f ‖x‖) (hpos : 0 < f ‖x‖) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (radialProfile f) x := by
  let φ : ℝ → ℝ := fun s => f (1 + s) - 1
  let s₀ := ‖x‖ - 1
  let z₀ := Schoenflies.sphereRetraction n x
  have hx' := norm_pos_iff.2 hx
  have hs₀ : -1 < s₀ := by simp only [s₀]; linarith
  have hrad : radial (s₀, z₀) = x := radial_sub_one_retraction hx
  have hV : IsOpen ((fun s : ℝ => 1 + s) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hφ : ContDiffOn ℝ ∞ φ ((fun s : ℝ => 1 + s) ⁻¹' U) :=
    (hf.comp (contDiff_const.add contDiff_id).contDiffOn fun s hs => hs).sub contDiffOn_const
  have hφ0 : s₀ ∈ (fun s : ℝ => 1 + s) ⁻¹' U := by
    show 1 + (‖x‖ - 1) ∈ U
    rwa [add_sub_cancel]
  have hφd : deriv φ s₀ = deriv f ‖x‖ := by
    simp only [φ, deriv_sub_const]
    rw [deriv_comp_const_add, add_sub_cancel]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ s₀ := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.eventually_of_mem (hV.mem_nhds hφ0) fun t ht =>
        hφ.contMDiffOn.contMDiffAt (hV.mem_nhds ht)) ?_
    rw [mfderiv_eq_fderiv]
    have : ⇑(fderiv ℝ φ s₀) = fun t : ℝ => t * deriv φ s₀ := by
      funext t
      exact fderiv_eq_smul_deriv t
    show Bijective ⇑(fderiv ℝ φ s₀)
    rw [this, hφd]
    exact ⟨fun a b hab => mul_right_cancel₀ hd.ne' hab,
      fun b => ⟨b / deriv f ‖x‖, div_mul_cancel₀ b hd.ne'⟩⟩
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (radialProfile f ∘ radial) (s₀, z₀) := by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (h1.prodMap
        ((Diffeomorph.refl (𝓡 n) _ ∞).isLocalDiffeomorph z₀))
        (isLocalDiffeomorphAt_radial (p := (φ s₀, z₀)) (by
          show -1 < f (1 + s₀) - 1
          simp only [s₀, add_sub_cancel]
          linarith))) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show -1 < ((s₀, z₀) : ℝ × _).1 from hs₀)] with q (hq : -1 < q.1)
    show radial (φ q.1, q.2) = radialProfile f (radial q)
    rw [radialProfile, norm_radial hq, radial, radial, smul_smul,
      div_mul_cancel₀ _ (by linarith)]
    simp [φ]
  rw [← hrad]
  exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_radial hs₀) h2

/-- A local diffeomorphism of an open preconnected set which is the identity near one of its
points preserves the standard orientation there. -/
theorem preservesAt_euclidean_of_eventuallyEq_id
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsPreconnected U)
    (hf : ∀ v ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f v)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : a ∈ U) (hfa : f =ᶠ[𝓝 a] id)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ∈ U) :
    (Orientation.euclidean (n + 1)).PreservesAt (Orientation.euclidean (n + 1)) f v := by
  set o := Orientation.euclidean (n + 1)
  have hcb : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 f x ∧
      Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f x) := fun x hx =>
    ⟨(hf x hx).contMDiffAt.of_le (by simp),
      ((hf x hx).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  refine hU.induction₂' (fun x y => (o.PreservesAt o f x ↔ o.PreservesAt o f y))
    (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') ha hv |>.1
      ((Orientation.preservesAt_id o a).congr_of_eventuallyEq hfa.symm)
  rcases Orientation.preservesAt_or_neg o o (hcb x hx).2 with h | h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually (hcb x hx).1)] with y hy
    exact ⟨⟨fun _ => hy, fun _ => h⟩, fun _ => h, fun _ => hy⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually (hcb x hx).1)] with y hy
    exact ⟨⟨fun hx' => absurd h hx'.not_neg, fun hy' => absurd hy hy'.not_neg⟩,
      fun hy' => absurd hy hy'.not_neg, fun hx' => absurd h hx'.not_neg⟩

/-- **Shrinking a neck.** -/
theorem exists_neckShrink (hn : 0 < n) :
    ∃ σ ρ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ σ ∧ Injective σ ∧ σ 0 = 0 ∧
      range σ = ball 0 2 ∧
      (∀ v, (Orientation.euclidean (n + 1)).PreservesAt (Orientation.euclidean (n + 1)) σ v) ∧
      (∀ v, v ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ρ v) ∧
      (∀ v, v ≠ 0 →
        (Orientation.euclidean (n + 1)).PreservesAt (Orientation.euclidean (n + 1)) ρ v) ∧
      InjOn ρ {0}ᶜ ∧ ρ '' {0}ᶜ = (closedBall 0 (1 / 2))ᶜ ∧ (∀ v, 2 ≤ ‖v‖ → ρ v = v) ∧
      (∀ v, v ≠ 0 → inversion 0 1 (ρ (σ v)) = ρ (σ (inversion 0 1 v))) ∧
      ρ '' (σ '' {0}ᶜ) = ball 0 2 \ closedBall 0 (1 / 2) ∧
      ∀ v, ‖v‖ ≤ 1 / 4 → σ v = v := by
  let q : ℝ → ℝ := fun t => (2 * t + 1) / (t + 2)
  have hqd : ∀ t : ℝ, -2 < t → HasDerivAt q (3 / (t + 2) ^ 2) t := fun t ht => by
    refine ((((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1).div
      ((hasDerivAt_id t).add_const 2) (by simp; linarith)).congr_deriv ?_
    simp only [id]
    ring
  have hqs : ContDiffOn ℝ ∞ q (Ioi (-2)) := by
    refine ContDiffOn.div (by fun_prop) (by fun_prop) fun t (ht : -2 < t) => by linarith
  have hq0 : ∀ t : ℝ, 0 < t → 1 / 2 < q t ∧ q t < 2 := fun t ht => by
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hqmono : StrictMonoOn q (Ioi 0) := fun a (ha : 0 < a) b (hb : 0 < b) hab => by
    show (2 * a + 1) / (a + 2) < (2 * b + 1) / (b + 2)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hqdpos : ∀ t, 0 < t → 0 < deriv q t := fun t ht => by
    rw [(hqd t (by linarith)).deriv]
    positivity
  obtain ⟨s, hs, hsd, hs0, hs1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 4) (b := 1 / 2) (f₀ := id) (f₁ := q) (U₀ := univ) (U₁ := Ioi 0) (by norm_num)
    isOpen_univ isOpen_Ioi (subset_univ _) (fun t ht => lt_of_lt_of_le (by norm_num) (mem_Ici.1 ht))
    contDiff_id.contDiffOn (hqs.mono fun t (ht : 0 < t) => show -2 < t by linarith)
    (fun t _ => by simp) hqdpos (fun t ht => by
      show t ≤ (2 * t + 1) / (t + 2)
      rw [le_div_iff₀ (by linarith [ht.1])]
      nlinarith [ht.1, ht.2])
  have hsm : StrictMono s := strictMono_of_deriv_pos hsd
  have hspos : ∀ t, 0 < t → 0 < s t := fun t ht => by
    have h0 : s 0 = 0 := hs0 0 (by norm_num)
    exact h0 ▸ hsm ht
  have hs2 : ∀ t, s t < 2 := fun t => by
    have h : s (max t 1) < 2 := by
      rw [hs1 _ (le_trans (by norm_num) (le_max_right _ _))]
      exact (hq0 _ (lt_of_lt_of_le one_pos (le_max_right _ _))).2
    exact (hsm.monotone (le_max_left _ _)).trans_lt h
  let σ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := radialProfile s
  let Q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := radialProfile q
  have hσid : ∀ v, ‖v‖ ≤ 1 / 4 → σ v = v := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · simp [σ, radialProfile]
    · simp [σ, radialProfile, hs0 _ hv, div_self (norm_ne_zero_iff.2 h0)]
  have hσ0 : σ 0 = 0 := by simp [σ, radialProfile]
  have hσev : σ =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
    exact hσid v (mem_closedBall_zero_iff.1 hv)
  have hσd : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ σ v := fun v => by
    rcases eq_or_ne v 0 with rfl | h0
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ ∞).isLocalDiffeomorph 0)
        hσev.symm
    · exact isLocalDiffeomorphAt_radialProfile isOpen_univ hs.contDiffOn h0 (mem_univ _) (hsd _)
        (hspos _ (norm_pos_iff.2 h0))
  have hσn : ∀ v, v ≠ 0 → ‖σ v‖ = s ‖v‖ := fun v hv =>
    norm_radialProfile hv (hspos _ (norm_pos_iff.2 hv)).le
  have hσne : ∀ v, v ≠ 0 → σ v ≠ 0 := fun v hv h => by
    have h1 := hσn v hv
    rw [h, norm_zero] at h1
    exact absurd h1 (hspos _ (norm_pos_iff.2 hv)).ne
  have hσi : Injective σ := fun a b h => by
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exact absurd (h.symm.trans hσ0) (hσne b hb)
    · exact absurd (h.trans hσ0) (hσne a ha)
    · exact injOn_radialProfile (hsm.strictMonoOn _) hspos ha hb h
  have hσr : range σ = ball 0 2 := by
    refine subset_antisymm (range_subset_iff.2 fun v => ?_) fun y hy => ?_
    · rcases eq_or_ne v 0 with rfl | hv
      · rw [hσ0]; exact mem_ball_self two_pos
      · rw [mem_ball_zero_iff, hσn v hv]
        exact hs2 _
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, hσ0⟩
    rw [mem_ball_zero_iff] at hy
    have hy' := norm_pos_iff.2 hy0
    obtain ⟨T, hT, hTy⟩ : ∃ T : ℝ, 1 ≤ T ∧ ‖y‖ ≤ s T := by
      refine ⟨max 1 (3 / (2 - ‖y‖)), le_max_left _ _, ?_⟩
      have h3 : 3 / (2 - ‖y‖) ≤ max 1 (3 / (2 - ‖y‖)) := le_max_right _ _
      rw [div_le_iff₀ (by linarith)] at h3
      have h1 : (1 : ℝ) ≤ max 1 (3 / (2 - ‖y‖)) := le_max_left _ _
      rw [hs1 _ (le_trans (by norm_num) h1), le_div_iff₀ (by linarith)]
      nlinarith
    obtain ⟨t, ht, hst⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ T by linarith)
      hs.continuous.continuousOn ⟨(hs0 0 (by norm_num)).le.trans hy'.le, hTy⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hy'.ne'
      (by rw [← hst, ← h]; exact hs0 0 (by norm_num))
    obtain ⟨x, -, hx⟩ := mem_image_radialProfile ht0 hy0 hst
    exact ⟨x, hx⟩
  let ρ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => if ‖y‖ < 2 then Q (invFun σ y) else y
  have hρσ : ∀ v, ρ (σ v) = Q v := fun v => by
    have : ‖σ v‖ < 2 := mem_ball_zero_iff.1 (hσr ▸ mem_range_self v)
    simp only [ρ, if_pos this, leftInverse_invFun hσi v]
  have hρid : ∀ y, 9 / 10 < ‖y‖ → ρ y = y := fun y hy => by
    by_cases h2 : ‖y‖ < 2
    · obtain ⟨v, rfl⟩ := hσr.symm ▸ mem_ball_zero_iff.2 h2
      rw [hρσ]
      have hv : v ≠ 0 := by
        rintro rfl
        rw [hσ0, norm_zero] at hy
        norm_num at hy
      rw [hσn v hv] at hy
      have h12 : 1 / 2 ≤ ‖v‖ := by
        by_contra h
        have := hsm (not_le.1 h)
        rw [hs1 _ le_rfl] at this
        norm_num [q] at this
        linarith
      simp only [Q, σ, radialProfile, hs1 _ h12]
    · simp only [ρ, if_neg h2]
  have hρd : ∀ v, v ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ ρ v := fun y hy => by
    by_cases h2 : ‖y‖ < 2
    · obtain ⟨v, rfl⟩ := hσr.symm ▸ mem_ball_zero_iff.2 h2
      have hv : v ≠ 0 := by
        rintro rfl
        exact hy hσ0
      refine isLocalDiffeomorphAt_of_comp_right (hσd v) ?_
      rw [show ρ ∘ σ = Q from funext hρσ]
      exact isLocalDiffeomorphAt_radialProfile isOpen_Ioi hqs hv
        (show -2 < ‖v‖ by linarith [norm_nonneg v]) (hqdpos _ (norm_pos_iff.2 hv))
        (by linarith [(hq0 _ (norm_pos_iff.2 hv)).1])
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ ∞).isLocalDiffeomorph y) ?_
      filter_upwards [continuous_norm.continuousAt.eventually
        (Ioi_mem_nhds (show 9 / 10 < ‖y‖ by linarith [not_lt.1 h2]))] with z hz
      exact (hρid z hz).symm
  have hQr : Q '' {0}ᶜ = ball 0 2 \ closedBall 0 (1 / 2) := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hq := hq0 _ (norm_pos_iff.2 hv)
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        norm_radialProfile hv (by linarith), not_le]
      exact ⟨hq.2, hq.1⟩
    · rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hy
      have ht : 0 < (2 * ‖y‖ - 1) / (2 - ‖y‖) := div_pos (by linarith [hy.2]) (by linarith [hy.1])
      obtain ⟨x, hxt, hx⟩ := mem_image_radialProfile (f := q) ht
        (fun (h : y = 0) => by rw [h, norm_zero] at hy; linarith [hy.2]) (by
          have : 2 - ‖y‖ ≠ 0 := by linarith [hy.1]
          simp only [q]
          field_simp
          ring)
      exact ⟨x, fun h => ht.ne' (by rw [← hxt, h, norm_zero]), hx⟩
  have hρσr : ρ '' (σ '' {0}ᶜ) = ball 0 2 \ closedBall 0 (1 / 2) := by
    rw [image_image, image_congr fun v _ => hρσ v, hQr]
  refine ⟨σ, ρ, hσd, hσi, hσ0, hσr, fun v => preservesAt_euclidean_of_eventuallyEq_id
    isPreconnected_univ (fun v _ => hσd v) (mem_univ 0) hσev (mem_univ v), hρd,
    fun v hv => ?_, ?_, ?_, fun v hv => hρid v (by linarith), fun v hv => ?_, hρσr, hσid⟩
  · obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (n + 1))) (show (0 : ℝ) ≤ 3 by norm_num)
    refine preservesAt_euclidean_of_eventuallyEq_id (isConnected_compl_singleton_of_one_lt_rank
      (one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)) 0).isPreconnected
      (fun v hv => hρd v hv) (a := e) (fun h => by rw [h, norm_zero] at he; norm_num at he) ?_ hv
    filter_upwards [continuous_norm.continuousAt.eventually
      (Ioi_mem_nhds (show 9 / 10 < ‖e‖ by rw [he]; norm_num))] with z hz
    exact hρid z hz
  · intro a ha b hb hab
    have hlow : ∀ y, y ≠ 0 → ‖y‖ < 2 → ‖ρ y‖ < 2 := fun y hy h2 => by
      obtain ⟨v, rfl⟩ := hσr.symm ▸ mem_ball_zero_iff.2 h2
      have : ρ (σ v) ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 2 :=
        (hρσr.subset ⟨σ v, ⟨v, fun h => hy ((congrArg σ h).trans hσ0), rfl⟩, rfl⟩).1
      exact mem_ball_zero_iff.1 this
    by_cases ha2 : ‖a‖ < 2 <;> by_cases hb2 : ‖b‖ < 2
    · obtain ⟨v, rfl⟩ := hσr.symm ▸ mem_ball_zero_iff.2 ha2
      obtain ⟨w, rfl⟩ := hσr.symm ▸ mem_ball_zero_iff.2 hb2
      rw [hρσ, hρσ] at hab
      exact congrArg σ (injOn_radialProfile hqmono (fun t ht => by linarith [(hq0 t ht).1])
        (fun h => ha ((congrArg σ h).trans hσ0)) (fun h => hb ((congrArg σ h).trans hσ0)) hab)
    · have := hlow a ha ha2
      rw [hab, hρid b (by linarith [not_lt.1 hb2])] at this
      exact absurd this hb2
    · have := hlow b hb hb2
      rw [← hab, hρid a (by linarith [not_lt.1 ha2])] at this
      exact absurd this ha2
    · rwa [hρid a (by linarith [not_lt.1 ha2]), hρid b (by linarith [not_lt.1 hb2])] at hab
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      by_cases h2 : ‖v‖ < 2
      · obtain ⟨w, rfl⟩ := hσr.symm ▸ mem_ball_zero_iff.2 h2
        exact (hρσr.subset ⟨σ w, ⟨w, fun h => hv ((congrArg σ h).trans hσ0), rfl⟩, rfl⟩).2
      · rw [hρid v (by linarith [not_lt.1 h2]), mem_compl_iff, mem_closedBall_zero_iff]
        linarith [not_lt.1 h2]
    · by_cases h2 : ‖y‖ < 2
      · obtain ⟨_, ⟨v, hv, rfl⟩, hx⟩ := hρσr.symm.subset ⟨mem_ball_zero_iff.2 h2, hy⟩
        exact ⟨σ v, hσne v hv, hx⟩
      · refine ⟨y, fun h => h2 (by rw [h, norm_zero]; norm_num), hρid y (by linarith [not_lt.1 h2])⟩
  · rw [hρσ, hρσ]
    have hv' := norm_pos_iff.2 hv
    have hn' : ‖inversion (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 v‖ = 1 / ‖v‖ := by
      rw [inversion_eq_div_sq_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [inversion_eq_div_sq_smul (Q v), norm_radialProfile hv (by linarith [(hq0 _ hv').1])]
    simp only [Q, radialProfile, hn']
    rw [inversion_eq_div_sq_smul v, smul_smul, smul_smul]
    congr 1
    have : 2 * ‖v‖ + 1 ≠ 0 := by positivity
    simp only [q]
    field_simp
    ring

end Manifold
