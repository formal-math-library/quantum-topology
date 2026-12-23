/-
Two blends of once differentiable maps with the identity near a point of a plane.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Motion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Straightening a crease at a point

Coordinates of the two tetrahedra at a common face are once differentiable up to the face on
either side.  Two blends make them linear near one point of the face by changes with small
support whose derivatives stay under control.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_axis_flatten`: a piece of surface made a plane by a
  displacement that is small with its derivative and rests to first order on the axis.
* `FieldTheoryResults.Orbifold.Rigidity.exists_halves_blend`: a map that fixes the plane and is
  differentiable on both halves is, near the point, a homeomorphism with small support whose
  derivatives are near the segments from the identity to the two derivatives at the point.
-/

open Set Filter Metric Function
open scoped Topology ContDiff NNReal

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cut-offs at all scales: `1` near the point, `0` off the ball, with derivative of order the
inverse of the radius. -/
theorem exists_scaled_cutoff [FiniteDimensional ℝ E] :
    ∃ C, 0 ≤ C ∧ ∀ r > (0 : ℝ), ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ x in 𝓝 0, β x = 1) ∧ tsupport β ⊆ closedBall 0 r ∧
      ∀ x, ‖fderiv ℝ β x‖ ≤ C / r := by
  obtain ⟨b, hb1, hb01, hb0⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := (⊤ : ℕ∞)) (isClosed_singleton (x := (0 : E)))
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2
      (closedBall_mem_nhds (0 : E) one_pos)))
  have hbs : ContDiff ℝ ∞ (b : E → ℝ) := b.contMDiff.contDiff
  rw [nhdsSet_singleton] at hb1
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖fderiv ℝ (b : E → ℝ) x‖ ≤ C := by
    have hcs : HasCompactSupport (b : E → ℝ) := (isCompact_closedBall (0 : E) 1).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun h => hx (hb01 x h))
        isClosed_closedBall)
    exact (hbs.continuous_fderiv (by simp)).bounded_above_of_compact_support (hcs.fderiv ℝ)
  refine ⟨max C 0, le_max_right _ _, fun r hr => ⟨fun x => b (r⁻¹ • x),
    hbs.comp (contDiff_const_smul _), fun x => hb0 _, ?_, ?_, fun x => ?_⟩⟩
  · have : Tendsto (fun x : E => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
      exact (continuous_const_smul r⁻¹).tendsto' 0 0 (smul_zero _)
    exact this hb1
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have h : r⁻¹ • x ∈ closedBall (0 : E) 1 := by_contra fun h => hx (hb01 _ h)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr,
      mul_one] at h
    rwa [mem_closedBall_zero_iff]
  · have h : HasFDerivAt (fun x : E => b (r⁻¹ • x))
        ((fderiv ℝ (b : E → ℝ) (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      ((hbs.differentiable (by simp) _).hasFDerivAt).comp x
        (r⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt
    rw [h.fderiv]
    calc ‖(fderiv ℝ (b : E → ℝ) (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖
        ≤ ‖fderiv ℝ (b : E → ℝ) (r⁻¹ • x)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max C 0 * r⁻¹ := by
          gcongr
          · exact (hC _).trans (le_max_left _ _)
          · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      _ = max C 0 / r := (div_eq_mul_inv _ _).symm

omit [NormedSpace ℝ E] in
/-- A homeomorphism is what is near the identity up to a Lipschitz error below one. -/
theorem exists_homeomorph_of_lipschitz [CompleteSpace E] {f : E → E} {θ : ℝ≥0} (hθ : θ < 1)
    (hf : LipschitzWith θ fun x => x - f x) : ∃ F : E ≃ₜ E, ⇑F = f := by
  have hlow : ∀ x y, (1 - θ : ℝ) * ‖x - y‖ ≤ ‖f x - f y‖ := fun x y => by
    have h := hf.norm_sub_le x y
    have h2 : ‖x - y‖ - ‖f x - f y‖ ≤ ‖(x - y) - (f x - f y)‖ := norm_sub_norm_le _ _
    rw [show (x - y) - (f x - f y) = x - f x - (y - f y) by abel] at h2
    linarith
  have hθ' : (0 : ℝ) < 1 - θ := sub_pos.2 (by exact_mod_cast hθ)
  have hinj : Injective f := fun x y h => by
    have := hlow x y
    rw [h, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hθ'))
  have hsurj : Surjective f := fun y => by
    have hc : ContractingWith θ fun x => y + (x - f x) :=
      ⟨hθ, LipschitzWith.of_dist_le_mul fun a b => by
        simpa [dist_eq_norm] using hf.norm_sub_le a b⟩
    obtain ⟨x, hx, -⟩ := hc.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨x, ?_⟩
    have hx' : y + (x - f x) = x := hx
    calc f x = y + x - (y + (x - f x)) := by abel
      _ = y := by rw [hx']; abel
  have hcont : Continuous f := by
    rw [show f = fun x => x - (x - f x) from funext fun x => (sub_sub_cancel x (f x)).symm]
    exact continuous_id.sub hf.continuous
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨{ toEquiv := e, continuous_toFun := hcont, continuous_invFun := ?_ }, rfl⟩
  refine (LipschitzWith.of_dist_le_mul (K := (⟨_, inv_nonneg.2 hθ'.le⟩ : ℝ≥0))
    fun a b => ?_).continuous
  have h := hlow (e.symm a) (e.symm b)
  rw [show f (e.symm a) = a from e.apply_symm_apply a,
    show f (e.symm b) = b from e.apply_symm_apply b] at h
  rw [dist_eq_norm, dist_eq_norm]
  show ‖e.symm a - e.symm b‖ ≤ (1 - (θ : ℝ))⁻¹ * ‖a - b‖
  rw [inv_mul_eq_div, le_div_iff₀ hθ']
  linarith

/-- A function Lipschitz on both closed halves of space is Lipschitz. -/
theorem lipschitzWith_of_halves {F : Type*} [NormedAddCommGroup F] (ℓ : E →L[ℝ] ℝ) {f : E → F}
    {θ : ℝ≥0} (hp : LipschitzOnWith θ f {x | 0 ≤ ℓ x}) (hm : LipschitzOnWith θ f {x | ℓ x ≤ 0}) :
    LipschitzWith θ f := by
  suffices key : ∀ x y, 0 ≤ ℓ x → ℓ y ≤ 0 → ‖f x - f y‖ ≤ θ * ‖x - y‖ by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    rcases le_total 0 (ℓ x) with hx | hx <;> rcases le_total 0 (ℓ y) with hy | hy
    · exact hp.norm_sub_le hx hy
    · exact key x y hx hy
    · rw [norm_sub_rev, norm_sub_rev x]
      exact key y x hy hx
    · exact hm.norm_sub_le hx hy
  intro x y hx hy
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · exact hp.norm_sub_le hx hy0.ge
  set t : ℝ := ℓ x / (ℓ x - ℓ y)
  have hd : 0 < ℓ x - ℓ y := by linarith
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨div_nonneg hx hd.le, (div_le_one hd).2 (by linarith)⟩
  set z := x + t • (y - x) with hz
  have hz0 : ℓ z = 0 := by
    simp only [hz, map_add, map_smul, map_sub, smul_eq_mul, t]
    field_simp
    ring
  have h1 := hp.norm_sub_le (show x ∈ {x | 0 ≤ ℓ x} from hx) (show z ∈ {x | 0 ≤ ℓ x} from hz0.ge)
  have h2 := hm.norm_sub_le (show z ∈ {x | ℓ x ≤ 0} from hz0.le) (show y ∈ {x | ℓ x ≤ 0} from hy)
  have e1 : ‖x - z‖ = t * ‖x - y‖ := by
    rw [hz, show x - (x + t • (y - x)) = t • (x - y) by module, norm_smul,
      Real.norm_of_nonneg ht.1]
  have e2 : ‖z - y‖ = (1 - t) * ‖x - y‖ := by
    rw [hz, show x + t • (y - x) - y = (1 - t) • (x - y) by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  calc ‖f x - f y‖ ≤ ‖f x - f z‖ + ‖f z - f y‖ := by
        simpa using norm_add_le (f x - f z) (f z - f y)
    _ ≤ θ * ‖x - z‖ + θ * ‖z - y‖ := add_le_add h1 h2
    _ = θ * ‖x - y‖ := by rw [e1, e2]; ring

/-- **A piece of surface made flat along an axis.**  A once differentiable map `f` of the plane
into space with the inclusion as derivative at `0` is made the inclusion near `0` by adding a
displacement with small support and small derivative which vanishes with its derivative on the
axis, and keeps the depths if `f` has depth zero. -/
theorem exists_axis_flatten {f : ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 0)
    (hf : ContDiffOn ℝ 1 f U) (h0 : f 0 = 0) (hd : ∀ v, fderiv ℝ f 0 v = (v.1, v.2, 0))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 1 κ ∧ (∀ x, ρ < ‖x‖ → κ x = 0) ∧
      (∀ x, ‖fderiv ℝ κ x‖ ≤ ε) ∧
      (∀ t, κ (0, 0, t) = 0 ∧ fderiv ℝ κ (0, 0, t) = 0) ∧
      (∀ᶠ u : ℝ × ℝ in 𝓝 0, f u + κ (f u) = (u.1, u.2, 0)) ∧
      ((∀ᶠ u : ℝ × ℝ in 𝓝 0, (f u).2.2 = 0) → ∀ x, (κ x).2.2 = 0) := by
  let π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let inc : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hfd : fderiv ℝ f 0 = inc := ContinuousLinearMap.ext fun v => (hd v).trans rfl
  have hπi : π.comp inc = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun v => rfl
  have hfat : ContDiffAt ℝ 1 f 0 := hf.contDiffAt hU
  have hgat : ContDiffAt ℝ 1 (π ∘ f) 0 := π.contDiff.contDiffAt.comp _ hfat
  have hgd : HasFDerivAt (π ∘ f)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) 0 := by
    have h := π.hasFDerivAt.comp 0 (hfat.differentiableAt one_ne_zero).hasFDerivAt
    rwa [hfd, hπi] at h
  set G := hgat.localInverse hgd one_ne_zero
  have hg0 : (π ∘ f) 0 = 0 := by simp [h0]
  have hGat : ContDiffAt ℝ 1 G 0 := hg0 ▸ hgat.to_localInverse hgd one_ne_zero
  have hG0 : G 0 = 0 := by
    conv_lhs => rw [← hg0]
    exact hgat.localInverse_apply_image hgd one_ne_zero
  have hGleft : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), G (π (f u)) = u :=
    (hgat.hasStrictFDerivAt' hgd one_ne_zero).eventually_left_inverse
  let k : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => inc (G (π y)) - f (G (π y))
  have hπ0 : π 0 = 0 := map_zero π
  have hπt : ∀ t, π (0, 0, t) = 0 := fun _ => rfl
  have hkd : ∀ t, ContDiffAt ℝ 1 k (0, 0, t) ∧ k (0, 0, t) = 0 ∧
      fderiv ℝ k (0, 0, t) = 0 := fun t => by
    have h1 : ContDiffAt ℝ 1 (fun y => G (π y)) (0, 0, t) :=
      ContDiffAt.comp _ ((hπt t).symm ▸ hGat) π.contDiff.contDiffAt
    refine ⟨(inc.contDiff.contDiffAt.comp _ h1).sub
      (ContDiffAt.comp _ (by rw [hπt, hG0]; exact hfat) h1),
      by simp [k, hπt, hG0, h0], ?_⟩
    have h2 : HasFDerivAt f inc (G (π (0, 0, t))) := by
      rw [hπt, hG0, ← hfd]
      exact (hfat.differentiableAt one_ne_zero).hasFDerivAt
    have h4 := (h1.differentiableAt one_ne_zero).hasFDerivAt
    exact ((inc.hasFDerivAt.comp (0, 0, t) h4).sub
      (HasFDerivAt.comp (f := fun y => G (π y)) (0, 0, t) h2 h4)).fderiv.trans (sub_self _)
  obtain ⟨hkat, hk0, hkd0⟩ := hkd 0
  obtain ⟨V, hV, hkV⟩ : ∃ V ∈ 𝓝 (0 : ℝ × ℝ × ℝ), ContDiffOn ℝ 1 k V :=
    hkat.contDiffOn le_rfl (by simp)
  obtain ⟨C, hC0, hcut⟩ := exists_scaled_cutoff (E := ℝ × ℝ × ℝ)
  set δ := ε / (C + 1)
  have hδ : 0 < δ := by positivity
  have hflat : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × ℝ),
      (∀ᶠ u : ℝ × ℝ in 𝓝 0, (f u).2.2 = 0) → (k y).2.2 = 0 := by
    by_cases h : ∀ᶠ u : ℝ × ℝ in 𝓝 0, (f u).2.2 = 0
    · have ht : Tendsto (fun y => G (π y)) (𝓝 0) (𝓝 0) := by
        have := (hGat.continuousAt.comp_of_eq π.continuous.continuousAt hπ0).tendsto
        rwa [comp_apply, hπ0, hG0] at this
      filter_upwards [ht.eventually h] with y hy _
      simp [k, inc, hy]
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × ℝ), y ∈ interior V ∧ ‖fderiv ℝ k y‖ < δ ∧
      ((∀ᶠ u : ℝ × ℝ in 𝓝 0, (f u).2.2 = 0) → (k y).2.2 = 0) := by
    refine Filter.Eventually.and (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hV))
      (Filter.Eventually.and ?_ hflat)
    have hc : ContinuousAt (fun y => ‖fderiv ℝ k y‖) 0 :=
      (ContinuousOn.continuousAt
        ((hkV.mono interior_subset).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl)
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hV))).norm
    exact hc.eventually (Iio_mem_nhds (by simpa [show fderiv ℝ k 0 = 0 from hkd0] using hδ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r := min (r₀ / 2) ρ
  have hr : 0 < r := lt_min (by linarith) hρ
  have hrball : closedBall (0 : ℝ × ℝ × ℝ) r ⊆ ball 0 r₀ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨β, hβs, hβ01, hβ1, hβsupp, hβd⟩ := hcut r hr
  have hkdiff : ∀ y ∈ closedBall (0 : ℝ × ℝ × ℝ) r, DifferentiableAt ℝ k y := fun y hy =>
    ((hkV.mono interior_subset).differentiableOn one_ne_zero).differentiableAt
      (isOpen_interior.mem_nhds (hball y (hrball hy)).1)
  have hksmall : ∀ y ∈ closedBall (0 : ℝ × ℝ × ℝ) r, ‖k y‖ ≤ δ * r := fun y hy => by
    have h := (convex_closedBall (0 : ℝ × ℝ × ℝ) r).norm_image_sub_le_of_norm_fderiv_le hkdiff
      (fun z hz => (hball z (hrball hz)).2.1.le) (mem_closedBall_self hr.le) hy
    rw [show k 0 = 0 from hk0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hδ.le)
  have hzero : ∀ y ∉ closedBall (0 : ℝ × ℝ × ℝ) r, (fun y => β y • k y) =ᶠ[𝓝 y] fun _ => 0 :=
    fun y hy => by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hβsupp h)] with z hz
      simp [hz]
  refine ⟨fun y => β y • k y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_, fun y => ?_,
    fun t => ?_, ?_, fun h y => ?_⟩
  · by_cases hy : y ∈ closedBall (0 : ℝ × ℝ × ℝ) r
    · exact (hβs.contDiffAt.of_le (by simp)).smul ((hkV.mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds (hball y (hrball hy)).1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero y hy)
  · simp [image_eq_zero_of_notMem_tsupport fun h =>
      absurd ((mem_closedBall_zero_iff.1 (hβsupp h)).trans (min_le_right _ _)) (not_le.2 hy)]
  · by_cases hy : y ∈ closedBall (0 : ℝ × ℝ × ℝ) r
    · have h : HasFDerivAt (fun y => β y • k y)
          (β y • fderiv ℝ k y + (fderiv ℝ β y).smulRight (k y)) y :=
        (hβs.differentiable (by simp) y).hasFDerivAt.smul (hkdiff y hy).hasFDerivAt
      rw [h.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply,
        Real.norm_of_nonneg (hβ01 y).1]
      calc β y * ‖fderiv ℝ k y‖ + ‖fderiv ℝ β y‖ * ‖k y‖
          ≤ 1 * δ + C / r * (δ * r) := by
            gcongr
            · exact (hβ01 y).2
            · exact (hball y (hrball hy)).2.1.le
            · exact hβd y
            · exact hksmall y hy
        _ = (C + 1) * δ := by field_simp; ring
        _ = ε := by simp only [δ]; field_simp
    · rw [(hzero y hy).fderiv_eq]
      simp [hε.le]
  · obtain ⟨h1, h2, h3⟩ := hkd t
    refine ⟨by simp [h2], ?_⟩
    rw [((hβs.differentiable (by simp) _).hasFDerivAt.fun_smul
      (h1.differentiableAt one_ne_zero).hasFDerivAt).fderiv, h2, h3]
    ext <;> simp
  · have hc : Tendsto f (𝓝 0) (𝓝 0) := h0 ▸ hfat.continuousAt.tendsto
    filter_upwards [hc.eventually hβ1, hGleft] with u h1 h2
    simp only [k, h1, h2, one_smul]
    exact add_sub_cancel (f u) (inc u)
  · by_cases hy : y ∈ closedBall (0 : ℝ × ℝ × ℝ) r
    · simp [(hball y (hrball hy)).2.2 h]
    · simp [(hzero y hy).eq_of_nhds]

/-- A cut-off in the depth which varies slowly on the logarithmic scale. -/
theorem exists_slow_cutoff {η w₂ : ℝ} (hη : 0 < η) (hw₂ : 0 < w₂) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ w, β w ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ w in 𝓝 0, β w = 1) ∧
      (∀ w, w₂ ≤ |w| → β =ᶠ[𝓝 w] 0) ∧ ∀ w, |w * deriv β w| ≤ η := by
  obtain ⟨D, hD⟩ : ∃ D, ∀ x, ‖deriv Real.smoothTransition x‖ ≤ D := by
    refine (Real.smoothTransition.contDiff.continuous_deriv
      le_rfl).bounded_above_of_compact_support ?_
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => by_contra fun h => hx ?_) isClosed_Icc)
    rcases lt_or_ge x 0 with h0 | h0
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    · have h2 : 2 < x := by by_contra hh; exact h ⟨by linarith, le_of_not_gt hh⟩
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < x by linarith)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
  set Λ : ℝ := 2 * (max D 0 + 1) / η
  have hΛ : 0 < Λ := by positivity
  set a : ℝ := w₂ ^ 2 / Real.exp (3 * Λ)
  have ha : 0 < a := by positivity
  have hpos : ∀ w : ℝ, 0 < 1 + w ^ 2 / a := fun w => by positivity
  have hu : ∀ w, HasDerivAt (fun w => 2 - Real.log (1 + w ^ 2 / a) / Λ)
      (-((2 * w / a) / (1 + w ^ 2 / a) / Λ)) w := fun w => by
    have h1 : HasDerivAt (fun w : ℝ => 1 + w ^ 2 / a) (2 * w / a) w := by
      simpa using ((hasDerivAt_pow 2 w).div_const a).const_add 1
    exact ((h1.log (hpos w).ne').div_const Λ).const_sub 2
  refine ⟨fun w => Real.smoothTransition (2 - Real.log (1 + w ^ 2 / a) / Λ), ?_,
    fun w => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_,
    fun w hw => ?_, fun w => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (((contDiff_const.add ((contDiff_id.pow 2).div_const a)).log fun w => (hpos w).ne').div_const
        Λ))
  · filter_upwards [(hu 0).continuousAt.eventually
      (Ioi_mem_nhds (show (1 : ℝ) < 2 - Real.log (1 + (0 : ℝ) ^ 2 / a) / Λ by norm_num))] with w hw
    exact Real.smoothTransition.one_of_one_le (le_of_lt hw)
  · have hneg : 2 - Real.log (1 + w ^ 2 / a) / Λ < 0 := by
      have h1 : Real.exp (3 * Λ) ≤ 1 + w ^ 2 / a := by
        have h2 : w₂ ^ 2 / a ≤ w ^ 2 / a := by
          gcongr ?_ / a
          rw [← sq_abs w]
          exact pow_le_pow_left₀ hw₂.le hw 2
        have h3 : w₂ ^ 2 / a = Real.exp (3 * Λ) := by simp only [a]; field_simp
        linarith
      have h4 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h4
      have h5 : 3 ≤ Real.log (1 + w ^ 2 / a) / Λ := (le_div_iff₀ hΛ).2 h4
      linarith
    filter_upwards [(hu w).continuousAt.eventually (Iio_mem_nhds hneg)] with z hz
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
  · have hd : HasDerivAt (fun w => Real.smoothTransition (2 - Real.log (1 + w ^ 2 / a) / Λ))
        (deriv Real.smoothTransition (2 - Real.log (1 + w ^ 2 / a) / Λ) *
          -((2 * w / a) / (1 + w ^ 2 / a) / Λ)) w :=
      (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        _).hasDerivAt).comp w (hu w)
    rw [hd.deriv]
    have hq : w ^ 2 / a / (1 + w ^ 2 / a) ≤ 1 := (div_le_one (hpos w)).2 (by linarith)
    have hq0 : 0 ≤ w ^ 2 / a / (1 + w ^ 2 / a) := by positivity
    rw [show w * (deriv Real.smoothTransition (2 - Real.log (1 + w ^ 2 / a) / Λ) *
        -((2 * w / a) / (1 + w ^ 2 / a) / Λ)) =
        -(deriv Real.smoothTransition (2 - Real.log (1 + w ^ 2 / a) / Λ) *
          (2 * (w ^ 2 / a / (1 + w ^ 2 / a)) / Λ)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * (w ^ 2 / a / (1 + w ^ 2 / a)) / Λ by positivity)]
    calc |deriv Real.smoothTransition (2 - Real.log (1 + w ^ 2 / a) / Λ)| *
          (2 * (w ^ 2 / a / (1 + w ^ 2 / a)) / Λ) ≤ (max D 0 + 1) * (2 * 1 / Λ) := by
            gcongr
            have := hD (2 - Real.log (1 + w ^ 2 / a) / Λ)
            rw [Real.norm_eq_abs] at this
            linarith [le_max_left D 0]
      _ = η := by simp only [Λ]; field_simp

/-- A vector of space with vanishing last coordinate. -/
theorem vertical_foot (x : ℝ × ℝ × ℝ) : x - (x.1, x.2.1, 0) = (0, 0, x.2.2) := by
  ext <;> simp

/-- The blend on one closed half: its values and its derivative. -/
theorem exists_half_derivative {q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)} (hS : Convex ℝ S)
    (hfoot : ∀ x ∈ S, (x.1, x.2.1, (0 : ℝ)) ∈ S) {r δ : ℝ}
    (hD : ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) r ∩ S, HasFDerivWithinAt q (D x) S x ∧
      ‖D x - D 0‖ ≤ δ)
    (hplane : ∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) r, x.2.2 = 0 → q x = x)
    {β₁ : ℝ × ℝ × ℝ → ℝ} (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₁01 : ∀ x, β₁ x ∈ Icc (0 : ℝ) 1)
    (hβ₁s : tsupport β₁ ⊆ closedBall 0 r) {C η w₂ : ℝ} (hC : ∀ x, ‖fderiv ℝ β₁ x‖ ≤ C)
    {β₂ : ℝ → ℝ} (hβ₂ : ContDiff ℝ ∞ β₂) (hβ₂01 : ∀ w, β₂ w ∈ Icc (0 : ℝ) 1)
    (hβ₂0 : ∀ w, w₂ ≤ |w| → β₂ =ᶠ[𝓝 w] 0) (hη : ∀ w, |w * deriv β₂ w| ≤ η)
    {x : ℝ × ℝ × ℝ} (hxS : x ∈ S) :
    ∃ c ∈ Icc (0 : ℝ) 1, ∃ A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivWithinAt (fun x => x + (β₁ x * β₂ x.2.2) • (q x - x)) A S x ∧
      ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • D 0)‖ ≤
        |δ| + (‖D 0 - ContinuousLinearMap.id ℝ _‖ + |δ|) * (|C| * |w₂| + |η|) := by
  set K := ‖D 0 - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ + |δ|
  have hK : 0 ≤ K := by positivity
  let p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  by_cases hs : x ∈ tsupport β₁ ∧ |x.2.2| < w₂
  · obtain ⟨hx₁, hw⟩ := hs
    have hxb := hβ₁s hx₁
    obtain ⟨hq, hDx⟩ := hD x ⟨hxb, hxS⟩
    refine ⟨β₁ x * β₂ x.2.2, ⟨mul_nonneg (hβ₁01 x).1 (hβ₂01 _).1,
      mul_le_one₀ (hβ₁01 x).2 (hβ₂01 _).1 (hβ₂01 _).2⟩, _,
      (hasFDerivWithinAt_id x S).add
        ((((hβ₁.differentiable (by simp) x).hasFDerivAt.mul
          ((hβ₂.differentiable (by simp) x.2.2).hasDerivAt.comp_hasFDerivAt x
            p.hasFDerivAt)).hasFDerivWithinAt).smul (hq.sub (hasFDerivWithinAt_id x S))), ?_⟩
    set c := β₁ x * β₂ x.2.2
    set z : ℝ × ℝ × ℝ := (x.1, x.2.1, 0)
    have hzb : z ∈ closedBall (0 : ℝ × ℝ × ℝ) r := by
      rw [mem_closedBall_zero_iff] at hxb ⊢
      refine le_trans ?_ hxb
      simp only [z, Prod.norm_def, norm_zero]
      exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))
    have hval : ‖q x - x‖ ≤ K * |x.2.2| := by
      have h := ((convex_closedBall (0 : ℝ × ℝ × ℝ) r).inter
        hS).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => q y - y) (C := K)
        (fun y hy => (((hD y hy).1.sub (hasFDerivWithinAt_id y S))).mono inter_subset_right)
        (fun y hy => by
          rw [show D y - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) =
            (D y - D 0) + (D 0 - ContinuousLinearMap.id ℝ _) by abel]
          refine (norm_add_le _ _).trans ?_
          rw [add_comm]
          exact add_le_add le_rfl ((hD y hy).2.trans (le_abs_self δ)))
        ⟨hzb, hfoot x hxS⟩ ⟨hxb, hxS⟩
      simp only [hplane z hzb rfl, sub_self, sub_zero] at h
      refine h.trans_eq ?_
      rw [show x - z = (0, 0, x.2.2) from vertical_foot x]
      simp [Prod.norm_def]
    set Q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := β₁ x • (deriv β₂ x.2.2 • p) + β₂ x.2.2 • fderiv ℝ β₁ x
    calc _ = ‖c • (D x - D 0) + Q.smulRight (q x - x)‖ := by
          refine congrArg _ (ContinuousLinearMap.ext fun v => ?_)
          simp [c, Q, p]
          module
      _ ≤ 1 * |δ| + (1 * (|deriv β₂ x.2.2| * 1) + 1 * |C|) * (K * |x.2.2|) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hβ₁01 x).1 (hβ₂01 _).1)]
            exact mul_le_mul (mul_le_one₀ (hβ₁01 x).2 (hβ₂01 _).1 (hβ₂01 _).2)
              (hDx.trans (le_abs_self _)) (norm_nonneg _) zero_le_one
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            refine mul_le_mul ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hval (norm_nonneg _)
              (by positivity)
            · rw [norm_smul, norm_smul, Real.norm_of_nonneg (hβ₁01 x).1, Real.norm_eq_abs]
              refine mul_le_mul (hβ₁01 x).2 (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
                (by positivity) zero_le_one
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
              rw [one_mul]
              exact (norm_snd_le v.2).trans (norm_snd_le v)
            · rw [norm_smul, Real.norm_of_nonneg (hβ₂01 _).1]
              exact mul_le_mul (hβ₂01 _).2 ((hC x).trans (le_abs_self _)) (norm_nonneg _)
                zero_le_one
      _ = |δ| + K * (|x.2.2 * deriv β₂ x.2.2| + |C| * |x.2.2|) := by rw [abs_mul]; ring
      _ ≤ |δ| + K * (|η| + |C| * |w₂|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ((hη _).trans (le_abs_self _))
            (mul_le_mul_of_nonneg_left (hw.le.trans (le_abs_self _)) (abs_nonneg _))) hK)
      _ = |δ| + K * (|C| * |w₂| + |η|) := by ring
  · refine ⟨0, left_mem_Icc.2 zero_le_one, ContinuousLinearMap.id ℝ _, ?_, ?_⟩
    · refine ((hasFDerivAt_id x).congr_of_eventuallyEq ?_).hasFDerivWithinAt
      rcases not_and_or.1 hs with h | h
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
        simp [hy]
      · filter_upwards [p.continuous.continuousAt.eventually (hβ₂0 _ (not_lt.1 h))] with y hy
        simp [show β₂ y.2.2 = 0 from hy]
    · simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, norm_zero]
      positivity

/-- **A crease blended away.**  Let `q` fix the plane and be differentiable on both closed halves,
with derivatives continuous at `0` whose values there are, up to a positive factor `m`, nearer the
identity than one, as is the identity itself.  Then a homeomorphism with small support is `q`
near `0` and has on each half derivatives near the segment from the identity to that of `q`. -/
theorem exists_halves_blend {q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    {Dp Dm : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hp : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ x.2.2 →
      HasFDerivWithinAt q (Dp x) {x | 0 ≤ x.2.2} x)
    (hpc : ContinuousWithinAt Dp {x | 0 ≤ x.2.2} 0)
    (hm : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 ≤ 0 →
      HasFDerivWithinAt q (Dm x) {x | x.2.2 ≤ 0} x)
    (hmc : ContinuousWithinAt Dm {x | x.2.2 ≤ 0} 0)
    (hplane : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 = 0 → q x = x)
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : θ < 1) (h1 : |1 - μ⁻¹| ≤ θ)
    (h2 : ‖ContinuousLinearMap.id ℝ _ - μ⁻¹ • Dp 0‖ ≤ θ)
    (h3 : ‖ContinuousLinearMap.id ℝ _ - μ⁻¹ • Dm 0‖ ≤ θ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ H : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ x, ρ < ‖x‖ → H x = x) ∧
      (∀ x, x.2.2 = 0 → H x = x) ∧ (∀ᶠ x in 𝓝 0, H x = q x) ∧
      (∃ β : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ tsupport β ⊆ ball 0 R ∧
        ∀ x, H x = x + β x • (q x - x)) ∧
      (∀ x, 0 ≤ x.2.2 → ∃ c ∈ Icc (0 : ℝ) 1, ∃ A, HasFDerivWithinAt H A {x | 0 ≤ x.2.2} x ∧
        ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • Dp 0)‖ ≤ ε) ∧
      ∀ x, x.2.2 ≤ 0 → ∃ c ∈ Icc (0 : ℝ) 1, ∃ A, HasFDerivWithinAt H A {x | x.2.2 ≤ 0} x ∧
        ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • Dm 0)‖ ≤ ε := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans h1
  set ε' := min ε (μ * (1 - θ) / 2)
  have hε' : 0 < ε' := lt_min hε (by nlinarith)
  set K := max ‖Dp 0 - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖
    ‖Dm 0 - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ + ε'
  have hK : 0 < K := by positivity
  obtain ⟨C, hC0, hcut⟩ := exists_scaled_cutoff (E := ℝ × ℝ × ℝ)
  have hsmall : ∀ {D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)},
      ContinuousWithinAt D S 0 → ∀ᶠ x in 𝓝 (0 : ℝ × ℝ × ℝ), x ∈ S → ‖D x - D 0‖ ≤ ε' / 3 := by
    intro D S hD
    have h : ∀ᶠ x in 𝓝[S] (0 : ℝ × ℝ × ℝ), ‖D x - D 0‖ < ε' / 3 := by
      have := hD.tendsto.eventually (ball_mem_nhds (D 0) (show 0 < ε' / 3 by positivity))
      simpa [dist_eq_norm] using this
    exact (eventually_nhdsWithin_iff.1 h).mono fun x hx hxS => (hx hxS).le
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hsmall hpc).and (hsmall hmc))
  set r := min (min (r₀ / 2) (R / 2)) ρ
  have hr : 0 < r := lt_min (lt_min (by linarith) (by linarith)) hρ
  have hrr₀ : closedBall (0 : ℝ × ℝ × ℝ) r ⊆ ball 0 r₀ :=
    closedBall_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
  have hrR : closedBall (0 : ℝ × ℝ × ℝ) r ⊆ ball 0 R :=
    closedBall_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith))
  obtain ⟨β₁, hβ₁, hβ₁01, hβ₁1, hβ₁s, hβ₁d⟩ := hcut r hr
  set w₂ := ε' / (3 * K * (C / r + 1))
  have hw₂ : 0 < w₂ := by positivity
  obtain ⟨β₂, hβ₂, hβ₂01, hβ₂1, hβ₂0, hβ₂d⟩ :=
    exists_slow_cutoff (η := ε' / (3 * K)) (by positivity) hw₂
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => x + (β₁ x * β₂ x.2.2) • (q x - x) with hf
  have hside : ∀ (D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
      Convex ℝ S → (∀ x ∈ S, (x.1, x.2.1, (0 : ℝ)) ∈ S) →
      (∀ x ∈ closedBall (0 : ℝ × ℝ × ℝ) r ∩ S, HasFDerivWithinAt q (D x) S x ∧
        ‖D x - D 0‖ ≤ ε' / 3) → ‖D 0 - ContinuousLinearMap.id ℝ _‖ + ε' / 3 ≤ K →
      ∀ x ∈ S, ∃ c ∈ Icc (0 : ℝ) 1, ∃ A, HasFDerivWithinAt f A S x ∧
        ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • D 0)‖ ≤ ε' := by
    intro D S hS hfoot hD hDK x hx
    obtain ⟨c, hc, A, hA, hle⟩ := exists_half_derivative hS hfoot hD
      (fun y hy h0 => hplane y (hrR hy) h0) hβ₁ hβ₁01 hβ₁s hβ₁d hβ₂ hβ₂01 hβ₂0 hβ₂d hx
    refine ⟨c, hc, A, hA, hle.trans ?_⟩
    rw [abs_of_pos (show 0 < ε' / 3 by positivity), abs_of_pos hw₂,
      abs_of_nonneg (show 0 ≤ C / r by positivity),
      abs_of_pos (show 0 < ε' / (3 * K) by positivity)]
    have h4 : (C / r) * w₂ ≤ ε' / (3 * K) := by
      simp only [w₂]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hK hε', show 0 ≤ C / r by positivity]
    calc ε' / 3 + (‖D 0 - ContinuousLinearMap.id ℝ _‖ + ε' / 3) * ((C / r) * w₂ + ε' / (3 * K))
        ≤ ε' / 3 + K * (ε' / (3 * K) + ε' / (3 * K)) := by gcongr
      _ = ε' := by field_simp; ring
  have hfp := hside Dp {x | 0 ≤ x.2.2}
    (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) (fun x _ => le_refl (0 : ℝ))
    (fun x hx => ⟨hp x (hrR hx.1) hx.2, (hball x (hrr₀ hx.1)).1 hx.2⟩)
    (by simp only [K]; linarith [le_max_left (‖Dp 0 - ContinuousLinearMap.id ℝ _‖)
          (‖Dm 0 - ContinuousLinearMap.id ℝ _‖)])
  have hfm := hside Dm {x | x.2.2 ≤ 0}
    (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) (fun x _ => le_refl (0 : ℝ))
    (fun x hx => ⟨hm x (hrR hx.1) hx.2, (hball x (hrr₀ hx.1)).2 hx.2⟩)
    (by simp only [K]; linarith [le_max_right (‖Dp 0 - ContinuousLinearMap.id ℝ _‖)
          (‖Dm 0 - ContinuousLinearMap.id ℝ _‖)])
  -- scaled by `μ⁻¹` it is the identity up to a contraction
  set θ' := θ + μ⁻¹ * ε'
  have hθ'0 : 0 ≤ θ' := by positivity
  have hθ'1 : θ' < 1 := by
    have h4 : μ⁻¹ * ε' ≤ (1 - θ) / 2 := by
      calc μ⁻¹ * ε' ≤ μ⁻¹ * (μ * (1 - θ) / 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (1 - θ) / 2 := by field_simp
    simp only [θ']
    linarith
  have hlip : ∀ (D0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)), Convex ℝ S →
      ‖ContinuousLinearMap.id ℝ _ - μ⁻¹ • D0‖ ≤ θ →
      (∀ x ∈ S, ∃ c ∈ Icc (0 : ℝ) 1, ∃ A, HasFDerivWithinAt f A S x ∧
        ‖A - ((1 - c) • ContinuousLinearMap.id ℝ _ + c • D0)‖ ≤ ε') →
      LipschitzOnWith (⟨θ', hθ'0⟩ : ℝ≥0) (fun x => x - μ⁻¹ • f x) S := by
    intro D0 S hS hD0 hd
    choose! c hc A hA hle using hd
    refine hS.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => ContinuousLinearMap.id ℝ _ - μ⁻¹ • A x)
      (fun x hx => (hasFDerivWithinAt_id x S).sub ((hA x hx).const_smul μ⁻¹)) fun x hx => ?_
    show ‖ContinuousLinearMap.id ℝ _ - μ⁻¹ • A x‖ ≤ θ'
    rw [show ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) - μ⁻¹ • A x =
        ((1 - c x) * (1 - μ⁻¹)) • ContinuousLinearMap.id ℝ _ +
          c x • (ContinuousLinearMap.id ℝ _ - μ⁻¹ • D0) -
          μ⁻¹ • (A x - ((1 - c x) • ContinuousLinearMap.id ℝ _ + c x • D0)) by module]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (hc x hx).1, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sub_nonneg.2 (hc x hx).2)]
      calc (1 - c x) * |1 - μ⁻¹| * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)‖ +
            c x * ‖ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) - μ⁻¹ • D0‖
          ≤ (1 - c x) * θ * 1 + c x * θ := by
            gcongr
            · exact mul_nonneg (sub_nonneg.2 (hc x hx).2) hθ0
            · exact sub_nonneg.2 (hc x hx).2
            · exact ContinuousLinearMap.norm_id_le
            · exact (hc x hx).1
        _ = θ := by ring
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hle x hx) (by positivity)
  obtain ⟨F, hF⟩ := exists_homeomorph_of_lipschitz (show (⟨θ', hθ'0⟩ : ℝ≥0) < 1 from hθ'1)
    (lipschitzWith_of_halves
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (hlip (Dp 0) _ (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) h2 hfp)
      (hlip (Dm 0) _ (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) h3 hfm))
  have hH : ∀ x, F.trans (Homeomorph.smulOfNeZero μ hμ.ne') x = f x := fun x => by
    simp [hF, smul_smul, mul_inv_cancel₀ hμ.ne']
  refine ⟨F.trans (Homeomorph.smulOfNeZero μ hμ.ne'), fun x hx => ?_, fun x hx => ?_, ?_,
    ⟨fun x => β₁ x * β₂ x.2.2, hβ₁.mul (hβ₂.comp contDiff_snd.snd),
      ((tsupport_mul_subset_left).trans hβ₁s).trans hrR, hH⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have h : β₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      absurd ((mem_closedBall_zero_iff.1 (hβ₁s h)).trans (min_le_right _ _)) (not_le.2 hx)
    simp [hH, f, h]
  · by_cases h : x ∈ tsupport β₁
    · simp [hH, f, hplane x (hrR (hβ₁s h)) hx]
    · simp [hH, f, image_eq_zero_of_notMem_tsupport h]
  · have hc : Tendsto (fun x : ℝ × ℝ × ℝ => x.2.2) (𝓝 0) (𝓝 0) :=
      (continuous_snd.comp continuous_snd).tendsto' _ _ rfl
    filter_upwards [hβ₁1, hc.eventually hβ₂1] with x h4 h5
    simp [hH, f, h4, h5]
  · obtain ⟨c, hc, A, hA, hle⟩ := hfp x hx
    exact ⟨c, hc, A, hA.congr (fun y _ => hH y) (hH x), hle.trans (min_le_left _ _)⟩
  · obtain ⟨c, hc, A, hA, hle⟩ := hfm x hx
    exact ⟨c, hc, A, hA.congr (fun y _ => hH y) (hH x), hle.trans (min_le_left _ _)⟩

end FieldTheoryResults.Orbifold.Rigidity

end
