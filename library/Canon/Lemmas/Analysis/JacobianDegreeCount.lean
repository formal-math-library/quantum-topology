/-
Signed counts of preimages do not change when a map is changed on a compact set.
-/
import Canon.Lemmas.Analysis.JacobianDegree
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Signed counts of preimages

Let two smooth maps of a finite-dimensional space agree off a compact subset of an open set `U`
and stay away from `v` there.  If `v` is a regular value of both, they have the same number of
preimages of `v`, counted with the signs of the Jacobian determinants: the degrees over a small
ball of the segment between the two maps form a continuous family of integers.

## Main results

* `Degree.finsum_sign_det_eq`: the two counts agree.
* `Degree.finsum_sign_det_eq_of_eqOn_closedBall`: the case of a closed ball.
-/

open MeasureTheory Metric Set Filter Module
open scoped Topology ContDiff

noncomputable section

namespace Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E} {F F' : E → E} {v : E}

/-- Two maps which agree off a compact set, and miss a ball about `v` there, have the same signed
count of preimages of `v`, if it is a regular value of both. -/
theorem finsum_sign_det_eq (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) (hF' : ContDiffOn ℝ ∞ F' U)
    (heq : ∀ x ∈ U, x ∉ K → F' x = F x) {r : ℝ} (hr : 0 < r)
    (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x - v‖)
    (hreg : ∀ x ∈ K, F x = v → (fderiv ℝ F x).det ≠ 0)
    (hreg' : ∀ x ∈ K, F' x = v → (fderiv ℝ F' x).det ≠ 0) :
    ∑ᶠ x ∈ K ∩ F ⁻¹' {v}, (SignType.sign (fderiv ℝ F x).det : ℤ) =
      ∑ᶠ x ∈ K ∩ F' ⁻¹' {v}, (SignType.sign (fderiv ℝ F' x).det : ℤ) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  -- the segment, moved so that the value is zero
  set G : ℝ → E → E := fun t x => (F x - v) + t • (F' x - F x) with hG
  have hGs : ∀ t, ContDiffOn ℝ ∞ (G t) U := fun t =>
    (hF.sub contDiffOn_const).add ((hF'.sub hF).const_smul t)
  have hGbig : ∀ t, ∀ x ∈ U, x ∉ K → r ≤ ‖G t x‖ := fun t x hx hxK => by
    simpa [hG, heq x hx hxK] using hbig x hx hxK
  choose k hk using fun t =>
    exists_int_setIntegral_det_fderiv_mul_comp μ hU hK hKU (hGs t) hr (hGbig t)
  have hdens : ∀ t (h : E → ℝ), ∫ x, density U (G t) h x ∂μ =
      ∫ x in U, (fderiv ℝ (G t) x).det * h (G t x) ∂μ := fun t h =>
    integral_indicator hU.measurableSet
  -- at the two ends the integer is the count
  have hcount : ∀ t, ∀ F₁ : E → E, G t = (fun x => F₁ x - v) →
      (∀ x ∈ K, F₁ x = v → (fderiv ℝ F₁ x).det ≠ 0) →
      k t = ∑ᶠ x ∈ K ∩ F₁ ⁻¹' {v}, (SignType.sign (fderiv ℝ F₁ x).det : ℤ) := by
    intro t F₁ hF₁ hreg₁
    have hd : ∀ x, fderiv ℝ (G t) x = fderiv ℝ F₁ x := fun x => by rw [hF₁, fderiv_sub_const]
    have hpre : K ∩ G t ⁻¹' {0} = K ∩ F₁ ⁻¹' {v} := by ext x; simp [hF₁, sub_eq_zero]
    obtain ⟨φ, hφ, hφs, hφpos, hφk⟩ := exists_bump_sum_sign μ hU hK hKU (hGs t) (hGbig t)
      (mem_ball_self (show 0 < r / 8 by linarith))
      fun x hx => by rw [hpre] at hx; rw [hd]; exact hreg₁ x hx.1 hx.2
    have hφc : HasCompactSupport φ :=
      (isCompact_closedBall (0 : E) (r / 4)).of_isClosed_subset (isClosed_tsupport _) hφs
    have h1 := hk t φ hφ hφc (hφs.trans (closedBall_subset_ball (by linarith)))
    rw [← hdens, hφk, hpre] at h1
    simp only [hd] at h1
    exact_mod_cast (mul_right_cancel₀ hφpos.ne' h1).symm
  -- the integer is continuous, hence constant
  let ψ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hψs : tsupport (ψ : E → ℝ) ⊆ ball 0 r := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (show r / 2 < r by linarith)
  have hval : ∀ t, (k t : ℝ) = (∫ x, density U (G t) ψ x ∂μ) / ∫ y, ψ y ∂μ := fun t => by
    rw [hdens, hk t ψ ψ.contDiff ψ.hasCompactSupport hψs,
      mul_div_cancel_right₀ _ (ψ.integral_pos (μ := μ)).ne']
  have hcont : Continuous fun p : ℝ × E => density U (G p.1) ψ p.2 := by
    have hsnd : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ U) U := fun p hp => hp.2
    have hfst : ContinuousOn Prod.fst ((univ : Set ℝ) ×ˢ U) := continuousOn_fst
    have hF2 := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp continuousOn_snd hsnd
    have hF2' := (hF'.continuousOn_fderiv_of_isOpen hU (by simp)).comp continuousOn_snd hsnd
    have hfd : ∀ p ∈ (univ : Set ℝ) ×ˢ U, fderiv ℝ (G p.1) p.2 =
        fderiv ℝ F p.2 + p.1 • (fderiv ℝ F' p.2 - fderiv ℝ F p.2) := fun p hp => by
      have h1 := ((hF.contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hF'.contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt
      exact ((h1.sub_const v).add ((h2.sub h1).const_smul p.1)).fderiv
    have hGc : ContinuousOn (fun p : ℝ × E => G p.1 p.2) ((univ : Set ℝ) ×ˢ U) :=
      ((hF.continuousOn.comp continuousOn_snd hsnd).sub continuousOn_const).add
        (hfst.smul ((hF'.continuousOn.comp continuousOn_snd hsnd).sub
          (hF.continuousOn.comp continuousOn_snd hsnd)))
    have hint : ContinuousOn (fun p : ℝ × E => (fderiv ℝ (G p.1) p.2).det * ψ (G p.1 p.2))
        ((univ : Set ℝ) ×ˢ U) :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (hF2.add (hfst.smul (hF2'.sub hF2)))).congr
          fun p hp => congrArg ContinuousLinearMap.det (hfd p hp)).mul
        (ψ.continuous.comp_continuousOn hGc)
    have hzero : ∀ p ∈ (univ : Set ℝ) ×ˢ U, p ∉ (univ : Set ℝ) ×ˢ K →
        (fderiv ℝ (G p.1) p.2).det * ψ (G p.1 p.2) = 0 := fun p hp hpK => by
      have := density_eq_zero (U := U) (hGbig p.1) hψs (x := p.2) fun h => hpK ⟨trivial, h⟩
      rwa [density, indicator_of_mem hp.2] at this
    refine (continuous_indicator_of_eq_zero (isOpen_univ.prod hU)
      (isClosed_univ.prod hK.isClosed) (prod_mono subset_rfl hKU) hint hzero).congr fun p => ?_
    by_cases hp : p.2 ∈ U <;> simp [density, hp]
  have hk_cont : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.toIsEmbedding.continuous_iff]
    have h1 : Continuous fun t => ∫ x in K, density U (G t) ψ x ∂μ :=
      continuous_parametric_integral_of_continuous hcont hK
    refine (h1.div_const (∫ y, ψ y ∂μ)).congr fun t => ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      density_eq_zero (hGbig t) hψs hx]
    exact (hval t).symm
  rw [← hcount 0 F (by simp [hG]) hreg, ← hcount 1 F' (by funext x; simp [hG]) hreg']
  exact PreconnectedSpace.constant inferInstance hk_cont

/-- Two maps defined near a closed ball which agree off a compact subset of the open ball have
the same signed count of preimages of a common regular value in the ball, if it is not a value
on the sphere. -/
theorem finsum_sign_det_eq_of_eqOn_closedBall {V : Set E} {c : E} {ρ : ℝ}
    (hρV : closedBall c ρ ⊆ V) (hF : ContDiffOn ℝ ∞ F V) (hF' : ContDiffOn ℝ ∞ F' V)
    (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) (heq : ∀ x ∈ closedBall c ρ, x ∉ K → F' x = F x)
    (hv : ∀ x ∈ sphere c ρ, F x ≠ v)
    (hreg : ∀ x ∈ ball c ρ, F x = v → (fderiv ℝ F x).det ≠ 0)
    (hreg' : ∀ x ∈ ball c ρ, F' x = v → (fderiv ℝ F' x).det ≠ 0) :
    ∑ᶠ x ∈ ball c ρ ∩ F ⁻¹' {v}, (SignType.sign (fderiv ℝ F x).det : ℤ) =
      ∑ᶠ x ∈ ball c ρ ∩ F' ⁻¹' {v}, (SignType.sign (fderiv ℝ F' x).det : ℤ) := by
  have hcl : ∀ F₁ : E → E, ContDiffOn ℝ ∞ F₁ V →
      IsCompact (closedBall c ρ ∩ F₁ ⁻¹' {v}) := fun F₁ h =>
    (isCompact_closedBall c ρ).of_isClosed_subset
      ((h.continuousOn.mono hρV).preimage_isClosed_of_isClosed isClosed_closedBall
        isClosed_singleton) inter_subset_left
  have hin : ∀ F₁ : E → E, (∀ x ∈ closedBall c ρ, x ∉ K → F₁ x = F x) →
      closedBall c ρ ∩ F₁ ⁻¹' {v} ⊆ ball c ρ := fun F₁ h x hx => by
    rcases (mem_closedBall.1 hx.1).lt_or_eq with h' | h'
    · exact mem_ball.2 h'
    · have hxs : x ∈ sphere c ρ := mem_sphere.2 h'
      have hxK : x ∉ K := fun hxK => (mem_ball.1 (hKρ hxK)).ne h'
      exact absurd ((h x hx.1 hxK).symm.trans hx.2) (hv x hxs)
  obtain ⟨ρ', hρ', hsub⟩ := exists_lt_subset_ball
    (((hK.union (hcl F hF)).union (hcl F' hF')).isClosed)
    (union_subset (union_subset hKρ (hin F fun _ _ _ => rfl)) (hin F' heq))
  have hsubK : K ⊆ closedBall c ρ' := fun x hx => ball_subset_closedBall (hsub (.inl (.inl hx)))
  obtain ⟨r, hr, hbig⟩ : ∃ r > (0 : ℝ), ∀ x ∈ ball c ρ, x ∉ closedBall c ρ' → r ≤ ‖F x - v‖ := by
    obtain ⟨r, hr, hle⟩ := ((isCompact_closedBall c ρ).diff (isOpen_ball (x := c) (ε := ρ')))
      |>.exists_forall_le' (f := fun x => ‖F x - v‖) (a := (0 : ℝ))
      ((hF.continuousOn.mono (sdiff_subset.trans hρV)).sub continuousOn_const).norm
      (fun x hx => norm_pos_iff.2 (sub_ne_zero.2 fun he => hx.2 (hsub (.inl (.inr ⟨hx.1, he⟩)))))
    exact ⟨r, hr, fun x hx hx' =>
      hle x ⟨ball_subset_closedBall hx, fun h => hx' (ball_subset_closedBall h)⟩⟩
  have hUV : ball c ρ ⊆ V := ball_subset_closedBall.trans hρV
  have hρ'ρ : closedBall c ρ' ⊆ ball c ρ := closedBall_subset_ball hρ'
  have hset : ∀ F₁ : E → E, closedBall c ρ ∩ F₁ ⁻¹' {v} ⊆ ball c ρ' →
      ball c ρ ∩ F₁ ⁻¹' {v} = closedBall c ρ' ∩ F₁ ⁻¹' {v} := fun F₁ h =>
    Subset.antisymm (fun x hx => ⟨ball_subset_closedBall (h ⟨ball_subset_closedBall hx.1, hx.2⟩),
      hx.2⟩) fun x hx => ⟨hρ'ρ hx.1, hx.2⟩
  rw [hset F fun x hx => hsub (.inl (.inr hx)), hset F' fun x hx => hsub (.inr hx)]
  exact finsum_sign_det_eq isOpen_ball (isCompact_closedBall c ρ') hρ'ρ
    (hF.mono hUV) (hF'.mono hUV)
    (fun x hx hx' => heq x (ball_subset_closedBall hx) fun h => hx' (hsubK h)) hr hbig
    (fun x hx => hreg x (hρ'ρ hx)) fun x hx => hreg' x (hρ'ρ hx)

end Degree
