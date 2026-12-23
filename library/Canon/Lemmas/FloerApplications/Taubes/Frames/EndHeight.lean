/-
The height of a holomorphic curve near its punctures.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.FramedTube
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndLift
import Canon.Lemmas.FloerApplications.Taubes.Frames.TangentFields
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends

/-!
# The height near a puncture

Near a puncture the height of a holomorphic curve in a symplectisation grows like that of the
cylinder over a closed orbit, with its derivative.  So it has no critical points there, and the
curve is an immersion transverse to the contact planes.

## Main results

* `FarFloer.Taubes.exists_isEndLift_of_isEnd`: each end is close to a cylinder.
* `FarFloer.Taubes.IsEndLift.tendsto_height`: the derivative of the height along a vector field.
* `FarFloer.Taubes.eventually_heightDeriv_ne_zero`: the height has no critical points.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {p : v.Domain} {s : ℤˣ}

/-- Every end of a curve has coordinates in which it is close to a cylinder. -/
theorem exists_isEndLift_of_isEnd [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) {C : Set M} {m : ℕ} (hC : v.IsEnd α p s C m) :
    ∃ θ T Ψ K U R, 0 < T ∧ IsEndLift v p s θ T Ψ K U R := by
  obtain ⟨hm, γ, T, c, hγ, rfl, -, hW⟩ := hC
  obtain ⟨ψ, hψ, hψα, hψ0⟩ := exists_section_ne_zero hα (countable_singleton (range γ))
    (singleton_subset_iff.2 ⟨γ, T, hγ, rfl⟩)
  obtain ⟨Ψ, K, hK⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => hψ0 _ rfl _ (mem_range_self t)
  have hT : 0 < m * T := mul_pos (Nat.cast_pos.2 hm) hγ.1
  obtain ⟨U, R, h⟩ := exists_isEndLift (θ := c / (m * T)) (s := s) (p := p) hα hn hJ hv hT hγ.2.1
    (hK.isTube.cover hm) fun W hWd => (hW W hWd).mono fun r hr t => by
      rw [mul_add, mul_div_cancel₀ _ hT.ne', add_comm]
      exact hr t
  exact ⟨_, _, _, _, U, R, hT, h⟩

section Height

omit [IsManifold (𝓡 3) ∞ M]
variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
  {θ T : ℝ} {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {U : ℂ → ℝ × ℝ × ℂ} {R : ℝ}
include hv

/-- The height has no critical points near a puncture. -/
theorem IsEndLift.eventually_heightDeriv_ne_zero (hT : T ≠ 0) (h : IsEndLift v p s θ T Ψ K U R) :
    ∀ᶠ z in 𝓝[≠] p, v.heightDeriv z ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have ht : Tendsto (endCoordinate v p s) (𝓝[≠] p) (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p s)
  obtain ⟨R', hR'⟩ := exists_endMap s (eventually_mem_interior p)
  have h0 : Tendsto (fun A : ℂ →L[ℝ] ℝ × ℝ × ℂ => (A 1).1) (𝓝 cylinderMap) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [cylinderMap])
  filter_upwards [ht.eventually (tendsto_comap.eventually (eventually_gt_atTop (max R R'))),
    ht.eventually ((h0.comp h.tendsto_fderiv).eventually_ne one_ne_zero), self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with z h1 h2 h3 h4 h8
  have hz : endMap v p s (endCoordinate v p s z) = z := endMap_endCoordinate s h4 h3
  set ζ := endCoordinate v p s z
  obtain ⟨h6, -, h7⟩ := hR' ζ ((le_max_right _ _).trans_lt h1)
  have h9 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (v.map z).1) (endMap v p s ζ) 0 := by
    rw [hz]
    exact (((contMDiff_fst.comp_contMDiffOn hv).contMDiffAt (isOpen_punctured.mem_nhds
      (hz ▸ h7))).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv h8
  have h10 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (endMap v p s) ζ := by
    have h11 : ContDiffAt ℝ ∞ (fun ζ : ℂ => chartAt ℂ p p + exp (-(2 * Real.pi * (s : ℤ) * ζ))) ζ :=
      contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).neg.cexp)
    exact (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt ℂ p).open_target.mem_nhds h6)).comp ζ h11.contMDiffAt).congr_of_eventuallyEq
        (.of_forall fun ζ => endMap_eq v p s ζ) |>.mdifferentiableAt (by simp)
  have ho : IsOpen {ζ : ℂ | R < s * ζ.re} := isOpen_lt continuous_const (by fun_prop)
  have h11 := ho.mem_nhds ((le_max_left _ _).trans_lt h1)
  have h12 := ((h.contDiffOn.contDiffAt h11).differentiableAt (by simp)).hasFDerivAt.fst.const_mul T
  have h13 := hasMFDerivAt_unique (h9.comp ζ h10.hasMFDerivAt)
    (h12.hasMFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [h11] with ζ' h14
      exact congrArg Prod.fst (h.map_endMap h14)))
  have h14 : (0 : ℝ) = T * (fderiv ℝ U ζ 1).1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h13
  exact mul_ne_zero hT h2 h14.symm

/-- **The height at an end**: the derivative of the height along the vector field tends to the
period, turned as the field. -/
theorem IsEndLift.tendsto_height {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ}
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) (h : IsEndLift v p (σ p) θ T Ψ K U R) :
    Tendsto (fun z => (v.heightDeriv z (X z) - I * v.heightDeriv z (I * X z)) *
      (endTurn v p (σ p) (l p) z)⁻¹) (𝓝[≠] p) (𝓝 (T : ℂ)) := by
  have ht : Tendsto (endCoordinate v p (σ p)) (𝓝[≠] p)
      (comap (fun ζ : ℂ => (σ p : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p (σ p))
  have htrue : ∀ᶠ z in 𝓝[≠] p, True := .of_forall fun _ => trivial
  obtain ⟨R₁, hc, -⟩ := exists_isCoordinate_end hX hp htrue
  obtain ⟨R₂, hR₂⟩ := exists_endMap (σ p) htrue
  let G (A : ℂ →L[ℝ] ℝ × ℝ × ℂ) : ℂ := T * ((A 1).1 - I * (A I).1)
  have hG : Continuous G := by
    have h1 (w : ℂ) : Continuous fun A : ℂ →L[ℝ] ℝ × ℝ × ℂ => (((A w).1 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_fst.comp (by fun_prop))
    exact continuous_const.mul ((h1 1).sub (continuous_const.mul (h1 I)))
  have hG0 : G cylinderMap = T := by simp [G, cylinderMap]
  refine ((hG.tendsto' _ _ hG0).comp (h.tendsto_fderiv.comp ht)).congr' ?_
  filter_upwards [ht.eventually (tendsto_comap.eventually (eventually_gt_atTop
    (max R (max R₁ R₂)))), self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z hz hzp hzs
  set ζ := endCoordinate v p (σ p) z
  have hzζ : endMap v p (σ p) ζ = z := endMap_endCoordinate (σ p) hzs hzp
  have h0 : R < σ p * ζ.re := (le_max_left _ _).trans_lt hz
  have h1 : R₁ < σ p * ζ.re := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hz
  have h2 : R₂ < σ p * ζ.re := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hz
  have hzi : z ∈ v.interior := hzζ ▸ hc.mem_interior h1
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (v.map z).1) z (v.heightDeriv z) :=
    ((contMDiff_fst.comp_contMDiffOn hv).contMDiffAt
      (isOpen_punctured.mem_nhds hzi)).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => ((v.map z).1 : ℂ)) z
      (ofRealCLM.comp (v.heightDeriv z)) := ofRealCLM.hasMFDerivAt.comp z hd
  have h3 := hc.operator_eq (T := 0) h1 (hzζ.symm ▸ hf.mdifferentiableAt)
  obtain ⟨L, hL, h4⟩ := surfaceOperator_of_mem (X := X) (T := 0)
    (f := fun z => ((v.map z).1 : ℂ)) hzi
  have h5 : HasFDerivAt ((fun z => ((v.map z).1 : ℂ)) ∘ endMap v p (σ p))
      (ofRealCLM.comp (T • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).comp (fderiv ℝ U ζ))) ζ := by
    have ho : IsOpen {ζ : ℂ | R < σ p * ζ.re} := isOpen_lt continuous_const (by fun_prop)
    have h6 := ((h.contDiffOn.contDiffAt (ho.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    refine (ofRealCLM.hasFDerivAt.comp ζ ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).hasFDerivAt.comp
      ζ h6)).const_mul T)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds h0] with w hw
    exact congrArg (fun q : ℝ × M => (q.1 : ℂ)) (h.map_endMap hw)
  rw [hzζ, h4, h5.fderiv, hL, hf.mfderiv] at h3
  have h6 : endTurn v p (σ p) (l p) z = exp (2 * Real.pi * l p * ζ.im * I) :=
    hzζ ▸ endTurn_endMap (l p) (hR₂ ζ h2).1
  have h7 : ‖endTurn v p (σ p) (l p) z‖ = 1 := by
    rw [h6, ← norm_exp_ofReal_mul_I (2 * Real.pi * l p * ζ.im)]
    push_cast
    rfl
  have h8 : ((T * (fderiv ℝ U ζ 1).1 : ℝ) : ℂ) + I * ((T * (fderiv ℝ U ζ I).1 : ℝ) : ℂ) =
      endTurn v p (σ p) (l p) z * (v.heightDeriv z (X z) + I * v.heightDeriv z (I * X z)) := by
    rw [h6]
    exact h3.trans (by rw [add_sub_cancel_right]; rfl)
  have h9 := congrArg conj h8
  simp only [map_mul, map_add, conj_I, conj_ofReal, ← inv_eq_conj h7, ofReal_mul] at h9
  change (T : ℂ) * (((fderiv ℝ U ζ 1).1 : ℝ) - I * ((fderiv ℝ U ζ I).1 : ℝ)) = _
  linear_combination h9

end Height

section Immersion

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- The height is stationary where the curve is tangent to the contact plane or not an immersion. -/
theorem heightDeriv_eq_zero_of_curveDeriv_eq {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {k : ℂ}
    (hk : k ≠ 0) {w : Space} (hw : contactCovector α (v.map z).2 w = 0)
    (h : curveDeriv v z k = (0, w)) : v.heightDeriv z = 0 := by
  have h1 : v.heightDeriv z k = 0 := congrArg Prod.fst h
  have h2 : v.heightDeriv z (I * k) = 0 := by
    refine (congrArg Prod.fst (complexStructure_curveDeriv
      (isStableStructure_of_isContactForm hα hJ) hz k)).symm.trans ?_
    rw [h]
    exact neg_eq_zero.2 hw
  refine ContinuousLinearMap.ext fun a => ?_
  have h3 : a = (a / k).re • k + (a / k).im • (I * k) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ hk]
  rw [h3, map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
  rfl

variable [CompactSpace M] [T2Space M] (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J)
  (hp : p ∈ v.punctures)
include hn hv hp

/-- **The height of a curve has no critical points near a puncture.** -/
theorem eventually_heightDeriv_ne_zero : ∀ᶠ z in 𝓝[≠] p, v.heightDeriv z ≠ 0 := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  obtain ⟨s, C, m, hC⟩ := hv.2.2.2.2.2.2.1 p hp
  obtain ⟨θ, T, Ψ, K, U, R, hT, h⟩ := exists_isEndLift_of_isEnd hα hn hJ hv hC
  exact h.eventually_heightDeriv_ne_zero hv.2.2.2.2.1 hT.ne'

/-- Near a puncture a curve is an immersion. -/
theorem eventually_injective_curveDeriv : ∀ᶠ z in 𝓝[≠] p, Function.Injective (curveDeriv v z) := by
  have : T2Space v.Domain := hv.2.1
  filter_upwards [eventually_heightDeriv_ne_zero hα hJ hn hv hp, eventually_mem_interior p]
    with z h1 h2
  refine (injective_iff_map_eq_zero _).2 fun k hk => by_contra fun h0 => h1 ?_
  exact heightDeriv_eq_zero_of_curveDeriv_eq hα hJ (hv.2.2.2.2.2.1 z h2) h0 (map_zero _) hk

/-- Near a puncture a curve is transverse to the contact planes. -/
theorem eventually_normalPart_ne_zero : ∀ᶠ z in 𝓝[≠] p, ∀ w : Space,
    contactCovector α (v.map z).2 w = 0 → w ≠ 0 → normalPart α J v z (0, w) ≠ 0 := by
  have : T2Space v.Domain := hv.2.1
  filter_upwards [eventually_heightDeriv_ne_zero hα hJ hn hv hp, eventually_mem_interior p]
    with z h1 h2 w hw hw0 h3
  obtain ⟨k, hk⟩ := exists_add_curveDeriv (α := α) (J := J) (v := v) (z := z) ((0, w) : ℝ × Space)
  rw [h3, zero_add] at hk
  refine h1 (heightDeriv_eq_zero_of_curveDeriv_eq hα hJ (hv.2.2.2.2.2.1 z h2) (fun h0 => hw0 ?_)
    hw hk.symm)
  rw [h0, map_zero] at hk
  exact congrArg Prod.snd hk

end Immersion

end FarFloer.Taubes
