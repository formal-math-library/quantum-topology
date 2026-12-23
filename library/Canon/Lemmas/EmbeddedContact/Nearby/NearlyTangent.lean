/-
Curves near a holomorphic curve are nearly tangent to it.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalChart
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.Nearby.TangentDirection
import Canon.Lemmas.EmbeddedContact.Nearby.TangentPlanes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.EmbeddedCurve
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Nearby.CurveChart

/-!
# Nearly tangent curves

If a sequence of curves in a symplectisation tends to an embedded holomorphic curve with
multiplicity one, then near each point the curves are nearly tangent to the limit: where they meet
its normal discs, their tangent planes are graphs of linear maps of small size.

The manifold is in the universe `Type`, not in an arbitrary one, as it is in
`EmbeddedContact.exists_isBox_constantMove`.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_eventually_isNearlyTangent`: this statement.
-/

open Filter Manifold Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- A plane whose vectors have small second coordinates is the graph of a small linear map. -/
theorem exists_equiv_of_norm_snd_lt {B : ℂ →L[ℝ] ℂ × ℂ} {κ η s : ℝ} {b : ℂ}
    (hB : ∀ h, h ≠ 0 → ‖(B h).2‖ < κ * ‖(B h).1‖) (hs : 0 < s) (hb : b ≠ 0) (hη : 0 ≤ η)
    (hκ : κ ≤ η * ‖b‖) : ∃ (A : ℂ ≃L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ), ‖L‖ ≤ η ∧
      ∀ h, A h = b * s • (B h).1 ∧ L (A h) = s • (B h).2 := by
  let F : ℂ →ₗ[ℝ] ℂ := (b • s • (ContinuousLinearMap.fst ℝ ℂ ℂ).comp B : ℂ →L[ℝ] ℂ)
  have hF (h : ℂ) : F h = b * s • (B h).1 := rfl
  have hi : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).2 fun h h0 => by_contra fun hh => ?_
    have h1 := hB h hh
    rw [hF, mul_eq_zero, or_iff_right hb, smul_eq_zero, or_iff_right hs.ne'] at h0
    rw [h0, norm_zero, mul_zero] at h1
    exact absurd h1 (norm_nonneg _).not_gt
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo F hi).toContinuousLinearEquiv
  have hA (h : ℂ) : A h = b * s • (B h).1 := rfl
  let L : ℂ →L[ℝ] ℂ := (s • (ContinuousLinearMap.snd ℝ ℂ ℂ).comp B).comp (A.symm : ℂ →L[ℝ] ℂ)
  have hL (h : ℂ) : L (A h) = s • (B h).2 := congrArg (fun h => s • (B h).2) (A.symm_apply_apply h)
  refine ⟨A, L, ContinuousLinearMap.opNorm_le_bound _ hη fun x => ?_, fun h => ⟨hA h, hL h⟩⟩
  obtain ⟨h, rfl⟩ := A.surjective x
  rw [hL, hA, norm_mul, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
  by_cases h0 : h = 0
  · simp [h0]
  · have h1 := (hB h h0).le.trans (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))
    nlinarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {u : Parametrisation M}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {v : ℕ → Parametrisation M}
  {E : TangentBundle (𝓡 3) M → M} {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ}
  {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ} {T : u.Domain → ℂ →L[ℝ] ℂ}
  {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **Near a point of the limit** the curves are nearly tangent to it. -/
theorem TendstoCurrent.exists_eventually_isNearlyTangent (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hi : InjOn u.map u.interior) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1)) {z₀ : u.Domain}
    (hz₀ : z₀ ∈ u.interior) {η : ℝ} (hη : 0 < η) : ∃ O ∈ 𝓝 z₀, ∃ r > 0, ∀ᶠ n in atTop, ∀ z ∈ O,
      ∀ w, ‖w‖ < r → ∀ ζ ∈ (v n).interior, (v n).map ζ = (constantMove α J E u f w).map z →
        IsNearlyTangent α J E u f Y (v n) η z w ζ := by
  obtain ⟨b, hb, hb0, h1⟩ := exists_isBox_constantMove hα hn hJ hE hu hz₀
  obtain ⟨c, hc, hc'⟩ := h.exists_isBrokenLimit
  have hu' := hu.isCurve.isTamedCurve hα hJ
  have := hu'.2.1
  have := hu'.2.2.2.1
  set χ := chartAt ℂ z₀
  set ζ₀ := χ z₀
  have hχ : z₀ ∈ χ.source := mem_chart_source ℂ z₀
  have hb2 : ∀ᶠ z in 𝓝 0, ‖b 0‖ / 2 < ‖b z‖ :=
    continuousAt_const.eventually_lt hb.norm (half_lt_self (norm_pos_iff.2 hb0))
  obtain ⟨ρ, hρ, hbρ⟩ := Metric.eventually_nhds_iff_ball.1 hb2
  obtain ⟨s, ⟨J₀, hΦ, hJ0, hJ9, hd⟩, hs0, hsρ⟩ := (h1.and (Ioo_mem_nhdsGT hρ)).exists
  set κ := fun z : ℂ => χ.symm (ζ₀ + s • z)
  set Φ := fun q : ℂ × ℂ => (constantMove α J E u f (s • q.2)).map (κ q.1)
  have hΦ0 (z : ℂ) : Φ (z, 0) = u.map (κ z) := by
    change (constantMove α J E u f (s • 0)).map (κ z) = _
    rw [smul_zero, map_constantMove_zero hE]
  have hX := isTamedStructure_complexStructure hα hJ
  have hz3 (z : ℂ) (hz : ‖z‖ < 3) : (z, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 3 := by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact hz
  have hφ : IsHolomorphicMap (complexStructure α J) (ball 0 1) fun z => Φ (z, 0) := by
    simp only [hΦ0]
    refine (hu'.isHolomorphicMap_chart z₀).comp_add_mul (w := ζ₀) (ρ := s)
      (χ.isOpen_inter_preimage_symm hu'.isOpen_interior) fun z hz => ?_
    have h2 := hd _ (hz3 z ((mem_ball_zero_iff.1 hz).trans (by norm_num)))
    exact ⟨h2.1, h2.2.1⟩
  -- the coordinates of points near `z₀`
  have hκ (z : u.Domain) (hz : z ∈ χ.source) : κ (s⁻¹ • (χ z - ζ₀)) = z := by
    change χ.symm (ζ₀ + s • s⁻¹ • (χ z - ζ₀)) = z
    rw [smul_inv_smul₀ hs0.ne', add_sub_cancel, χ.left_inv hz]
  have hO (t : ℝ) (ht : 0 < t) : {z ∈ χ.source | ‖s⁻¹ • (χ z - ζ₀)‖ < t} ∈ 𝓝 z₀ := by
    have h2 : ContinuousAt (fun z => ‖s⁻¹ • (χ z - ζ₀)‖) z₀ :=
      (((χ.continuousAt hχ).sub continuousAt_const).const_smul s⁻¹).norm
    filter_upwards [χ.open_source.mem_nhds hχ, h2.eventually_lt continuousAt_const
      (by simpa [ζ₀] using ht)] with z h3 h4 using ⟨h3, h4⟩
  obtain ⟨δ, hδ, hm⟩ : ∃ δ > 0, ∀ q : ℂ × ℂ, ‖q‖ ≤ δ →
      currentWeight (.single u.image 1) (Φ q) = if q.2 = 0 then 1 else 0 := by
    have h2 : Φ 0 = u.map z₀ := (hΦ0 0).trans (congrArg u.map (by simpa [κ] using χ.left_inv hχ))
    have h3 := (hΦ.contMDiffOn.contMDiffAt (ball_mem_nhds (0 : ℂ × ℂ) three_pos)).continuousAt
    rw [ContinuousAt, h2] at h3
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1
      (h3.eventually (hu'.eventually_forall_mem hi hz₀ (hO 3 three_pos)))
    refine ⟨min (δ / 2) 1, by positivity, fun q hq => ?_⟩
    have hq3 : ‖q‖ < 3 := (hq.trans (min_le_right _ _)).trans_lt (by norm_num)
    split_ifs with h5
    · exact currentWeight_single ⟨κ q.1, (hd q (mem_ball_zero_iff.2 hq3)).2.1,
        (hΦ0 q.1).symm.trans (congrArg Φ (Prod.ext rfl h5.symm))⟩
    · by_contra h6
      obtain ⟨S, hS, h7⟩ := currentWeight_ne_zero_iff.1 h6
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hS)
      obtain ⟨ζ, hζ, h8⟩ := h7
      have h9 := h4 q (mem_ball_zero_iff.2 ((hq.trans (min_le_left _ _)).trans_lt
        (half_lt_self hδ))) ζ hζ h8
      refine h5 (congrArg Prod.snd (hΦ.injOn (hz3 _ h9.2) (mem_ball_zero_iff.2 hq3) ?_)).symm
      rw [hΦ0, hκ ζ h9.1, h8]
  obtain ⟨r, hr, h2⟩ := hΦ.exists_forall_eventually_norm_snd_lt (κ := min 1 (η * (‖b 0‖ / 2))) he hX
    hJ0 hJ9 hφ hs.toTendstoStructure hs.isContactForm hs.isTamedStructure h.isTamedCurve
    (fun n => (hc n).1) (fun n => (hc n).2) (hc'.tendstoCurve 0) hδ hm (by positivity)
    (min_le_left _ _)
  refine ⟨_, hO (min r 1) (by positivity), s * min r 1, by positivity, ?_⟩
  filter_upwards [h2] with n h2 z hz w hw ζ hζ h3
  have h4 : ‖s⁻¹ • w‖ < min r 1 := by
    rwa [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0]
  have h5 : ‖(s⁻¹ • (χ z - ζ₀), s⁻¹ • w)‖ < min r 1 := max_lt hz.2 h4
  have h6 : s • s⁻¹ • w = w := smul_inv_smul₀ hs0.ne' w
  obtain ⟨B, hB, hB2⟩ := h2 _ (h5.trans_le (min_le_left _ _)) ζ hζ (by
    change _ = (constantMove α J E u f (s • s⁻¹ • w)).map (κ (s⁻¹ • (χ z - ζ₀)))
    rw [h3, h6, hκ z hz.1])
  have h7 := (hd _ (mem_ball_zero_iff.2 (h5.trans ((min_le_right _ _).trans_lt (by norm_num))))).2.2
  have h8 := hbρ (s • s⁻¹ • (χ z - ζ₀)) (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
    nlinarith [hz.2, min_le_right r 1])
  obtain ⟨A, L, hL, hAL⟩ := exists_equiv_of_norm_snd_lt (b := b (s • s⁻¹ • (χ z - ζ₀))) hB2 hs0
    (norm_pos_iff.1 ((by positivity : 0 ≤ ‖b 0‖ / 2).trans_lt h8)) hη.le
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left h8.le hη.le))
  refine ⟨A, L, hL, fun a => ?_⟩
  rw [hB, h7, (hAL a).2, (hAL a).1]
  simp only [h6, hκ z hz.1]

end EmbeddedContact
