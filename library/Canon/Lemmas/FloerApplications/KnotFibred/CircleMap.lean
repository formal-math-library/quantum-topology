/-
A regular map of a knot complement to the circle that is the meridian angle near the knot.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.PageExtension
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Regular circle maps of a knot complement

Let a map of the complement of a knot to the unit circle be smooth with regular angle and equal
the angle of the meridian disc inside a tube of the knot.  Scaled inside the tube it becomes a
smooth complex function on the sphere with simple zeros at the knot, a page function of its level
over `1` together with the knot.  So this level is a fibre surface as soon as it has one boundary
circle.

## Main results

* `FarFloer.FibredDetection.exists_isPageFunction_of_circleMap`
* `FarFloer.FibredDetection.isFibreSurface_of_circleMap`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter Knot

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- For radii `0 < a < b` a smooth map of the plane is the identity where the norm is below `a`,
is the direction where it is above `b`, and has the same direction everywhere. -/
theorem exists_capProfile {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ν : ℂ → ℂ, ContDiff ℝ ∞ ν ∧ (∀ w, ‖w‖ ≤ a → ν w = w) ∧
      (∀ w, b ≤ ‖w‖ → ν w = w / (‖w‖ : ℂ)) ∧ ∀ w, ∃ r : ℝ, 0 < r ∧ ν w = r • w := by
  set s : ℂ → ℝ := fun w => Real.smoothTransition ((‖w‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) with hs
  set q : ℂ → ℝ := fun w => s w * ‖w‖ ^ 2 + (1 - s w) with hq
  have hb2 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hs0 : ∀ w, ‖w‖ ≤ a → s w = 0 := fun w hw => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg w]) hb2.le)
  have hqpos : ∀ w, 0 < q w := fun w => by
    have h0 : 0 ≤ s w := Real.smoothTransition.nonneg _
    have h1 : s w ≤ 1 := Real.smoothTransition.le_one _
    rcases le_or_gt ‖w‖ a with hw | hw
    · simp [hq, hs0 w hw]
    · have hm : 0 < ‖w‖ ^ 2 := pow_pos (ha.trans hw) 2
      rcases h1.lt_or_eq with h | h
      · simp only [hq]; nlinarith
      · simp only [hq, h]; linarith
  have hsm : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hqs : ContDiff ℝ ∞ q := (hsm.mul (contDiff_norm_sq ℝ)).add (contDiff_const.sub hsm)
  refine ⟨fun w => (Real.sqrt (q w))⁻¹ • w,
    (((hqs.sqrt fun w => (hqpos w).ne').inv fun w => (Real.sqrt_pos.2 (hqpos w)).ne').smul
      contDiff_id), fun w hw => by simp [hq, hs0 w hw], fun w hw => ?_,
    fun w => ⟨_, inv_pos.2 (Real.sqrt_pos.2 (hqpos w)), rfl⟩⟩
  have h1 : s w = 1 := Real.smoothTransition.one_of_one_le <| by
    rw [le_div_iff₀ hb2]
    nlinarith [norm_nonneg w]
  have hqw : q w = ‖w‖ ^ 2 := by simp [hq, h1]
  show (Real.sqrt (q w))⁻¹ • w = _
  rw [hqw, Real.sqrt_sq (norm_nonneg w), Complex.real_smul,
    Complex.ofReal_inv, inv_mul_eq_div]

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {σ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- **The level of a regular circle map is a page.**  A map of modulus one, smooth and with regular
angle off the knot, that is the direction of the meridian disc inside a tube of radius `c` gives a
page function of its level over `1` with the knot. -/
theorem exists_isPageFunction_of_circleMap (hσe : Topology.IsOpenEmbedding σ)
    (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    (hcore : range (fun z : Circle => σ (z, 0)) = K.carrier) {c : ℝ} (hc : 0 < c)
    (hP : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P x)
    (hP1 : ∀ x ∉ K.carrier, ‖P x‖ = 1)
    (hreg : ∀ x ∉ K.carrier, ∃ v : TangentSpace (𝓡 3) x,
      (conj (P x) * mvfderiv (𝓡 3) P x v).im ≠ 0)
    (htube : ∀ z w, w ≠ 0 → ‖w‖ < c → P (σ (z, w)) = w / (‖w‖ : ℂ)) :
    ∃ G, IsPageFunction K (K.carrier ∪ {x | P x = 1}) G := by
  classical
  obtain ⟨ν, hν, hνin, hνout, hνdir⟩ :=
    exists_capProfile (show (0 : ℝ) < c / 3 by positivity) (show c / 3 < 2 * c / 3 by linarith)
  have hcoreiff : ∀ z w, σ (z, w) ∈ K.carrier ↔ w = 0 := fun z w => by
    rw [← hcore]
    refine ⟨fun ⟨z', hz'⟩ => (Prod.ext_iff.1 (hσe.injective hz')).2.symm, ?_⟩
    rintro rfl
    exact ⟨z, rfl⟩
  -- the function on the sphere
  let G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    if h : ∃ p : Circle × ℂ, ‖p.2‖ < c ∧ σ p = x then ν h.choose.2 else P x
  have hGT : ∀ p : Circle × ℂ, ‖p.2‖ < c → G (σ p) = ν p.2 := fun p hp => by
    have h : ∃ q : Circle × ℂ, ‖q.2‖ < c ∧ σ q = σ p := ⟨p, hp, rfl⟩
    simp only [G, dif_pos h]
    rw [hσe.injective h.choose_spec.2]
  have hD : IsClosed (σ '' (univ ×ˢ closedBall (0 : ℂ) (2 * c / 3))) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hσe.continuous).isClosed
  have hGP : ∀ x ∉ σ '' (univ ×ˢ closedBall (0 : ℂ) (2 * c / 3)), G x = P x := fun x hx => by
    by_cases h : ∃ p : Circle × ℂ, ‖p.2‖ < c ∧ σ p = x
    · obtain ⟨⟨z, w⟩, hw, rfl⟩ := h
      have hb : 2 * c / 3 < ‖w‖ := not_le.1 fun hb =>
        hx ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hb⟩, rfl⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((show 0 < 2 * c / 3 by positivity).trans hb)
      rw [hGT _ hw, hνout w hb.le, htube z w hw0 hw]
    · simp only [G, dif_neg h]
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G := fun x => by
    by_cases hx : x ∈ σ '' (univ ×ˢ closedBall (0 : ℂ) (2 * c / 3))
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      have hp' : ‖p.2‖ < c := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by linarith)
      refine IsLocalDiffeomorphAt.contMDiffAt_comp_iff (hσd p) |>.1 ?_
      refine ((hν.contMDiff.comp contMDiff_snd).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp'] with q hq
      exact hGT q hq
    · have hxK : x ∉ K.carrier := fun h => hx (by
        obtain ⟨z, rfl⟩ := hcore.superset h
        exact ⟨(z, 0), ⟨mem_univ _, by simp; positivity⟩, rfl⟩)
      exact (hP x hxK).congr_of_eventuallyEq
        ((hD.isOpen_compl.eventually_mem hx).mono fun y hy => hGP y hy)
  have hdir : ∀ x ∉ K.carrier, ∃ r : ℝ, 0 < r ∧ G x = r • P x := fun x hx => by
    by_cases h : ∃ p : Circle × ℂ, ‖p.2‖ < c ∧ σ p = x
    · obtain ⟨⟨z, w⟩, hw, rfl⟩ := h
      obtain ⟨r, hr, hrw⟩ := hνdir w
      have hw0 : w ≠ 0 := fun h0 => hx ((hcoreiff z w).2 h0)
      refine ⟨r * ‖w‖, mul_pos hr (norm_pos_iff.2 hw0), ?_⟩
      rw [hGT _ hw, hrw, htube z w hw0 hw, mul_smul, Complex.real_smul (x := ‖w‖),
        mul_div_cancel₀ _ (by simpa using hw0)]
    · exact ⟨1, one_pos, by simp only [G, dif_neg h, one_smul]⟩
  have hdirN : ∀ x ∉ K.carrier, ‖G x‖⁻¹ • G x = P x := fun x hx => by
    obtain ⟨r, hr, hrx⟩ := hdir x hx
    rw [hrx, norm_smul, hP1 x hx, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  have hzero : ∀ x, G x = 0 ↔ x ∈ K.carrier := fun x => by
    refine ⟨fun h => by_contra fun hx => ?_, fun h => ?_⟩
    · have h' := hdirN x hx
      rw [h, smul_zero] at h'
      simpa [← h'] using hP1 x hx
    · obtain ⟨z, rfl⟩ := hcore.superset h
      rw [hGT _ (by simpa using hc), hνin _ (by simp; positivity)]
  refine ⟨G, hGs, hzero, fun x hx d => ?_, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := hcore.superset hx
    have hcomp := (hGs.mdifferentiableAt (by simp) (x := σ (z, 0))).hasMFDerivAt.comp (z, (0 : ℂ))
      ((hσd (z, 0)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hev : G ∘ σ =ᶠ[𝓝 (z, 0)] Prod.snd := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((z, (0 : ℂ)) : Circle × ℂ).2‖ < c / 3 by rw [norm_zero]; positivity)]
        with q hq
      have hq' : ‖q.2‖ < c / 3 := hq
      rw [Function.comp_apply, hGT q (hq'.trans (by linarith)), hνin _ hq'.le]
    have heq := hasMFDerivAt_unique (hcomp.congr_of_eventuallyEq hev.symm)
      (hasMFDerivAt_snd ((z, (0 : ℂ)) : Circle × ℂ))
    exact ⟨mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (z, 0) (0, d), congrArg (fun A => A (0, d)) heq⟩
  · obtain ⟨v, hv⟩ := hreg x hx
    have hne : G x ≠ 0 := fun h => hx ((hzero x).1 h)
    have hK : IsClosed K.carrier := by
      rw [← hcore]
      exact (isCompact_range (hσe.continuous.comp (by fun_prop))).isClosed
    have hN : DifferentiableAt ℝ (fun z : ℂ => ‖z‖⁻¹ • z) (G x) :=
      ((differentiableAt_id.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul differentiableAt_id
    have hev : (fun z : ℂ => ‖z‖⁻¹ • z) ∘ G =ᶠ[𝓝 x] P :=
      (hK.isOpen_compl.eventually_mem hx).mono fun y hy => hdirN y hy
    have e : mvfderiv (𝓡 3) P x v =
        fderiv ℝ (fun z : ℂ => ‖z‖⁻¹ • z) (G x) (mvfderiv (𝓡 3) G x v) := by
      have h := mfderiv_comp_apply x hN.mdifferentiableAt
        ((hGs x).mdifferentiableAt (by simp)) v
      rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at h
      exact h
    refine ⟨v, fun h0 => hv ?_⟩
    rw [e, ← hdirN x hx, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.im_ofReal_mul, im_conj_mul_fderiv_direction hne, h0, mul_zero, mul_zero]
  · by_cases hx : x ∈ K.carrier
    · exact iff_of_true (Or.inl hx) ⟨0, le_rfl, by rw [(hzero x).2 hx, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, hrx⟩ := hdir x hx
      constructor
      · rintro (h | h)
        · exact absurd h hx
        · exact ⟨r, hr.le, by rw [hrx, show P x = 1 from h, Complex.real_smul, mul_one]⟩
      · rintro ⟨s, hs, hsx⟩
        right
        have hs0 : s ≠ 0 := fun h0 => hx ((hzero x).1 (by rw [hsx, h0, Complex.ofReal_zero]))
        show P x = 1
        rw [← hdirN x hx, hsx, Complex.norm_real, Real.norm_of_nonneg hs, Complex.real_smul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hs0, Complex.ofReal_one]

/-- **The level of a regular circle map is a fibre surface.**  A map of modulus one, smooth and
with regular angle off the knot, that is the direction of the meridian disc inside a tube of
radius `c` has as level over `1` a fibre surface of the knot, provided that this level with the
knot is a surface with one boundary circle. -/
theorem isFibreSurface_of_circleMap (hσe : Topology.IsOpenEmbedding σ)
    (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    (hcore : range (fun z : Circle => σ (z, 0)) = K.carrier) {c : ℝ} (hc : 0 < c)
    (hP : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P x)
    (hP1 : ∀ x ∉ K.carrier, ‖P x‖ = 1)
    (hreg : ∀ x ∉ K.carrier, ∃ v : TangentSpace (𝓡 3) x,
      (conj (P x) * mvfderiv (𝓡 3) P x v).im ≠ 0)
    (htube : ∀ z w, w ≠ 0 → ‖w‖ < c → P (σ (z, w)) = w / (‖w‖ : ℂ))
    {g : ℕ} (htype : Surface.IsOfType ↥(K.carrier ∪ {x | P x = 1}) g 1 0) :
    IsFibreSurface K (K.carrier ∪ {x | P x = 1}) := by
  obtain ⟨G, hG⟩ := exists_isPageFunction_of_circleMap hσe hσd hcore hc hP hP1 hreg htube
  exact hG.isFibreSurface htype

end FarFloer.FibredDetection
