/-
A page of a smooth function with zero set a knot is a fibre surface that misses the pole.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.PageExtension

/-!
# The page of a binding function

Let a smooth complex function on the 3-sphere vanish exactly on a knot of space, with onto
differential there and regular angle elsewhere.  After a rotation of the values its level over the
non-negative reals misses the pole and is a fibre surface of the knot.

## Main results

* `FarFloer.FibredDetection.exists_isFibreSurface_level`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Knot

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {Φ : EuclideanSpace ℝ (Fin 4) → ℂ}

/-- The pages of a function with simple zeros at a knot of space and regular argument are
connected surfaces with one boundary circle, as soon as they miss the pole. -/
theorem exists_isOfType_anglePage (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0)
    (hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 ↔ x ∈ k.toSphere.carrier)
    (hsub : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
      Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
      ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0)
    (z₀ : Circle) (hpole : spherePole ∉ anglePage Φ z₀) :
    ∃ g, Surface.IsOfType ↥(anglePage Φ z₀) g 1 0 := by
  have hC : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | Φ y = 0} = k.toSphere.carrier :=
    Set.ext hzero
  obtain ⟨Θ, hΘs, hΘ0, hadd, hmem, -, hrot⟩ := exists_angleFlow hΦ hrad hsub hreg
  have hΘc := hΘs.continuous
  have hne : ∀ x : ↥(k.toSphere.carrierᶜ), Φ x.1 ≠ 0 := fun x h => x.2 ((hzero _).1 h)
  let p : ↥(k.toSphere.carrierᶜ) → Circle := fun x =>
    ⟨‖Φ x.1‖⁻¹ • Φ x.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))])⟩
  have hp_eq : ∀ (x : ↥(k.toSphere.carrierᶜ)) (z : Circle) (r : ℝ), 0 < r →
      Φ x.1 = r • (z : ℂ) → p x = z := fun x z r hr h => by
    refine Circle.ext ?_
    change ‖Φ x.1‖⁻¹ • Φ x.1 = (z : ℂ)
    rw [h, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  have hp_val : ∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ) := fun x =>
    (smul_inv_smul₀ (norm_ne_zero_iff.2 (hne x)) _).symm
  have hcont : Continuous p := by
    have hc : Continuous fun x : ↥(k.toSphere.carrierᶜ) => Φ x.1 :=
      hΦ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hc).subtype_mk _
  have hstay : ∀ (s : ℝ) (x : ↥(k.toSphere.carrierᶜ)),
      (⟨Θ s x.1, hmem s _ x.1.2⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ k.toSphere.carrier :=
    fun s x h => by
      obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
      rw [← hzero, hr'] at h
      simp [hr.ne', hne x] at h
  let Θ' : ℝ → ↥(k.toSphere.carrierᶜ) → ↥(k.toSphere.carrierᶜ) := fun s x =>
    ⟨⟨Θ s x.1, hmem s _ x.1.2⟩, hstay s x⟩
  have hΘ'c : Continuous fun q : ℝ × ↥(k.toSphere.carrierᶜ) => Θ' q.1 q.2 :=
    ((hΘc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
  have hequi : ∀ s x, p (Θ' s x) = Circle.exp s * p x := fun s x => by
    obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
    refine hp_eq _ _ (r * ‖Φ x.1‖) (mul_pos hr (norm_pos_iff.2 (hne x))) ?_
    change Φ (Θ s x.1) = _
    rw [hr', Circle.coe_mul]
    conv_lhs => rw [hp_val x, mul_smul_comm, smul_smul]
  -- the fibre is connected
  have : PathConnectedSpace ↥(k.toSphere.carrierᶜ) := by
    rw [← isPathConnected_iff_pathConnectedSpace, k.carrier_toSphere]
    refine isPathConnected_compl_image_stereoInv ?_ k.isPathConnected_carrier_compl
    exact isCompact_iUnion fun i =>
      (k.periodic i).compact_of_continuous Real.two_pi_pos.ne' (k.contMDiff i).continuous
  have hfib : IsPathConnected (p ⁻¹' {z₀}) := by
    have hx₀ := (hzero _).2 (k.toSphere.apply_mem_carrier 0 0)
    obtain ⟨δ, θ, hδ, hθ, hloop, hdeg, hlift⟩ := exists_loop_of_surjective hΦ
      (k.toSphere 0 0).2 hx₀ (hrad _ (k.toSphere 0 0).2) (hsub _ (k.toSphere 0 0).2 hx₀)
    have hmem' : ∀ t, (⟨δ t, (hlift t).1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
        k.toSphere.carrier := fun t h => by
      obtain ⟨r, hr, hr'⟩ := (hlift t).2
      rw [← hzero, hr'] at h
      simp [hr.ne'] at h
    refine isPathConnected_fibre_of_equivariant hΘ'c (fun x => Subtype.ext (Subtype.ext (hΘ0 _)))
      (fun s t x => Subtype.ext (Subtype.ext (hadd s t _))) hcont hequi
      (δ := fun t => ⟨⟨δ t, (hlift t).1⟩, hmem' t⟩) (θ := θ)
      ((hδ.subtype_mk _).subtype_mk _) hθ (Subtype.ext (Subtype.ext hloop)) hdeg (fun t _ => ?_) z₀
    obtain ⟨r, hr, hr'⟩ := (hlift t).2
    exact hp_eq _ _ r hr hr'
  have himage : Subtype.val '' (p ⁻¹' {z₀}) = anglePage Φ z₀ \ k.toSphere.carrier := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_anglePage_iff.2 ⟨‖Φ y.1‖, norm_nonneg _, ?_⟩, y.2⟩
      rw [← show p y = z₀ from hy]
      exact hp_val y
    · rintro ⟨hx, hxC⟩
      obtain ⟨r, hr, hxr⟩ := mem_anglePage_iff.1 hx
      have hr0 : r ≠ 0 := fun h => hxC ((hzero x).1 (by rw [hxr, h, zero_smul]))
      exact ⟨⟨x, hxC⟩, hp_eq ⟨x, hxC⟩ z₀ r (lt_of_le_of_ne hr (Ne.symm hr0)) hxr, rfl⟩
  have hedge : ∀ x ∈ k.toSphere.carrier,
      IsSurfaceWithEdgeAt (anglePage Φ z₀) k.toSphere.carrier x := fun x hx =>
    hC ▸ isSurfaceWithEdgeAt_anglePage hΦ hrad hsub z₀ ((hzero x).2 hx)
  have hclos : closure (Subtype.val '' (p ⁻¹' {z₀})) = anglePage Φ z₀ := by
    rw [himage]
    refine Subset.antisymm (closure_minimal Set.sdiff_subset (isClosed_anglePage hΦ.continuous z₀))
      fun x hx => ?_
    by_cases hxC : x ∈ k.toSphere.carrier
    · exact (hedge x hxC).mem_closure_diff hxC
    · exact subset_closure ⟨hx, hxC⟩
  have hconn : IsConnected (anglePage Φ z₀) :=
    hclos ▸ (hfib.isConnected.image _ continuous_subtype_val.continuousOn).closure
  -- the page in space
  have hsubrange : anglePage Φ z₀ ⊆ range stereoInv := fun y hy => by
    rw [range_stereoInv_eq_compl_pole]
    exact fun h => hpole (h ▸ hy)
  set F : Set (EuclideanSpace ℝ (Fin 3)) := stereoInv ⁻¹' anglePage Φ z₀ with hF
  have hFimg : stereoInv '' F = anglePage Φ z₀ := image_preimage_eq_of_subset hsubrange
  have hFc : IsCompact F :=
    isOpenEmbedding_stereoInv.isEmbedding.isInducing.isCompact_preimage'
      (isClosed_anglePage hΦ.continuous z₀).isCompact hsubrange
  have hFC : stereoInv ⁻¹' k.toSphere.carrier = k.carrier := by
    rw [k.carrier_toSphere, preimage_image_eq _ stereoInv_injective]
  have hΦσ : ContDiff ℝ ∞ fun y => Φ (stereoInv y) := hΦ.comp contDiff_coe_stereoInv
  have hregF : ∀ y ∈ F, fderiv ℝ (fun y => (conj (z₀ : ℂ) * Φ (stereoInv y)).im) y ≠ 0 :=
    fun y hy h => by
      obtain ⟨v, hv, hvne⟩ := exists_im_conj_mul_ne_zero hrad hsub hreg (x := stereoInv y) hy
      obtain ⟨u, hu⟩ := exists_fderiv_stereoInv_eq y (v := v) hv
      refine hvne ?_
      have h1 := ((Complex.imCLM.contDiff.comp
        ((contDiff_const (c := conj (z₀ : ℂ))).mul hΦ)).differentiable (by simp)
          (stereoInv y : EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp y
        (contDiff_coe_stereoInv.differentiable (by simp) y).hasFDerivAt
      rw [← (fderiv_im_re_conj_mul hΦ z₀ (stereoInv y) v).1, ← hu]
      exact ((congrArg (fun A => A u) h1.fderiv).symm).trans (congrArg (fun A => A u) h)
  obtain ⟨ν₀, hν₀, hν₀1, -, hν₀o⟩ := exists_contDiff_normal_of_complex hΦσ (Circle.norm_coe z₀) hFc
    (fun y hy => mem_anglePage_iff.1 hy) hregF
  have hspan : IsOrientedSpan k F ν₀ :=
    { isCompact := hFc
      isConnected := by
        refine ⟨hconn.nonempty.preimage' hsubrange, ?_⟩
        rw [← isOpenEmbedding_stereoInv.isEmbedding.isInducing.isPreconnected_image, hFimg]
        exact hconn.isPreconnected
      isSurfaceAt := fun y hy => (isSurfaceAt_anglePage hΦ hrad hsub hreg hy.1
        fun h => hy.2 (by rw [← hFC]; exact (hzero _).1 h)).preimage_stereoInv
      isSurfaceWithEdgeAt := fun y hy => by
        have hy' : stereoInv y ∈ k.toSphere.carrier := by rwa [← mem_preimage, hFC]
        exact hFC ▸ (hedge _ hy').preimage_stereoInv
      continuousOn := hν₀.continuous.continuousOn
      norm_eq_one := hν₀1
      inner_eq_zero := fun γ w hγ hw => (hν₀o γ w hγ hw).1 }
  obtain ⟨g, hg⟩ := hspan.exists_isOfType_link
  exact ⟨g, hFimg ▸ isOfType_stereoInv_image hg⟩

/-- **A fibre surface off the pole.**  A smooth function on the sphere with zero set a knot of
space, onto differential there and regular angle elsewhere, becomes after a rotation of its
values one whose level over the non-negative reals misses the pole and is a fibre surface. -/
theorem exists_isFibreSurface_level (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
    (h0 : ∀ x, f x = 0 ↔ x ∈ k.toSphere.carrier)
    (hsub : ∀ x, f x = 0 → Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x))
    (hreg : ∀ x, f x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (f x) * mvfderiv (𝓡 3) f x v).im ≠ 0) :
    ∃ u : Circle, ¬((conj (u : ℂ) * f spherePole).im = 0 ∧
        0 ≤ (conj (u : ℂ) * f spherePole).re) ∧
      IsFibreSurface k.toSphere
        {x | (conj (u : ℂ) * f x).im = 0 ∧ 0 ≤ (conj (u : ℂ) * f x).re} := by
  obtain ⟨Φ, hΦ, hΦf, hrad, hsub', hreg'⟩ := exists_regularExtension hf hsub hreg
  have hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Φ x = 0 ↔ x ∈ k.toSphere.carrier := fun x => by rw [hΦf, h0]
  have hne : f spherePole ≠ 0 := fun h =>
    k.apply_three_ne_one_of_mem_carrier_toSphere ((h0 _).1 h) (by simp [spherePole])
  obtain ⟨u, hu⟩ : ∃ u : Circle,
      ¬((conj (u : ℂ) * f spherePole).im = 0 ∧ 0 ≤ (conj (u : ℂ) * f spherePole).re) := by
    refine ⟨⟨-(‖f spherePole‖⁻¹ • f spherePole), mem_sphere_zero_iff_norm.2 (by
      rw [norm_neg, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)])⟩, fun h => ?_⟩
    have h2 := h.2
    simp only [map_neg, Complex.real_smul, map_mul, Complex.conj_ofReal, neg_mul, mul_assoc,
      Complex.conj_mul', Complex.neg_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h2
    have : 0 < ‖f spherePole‖⁻¹ * ‖f spherePole‖ ^ 2 := by positivity
    linarith
  have hlevel : {x | (conj (u : ℂ) * f x).im = 0 ∧ 0 ≤ (conj (u : ℂ) * f x).re} =
      anglePage Φ u := Set.ext fun x => by simp only [anglePage, mem_ofPred_eq, hΦf]
  obtain ⟨g, hg⟩ := exists_isOfType_anglePage k hΦ hrad hzero hsub' hreg' u (by
    rw [← hlevel]
    exact hu)
  exact ⟨u, hu, hlevel ▸ isFibreSurface_anglePage hΦ hrad hzero hsub' hreg' u hg⟩

end FarFloer.FibredDetection
