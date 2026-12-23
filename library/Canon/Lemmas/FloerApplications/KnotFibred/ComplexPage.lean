/-
A page of a complex function on the 3-sphere whose zero set is a knot is a fibre surface.
-/
import Canon.Knot.Fibred
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Criterion

/-!
# Pages of a complex function are fibre surfaces

Let a smooth complex function on the 3-sphere, extended so that its differential kills the radii,
vanish exactly on a knot, with onto differential there and regular argument elsewhere.  If one
page of it is a surface with one boundary circle, then that page is a fibre surface of the knot:
the flow that turns the argument carries it to every other page and trivialises the argument.

## Main results

* `FarFloer.FibredDetection.exists_isFibration_angle`
* `FarFloer.FibredDetection.isFibreSurface_anglePage`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Knot

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {Φ : EuclideanSpace ℝ (Fin 4) → ℂ}

/-- **The angle is a fibration.**  If a smooth complex function with zero set a knot has simple
zeros and regular argument off them, and a page is of the type of a surface with one boundary
circle, then the argument is a fibration of the complement of the knot by the pages. -/
theorem exists_isFibration_angle (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0)
    (hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 ↔ x ∈ K.carrier)
    (hsub : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
      Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
      ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0)
    (z₀ : Circle) {g : ℕ} (htype : Surface.IsOfType ↥(anglePage Φ z₀) g 1 0) :
    ∃ p : ↥(K.carrierᶜ) → Circle, IsFibration K p ∧
      (∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ)) ∧
      ∀ z, Subtype.val '' (p ⁻¹' {z}) = anglePage Φ z \ K.carrier := by
  have hC : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | Φ y = 0} = K.carrier := Set.ext hzero
  obtain ⟨Θ, hΘs, hΘ0, hadd, hmem, hfix, hrot⟩ := exists_angleFlow hΦ hrad hsub hreg
  have hΘc := hΘs.continuous
  have hne : ∀ x : ↥(K.carrierᶜ), Φ x.1 ≠ 0 := fun x h => x.2 ((hzero _).1 h)
  -- the projection
  let p : ↥(K.carrierᶜ) → Circle := fun x =>
    ⟨‖Φ x.1‖⁻¹ • Φ x.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))])⟩
  have hp_val : ∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ) := fun x =>
    (smul_inv_smul₀ (norm_ne_zero_iff.2 (hne x)) _).symm
  have hp_eq : ∀ (x : ↥(K.carrierᶜ)) (z : Circle) (r : ℝ), 0 < r →
      Φ x.1 = r • (z : ℂ) → p x = z := fun x z r hr h => by
    refine Circle.ext ?_
    change ‖Φ x.1‖⁻¹ • Φ x.1 = (z : ℂ)
    rw [h, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  have hcont : Continuous p := by
    have hc : Continuous fun x : ↥(K.carrierᶜ) => Φ x.1 :=
      hΦ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hc).subtype_mk _
  -- the flow of the complement
  have hstay : ∀ (s : ℝ) (x : ↥(K.carrierᶜ)),
      (⟨Θ s x.1, hmem s _ x.1.2⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ K.carrier :=
    fun s x h => by
      obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
      rw [← hzero, hr'] at h
      simp [hr.ne', hne x] at h
  let Θ' : ℝ → ↥(K.carrierᶜ) → ↥(K.carrierᶜ) := fun s x =>
    ⟨⟨Θ s x.1, hmem s _ x.1.2⟩, hstay s x⟩
  have hΘ'c : Continuous fun q : ℝ × ↥(K.carrierᶜ) => Θ' q.1 q.2 :=
    ((hΘc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
  have hequi : ∀ s x, p (Θ' s x) = Circle.exp s * p x := fun s x => by
    obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
    refine hp_eq _ _ (r * ‖Φ x.1‖) (mul_pos hr (norm_pos_iff.2 (hne x))) ?_
    change Φ (Θ s x.1) = _
    rw [hr', Circle.coe_mul]
    conv_lhs => rw [hp_val x, mul_smul_comm, smul_smul]
  -- the fibres are the pages without the knot
  have himage : ∀ z, Subtype.val '' (p ⁻¹' {z}) = anglePage Φ z \ K.carrier := by
    intro z
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_anglePage_iff.2 ⟨‖Φ y.1‖, norm_nonneg _, ?_⟩, y.2⟩
      rw [← show p y = z from hy]
      exact hp_val y
    · rintro ⟨hx, hxC⟩
      obtain ⟨r, hr, hxr⟩ := mem_anglePage_iff.1 hx
      have hr0 : r ≠ 0 := fun h => hxC ((hzero x).1 (by rw [hxr, h, zero_smul]))
      exact ⟨⟨x, hxC⟩, hp_eq ⟨x, hxC⟩ z r (lt_of_le_of_ne hr (Ne.symm hr0)) hxr, rfl⟩
  have hedge : ∀ z, ∀ x ∈ K.carrier, IsSurfaceWithEdgeAt (anglePage Φ z) K.carrier x :=
    fun z x hx => hC ▸ isSurfaceWithEdgeAt_anglePage hΦ hrad hsub z ((hzero x).2 hx)
  have hclos : ∀ z, closure (Subtype.val '' (p ⁻¹' {z})) = anglePage Φ z := fun z => by
    rw [himage z]
    refine Subset.antisymm (closure_minimal Set.sdiff_subset (isClosed_anglePage hΦ.continuous z))
      fun x hx => ?_
    by_cases hxC : x ∈ K.carrier
    · exact (hedge z x hxC).mem_closure_diff hxC
    · exact subset_closure ⟨hx, hxC⟩
  -- all pages have the type of the given one
  have hpages : ∀ z, Surface.IsOfType ↥(anglePage Φ z) g 1 0 := fun z => by
    obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = z * z₀⁻¹ := ⟨_, Circle.exp_arg _⟩
    have hto : ∀ y : ↥(anglePage Φ z₀), (⟨Θ s y.1, hmem s _ y.1.2⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ anglePage Φ z := fun y => by
      have h := mem_anglePage_flow hfix hrot hmem s y.2
      rwa [hs, inv_mul_cancel_right] at h
    have hfrom : ∀ y : ↥(anglePage Φ z), (⟨Θ (-s) y.1, hmem (-s) _ y.1.2⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ anglePage Φ z₀ := fun y => by
      have h := mem_anglePage_flow hfix hrot hmem (-s) y.2
      rwa [Circle.exp_neg, hs, mul_inv_rev, inv_inv, inv_mul_cancel_right] at h
    refine htype.of_homeomorph
      { toFun := fun y => ⟨_, hto y⟩
        invFun := fun y => ⟨_, hfrom y⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (by
          change Θ (-s) (Θ s y.1) = y.1
          rw [← hadd, neg_add_cancel, hΘ0]))
        right_inv := fun y => Subtype.ext (Subtype.ext (by
          change Θ s (Θ (-s) y.1) = y.1
          rw [← hadd, add_neg_cancel, hΘ0]))
        continuous_toFun := ((hΘc.comp (continuous_const.prodMk (continuous_subtype_val.comp
          continuous_subtype_val))).subtype_mk _).subtype_mk _
        continuous_invFun := ((hΘc.comp (continuous_const.prodMk (continuous_subtype_val.comp
          continuous_subtype_val))).subtype_mk _).subtype_mk _ }
  refine ⟨p, ⟨?_, fun z => ?_⟩, hp_val, himage⟩
  · exact Milnor.exists_trivialization_of_equivariant Θ' hΘ'c
      (fun x => Subtype.ext (Subtype.ext (hΘ0 _)))
      (fun s t x => Subtype.ext (Subtype.ext (hadd s t _))) hcont
      (k := 1) one_ne_zero (fun s x => by rw [one_mul]; exact hequi s x)
  · rw [hclos z]
    exact ⟨⟨g, hpages z⟩, fun x hx => isSurfaceAt_anglePage hΦ hrad hsub hreg hx.1
      fun h => hx.2 ((hzero x).1 h), hedge z⟩

/-- **A page is a fibre surface.**  If a smooth complex function with zero set a knot has simple
zeros and regular argument off them, a page of the type of a surface with one boundary circle
is a fibre surface of the knot. -/
theorem isFibreSurface_anglePage (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0)
    (hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 ↔ x ∈ K.carrier)
    (hsub : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
      Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
      ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0)
    (z₀ : Circle) {g : ℕ} (htype : Surface.IsOfType ↥(anglePage Φ z₀) g 1 0) :
    IsFibreSurface K (anglePage Φ z₀) := by
  obtain ⟨p, hp, -, himage⟩ := exists_isFibration_angle hΦ hrad hzero hsub hreg z₀ htype
  exact ⟨fun x hx => by simp [anglePage, (hzero x).2 hx], p, hp, z₀, himage z₀⟩

end FarFloer.FibredDetection
