/-
The scalings of the sphere with one marked point.
-/
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Bundle
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.Vertex.MovingPoints

/-!
# The scalings of the sphere with one marked point

The scalings `z ↦ bz` are automorphisms of the Riemann sphere with the point `0`, and depend
holomorphically on `b`. They act on the cotangent line at `0` by the factors `b⁻¹`.

* `markedSphere`, `scaling`: the sphere and its scalings.
* `mdifferentiable_scale`: the scalings depend holomorphically on the factor.
* `cotangentTransport_scaling`: their action on the cotangent line.
* `not_mdifferentiable_conj_factor`: the complex conjugate of the factor is not holomorphic.
-/

open Set Topology TopologicalSpace OnePoint
open scoped Manifold ContDiff
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.ConfigurationFamily

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The Riemann sphere with the marked point `0`. -/
def markedSphere : PointedRiemannSurface 0 1 where
  surface :=
    { carrier := OnePoint ℂ
      hasGenus := (StableMappingClass.Moduli.PolygonModel.hasGenus_iff_of_isOfType
        Surface.isOfType_onePoint_complex).2 rfl }
  mark := ⟨fun _ => ((0 : ℂ) : OnePoint ℂ), fun _ _ _ => Subsingleton.elim _ _⟩

/-- The nonzero factors. -/
def factors : Opens (Fin 1 → ℂ) :=
  ⟨{b | b 0 ≠ 0}, isOpen_ne_fun (continuous_apply 0) continuous_const⟩

/-- The scalings of the sphere, as homeomorphisms. -/
def scale (b : factors) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (b.1 0) b.2)

/-- A scaling in the coordinate `z`. -/
theorem scale_chartZero (b : factors) {x : OnePoint ℂ} (hx : x ∈ chartZero.source) :
    scale b x = chartZero.symm (b.1 0 * chartZero x) := by
  rw [chartZero_source] at hx
  obtain ⟨z, rfl⟩ := hx
  rw [chartZero_coe, chartZero_symm_apply]
  rfl

/-- A scaling in the coordinate `1 / z`. -/
theorem scale_chartInfty (b : factors) {x : OnePoint ℂ} (hx : x ∈ chartInfty.source) :
    scale b x = chartInfty.symm ((b.1 0)⁻¹ * chartInfty x) := by
  rw [chartInfty_source] at hx
  obtain ⟨z, hz⟩ := hx
  have hx' : x = sphereInv (z : OnePoint ℂ) := by rw [hz, sphereInv_sphereInv]
  rw [chartInfty_apply, chartInfty_symm_apply, ← hz, chartZero_coe, hx', sphereInv_coe]
  by_cases h : z = 0
  · rw [if_pos h, h, mul_zero, sphereInv_zero]
    rfl
  · rw [if_neg h, sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero b.2) h), mul_inv, inv_inv]
    rfl

/-- The factor is a holomorphic function. -/
theorem mdifferentiable_factor : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) fun b : factors => b.1 0 :=
  (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0).mdifferentiable.comp
    ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp))

/-- **The scalings depend holomorphically on the factor.** -/
theorem mdifferentiable_scale : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) 𝓘(ℂ)
    fun x : OnePoint ℂ × factors => scale x.2 x.1 := by
  have key {c : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (hc : c ∈ atlas ℂ (OnePoint ℂ))
      (ht : c.target = univ) {q : factors → ℂ} (hq : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) q)
      (h : ∀ b, ∀ y ∈ c.source, scale b y = c.symm (q b * c y)) {x : OnePoint ℂ × factors}
      (hx : x.1 ∈ c.source) : MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) 𝓘(ℂ)
        (fun x : OnePoint ℂ × factors => scale x.2 x.1) x := by
    have h1 : MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) 𝓘(ℂ)
        (fun x : OnePoint ℂ × factors => q x.2 * c x.1) x :=
      ((hq _).comp x mdifferentiableAt_snd).mul
        ((mdifferentiableAt_atlas hc hx).comp x mdifferentiableAt_fst)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (q x.2 * c x.1) :=
      mdifferentiableAt_atlas_symm hc (by rw [ht]; exact mem_univ _)
    refine (h2.comp x h1).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (c.open_source.mem_nhds hx)] with y hy
    exact h _ _ hy
  rintro ⟨x, b⟩
  induction x using OnePoint.rec with
  | infty =>
    have h : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) fun b : factors => (b.1 0)⁻¹ := fun b =>
      MDifferentiableAt.comp b (g := fun z : ℂ => z⁻¹)
        (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_inv b.2))
        (mdifferentiable_factor b)
    exact key chartInfty_mem_atlas chartInfty_target h (fun b y hy => scale_chartInfty b hy)
      (by rw [chartInfty_source]; exact ⟨0, rfl⟩)
  | coe z =>
    exact key chartZero_mem_atlas chartZero_target mdifferentiable_factor
      (fun b y hy => scale_chartZero b hy) (by rw [chartZero_source]; exact ⟨z, rfl⟩)

/-- The inverse of a factor. -/
def invFactor (b : factors) : factors :=
  ⟨fun _ => (b.1 0)⁻¹, inv_ne_zero b.2⟩

/-- **A scaling of the sphere**, as an automorphism. -/
def scaling (b : factors) :
    RiemannSurface.Biholomorph markedSphere.surface.carrier markedSphere.surface.carrier where
  toEquiv := (scale b).toEquiv
  mdifferentiable_toFun := mdifferentiable_scale.comp (mdifferentiable_id.prodMk
    (mdifferentiable_const (c := b)))
  mdifferentiable_invFun := mdifferentiable_scale.comp (mdifferentiable_id.prodMk
    (mdifferentiable_const (c := invFactor b)))

/-- The scalings fix the marked point. -/
theorem scaling_mark (b : factors) (i : Fin 1) :
    (scaling b).toEquiv (markedSphere.mark i) = markedSphere.mark i :=
  congrArg OnePoint.some (mul_zero (b.1 0))

/-- The derivative of a scaling at the marked point is its factor. -/
theorem mderiv_scaling (b : factors) (i : Fin 1) :
    mderiv (scaling b).toEquiv (markedSphere.mark i) = b.1 0 := by
  let j : ℂ → OnePoint ℂ := fun z => z
  have hj := CFT.mdifferentiable_coe_onePoint
  have h0 : mderiv j 0 ≠ 0 := by
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) chartZero (j 0) :=
      mdifferentiableAt_atlas chartZero_mem_atlas (by rw [chartZero_source]; exact ⟨0, rfl⟩)
    have h1 := mderiv_comp h (hj 0)
    have h2 : chartZero ∘ j = id := funext chartZero_coe
    have h3 : mderiv (id : ℂ → ℂ) 0 = 1 := mderiv_id 0
    exact right_ne_zero_of_mul (a := mderiv chartZero (j 0)) (by
      rw [← h1]
      exact (congrArg (fun φ => mderiv φ (0 : ℂ)) h2).trans h3 ▸ one_ne_zero)
  let m : ℂ → ℂ := fun z => b.1 0 * z
  have h1 : mderiv m 0 = b.1 0 := by
    have h : HasDerivAt m (b.1 0 * 1) 0 := (hasDerivAt_id 0).const_mul _
    rw [mul_one] at h
    rw [mderiv, mfderiv_eq_fderiv]
    exact h.deriv
  have h2 : mderiv (j ∘ m) 0 = mderiv j (m 0) * mderiv m 0 :=
    mderiv_comp (hj _) (differentiable_id.const_mul (b.1 0)).mdifferentiable.mdifferentiableAt
  have h3 : mderiv (scale b ∘ j) 0 = mderiv (scale b) (j 0) * mderiv j 0 :=
    mderiv_comp ((scaling b).mdifferentiable_toFun (j 0)) (hj 0)
  have h4 : scale b ∘ j = j ∘ m := rfl
  have h5 : m 0 = 0 := mul_zero _
  rw [h4, h2, h1, h5, mul_comm] at h3
  exact (mul_right_cancel₀ h0 h3).symm

/-- The scalings act on the cotangent line by the inverse factors. -/
theorem cotangentTransport_scaling (b : factors) (i : Fin 1) (l : cotangentLine markedSphere i) :
    cotangentTransport (scaling b) i l = (b.1 0)⁻¹ • l := by
  refine (cotangentTransport_eq_iff (scaling b)).2 (ContinuousLinearMap.ext fun v => ?_)
  refine Eq.trans ?_ (cotangentPullback_apply (scaling b) _ v).symm
  rw [mderiv_scaling]
  exact (mul_inv_cancel_left₀ b.2 _).symm

/-- The complex conjugate of the factor is not holomorphic. -/
theorem not_mdifferentiable_conj_factor :
    ¬ MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) fun b : factors => starRingEnd ℂ (b.1 0) := by
  intro h
  let b : factors := ⟨fun _ => 1, one_ne_zero⟩
  have h1 : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (fun b : factors => starRingEnd ℂ (b.1 0)) b :=
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_univ
      h.mdifferentiableOn).contMDiffAt Filter.univ_mem
  have h2 := ((contMDiffAt_subtype_iff (f := fun w : Fin 1 → ℂ => starRingEnd ℂ (w 0))).1
    h1).contDiffAt.differentiableAt (by simp)
  have h3 : DifferentiableAt ℂ (fun (z : ℂ) (_ : Fin 1) => z) 1 :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have h4 : DifferentiableAt ℂ ((fun w : Fin 1 → ℂ => starRingEnd ℂ (w 0)) ∘ fun z _ => z) 1 :=
    h2.comp (1 : ℂ) h3
  exact HeegaardFloer.TwoChartPlane.not_differentiableAt_conj 1 h4

end ComplementaryLemmas.ConfigurationFamily
