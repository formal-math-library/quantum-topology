/-
The angle of a complex function on the 3-sphere is a smooth surface bundle.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.ComplexPage
import Canon.Lemmas.Knot.EquivariantBundle
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps

/-!
# The angle of a complex function is a smooth bundle

Let a smooth complex function on the 3-sphere, extended so that its differential kills the radii,
vanish exactly on a link, with onto differential there and regular argument elsewhere.  A half of a
level set is a fibre of the argument, so the fibres are smooth surfaces, and the flow that turns the
argument makes it a smooth bundle.

## Main results

* `FarFloer.FibredDetection.isSubmersiveLevelSet_angle`: the level set.
* `FarFloer.FibredDetection.exists_contMDiff_trivialization_angle`: the smooth bundle.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Knot Module

noncomputable section

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Φ : EuclideanSpace ℝ (Fin 4) → ℂ}

/-- The points of the unit sphere where `Φ` is a real multiple of `z` are a smooth level set. -/
theorem isSubmersiveLevelSet_angle (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0)
    (hsub : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
      Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
      ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0) (z : Circle) :
    Manifold.IsSubmersiveLevelSet
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 ∧ (conj (z : ℂ) * Φ x).im = 0}
      fun x => ((‖x‖ ^ 2 - 1, (conj (z : ℂ) * Φ x).im) : ℝ × ℝ) := by
  have hc : ContDiff ℝ ∞ fun x => (conj (z : ℂ) * Φ x).im :=
    Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ)
  refine ⟨fun x => ?_, ((contDiff_norm_sq ℝ).sub contDiff_const).prodMk hc, fun x hx => ?_⟩
  · rw [Prod.mk_eq_zero, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]
    rfl
  · have hx1 : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_sphere_zero_iff_norm.2 hx.1
    have hd : ∀ v, fderiv ℝ (fun x => ((‖x‖ ^ 2 - 1, (conj (z : ℂ) * Φ x).im) : ℝ × ℝ)) x v =
        (2 * inner ℝ x v, (conj (z : ℂ) * fderiv ℝ Φ x v).im) := fun v => by
      have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
      have h2 : HasFDerivAt (fun x => (conj (z : ℂ) * Φ x).im)
          (Complex.imCLM.comp (conj (z : ℂ) • fderiv ℝ Φ x)) x :=
        Complex.imCLM.hasFDerivAt.comp x
          ((hΦ.differentiable (by simp) x).hasFDerivAt.const_mul (conj (z : ℂ)))
      rw [(h1.prodMk h2).fderiv]
      simp
    obtain ⟨v, hv⟩ : ∃ v, (conj (z : ℂ) * fderiv ℝ Φ x v).im ≠ 0 := by
      by_cases h0 : Φ x = 0
      · obtain ⟨v, hv⟩ := hsub x hx1 h0 (z * Complex.I)
        refine ⟨v, ?_⟩
        rw [hv, ← mul_assoc, Complex.conj_mul', Circle.norm_coe]
        simp
      · obtain ⟨v, hv⟩ := hreg x hx1 h0
        refine ⟨v, fun h => hv ?_⟩
        obtain ⟨r, hr⟩ : ∃ r : ℝ, Φ x = r * z := ⟨(conj (z : ℂ) * Φ x).re, by
          have h1 : conj (z : ℂ) * Φ x = ((conj (z : ℂ) * Φ x).re : ℂ) :=
            Complex.ext (by simp) (by simpa using hx.2)
          rw [← h1, mul_right_comm, Complex.conj_mul', Circle.norm_coe]
          simp⟩
        rw [hr, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, h, mul_zero]
    rintro ⟨a, b⟩
    refine ⟨(b / (conj (z : ℂ) * fderiv ℝ Φ x v).im) • v +
      (a / 2 - b / (conj (z : ℂ) * fderiv ℝ Φ x v).im * inner ℝ x v) • x, ?_⟩
    rw [hd, map_add, map_smul, map_smul, hrad x hx1, smul_zero, add_zero, mul_smul_comm,
      Complex.smul_im, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx.1, smul_eq_mul, div_mul_cancel₀ b hv]
    exact Prod.ext (by ring) rfl

/-- Positive multiples of two points of the circle are equal only if the points are. -/
theorem eq_of_smul_eq_smul {u w : Circle} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • (u : ℂ) = s • (w : ℂ)) : u = w := by
  have h1 := congrArg norm h
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le] at h1
  exact Circle.ext (smul_right_injective ℂ hs.ne' (h1 ▸ h))

/-- The flow that turns the argument of `Φ` restricts to a smooth flow of the complement of the
link. -/
theorem exists_complementFlow (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0)
    (hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 ↔ x ∈ K.carrier)
    (hsub : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
      Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
      ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0)
    {p : ↥K.complement → Circle} (hp : ∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ)) :
    ∃ Θ : ℝ → ↥K.complement → ↥K.complement,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × ↥K.complement => Θ q.1 q.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ s x, p (Θ s x) = Circle.exp s * p x := by
  obtain ⟨Θ, hΘc, hΘ0, hadd, hmem, -, hrot⟩ := exists_angleFlow hΦ hrad hsub hreg
  have hne : ∀ x : ↥K.complement, Φ x.1 ≠ 0 := fun x h => x.2 ((hzero _).1 h)
  have hstay : ∀ (s : ℝ) (x : ↥K.complement),
      (⟨Θ s x.1, hmem s _ x.1.2⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K.complement :=
    fun s x h => by
      obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
      have h1 := (hzero _).2 h
      simp only [hr'] at h1
      simp [hr.ne', hne x] at h1
  refine ⟨fun s x => ⟨⟨Θ s x.1, hmem s _ x.1.2⟩, hstay s x⟩, ?_,
    fun x => Subtype.ext (Subtype.ext (hΘ0 _)),
    fun s t x => Subtype.ext (Subtype.ext (hadd s t _)), fun s x => ?_⟩
  · rw [Manifold.contMDiff_opens_iff]
    exact ContMDiff.codRestrict_sphere (hΘc.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere.comp contMDiff_subtype_val).comp contMDiff_snd))) _
  · obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
    refine eq_of_smul_eq_smul (norm_pos_iff.2 (hne _))
      (mul_pos hr (norm_pos_iff.2 (hne x))) ((hp _).symm.trans (hr'.trans ?_))
    rw [Circle.coe_mul, mul_smul, ← mul_smul_comm ‖Φ x.1‖, ← hp]

/-- **The argument is a smooth surface bundle.**  If a smooth complex function with zero set a link
has simple zeros and regular argument off them, the argument is a smooth bundle of the complement of
the link over the circle, with surfaces as fibres. -/
theorem exists_contMDiff_trivialization_angle (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0)
    (hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 ↔ x ∈ K.carrier)
    (hsub : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
      Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
      ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0)
    {p : ↥K.complement → Circle} (hp : ∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ)) (z : Circle) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (e : Bundle.Trivialization F p), z ∈ e.baseSet ∧
      ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ e e.source ∧
      ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ e.toOpenPartialHomeomorph.symm e.target := by
  obtain ⟨Θ, hΘ, hΘ0, hadd, hequi⟩ := exists_complementFlow hΦ hrad hzero hsub hreg hp
  have h := isSubmersiveLevelSet_angle hΦ hrad hsub hreg z
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 + finrank ℝ (ℝ × ℝ) := by simp
  let _ := h.chartedSpace hE
  have := h.isManifold hE
  let U : TopologicalSpace.Opens
      ↥{x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 ∧ (conj (z : ℂ) * Φ x).im = 0} :=
    ⟨{x | 0 < (conj (z : ℂ) * Φ x).re}, isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_const.mul (hΦ.continuous.comp continuous_subtype_val)))⟩
  have hU : ∀ y : ↥U, Φ y.1.1 = (conj (z : ℂ) * Φ y.1.1).re • (z : ℂ) := fun y => by
    have h1 : conj (z : ℂ) * Φ y.1.1 = ((conj (z : ℂ) * Φ y.1.1).re : ℂ) :=
      Complex.ext (by simp) (by simpa using y.1.2.2)
    rw [Complex.real_smul, ← h1, mul_right_comm, Complex.conj_mul', Circle.norm_coe]
    simp
  have hUK : ∀ y : ↥U, (⟨y.1.1, mem_sphere_zero_iff_norm.2 y.1.2.1⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ K.complement := fun y hy => by
    have h1 : (0 : ℝ) < (conj (z : ℂ) * Φ y.1.1).re := y.2
    rw [(hzero _).2 hy] at h1
    simp at h1
  have hpos : ∀ x : ↥K.complement, 0 < ‖Φ x.1‖ := fun x =>
    norm_pos_iff.2 fun h => x.2 ((hzero _).1 h)
  have hconj : ∀ x : ↥(p ⁻¹' {z}), conj (z : ℂ) * Φ x.1.1 = (‖Φ x.1.1‖ : ℂ) := fun x => by
    have h1 := hp x.1
    rw [show p x.1 = z from x.2] at h1
    rw [h1, norm_smul, norm_norm, Circle.norm_coe, mul_one, mul_smul_comm, Complex.conj_mul',
      Circle.norm_coe]
    simp
  have hS : ∀ x : ↥(p ⁻¹' {z}), (x.1.1 : EuclideanSpace ℝ (Fin 4)) ∈
      {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 ∧ (conj (z : ℂ) * Φ x).im = 0} := fun x =>
    ⟨mem_sphere_zero_iff_norm.1 x.1.1.2, by rw [hconj]; simp⟩
  have hSU : ∀ x : ↥(p ⁻¹' {z}), ⟨_, hS x⟩ ∈ U := fun x => by
    change 0 < (conj (z : ℂ) * Φ x.1.1).re
    rw [hconj]
    exact hpos x.1
  let ι : ↥U ≃ₜ ↥(p ⁻¹' {z}) :=
    { toFun := fun y => ⟨⟨⟨y.1.1, mem_sphere_zero_iff_norm.2 y.1.2.1⟩, hUK y⟩,
        eq_of_smul_eq_smul (hpos ⟨_, hUK y⟩) y.2 ((hp ⟨_, hUK y⟩).symm.trans (hU y))⟩
      invFun := fun x => ⟨⟨_, hS x⟩, hSU x⟩
      left_inv := fun y => rfl
      right_inv := fun x => rfl
      continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk hS).subtype_mk hSU }
  have hval : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : ↥K.complement => (x.1 : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_coe_sphere.comp contMDiff_subtype_val
  have hps : ContMDiff (𝓡 3) (𝓡 1) ∞ p := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (p x : ℂ) := fun x => by
      have h2 : ContDiffAt ℝ ∞ (fun y => ‖Φ y‖⁻¹ • Φ y) (x.1 : EuclideanSpace ℝ (Fin 4)) :=
        ((hΦ.contDiffAt.norm ℝ (norm_pos_iff.1 (hpos x))).inv (hpos x).ne').smul hΦ.contDiffAt
      refine (h2.contMDiffAt.comp x (hval x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
      exact (eq_inv_smul_iff₀ (hpos y).ne').2 (hp y).symm
    exact ContMDiff.codRestrict_sphere (n := 1) h1 fun x =>
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  obtain ⟨e, he, hes, hes'⟩ := Milnor.exists_contMDiff_trivialization (I' := 𝓡 2) hΘ hΘ0 hadd
    hps hequi z ι (Manifold.contMDiff_opens_iff.2 (ContMDiff.codRestrict_sphere
      ((h.contMDiff_val hE).comp contMDiff_subtype_val) _))
    fun g x hc hg => Manifold.contMDiffWithinAt_opens_iff.2 (h.contMDiffAt_of_val hE
      (continuous_subtype_val.continuousAt.comp hc) ((hval _).comp x hg))
  exact ⟨↥U, inferInstance, inferInstance, inferInstance, e, he, hes, hes'⟩

end FarFloer.FibredDetection

end
