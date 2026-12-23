/-
The unit tangent field of the circle.
-/
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The unit tangent field of the circle

The field that turns the circle with speed one, and the derivatives along it.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

/-- The circle turned by an angle. -/
def rotate (u : Circle × ℝ) : Circle := u.1 * Circle.exp u.2

theorem contMDiff_rotate : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ω rotate :=
  contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd)

/-- The field of tangent vectors that turns the circle counterclockwise with speed one. -/
def turn (z : Circle) : TangentSpace (𝓡 1) z :=
  (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotate (z, 0) (0, (1 : ℝ)) : EuclideanSpace ℝ (Fin 1))

theorem contMDiff_turn :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞ fun z => (⟨z, turn z⟩ : TangentBundle (𝓡 1) Circle) := by
  let F₁ : Circle → TangentBundle (𝓡 1) Circle × TangentBundle 𝓘(ℝ, ℝ) ℝ :=
    fun z => (⟨z, 0⟩, ⟨0, (1 : ℝ)⟩)
  have h₁ : ContMDiff (𝓡 1) ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ).tangent) ∞ F₁ :=
    (contMDiff_zeroSection _ _).prodMk contMDiff_const
  have h₂ : ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ).tangent) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞
      (equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).symm := contMDiff_equivTangentBundleProd_symm
  have h₃ := contMDiff_rotate.contMDiff_tangentMap (m := ∞) (by simp)
  refine (h₃.comp (h₂.comp h₁)).congr fun z => ?_
  have h : z = rotate (z, 0) := by simp [rotate]
  exact TotalSpace.ext h (heq_of_eq rfl)

/-- The angle moves along the field. -/
theorem hasMFDerivAt_exp (s : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s
    ((1 : ℝ →L[ℝ] ℝ).smulRight (turn (Circle.exp s))) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun x => (Circle.exp s, x - s)) s
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (Circle.exp s) s).prodMk
      ((hasFDerivAt_id s).sub_const s).hasMFDerivAt
  have h₂ : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotate (Circle.exp s, s - s)
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotate (Circle.exp s, 0)) := by
    rw [sub_self]
    exact (contMDiff_rotate.mdifferentiable (by simp) _).hasMFDerivAt
  have h₃ := h₂.comp s h₁
  have e : rotate ∘ (fun x => (Circle.exp s, x - s)) = Circle.exp := by
    funext x
    simp [rotate]
  rw [e] at h₃
  refine h₃.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  show _ = (1 : ℝ) • turn (Circle.exp s)
  rw [one_smul]
  rfl

/-- The derivative of a function along the field is that by the angle. -/
theorem hasDerivAt_comp_exp {F : Circle → ℝ} {s : ℝ}
    (hF : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) F (Circle.exp s)) : HasDerivAt (fun x => F (Circle.exp x))
      (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) F (Circle.exp s) (turn (Circle.exp s)) : ℝ) s := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) F (Circle.exp s)
  let u : EuclideanSpace ℝ (Fin 1) := turn (Circle.exp s)
  have h : HasFDerivAt (fun x => F (Circle.exp x)) (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight u)) s :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hF.hasMFDerivAt.comp s (hasMFDerivAt_exp s))
  refine h.hasDerivAt.congr_deriv ?_
  show L ((1 : ℝ) • u) = L u
  rw [one_smul]

attribute [local instance] finrank_real_complex_fact'

/-- The real part on the circle. -/
def re (z : Circle) : ℝ := (z : ℂ).re

/-- The imaginary part on the circle. -/
def im (z : Circle) : ℝ := (z : ℂ).im

theorem contMDiff_re : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ re :=
  Complex.reCLM.contMDiff.comp contMDiff_coe_sphere

theorem contMDiff_im : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ im :=
  Complex.imCLM.contMDiff.comp contMDiff_coe_sphere

theorem re_exp (s : ℝ) : re (Circle.exp s) = Real.cos s := by
  rw [re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem im_exp (s : ℝ) : im (Circle.exp s) = Real.sin s := by
  rw [im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem mfderiv_re_turn (z : Circle) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z (turn z) : ℝ) = -im z := by
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  have h := hasDerivAt_comp_exp (contMDiff_re.mdifferentiable (by simp) (Circle.exp s))
  simp only [re_exp] at h
  rw [h.unique (Real.hasDerivAt_cos s), im_exp]

theorem mfderiv_im_turn (z : Circle) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) im z (turn z) : ℝ) = re z := by
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  have h := hasDerivAt_comp_exp (contMDiff_im.mdifferentiable (by simp) (Circle.exp s))
  simp only [im_exp] at h
  rw [h.unique (Real.hasDerivAt_sin s), re_exp]

theorem re_sq_add_im_sq (z : Circle) : re z ^ 2 + im z ^ 2 = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  rw [re_exp, im_exp, Real.cos_sq_add_sin_sq]

theorem turn_ne_zero (z : Circle) : turn z ≠ 0 := by
  intro h
  have h0 : (0 : ℝ) = -im z := (map_zero (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z)).symm.trans
    (h ▸ mfderiv_re_turn z)
  have h1 : (0 : ℝ) = re z := (map_zero (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) im z)).symm.trans
    (h ▸ mfderiv_im_turn z)
  have h2 := re_sq_add_im_sq z
  rw [← h1, neg_eq_zero.1 h0.symm] at h2
  norm_num at h2

/-- Every tangent vector is a multiple of the value of the field. -/
theorem exists_smul_turn (z : Circle) (w : TangentSpace (𝓡 1) z) : ∃ a : ℝ, w = a • turn z := by
  obtain ⟨a, h⟩ := exists_smul_eq_of_finrank_eq_one
    (K := ℝ) (V := EuclideanSpace ℝ (Fin 1)) finrank_euclideanSpace_fin (turn_ne_zero z) w
  exact ⟨a, h.symm⟩

/-- The circle has a Riemannian metric for which the field has length one. -/
theorem exists_metric : ∃ g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun z : Circle => TangentSpace (𝓡 1) z), ∀ z, g.inner z (turn z) (turn z) = 1 := by
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners (I := 𝓡 1) (M := Circle)
  have hpos (z : Circle) : 0 < g.inner z (turn z) (turn z) := g.pos z _ (turn_ne_zero z)
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z => (g.inner z (turn z) (turn z))⁻¹ := fun z => by
    have h := g.contMDiff.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin 1))
      (F₂ := EuclideanSpace ℝ (Fin 1)) contMDiff_turn contMDiff_turn
    exact ((contDiffAt_inv ℝ (hpos z).ne').contMDiffAt (n := ∞)).comp z
      (contMDiffAt_totalSpace.1 (h z)).2
  refine ⟨{ inner := fun z => (g.inner z (turn z) (turn z))⁻¹ • g.inner z
            symm := fun z v w => congrArg ((g.inner z (turn z) (turn z))⁻¹ * ·) (g.symm z v w)
            pos := fun z v hv => mul_pos (inv_pos.2 (hpos z)) (g.pos z v hv)
            isVonNBounded := fun z => ?_
            contMDiff := ContMDiff.smul_section hq g.contMDiff }, fun z =>
              inv_mul_cancel₀ (hpos z).ne'⟩
  let u : EuclideanSpace ℝ (Fin 1) := turn z
  have hb : Bornology.IsBounded ((fun a : ℝ => a • u) '' Icc (-1) 1) :=
    (isCompact_Icc.image (continuous_id.smul continuous_const)).isBounded
  refine (NormedSpace.isVonNBounded_iff ℝ (E := EuclideanSpace ℝ (Fin 1))).2
    (hb.subset fun v hv => ?_)
  obtain ⟨a, rfl⟩ := exists_smul_turn z v
  refine ⟨a, ?_, rfl⟩
  have h : (g.inner z (turn z) (turn z))⁻¹ * g.inner z (a • turn z) (a • turn z) < 1 := hv
  have e : g.inner z (a • turn z) (a • turn z) = a * (a * g.inner z (turn z) (turn z)) := by
    rw [map_smul, map_smul]
    rfl
  rw [e, mul_comm, mul_assoc, mul_assoc, mul_inv_cancel₀ (hpos z).ne', mul_one] at h
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h.le)

end ComplementaryLemmas.CircleMorse
