import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller.Tangent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The tangent line of the circle group

The tangent representation of the trivial subgroup of the circle is its tangent line at `1`, and
the arcs `l ↦ exp(± i l)` embed the unit interval into the circle.
-/

open Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.SliceExample

/-- Derivatives within the unit interval `[-1, 1]` are unique. -/
theorem uniqueMDiffWithinAt_interval {l : ℝ} (hl : ‖l‖ ≤ 1) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Metric.closedBall (0 : ℝ) 1) l :=
  (uniqueDiffOn_convex (convex_closedBall (0 : ℝ) 1)
    ((interior_closedBall (0 : ℝ) one_ne_zero).symm ▸ ⟨0, Metric.mem_ball_self one_pos⟩) l
      (mem_closedBall_zero_iff.2 hl)).uniqueMDiffWithinAt

/-- The inclusion of the circle into the complex plane is smooth. -/
theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  contMDiff_coe_sphere

/-- The imaginary part of a tangent vector of the circle at `1`. -/
def imaginaryPart : GroupLieAlgebra (𝓡 1) Circle →L[ℝ] ℝ :=
  Complex.imCLM.comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) 1)

/-- If `f` is a differentiable map to the circle with `f(x) = 1`, the imaginary part of its
derivative at `x` is the derivative of its imaginary part. -/
theorem hasFDerivAt_im {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → Circle} {x : F}
    (hx : f x = 1) (hf : MDifferentiableAt 𝓘(ℝ, F) (𝓡 1) f x) :
    HasFDerivAt (fun y => (f y : ℂ).im)
      (imaginaryPart.comp (mfderiv 𝓘(ℝ, F) (𝓡 1) f x : F →L[ℝ] EuclideanSpace ℝ (Fin 1))) x := by
  have h := ((contMDiff_coe_circle.mdifferentiable (by simp) (f x)).hasMFDerivAt.comp x
    hf.hasMFDerivAt).hasFDerivAt
  have h' := Complex.imCLM.hasFDerivAt.comp x h
  rw [hx] at h'
  exact h'

/-- `exp(i l)` has derivative `1` at `l = 0`. -/
theorem imaginaryPart_mfderiv_exp (l : ℝ) :
    imaginaryPart (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 l) = l := by
  have h := (hasFDerivAt_im Circle.exp_zero
    (contMDiff_circleExp.mdifferentiable one_ne_zero 0)).hasDerivAt
  have e : (fun t : ℝ => (Circle.exp t : ℂ).im) = Real.sin := by
    funext t
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [e] at h
  have h1 := h.unique (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at h1
  have h2 : imaginaryPart (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = 1 := h1
  let D : ℝ →L[ℝ] ℝ := imaginaryPart.comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0)
  have h3 := D.map_smul l 1
  rw [smul_eq_mul, mul_one] at h3
  exact h3.trans ((congrArg (l • ·) h2).trans (mul_one l))

/-- The imaginary part identifies the tangent line at `1` with `ℝ`. -/
theorem bijective_imaginaryPart : Function.Bijective imaginaryPart := by
  have hs : Function.Surjective imaginaryPart := fun l => ⟨_, imaginaryPart_mfderiv_exp l⟩
  refine ⟨?_, hs⟩
  let f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := imaginaryPart
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
    (by simp)).2 hs

/-- The tangent representation of the trivial subgroup of the circle. -/
def circleTangent : TangentRepresentation (𝓡 1) (1 : (⊥ : Subgroup Circle) →* (ℝ ≃ₗᵢ[ℝ] ℝ)) where
  proj := imaginaryPart
  surjective_proj := bijective_imaginaryPart.2
  proj_eq_zero_iff X := by
    rw [map_eq_zero_iff _ bijective_imaginaryPart.1]
    constructor
    · rintro rfl
      refine ⟨fun _ => 1, fun _ => rfl, rfl, ?_⟩
      have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : EuclideanSpace ℝ (Fin 1)) = 0 :=
        ContinuousLinearMap.ext fun x => smul_zero x
      exact h0 ▸ hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (1 : Circle) (0 : ℝ)
    · rintro ⟨γ, hγ, -, h⟩
      have e : γ = fun _ => 1 := funext fun t => Subgroup.mem_bot.1 (hγ t)
      subst e
      have h1 := hasMFDerivAt_unique h (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1)
        (1 : Circle) (0 : ℝ))
      have := congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => f 1) h1
      exact (one_smul ℝ (X : EuclideanSpace ℝ (Fin 1))).symm.trans this
  proj_adjoint h X := by
    obtain ⟨h, hh⟩ := h
    rw [Subgroup.mem_bot] at hh
    subst hh
    have e : (fun z : Circle => 1 * z * 1⁻¹) = id := funext fun z => by simp
    change imaginaryPart (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => 1 * z * 1⁻¹) 1 X) = imaginaryPart X
    rw [e, mfderiv_id]
    rfl

/-- The arc `l ↦ exp(i c l)`. -/
def arc (c l : ℝ) : Circle := Circle.exp (c * l)

theorem arc_zero (c : ℝ) : arc c 0 = 1 := by rw [arc, mul_zero, Circle.exp_zero]

theorem arc_neg (c l : ℝ) : arc c (-l) = (arc c l)⁻¹ := by
  rw [arc, arc, mul_neg, Circle.exp_neg]

theorem contMDiff_arc (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (arc c) :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

theorem arc_injective {c l l' : ℝ} (hc : |c| = 1) (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1)
    (e : arc c l = arc c l') : l = l' := by
  have h : ∀ {x : ℝ}, ‖x‖ ≤ 1 → -Real.pi < c * x ∧ c * x ≤ Real.pi := fun {x} hx => by
    have hx' : |c * x| ≤ 1 := by rwa [abs_mul, hc, one_mul]
    rw [abs_le] at hx'
    have := Real.two_le_pi
    exact ⟨by linarith, by linarith⟩
  have h1 := Circle.arg_exp (h hl).1 (h hl).2
  rw [show Circle.exp (c * l) = Circle.exp (c * l') from e,
    Circle.arg_exp (h hl').1 (h hl').2] at h1
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, abs_zero] at hc; exact zero_ne_one hc
  exact (mul_left_cancel₀ hc0 h1).symm

theorem hasMFDerivAt_arc (c : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (arc c) 0
    ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
      (c • ContinuousLinearMap.id ℝ ℝ)) := by
  have h := (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) (c * 0) |>.hasMFDerivAt
  have h' := HasMFDerivAt.comp (f := fun x : ℝ => c * x) 0 h
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul c).hasMFDerivAt
  rwa [mul_zero] at h'

theorem imaginaryPart_mfderiv_arc (c v : ℝ) :
    imaginaryPart (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (arc c) 0 v) = c * v := by
  rw [(hasMFDerivAt_arc c).mfderiv]
  exact imaginaryPart_mfderiv_exp (c * v)

theorem imaginaryPart_mfderivWithin_arc {c l : ℝ} (hl : ‖l‖ ≤ 1) (v : ℝ) :
    imaginaryPart (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) (fun x => (arc c l)⁻¹ * arc c x)
      (Metric.closedBall 0 1) l v) = c * v := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun x => (arc c l)⁻¹ * arc c x) l
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (c • ContinuousLinearMap.id ℝ ℝ)) := by
    have h0 : ∀ x, x = 0 → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (arc c) x
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
          (c • ContinuousLinearMap.id ℝ ℝ)) := by
      rintro _ rfl
      exact hasMFDerivAt_arc c
    have h := HasMFDerivAt.comp (f := fun x : ℝ => x - l) l (h0 _ (sub_self l))
      ((hasFDerivAt_id (𝕜 := ℝ) l).sub_const l).hasMFDerivAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    change (arc c l)⁻¹ * arc c x = Circle.exp (c * (x - l))
    rw [← arc_neg, arc, arc, ← Circle.exp_add]
    congr 1
    ring
  rw [h.hasMFDerivWithinAt.mfderivWithin (uniqueMDiffWithinAt_interval hl)]
  exact imaginaryPart_mfderiv_exp (c * v)

theorem isOpen_arc_tube {c : ℝ} (hc : |c| = 1) :
    IsOpen {g : Circle | ∃ q : ℝ × (⊥ : Subgroup Circle), ‖q.1‖ < 1 ∧ g = arc c q.1 * q.2} := by
  have e : {g : Circle | ∃ q : ℝ × (⊥ : Subgroup Circle), ‖q.1‖ < 1 ∧ g = arc c q.1 * q.2} =
      Circle.exp '' Metric.ball 0 1 := by
    have hcc : c * c = 1 := by rw [← abs_mul_abs_self, hc, one_mul]
    ext g
    constructor
    · rintro ⟨⟨l, h, hh⟩, hl, rfl⟩
      rw [Subgroup.mem_bot] at hh
      subst hh
      exact ⟨c * l, by simpa [abs_mul, hc] using hl, (mul_one _).symm⟩
    · rintro ⟨l, hl, rfl⟩
      refine ⟨(c * l, 1), by simpa [abs_mul, hc] using hl, ?_⟩
      change Circle.exp l = Circle.exp (c * (c * l)) * 1
      rw [← mul_assoc, hcc, one_mul, mul_one]
  rw [e]
  exact isLocalHomeomorph_circleExp.isOpenMap _ Metric.isOpen_ball

end ComplementaryLemmas.SliceExample
