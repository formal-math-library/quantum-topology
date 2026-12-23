/-
Velocities of curves on a Riemann surface and the differentials of the curves.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Velocities and differentials

The velocity of a closed curve on a Riemann surface spans the image of its differential.  So curves
on another surface that cross transversely are carried by a local diffeomorphism to curves with
independent velocities.

## Main results

* `BorderedFloer.range_mfderiv_eq_span_velocity`: the image of the differential.
* `BorderedFloer.im_velocity_ne_zero`: transversality is carried over.
-/

open Set Filter Function Manifold HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace BorderedFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The velocity of a closed curve is the image of the unit vector. -/
theorem velocity_eq_mfderiv {γ : Circle → X} {a : ℝ}
    (h : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) γ (Circle.exp a)) :
    velocity γ (Circle.exp a) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ Circle.exp) a : ℝ →L[ℝ] ℂ) (1 : ℝ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ Circle.exp) a :=
    h.comp a ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) a)
  let F : ℝ → ℂ := fun b => chartAt ℂ (γ (Circle.exp a)) (γ (Circle.exp b))
  have h2 : velocity γ (Circle.exp a) = deriv F (a + 0) := by
    rw [← deriv_comp_const_add F a 0, velocity]
    congr 1
    funext b
    show chartAt ℂ _ (γ (Circle.exp a * Circle.exp b)) = chartAt ℂ _ (γ (Circle.exp (a + b)))
    rw [Circle.exp_add]
  rw [h2, add_zero, h1.mfderiv]
  simp [writtenInExtChartAt, Function.comp_def]
  rfl

/-- The velocity of a closed curve spans the image of its differential. -/
theorem range_mfderiv_eq_span_velocity {γ : Circle → X} {s : Circle}
    (h : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) γ s) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ s : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ).toLinearMap =
      Submodule.span ℝ {velocity γ s} := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective s
  have hexp := isLocalDiffeomorph_circleExp (n := ∞) a
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ (Circle.exp a)
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a
  have hb : Surjective T := (hexp.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hv : velocity γ (Circle.exp a) = D (T 1) := (velocity_eq_mfderiv h).trans
    (DFunLike.congr_fun (mfderiv_comp a h (hexp.contMDiffAt.mdifferentiableAt (by simp))) (1 : ℝ))
  show LinearMap.range D.toLinearMap = _
  rw [hv]
  ext v
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨r, rfl⟩ := hb w
    refine ⟨r, ?_⟩
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    rfl
  · rintro ⟨r, rfl⟩
    exact ⟨r • T 1, map_smul _ _ _⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A curve with a tangent line is carried by a local diffeomorphism to one with a velocity. -/
theorem velocity_comp_ne_zero {θ : S → X} {γ : Circle → S} {s : Circle}
    (hθ : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ (γ s))
    (hγ : MDifferentiableAt (𝓡 1) (𝓡∂ 2) γ s)
    (h : LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) γ s :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap ≠ ⊥) :
    velocity (θ ∘ γ) s ≠ 0 := fun h0 => by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) θ (γ s)
  let P : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) (𝓡∂ 2) γ s
  have hA : Injective A := (hθ.mfderivToContinuousLinearEquiv (by simp)).injective
  have h1 := (hθ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hγ.hasMFDerivAt
  have h2 := range_mfderiv_eq_span_velocity h1.mdifferentiableAt
  rw [h1.mfderiv, h0, Submodule.span_zero_singleton] at h2
  have h3 : (A.comp P).toLinearMap = 0 := LinearMap.range_eq_bot.1 h2
  refine h (LinearMap.range_eq_bot.2 (LinearMap.ext fun v => hA ?_))
  exact (DFunLike.congr_fun h3 v).trans (map_zero A).symm

/-- **Transversality is carried over** by a local diffeomorphism. -/
theorem im_velocity_ne_zero {θ : S → X} {α β : Circle → S} {s t : Circle}
    (hθ : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ (α s))
    (hα : MDifferentiableAt (𝓡 1) (𝓡∂ 2) α s) (hβ : MDifferentiableAt (𝓡 1) (𝓡∂ 2) β t)
    (hst : α s = β t)
    (h : LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) α s :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap ⊔
        LinearMap.range (mfderiv (𝓡 1) (𝓡∂ 2) β t :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap = ⊤) :
    (conj (velocity (θ ∘ α) s) * velocity (θ ∘ β) t).im ≠ 0 := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) θ (α s)
  have hA : Surjective A := (hθ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have key : ∀ y, α s = y → HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) θ y A := by
    rintro _ rfl
    exact (hθ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (key _ rfl).comp s hα.hasMFDerivAt
  have h2 := (key _ hst).comp t hβ.hasMFDerivAt
  have h3 := range_mfderiv_eq_span_velocity h1.mdifferentiableAt
  have h4 := range_mfderiv_eq_span_velocity h2.mdifferentiableAt
  rw [h1.mfderiv] at h3
  rw [h2.mfderiv] at h4
  set v := velocity (θ ∘ α) s
  set w := velocity (θ ∘ β) t
  let P : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) (𝓡∂ 2) α s
  let Q : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) (𝓡∂ 2) β t
  have h' : LinearMap.range P.toLinearMap ⊔ LinearMap.range Q.toLinearMap =
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := h
  have h3' : LinearMap.range (A.comp P).toLinearMap = Submodule.span ℝ {v} := h3
  have h4' : LinearMap.range (A.comp Q).toLinearMap = Submodule.span ℝ {w} := h4
  have hall : ∀ z : ℂ, ∃ x y : ℝ, x • v + y • w = z := by
    intro z
    obtain ⟨e, rfl⟩ := hA z
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      (h'.symm ▸ Submodule.mem_top (R := ℝ) (x := e))
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 (h3' ▸ LinearMap.mem_range_self _ p)
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (h4' ▸ LinearMap.mem_range_self _ q)
    exact ⟨x, y, by rw [hx, hy, map_add]; rfl⟩
  intro h0
  obtain ⟨x, y, h5⟩ := hall 1
  obtain ⟨x', y', h6⟩ := hall Complex.I
  have h7 : (conj (x • v + y • w) * (x' • v + y' • w)).im =
      (x * y' - y * x') * (conj v * w).im := by
    simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [h5, h6, h0] at h7
  simp at h7

end BorderedFloer
