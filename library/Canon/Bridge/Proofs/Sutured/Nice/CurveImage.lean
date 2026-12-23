/-
Velocities and crossings of images of closed curves.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Images of curves that are differentiable in the angle

The velocity of the image of such a curve is the image of its velocity.  So a diffeomorphism
carries curve families to curve families, and curves whose images cross cross themselves.

## Main results

* `Sutured.Nice.isCurveFamily_comp`: the image of a curve family.
* `Sutured.Nice.crosses_of_crosses_comp`: crossings pulled back.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace Sutured.Nice

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {n : ℕ} {φ : X → Y}

/-- Crossing is symmetric. -/
theorem crosses_symm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
    {a b : Fin n → Circle → X} (h : Crosses a b) : Crosses b a := fun i j s t hst h0 =>
  h j i t s hst.symm (by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    linarith)

/-- A curve differentiable in the angle is differentiable in the angle from each of its points. -/
theorem mdifferentiableAt_angle_of_exp {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (s : Circle) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  simp only [← Circle.exp_add]
  exact (hc.comp (contDiff_const.add contDiff_id).contMDiff).mdifferentiable (by simp) 0

/-- The velocity of the image of a curve differentiable in the angle. -/
theorem velocity_comp_of_exp {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hφ : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ) (s : Circle) :
    velocity (φ ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s) (velocity c s) := by
  have hd := mdifferentiableAt_angle_of_exp hc s
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv
      (MDifferentiableAt.comp (f := fun θ => c (s * Circle.exp θ)) (g := φ) 0 (hφ _) hd),
    FloerAnalysis.MOV.velocity_eq_mfderiv hd]
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun θ => c (s * Circle.exp θ)) (g := φ) 0 (hφ _) hd
  rw [Circle.exp_zero, mul_one] at h
  exact congrArg (fun L => L (1 : ℝ)) h

/-- A diffeomorphism carries a curve family to a curve family. -/
theorem isCurveFamily_comp {c : Fin n → Circle → X} (h : IsCurveFamily c)
    (φ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) : IsCurveFamily fun k => φ ∘ c k where
  injective k := φ.injective.comp (h.injective k)
  disjoint i j hij := by
    show Disjoint (range (φ ∘ c i)) (range (φ ∘ c j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective φ.injective (h.disjoint hij)
  contMDiff k := (φ.contMDiff.of_le (by simp)).comp (h.contMDiff k)
  velocity_ne_zero k s := by
    rw [velocity_comp_of_exp (h.contMDiff k) (φ.mdifferentiable (by simp))]
    exact fun h0 => h.velocity_ne_zero k s
      (FloerAnalysis.MOV.injective_mfderiv φ _ (h0.trans (map_zero _).symm))

/-- Curves whose images cross cross. -/
theorem crosses_of_crosses_comp {a b : Fin n → Circle → X}
    (ha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a i (Circle.exp θ))
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b i (Circle.exp θ))
    (hφ : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ)
    (h : Crosses (fun i => φ ∘ a i) (fun i => φ ∘ b i)) : Crosses a b := by
  intro i j s t hst h0
  refine h i j s t (congrArg φ hst) ?_
  rw [velocity_comp_of_exp (ha i) hφ, velocity_comp_of_exp (hb j) hφ, hst]
  refine (FloerAnalysis.MOV.im_conj_mul_apply
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (b j t) : ℂ →L[ℝ] ℂ) (velocity (a i) s) (velocity (b j) t)).trans ?_
  rw [h0, mul_zero]

end Sutured.Nice
