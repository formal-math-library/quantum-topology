/-
Rotations of an annulus are ambient isotopies that move its boundary.
-/
import Canon.Skein.AmbientIsotopyB
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Rotations of the annulus

An ambient isotopy of a manifold with boundary may move the boundary.  In the annulus
`S¹ × [0, 1]`, which is compact, every subset is ambient isotopic to its images under the rotations;
so any two points of one boundary circle are ambient isotopic.

## Main results

* `AdditionalLemmas.Annulus.ambientIsotopic_rotate`: a subset of the annulus and its image under a
  rotation.
* `AdditionalLemmas.Annulus.ambientIsotopic_boundary_points`: two points of a boundary circle.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace AdditionalLemmas.Annulus

/-- The rotations `(z, s) ↦ (exp (i t θ) z, s)` of the annulus, for all times `t`, as a
diffeomorphism of the product of the line of times with the annulus. -/
def rotation (θ : ℝ) :
    (ℝ × Circle × Icc (0 : ℝ) 1)
      ≃ₘ⟮𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1)), 𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))⟯
        (ℝ × Circle × Icc (0 : ℝ) 1) where
  toFun p := (p.1, Circle.exp (p.1 * θ) * p.2.1, p.2.2)
  invFun p := (p.1, Circle.exp (p.1 * -θ) * p.2.1, p.2.2)
  left_inv p := by
    ext <;> simp [← mul_assoc]
  right_inv p := by
    ext <;> simp [← mul_assoc]
  contMDiff_toFun := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡 1) ∞
        fun p : ℝ × Circle × Icc (0 : ℝ) 1 => Circle.exp (p.1 * θ) :=
      contMDiff_circleExp.comp ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)
    exact contMDiff_fst.prodMk ((h.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡 1) ∞
        fun p : ℝ × Circle × Icc (0 : ℝ) 1 => Circle.exp (p.1 * -θ) :=
      contMDiff_circleExp.comp ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)
    exact contMDiff_fst.prodMk ((h.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- In the annulus `S¹ × [0, 1]` every subset is ambient isotopic to its image under a rotation. -/
theorem ambientIsotopic_rotate (z : Circle) (S : Set (Circle × Icc (0 : ℝ) 1)) :
    Skein.AmbientIsotopic ((𝓡 1).prod (𝓡∂ 1)) S ((fun p => (z * p.1, p.2)) '' S) := by
  refine ⟨rotation (Complex.arg z), fun p => rfl, fun x => ?_,
    ⟨univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩, image_congr fun x _ => ?_⟩
  · change ((0 : ℝ), Circle.exp (0 * Complex.arg z) * x.1, x.2) = (0, x)
    simp
  · change (Circle.exp (1 * Complex.arg z) * x.1, x.2) = (z * x.1, x.2)
    rw [one_mul, Circle.exp_arg]

/-- Two points of a boundary circle of the annulus are ambient isotopic: the isotopy moves the
boundary. -/
theorem ambientIsotopic_boundary_points (z w : Circle) :
    Skein.AmbientIsotopic ((𝓡 1).prod (𝓡∂ 1)) ({(z, 0)} : Set (Circle × Icc (0 : ℝ) 1))
      {(w, 0)} := by
  have h := ambientIsotopic_rotate (w * z⁻¹) {(z, 0)}
  simpa using h

end AdditionalLemmas.Annulus
