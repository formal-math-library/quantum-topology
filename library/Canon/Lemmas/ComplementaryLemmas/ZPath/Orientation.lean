import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Orientation

/-!
# Orientations of the line and of the plane

The sign of a frame for the orientation of a form is the sign of the value of that form. The
standard orientations of the line and of the plane are given by the forms `w` and `dt ∧ dw`.
-/

noncomputable section

namespace ComplementaryLemmas.ZPath

/-- The sign of a frame for the orientation given by a form is that of the value of the form. -/
theorem sign_someVector {M ι : Type*} [AddCommGroup M] [Module ℝ M] (θ : M [⋀^ι]→ₗ[ℝ] ℝ)
    (hθ : θ ≠ 0) (v : ι → M) :
    SignType.sign ((rayOfNeZero ℝ θ hθ).someVector v) = SignType.sign (θ v) := by
  have h : SameRay ℝ (rayOfNeZero ℝ θ hθ).someVector θ :=
    (ray_eq_iff (Module.Ray.someVector_ne_zero _) hθ).1 (Module.Ray.someVector_ray _)
  obtain ⟨r₁, r₂, h₁, h₂, he⟩ := h.exists_pos (Module.Ray.someVector_ne_zero _) hθ
  have e := congrArg (fun φ : M [⋀^ι]→ₗ[ℝ] ℝ ↦ SignType.sign (φ v)) he
  simp only [AlternatingMap.smul_apply, smul_eq_mul, sign_mul, sign_pos h₁, sign_pos h₂,
    one_mul] at e
  exact e

/-- A frame that is positive for an orientation is not positive for the opposite one. -/
theorem not_pos_neg {M ι : Type*} [AddCommGroup M] [Module ℝ M] (o : Module.Ray ℝ (M [⋀^ι]→ₗ[ℝ] ℝ))
    {v : ι → M} (h : 0 < o.someVector v) : ¬ 0 < (-o).someVector v := by
  have e : -o = rayOfNeZero ℝ (-o.someVector) (neg_ne_zero.2 o.someVector_ne_zero) := by
    rw [← neg_rayOfNeZero ℝ _ o.someVector_ne_zero, o.someVector_ray]
  rw [e, ← sign_eq_one_iff, sign_someVector, AlternatingMap.neg_apply, Left.sign_neg, sign_pos h]
  decide

instance : Subsingleton (Fin (Module.finrank ℝ ℝ)) := by
  rw [Module.finrank_self]
  infer_instance

/-- The form `w ↦ w` on the line. -/
def lineForm : ℝ [⋀^Fin (Module.finrank ℝ ℝ)]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ ℝ ℝ ⟨0, by simp⟩ LinearMap.id

theorem lineForm_apply (v : Fin (Module.finrank ℝ ℝ) → ℝ) : lineForm v = v ⟨0, by simp⟩ := rfl

theorem lineForm_ne_zero : lineForm ≠ 0 := fun h ↦ by
  simpa [lineForm_apply] using congrArg (fun φ : ℝ [⋀^Fin (Module.finrank ℝ ℝ)]→ₗ[ℝ] ℝ ↦
    φ fun _ ↦ 1) h

/-- The standard orientation of the line. -/
def lineOrientation : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ)) :=
  rayOfNeZero ℝ lineForm lineForm_ne_zero

theorem pos_lineOrientation_iff (v : Fin (Module.finrank ℝ ℝ) → ℝ) :
    0 < lineOrientation.someVector v ↔ 0 < v ⟨0, by simp⟩ := by
  rw [← sign_eq_one_iff, lineOrientation, sign_someVector, lineForm_apply, sign_eq_one_iff]

theorem finrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp

/-- The area form `dt ∧ dw` on the plane. -/
def planeForm : (ℝ × ℝ) [⋀^Fin (Module.finrank ℝ (ℝ × ℝ))]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![LinearMap.fst ℝ ℝ ℝ,
    LinearMap.snd ℝ ℝ ℝ])).domDomCongr (finCongr finrank_plane.symm)

theorem planeForm_apply (v : Fin (Module.finrank ℝ (ℝ × ℝ)) → ℝ × ℝ) :
    planeForm v = (v (Fin.cast finrank_plane.symm 0)).1 * (v (Fin.cast finrank_plane.symm 1)).2 -
      (v (Fin.cast finrank_plane.symm 0)).2 * (v (Fin.cast finrank_plane.symm 1)).1 :=
  Matrix.det_fin_two _

theorem planeForm_ne_zero : planeForm ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : (ℝ × ℝ) [⋀^Fin (Module.finrank ℝ (ℝ × ℝ))]→ₗ[ℝ] ℝ ↦
    φ fun i ↦ ![((1 : ℝ), (0 : ℝ)), (0, 1)] (Fin.cast finrank_plane i)) h
  simp [planeForm_apply] at this

/-- The orientation `dt ∧ dw` of the plane. -/
def planeOrientation : Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))) :=
  rayOfNeZero ℝ planeForm planeForm_ne_zero

end ComplementaryLemmas.ZPath
