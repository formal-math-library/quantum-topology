/-
Images of the standard marking of the one-holed torus under products of twists.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Action

/-!
# Images of the standard marking under twists

Right-handed twists act by the inverse matrices, and every member of the homeomorphism group
carries the standard marking to a marking.

## Main results

* `BordismPresentation.OneHoledTorus.torusClass_inv_twist_seam`, `torusClass_inv_twist_curve`.
* `BordismPresentation.OneHoledTorus.exists_isImage_marking`.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- A right-handed twist about the seam takes the class `(a, b)` to `(a + b, b)`. -/
theorem torusClass_inv_twist_seam {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation seam (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass ((((t⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ) = ![torusClass γ 0 + torusClass γ 1, torusClass γ 1] := by
  set γ' := (((t⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
    C(Body, Body)).comp γ
  have e : ((t : Body ≃ₜ Body) : C(Body, Body)).comp γ' = γ :=
    ContinuousMap.ext fun z => (t : Body ≃ₜ Body).apply_symm_apply (γ z)
  have h := torusClass_twist_seam ht γ'
  rw [e] at h
  rw [h]
  ext i
  fin_cases i <;> simp

/-- A right-handed twist about the curve takes the class `(a, b)` to `(a, b - a)`. -/
theorem torusClass_inv_twist_curve {t : homeoGroup orientation (∅ : Set Body)}
    (ht : IsLeftDehnTwist orientation curve (HomeoMod.mk t)) (γ : C(Circle, Body)) :
    torusClass ((((t⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
      C(Body, Body)).comp γ) = ![torusClass γ 0, torusClass γ 1 - torusClass γ 0] := by
  set γ' := (((t⁻¹ : homeoGroup orientation (∅ : Set Body)) : Body ≃ₜ Body) :
    C(Body, Body)).comp γ
  have e : ((t : Body ≃ₜ Body) : C(Body, Body)).comp γ' = γ :=
    ContinuousMap.ext fun z => (t : Body ≃ₜ Body).apply_symm_apply (γ z)
  have h := torusClass_twist_curve ht γ'
  rw [e] at h
  rw [h]
  ext i
  fin_cases i <;> simp

/-- Every member of the homeomorphism group carries the standard marking to a marking. -/
theorem exists_isImage_marking (h : homeoGroup orientation (∅ : Set Body)) :
    ∃ M' : Marking eSurface, Marking.IsImage (h : Body ≃ₜ Body) marking M' :=
  ⟨imageMarking (X := eSurface) h marking, isImage_imageMarking (X := eSurface) h marking⟩

/-- Both holes of the standard chart go onto the curve. -/
theorem image_chart_hole : ∀ a ∈ pantsHoles, chart '' Metric.sphere a (1 / 2) = curve := by
  intro a ha
  simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simpa using (chart_hole (s := -1) (Or.inr rfl)).2
  · simpa using (chart_hole (s := 1) (Or.inl rfl)).2

end BordismPresentation.OneHoledTorus
