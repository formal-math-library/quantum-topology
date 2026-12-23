/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Coupon
import Canon.Lemmas.TensorCat.GradingDual

/-!
# Colours of degree one

When the colours of the edges of a quadrilateral are homogeneous and the degree of the diagonal
`02` is the product of those of `01` and `12`, the products that the saddles with colours need are
of degree one.

## Main results

* `TensorCat.Grading.colour_mem`, `reversedColour_mem`: the colours of a triangle.
* `TensorCat.Grading.curl_mem`, `turn_mem`: the products of the curl and of the turn of the
  middle edge.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

namespace TensorCat.Grading

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C) [MonoidalPreadditive C] [RightRigidCategory C]
  {a b : G} {x01 x12 x02 : C} (h01 : γ.component a x01) (h12 : γ.component b x12)
  (h02 : γ.component (a * b) x02)

include h01 h12 h02

/-- The colour of a triangle with product degrees has degree one, and so has its dual. -/
theorem colour_mem :
    γ.component 1 (triangle (x02ᘁ : C) x01 x12) ∧
      γ.component 1 ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) := by
  have h := γ.tensor_mem (γ.of_exactPairing_right x02 (x02ᘁ : C) h02) (γ.tensor_mem h01 h12)
  rw [inv_mul_cancel] at h
  exact ⟨h, γ.rightDual_mem h⟩

/-- The reversed colour of a triangle with product degrees has degree one. -/
theorem reversedColour_mem :
    γ.component 1 (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)) := by
  have h := γ.tensor_mem (γ.tensor_mem (γ.of_exactPairing_right x12 (x12ᘁ : C) h12)
    (γ.of_exactPairing_right x01 (x01ᘁ : C) h01))
    (γ.of_exactPairing_right (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)
      (γ.of_exactPairing_right x02 (x02ᘁ : C) h02))
  rwa [inv_inv, ← mul_inv_rev, inv_mul_cancel] at h

/-- The products of the curl of the middle edge have degree one. -/
theorem curl_mem :
    γ.component 1 ((x12ᘁ : C) ⊗ x12) ∧
      γ.component 1 ((x12ᘁ : C) ⊗ ((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C))) ∧
      γ.component 1 (((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C)) ⊗ (x12ᘁ : C)) := by
  have d12 := γ.of_exactPairing_right x12 (x12ᘁ : C) h12
  have hU := γ.tensor_mem (γ.of_exactPairing_right x01 (x01ᘁ : C) h01)
    (γ.of_exactPairing_right (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)
      (γ.of_exactPairing_right x02 (x02ᘁ : C) h02))
  rw [inv_inv, inv_mul_cancel_left] at hU
  refine ⟨?_, ?_, ?_⟩
  · simpa using γ.tensor_mem d12 h12
  · simpa using γ.tensor_mem d12 hU
  · simpa using γ.tensor_mem hU d12

/-- The products of the turn of the middle edge have degree one. -/
theorem turn_mem :
    γ.component 1 (x12 ⊗ ((x02ᘁ : C) ⊗ x01)) ∧
      γ.component 1 (((x02ᘁ : C) ⊗ x01) ⊗ x12) ∧
      γ.component 1 (((x02ᘁ : C) ⊗ x01) ⊗ ((x12ᘁ : C)ᘁ : C)) := by
  have hU := γ.tensor_mem (γ.of_exactPairing_right x02 (x02ᘁ : C) h02) h01
  rw [mul_inv_rev, inv_mul_cancel_right] at hU
  have dd12 := γ.of_exactPairing_right (x12ᘁ : C) ((x12ᘁ : C)ᘁ : C)
    (γ.of_exactPairing_right x12 (x12ᘁ : C) h12)
  refine ⟨?_, ?_, ?_⟩
  · simpa using γ.tensor_mem h12 hU
  · simpa using γ.tensor_mem hU h12
  · simpa using γ.tensor_mem hU dd12

end TensorCat.Grading
