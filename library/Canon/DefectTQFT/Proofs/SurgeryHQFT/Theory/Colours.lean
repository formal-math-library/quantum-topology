/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Coupon
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate
import Canon.Lemmas.TensorCat.GradingDual
import Canon.TensorCat.GFusion

/-!
# Colours of edges and triangles

Every degree gets one object of non-zero dimension, and a triangle of degrees `a`, `b`, `c = a b`
gets the object `(x c)ᘁ ⊗ (x a ⊗ x b)` of the neutral component.

## Main definitions

* `DefectTQFT.SurgeryHQFT.triangleColour`: the colour of a triangle.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_degreeObjects`: objects of non-zero dimension in every degree.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [MonoidalCategory C] {γ : Grading G C}

section Colour

variable [MonoidalPreadditive C] [RightRigidCategory C] (x : ∀ g, (γ.component g).FullSubcategory)

/-- The colour of a triangle with degrees `a`, `b` of the short edges and `c` of the long one. -/
def triangleColour (a b c : G) (h : c = a * b) : (γ.component 1).FullSubcategory :=
  ⟨NeutralBraiding.triangle ((x c).objᘁ) (x a).obj (x b).obj, by
    simpa [h] using γ.tensor_mem (γ.of_exactPairing_right (x c).obj (x c).objᘁ (x c).property)
      (γ.tensor_mem (x a).property (x b).property)⟩

/-- The colour of a triangle depends on the degrees only. -/
theorem triangleColour_congr {a a' b b' c c' : G} (ha : a = a') (hb : b = b') (hc : c = c')
    (h : c = a * b) (h' : c' = a' * b') : triangleColour x a b c h = triangleColour x a' b' c' h' := by
  subst ha hb hc
  rfl

end Colour

/-- A spherical fusion graded category has an object of non-zero dimension in every degree. -/
theorem exists_degreeObjects [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] (hγ : γ.IsGFusion k) :
    ∃ x : ∀ g, (γ.component g).FullSubcategory,
      ∀ g, PivotalCategoryB.scalarDim k (x g).obj ≠ 0 := by
  choose n I hI using hγ.exists_simples
  refine ⟨fun g => ⟨I g ⟨0, (hI g).nonempty⟩, (hI g).mem _⟩, fun g => ?_⟩
  refine hγ.scalarDim_ne_zero (fun h0 => ?_) fun f => ?_
  · have hb := (hI g).end_scalar ⟨0, (hI g).nonempty⟩
    exact one_ne_zero (hb.1 (a₁ := (1 : k)) (a₂ := 0) (by simpa using h0))
  · obtain ⟨c, hc⟩ := ((hI g).end_scalar ⟨0, (hI g).nonempty⟩).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

end DefectTQFT.SurgeryHQFT

end
