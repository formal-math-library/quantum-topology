/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Universal arrows out of a triangle

Let a triangulated functor have a left adjoint.  Universal arrows from the objects of a triangle to
values of the functor have a triangle as target.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_distTriang`
-/

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C]
  [HasZeroObject D] [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] {G : D ⥤ C}

/-- **Universal arrows out of a triangle** have a triangle as target. -/
theorem exists_distTriang [G.CommShift ℤ] [G.IsTriangulated] [G.IsRightAdjoint] {T : Triangle C}
    (hT : T ∈ distTriang C) {V₁ V₂ V₃ : D} {η₁ : T.obj₁ ⟶ G.obj V₁} {η₂ : T.obj₂ ⟶ G.obj V₂}
    {η₃ : T.obj₃ ⟶ G.obj V₃} (h₁ : G.IsUniversalArrowTo η₁) (h₂ : G.IsUniversalArrowTo η₂)
    (h₃ : G.IsUniversalArrowTo η₃) :
    ∃ (f : V₁ ⟶ V₂) (g : V₂ ⟶ V₃) (h : V₃ ⟶ V₁⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D ∧
      η₁ ≫ G.map f = T.mor₁ ≫ η₂ ∧ η₂ ≫ G.map g = T.mor₂ ≫ η₃ := by
  let adj := Adjunction.ofIsRightAdjoint G
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := (adj.isUniversalArrowTo_iff η₁).1 h₁
  have := (adj.isUniversalArrowTo_iff η₂).1 h₂
  have := (adj.isUniversalArrowTo_iff η₃).1 h₃
  have key {M M' : C} {N N' : D} (η : M ⟶ G.obj N) (η' : M' ⟶ G.obj N') (φ : M ⟶ M')
      [IsIso ((adj.homEquiv _ _).symm η)] :
      η ≫ G.map (CategoryTheory.inv ((adj.homEquiv _ _).symm η) ≫ G.leftAdjoint.map φ ≫
        (adj.homEquiv _ _).symm η') = φ ≫ η' := by
    conv_lhs => enter [1]; rw [← (adj.homEquiv _ _).apply_symm_apply η]
    rw [← adj.homEquiv_naturality_right, IsIso.hom_inv_id_assoc, adj.homEquiv_naturality_left,
      Equiv.apply_symm_apply]
  let e₁ := asIso ((adj.homEquiv _ _).symm η₁)
  let e₂ := asIso ((adj.homEquiv _ _).symm η₂)
  let e₃ := asIso ((adj.homEquiv _ _).symm η₃)
  let T' := G.leftAdjoint.mapTriangle.obj T
  have hcomp {a b c d : D} (e : a ≅ b) (φ : a ⟶ c) (e' : c ≅ d) :
      (e.inv ≫ φ ≫ e'.hom) ≫ e'.inv = e.inv ≫ φ := by
    simp
  exact ⟨_, _, e₃.inv ≫ T'.mor₃ ≫ (shiftFunctor D (1 : ℤ)).map e₁.hom,
    isomorphic_distinguished _ (G.leftAdjoint.map_distinguished T hT) _ (Triangle.isoMk _ _ e₁.symm
      e₂.symm e₃.symm (hcomp e₁ T'.mor₁ e₂) (hcomp e₂ T'.mor₂ e₃)
      (hcomp e₃ T'.mor₃ ((shiftFunctor D (1 : ℤ)).mapIso e₁))), key η₁ η₂ _, key η₂ η₃ _⟩

end CategoryTheory.Functor.IsUniversalArrowTo
