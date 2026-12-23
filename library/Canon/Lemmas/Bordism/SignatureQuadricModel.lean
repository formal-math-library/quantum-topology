/-
Euclidean spaces in dimensions three and four over models with corners.
-/
import Canon.Manifold.ModelChangeEuclidean

/-!
# Models of closed-up 3-manifolds and their bounding 4-manifolds

`ℝ³` is read over the model `[0, ∞) × [0, ∞) × ℝ` of closed-up 3-manifolds, and the half-space of
dimension four over `[0, ∞)` times that model, by smooth open embeddings with smooth inverses.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.SignatureQuadric

/-- The model space of closed-up 3-manifolds. -/
abbrev ClosedModel : Type :=
  ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))

/-- The space of the model with corners of closed-up 3-manifolds. -/
abbrev ClosedSpace : Type :=
  EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1))

/-- The splitting `ℝ³ = ℝ × ℝ²`. -/
def split : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ClosedSpace :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 2)

/-- `ℝ³` as an open subset of the model of closed-up 3-manifolds. -/
def threeModel : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) ClosedModel :=
  split.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (EuclideanHalfSpace.expChart 1).prod (EuclideanHalfSpace.expChart (1 + 1))

/-- Every point lies in the domain of `threeModel`. -/
theorem mem_source_threeModel (x : EuclideanSpace ℝ (Fin 3)) : x ∈ threeModel.source :=
  ⟨trivial, trivial, trivial⟩

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}

/-- A map into a product of model spaces is smooth when its two components are. -/
theorem contMDiffOn_modelProd {f : M → ModelProd H₁ H₂} {s : Set M}
    (h₁ : ContMDiffOn I I₁ n (fun x => (f x).1) s) (h₂ : ContMDiffOn I I₂ n (fun x => (f x).2) s) :
    ContMDiffOn I (I₁.prod I₂) n f s := by
  have h := h₁.prodMk h₂
  rw [chartedSpaceSelf_prod] at h
  exact h

/-- The first projection of a product of model spaces is smooth. -/
theorem contMDiff_modelFst : ContMDiff (I₁.prod I₂) I₁ n (fun p : ModelProd H₁ H₂ => p.1) := by
  have h : ContMDiff (I₁.prod I₂) I₁ n (Prod.fst : H₁ × H₂ → H₁) := contMDiff_fst
  rw [chartedSpaceSelf_prod] at h
  exact h

/-- The second projection of a product of model spaces is smooth. -/
theorem contMDiff_modelSnd : ContMDiff (I₁.prod I₂) I₂ n (fun p : ModelProd H₁ H₂ => p.2) := by
  have h : ContMDiff (I₁.prod I₂) I₂ n (Prod.snd : H₁ × H₂ → H₂) := contMDiff_snd
  rw [chartedSpaceSelf_prod] at h
  exact h

end Model

/-- The chart `threeModel` is smooth. -/
theorem contMDiffOn_threeModel :
    ContMDiffOn (𝓡 3) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ threeModel threeModel.source :=
  contMDiffOn_modelProd
    ((Manifold.contMDiffOn_expChart 1 ∞).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (1 + 1)))).comp
        (split : EuclideanSpace ℝ (Fin 3) →L[ℝ] ClosedSpace)).contMDiff.contMDiffOn fun _ _ =>
            trivial)
    ((Manifold.contMDiffOn_expChart (1 + 1) ∞).comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin (1 + 1)))).comp
        (split : EuclideanSpace ℝ (Fin 3) →L[ℝ] ClosedSpace)).contMDiff.contMDiffOn fun _ _ =>
            trivial)

/-- The inverse of `threeModel` is smooth. -/
theorem contMDiffOn_threeModel_symm :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 3) ∞ threeModel.symm threeModel.target := by
  have h1 : ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 1) ∞
      (fun p : ClosedModel => (EuclideanHalfSpace.expChart 1).symm p.1) threeModel.target :=
    (Manifold.contMDiffOn_expChart_symm 1 ∞).comp contMDiff_modelFst.contMDiffOn
      fun x hx => hx.1.1
  have h2 : ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 (1 + 1)) ∞
      (fun p : ClosedModel => (EuclideanHalfSpace.expChart (1 + 1)).symm p.2) threeModel.target :=
    (Manifold.contMDiffOn_expChart_symm (1 + 1) ∞).comp contMDiff_modelSnd.contMDiffOn
      fun x hx => hx.1.2
  exact (split.symm : ClosedSpace →L[ℝ] EuclideanSpace ℝ (Fin 3)).contMDiff.comp_contMDiffOn
    (h1.prodMk_space h2)

/-- The half-space of dimension four, as `[0, ∞)` times the model of closed-up 3-manifolds. -/
def fourModel :
    OpenPartialHomeomorph (EuclideanHalfSpace (3 + 1))
      (ModelProd (EuclideanHalfSpace 1) ClosedModel) :=
  (Manifold.halfSpaceProdHomeomorph 3).symm.toOpenPartialHomeomorph ≫ₕ
    (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod threeModel

/-- Every point lies in the domain of `fourModel`. -/
theorem mem_source_fourModel (x : EuclideanHalfSpace (3 + 1)) : x ∈ fourModel.source :=
  ⟨trivial, trivial, mem_source_threeModel _⟩

/-- The chart `fourModel` is smooth. -/
theorem contMDiffOn_fourModel :
    ContMDiffOn (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ fourModel
      fourModel.source := by
  have h := Manifold.contMDiffOn_halfSpaceProdHomeomorph_symm 3 ∞ fourModel.source
  have h1 : ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ 1) ∞
      (fun x => ((Manifold.halfSpaceProdHomeomorph 3).symm x).1) fourModel.source :=
    contMDiff_modelFst.comp_contMDiffOn h
  have h2 : ContMDiffOn (𝓡∂ (3 + 1)) (𝓡 3) ∞
      (fun x => ((Manifold.halfSpaceProdHomeomorph 3).symm x).2) fourModel.source :=
    contMDiff_modelSnd.comp_contMDiffOn h
  exact contMDiffOn_modelProd h1
    (contMDiffOn_threeModel.comp h2 fun _ _ => mem_source_threeModel _)

/-- The inverse of `fourModel` is smooth. -/
theorem contMDiffOn_fourModel_symm :
    ContMDiffOn ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡∂ (3 + 1)) ∞ fourModel.symm
      fourModel.target :=
  (Manifold.contMDiffOn_halfSpaceProdHomeomorph 3 ∞ univ).comp
    (contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      (contMDiffOn_threeModel_symm.comp contMDiff_modelSnd.contMDiffOn fun _ hx => hx.1.2))
    fun _ _ => trivial

end BordismB.SignatureQuadric
