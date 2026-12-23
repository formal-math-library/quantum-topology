import Canon.DefectTQFT.FRS.BoundaryFields
import Canon.Lemmas.DefectTQFT.FRS.ToricBulkFields
import Canon.TensorCat.FRS.InductionBimodule.Sanity

/-!
# Tests for the spaces of field labels

At the unit object boundary fields are the morphisms of modules.  From the regular module they
correspond linearly to all morphisms out of the object, so for the matrix algebra they form a
space of dimension four among sixteen.  Bulk fields of the trivial algebra are all morphisms,
and for the group algebra of the Klein group in a non-symmetric braiding they see which crossing
is over and which is under, as they do in the toric code.
-/

namespace DefectTQFT.BoundaryFieldsSanity

universe w v u

open CategoryTheory MonoidalCategory
open scoped MonObj ModObj

section General

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] {A : C} [MonObj A]

/-- At the unit object the boundary fields are the morphisms of modules. -/
theorem mem_boundaryFields_unit (M N : Mod C A) (f : M.X ⟶ N.X) :
    (ρ_ M.X).hom ≫ f ∈ boundaryFields k M N (𝟙_ C) ↔ IsModHom A f := by
  constructor
  · intro h
    change A ◁ ((ρ_ M.X).hom ≫ f) ≫ _ = _ at h
    constructor
    change (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ≫ f = A ◁ f ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X)
    rw [← cancel_epi (A ◁ (ρ_ M.X).hom)]
    rw [whiskerLeft_comp, Category.assoc] at h
    rw [h, rightUnitor_naturality_assoc]
    monoidal
  · intro h
    have h' : (γ[A, M.X] : A ⊗ M.X ⟶ M.X) ≫ f = A ◁ f ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) :=
      h.smul_hom
    change A ◁ ((ρ_ M.X).hom ≫ f) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc, ← h', rightUnitor_naturality_assoc]
    monoidal

/-- An endomorphism `σ` of the algebra is a boundary field from the regular module to its
restriction along `σ`, since `σ (a x) = σ (a) σ (x)`. -/
theorem mem_boundaryFields_comap (σ : A ⟶ A) [IsMonHom σ] :
    ((ρ_ A).hom ≫ σ : A ⊗ 𝟙_ C ⟶ A) ∈
      boundaryFields k (Mod.regular A) ((Mod.comap σ).obj (Mod.regular A)) (𝟙_ C) := by
  refine (mem_boundaryFields_unit (Mod.regular A) ((Mod.comap σ).obj (Mod.regular A)) σ).2 ⟨?_⟩
  change μ[A] ≫ σ = A ◁ σ ≫ σ ▷ A ≫ μ[A]
  rw [IsMonHom.mul_hom, tensorHom_def', Category.assoc]

/-- Boundary fields out of the regular module are the morphisms out of the object: a field is
fixed by its value on the unit of the algebra, and every morphism extends by the action. -/
noncomputable def boundaryFieldsRegularEquiv (N : Mod C A) (U : C) :
    boundaryFields k (Mod.regular A) N U ≃ₗ[k] (U ⟶ N.X) where
  toFun ψ := (λ_ U).inv ≫ η[A] ▷ U ≫ (ψ.1 : (Mod.regular A).X ⊗ U ⟶ N.X)
  map_add' a b := (by simp : ∀ x y : A ⊗ U ⟶ N.X, (λ_ U).inv ≫ η[A] ▷ U ≫ (x + y) =
    (λ_ U).inv ≫ η[A] ▷ U ≫ x + (λ_ U).inv ≫ η[A] ▷ U ≫ y) a.1 b.1
  map_smul' r a := (by simp : ∀ x : A ⊗ U ⟶ N.X, (λ_ U).inv ≫ η[A] ▷ U ≫ (r • x) =
    r • ((λ_ U).inv ≫ η[A] ▷ U ≫ x)) a.1
  invFun f := ⟨(A ◁ f ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) : A ⊗ U ⟶ N.X), by
    change A ◁ (A ◁ f ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X)) ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) =
      (α_ A A U).inv ≫ μ[A] ▷ U ≫ A ◁ f ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X)
    rw [← whisker_exchange_assoc, ModObj.mul_smul_self, whiskerLeft_comp, Category.assoc,
      tensor_whiskerLeft]
    simp⟩
  left_inv ψ := by
    apply Subtype.ext
    suffices key : ∀ g : A ⊗ U ⟶ N.X, A ◁ g ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) =
        (α_ A A U).inv ≫ μ[A] ▷ U ≫ g →
          A ◁ ((λ_ U).inv ≫ η[A] ▷ U ≫ g) ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) = g from
      key ψ.1 ψ.2
    intro g h
    simp only [whiskerLeft_comp, Category.assoc, h]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
    monoidal
  right_inv f := by
    change (λ_ U).inv ≫ η[A] ▷ U ≫ A ◁ f ≫ (γ[A, N.X] : A ⊗ N.X ⟶ N.X) = f
    rw [← whisker_exchange_assoc, ModObj.one_smul_self]
    simp

end General

section Values

attribute [local instance] FGModuleCat.matrixFrobenius

/-- The boundary fields of the matrix algebra between its regular module and itself, at the unit
object, form a space of dimension four, a proper subspace of the sixteen dimensions of all
linear maps. -/
theorem finrank_boundaryFields_matrix :
    let A := FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
    let := FGModuleCat.matrixFrobenius.toMonObj
    Module.finrank ℚ (boundaryFields ℚ (Mod.regular A) (Mod.regular A) (𝟙_ (FGModuleCat ℚ))) = 4 ∧
      Module.finrank ℚ (A ⊗ 𝟙_ (FGModuleCat ℚ) ⟶ A) = 16 := by
  intro A _
  constructor
  · rw [(boundaryFieldsRegularEquiv (Mod.regular A) _).finrank_eq]
    exact (InducedCategory.homLinearEquiv (R := ℚ)).finrank_eq.trans
      ((ModuleCat.homLinearEquiv (S := ℚ)).finrank_eq.trans
        ((LinearMap.ringLmapEquivSelf ℚ ℚ _).finrank_eq.trans (by
          change Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4
          simp [Module.finrank_matrix])))
  · rw [(Linear.homCongr ℚ (ρ_ A) (Iso.refl A)).finrank_eq]
    exact (InducedCategory.homLinearEquiv (R := ℚ)).finrank_eq.trans
      ((ModuleCat.homLinearEquiv (S := ℚ)).finrank_eq.trans (by
        change Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) = 16
        simp [Module.finrank_linearMap, Module.finrank_matrix]))

/-- At the two units the bulk fields of the matrix algebra form a line, its centre. -/
theorem finrank_bulkFields_matrix :
    let A := FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
    let := FGModuleCat.matrixFrobenius.toMonObj
    Module.finrank ℚ (bulkFields ℚ A (𝟙_ (FGModuleCat ℚ)) (𝟙_ (FGModuleCat ℚ))) = 1 :=
  TensorCat.InductionBimoduleSanity.inductionMultiplicity_matrix_unit

open KleinGroupAlgebra PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The bulk fields of the Klein group algebra of type `((0, 1), (1, 0))`, crossed under on the
left and over on the right, form a line. -/
theorem finrank_bulkFields_klein :
    Module.finrank ℂ (bulkFields ℂ algebra (line (0, 1)) (line (1, 0))) = 1 :=
  TensorCat.InductionBimoduleSanity.inductionMultiplicity_klein_false_true

/-- In the toric code the condensate `𝟙 ⊕ e` has no bulk field of type `(m, m)`: the algebra
passes the left magnetic line by the plain exchange and the right one after the charge. -/
theorem bulkFields_toric :
    bulkFields ℂ TensorCat.ToricRep.chargeAlg TensorCat.ToricRep.m TensorCat.ToricRep.m = ⊥ :=
  FRS.ToricBulk.homSubmodule_under_over_eq_bot

end Values

section Trivial

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- For the trivial algebra the bulk fields of type `(U, V)` have the dimension of the morphisms
`U ⊗ V ⟶ 𝟙`. -/
theorem finrank_bulkFields_unit (U V : C) :
    Module.finrank k (bulkFields k (𝟙_ C) U V) = Module.finrank k (U ⊗ V ⟶ 𝟙_ C) :=
  TensorCat.InductionBimoduleSanity.inductionMultiplicity_unit false true U V

end Trivial

end DefectTQFT.BoundaryFieldsSanity
