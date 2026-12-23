/-
The squared norm of a representation in the one-object bicategory of the representations of a
group, and a simple 1-morphism of squared norm 4.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.RepLoop
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm

/-!
# A simple 1-morphism of squared norm 4

In the one-object bicategory of a braided linear monoidal category, an object `X` with a dual `Y`
has the adjunctions `X ⊣ Y` and `Y ⊣ X`, and the two scalars of its squared norm are the two
loops `𝟙 ⟶ X ⊗ Y ⟶ Y ⊗ X ⟶ 𝟙` made of the coevaluation, a braiding and the evaluation.  In the
category of the finite-dimensional representations of a group over a field `K` both loops are
the dimension of the representation.  So a representation of dimension `d`, all of whose
endomorphisms are scalars, has squared norm `d ^ 2`: the plane representation of the dihedral
group of order six over the complex numbers is a simple 1-morphism of squared norm `4`.

## Main results

* `CategoryTheory.MonoidalSingleObj.squaredNorm_eq_mul_of_loops`: the squared norm from the two
  loops.
* `CategoryTheory.MonoidalSingleObj.squaredNorm_fdRep`: the squared norm of a representation
  with scalar endomorphisms is the square of its dimension.
* `CategoryTheory.MonoidalSingleObj.squaredNorm_dihedralThreeRep`: the plane representation of
  the dihedral group of order six has squared norm `4`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CategoryTheory.MonoidalSingleObj

attribute [local instance] preadditiveHom linearHom

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In the one-object bicategory of a braided linear monoidal category, let `X` be an object
with a dual `Y`, all of whose endomorphisms are scalars.  If the loops
`𝟙 ⟶ X ⊗ Y ⟶ Y ⊗ X ⟶ 𝟙` made of the coevaluation, of one of the two braidings and of the
evaluation are the scalars `d₁` and `d₂`, then the squared norm of `X` is `d₁ * d₂`. -/
theorem squaredNorm_eq_mul_of_loops (X Y : C) [ExactPairing X Y] {d₁ d₂ : k}
    (h₁ : η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = d₁ • 𝟙 (𝟙_ C))
    (h₂ : η_ X Y ≫ (β_ Y X).inv ≫ ε_ X Y = d₂ • 𝟙 (𝟙_ C)) (h0 : 𝟙 (𝟙_ C) ≠ 0)
    (hX : ∀ φ : X ⟶ X, ∃ c : k, φ = c • 𝟙 X) :
    Bicategory.squaredNorm (C := MonoidalSingleObj C) k (A := MonoidalSingleObj.star C)
      (B := MonoidalSingleObj.star C) X = d₁ * d₂ := by
  let _ : ExactPairing Y X := BraidedCategory.exactPairing_swap X Y
  rw [Bicategory.squaredNorm_eq_squaredNormWith (C := MonoidalSingleObj C) k
    (whiskerLeft_smul C k) (smul_whiskerRight C k) (adjunctionOfExactPairing X Y)
    (adjunctionOfExactPairing Y X) (Iso.refl _) hX, Bicategory.squaredNormWith]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (congrArg (Bicategory.endScalar k) ?_).trans
      (Bicategory.endScalar_smul_id (C := MonoidalSingleObj C) k h0 d₁)
    change η_ X Y ≫ 𝟙 X ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y = _
    rw [id_whiskerRight, Category.id_comp, h₁]
  · refine (congrArg (Bicategory.endScalar k) ?_).trans
      (Bicategory.endScalar_smul_id (C := MonoidalSingleObj C) k h0 d₂)
    change (η_ X Y ≫ (β_ Y X).inv) ≫ Y ◁ 𝟙 X ≫ ε_ X Y = _
    rw [whiskerLeft_id, Category.id_comp, Category.assoc, h₂]

end General

/-- **The squared norm of a representation.**  In the one-object bicategory of the
finite-dimensional representations of a group `G` over a field `K`, a representation all of
whose endomorphisms are scalars has the square of its dimension as squared norm. -/
theorem squaredNorm_fdRep {K : Type u} {G : Type v} [Field K] [Group G] (X : FDRep K G)
    (hX : ∀ φ : X ⟶ X, ∃ c : K, φ = c • 𝟙 X) :
    Bicategory.squaredNorm (C := MonoidalSingleObj (FDRep K G)) K
      (A := MonoidalSingleObj.star _) (B := MonoidalSingleObj.star _) X =
        (Module.finrank K X.V : K) * (Module.finrank K X.V : K) :=
  squaredNorm_eq_mul_of_loops K X Xᘁ (FDRep.coevaluation_braiding_evaluation X)
    (FDRep.coevaluation_braiding_inv_evaluation X) FDRep.id_unit_ne_zero hX

/-- **A simple 1-morphism of squared norm `4`.**  In the one-object bicategory of the complex
representations of the dihedral group of order six, a fusion category, the plane representation
is a simple 1-morphism of squared norm `4`, the square of its dimension. -/
theorem squaredNorm_dihedralThreeRep :
    Bicategory.squaredNorm (C := MonoidalSingleObj (FDRep ℂ (DihedralGroup 3))) ℂ
      (A := MonoidalSingleObj.star _) (B := MonoidalSingleObj.star _)
      (FDRep.of TensorCat.dihedralThreeRep) = 4 := by
  rw [squaredNorm_fdRep _ TensorCat.dihedralThreeRep_end_eq_smul_id]
  change (Module.finrank ℂ (FDRep.of TensorCat.dihedralThreeRep) : ℂ) *
    (Module.finrank ℂ (FDRep.of TensorCat.dihedralThreeRep) : ℂ) = 4
  rw [TensorCat.dihedralThreeRep_finrank]
  norm_num

end CategoryTheory.MonoidalSingleObj
