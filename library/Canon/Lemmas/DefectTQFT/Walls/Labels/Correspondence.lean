/-
Labels of walls and Frobenius algebras of bimodules over the pair.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.DefectTQFT.Walls.WallBicategory
import Canon.Lemmas.DefectTQFT.Walls.Labels.RoundTrip
import Canon.Lemmas.DefectTQFT.Walls.Labels.Symmetry

/-!
# Labels as algebras of bimodules over the pair

* `DefectTQFT.Walls.exists_underlyingAlgebra_eq`: every label is the algebra under a Δ-separable
  symmetric Frobenius algebra of bimodules over the pair.
* `DefectTQFT.Walls.exists_wallLabel_eq_underlyingAlgebra`: the algebra under every such algebra
  is a label.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Limits
open TensorCat (FrobeniusAlgebraOver IsDeltaSeparableSymmetric)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory.{v} E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] [Preadditive E]
  [MonoidalPreadditive E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (sA : IsDeltaSeparableSymmetric A) (sB : IsDeltaSeparableSymmetric B)

omit [Preadditive E] [MonoidalPreadditive E] in
include sA sB in
/-- Every label is the algebra under a Δ-separable symmetric Frobenius algebra of bimodules over
the pair. -/
theorem exists_underlyingAlgebra_eq (Φ : WallLabel A B) :
    letI := pivotalCategory hA hB sA sB
    ∃ Ψ : SymmetricFrobeniusAlgebra (BimodulesOverPair hA hB),
      letI := Ψ.frobenius
      Φ.algebra = underlyingAlgebra hA hB Ψ.obj := by
  let := pivotalCategory hA hB sA sB
  let := labelFrobeniusObj hA hB Φ.algebra
  exact ⟨⟨labelObj hA hB Φ.algebra, isDeltaSeparableSymmetric_labelObj hA hB sA sB Φ.algebra
    Φ.isDeltaSeparableSymmetric⟩, (underlyingAlgebra_labelObj hA hB Φ.algebra).symm⟩

omit [Preadditive E] [MonoidalPreadditive E] in
include sA sB in
/-- The algebra under every Δ-separable symmetric Frobenius algebra of bimodules over the pair is
a label. -/
theorem exists_wallLabel_eq_underlyingAlgebra :
    letI := pivotalCategory hA hB sA sB
    ∀ Ψ : SymmetricFrobeniusAlgebra (BimodulesOverPair hA hB),
      ∃ Φ : WallLabel A B, letI := Ψ.frobenius
        Φ.algebra = underlyingAlgebra hA hB Ψ.obj := by
  let := pivotalCategory hA hB sA sB
  intro Ψ
  let := Ψ.frobenius
  exact ⟨⟨underlyingAlgebra hA hB Ψ.obj, isDeltaSeparableSymmetric_underlyingAlgebra hA hB sA sB
    Ψ.obj Ψ.isDeltaSeparableSymmetric⟩, rfl⟩

end DefectTQFT.Walls
