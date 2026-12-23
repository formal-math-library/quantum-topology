/-
The algebra over the pair underlying a Frobenius algebra of bimodules over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Underlying
import Canon.TensorCat.SurfaceDefects.AlgebraOver
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# Algebras of bimodules as wall labels

* `DefectTQFT.BimodulesOverPair.underlyingAlgebra hA hB Ψ`: a Frobenius algebra of bimodules over
  the pair, read in the ambient category as a Frobenius algebra over the pair.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat BimodulesOverPair Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The Frobenius algebra `Ψ` of bimodules over the pair, **read in the ambient category** as a
Frobenius algebra over `(A, B)`.  It has the object and the two actions of `Ψ`.  Its product is
the projection onto the product over the pair followed by the product of `Ψ`, its unit is
`η_A ⊗ η_B` followed by the unit of `Ψ`, its coproduct is the coproduct of `Ψ` followed by the
inclusion of the product over the pair, and its counit is the counit of `Ψ` followed by
`ε_A ⊗ ε_B`.

See more: kmrs-domain-walls-between p.26
Convention: the page gives product and unit and leaves the coalgebra to a similar argument: coproduct and counit are taken dual to them, with no scalar; symmetry and Δ-separability are not assumed, as they are separate properties. -/
noncomputable def BimodulesOverPair.underlyingAlgebra (Ψ : BimodulesOverPair hA hB)
    [FrobeniusObj Ψ] : FrobeniusAlgebraOver A B :=
  let P := underlyingBimod hA hB Ψ
  letI : FrobeniusObj P.X :=
    { one := pairUnitElement A B ≫ (η[Ψ] : pairUnit A B ⟶ P).hom
      mul := underlyingMul hA hB (P := P) μ[Ψ]
      one_mul := underlying_one_mul (P := P) η[Ψ] μ[Ψ] (MonObj.one_mul Ψ)
      mul_one := underlying_mul_one (P := P) η[Ψ] μ[Ψ] (MonObj.mul_one Ψ)
      mul_assoc := underlying_mul_assoc (P := P) μ[Ψ] (MonObj.mul_assoc Ψ)
      counit := (ε[Ψ] : P ⟶ pairUnit A B).hom ≫ pairUnitCounit A B
      comul := underlyingComul hA hB (P := P) Δ[Ψ]
      counit_comul :=
        underlying_counit_comul (P := P) ε[Ψ] Δ[Ψ] (ComonObj.counit_comul Ψ)
      comul_counit :=
        underlying_comul_counit (P := P) ε[Ψ] Δ[Ψ] (ComonObj.comul_counit Ψ)
      comul_assoc := underlying_comul_assoc (P := P) Δ[Ψ] (ComonObj.comul_assoc Ψ)
      mul_comul := underlying_mul_comul (P := P) μ[Ψ] Δ[Ψ] (FrobeniusObj.mul_comul Ψ)
      mul_comul' := underlying_mul_comul' (P := P) μ[Ψ] Δ[Ψ] (FrobeniusObj.mul_comul' Ψ) }
  { obj := P.X
    bimodule :=
      { actLeft := P.actLeft
        actRight := P.actRight
        one_actLeft := P.one_actLeft
        mul_actLeft := P.left_assoc
        actRight_one := P.actRight_one
        actRight_mul := P.right_assoc
        actLeft_actRight := P.middle_assoc }
    actLeft_mul := (actLeft_underlyingMul (hA := hA) (hB := hB) (P := P) _).trans
      (Category.assoc _ _ _)
    actLeft_mul_braiding := underlying_actLeft_mul_braiding (P := P) μ[Ψ]
    actRight_mul := (actRight_underlyingMul (hA := hA) (hB := hB) (P := P) _).trans
      (Category.assoc _ _ _)
    actRight_mul_braiding := underlying_actRight_mul_braiding (P := P) μ[Ψ] }

end DefectTQFT
