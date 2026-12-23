import Canon.AlgebraicGeometry.Variety.Descent
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

universe w

namespace DescentRegime

open CategoryTheory Limits AlgebraicGeometry

section Rat

attribute [local instance high] AlgebraicClosure.instAlgebra IntermediateField.algebra'

/-- At the source's ground field `ℚ` the separable closure `ℚˢ` is an algebraic closure of `ℚ`
(`ℚ` is perfect), and `Gal(ℚˢ/ℚ)` acts on `G(ℚˢ)` through `G`: `σ · x = G(σ)(x)`, the action
of `Gal(ℚᵃ/ℚ)` on `G(ℚᵃ)`.

Catalogue: nt-def-non-abelian-galois-cohomology. -/
theorem galoisMulDistribMulAction_rat (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{w}) :
    IsAlgClosure ℚ (SeparableClosure ℚ) ∧
      ∀ (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
        (x : G.obj (.of ℚ (SeparableClosure ℚ))),
        σ • x = (G.map (CommAlgCat.ofHom σ.toAlgHom)).hom x :=
  ⟨⟨inferInstance, inferInstance⟩, fun _ _ => rfl⟩

/-- At the source's ground field `ℚ`, `H¹(ℚ, G)` is the set of continuous crossed homomorphisms
`Gal(ℚˢ/ℚ) → G(ℚˢ)` modulo cohomology, with `ℚˢ` an algebraic closure of `ℚ`: the source's
`H¹(Gal(ℚᵃ/ℚ), G(ℚᵃ))`.

Catalogue: nt-def-non-abelian-galois-cohomology. -/
theorem galoisH1_rat (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{w}) :
    IsAlgClosure ℚ (SeparableClosure ℚ) ∧
      G.galoisH1 ℚ =
        NonAbelianH1 (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
          (G.obj (.of ℚ (SeparableClosure ℚ))) :=
  ⟨⟨inferInstance, inferInstance⟩, rfl⟩

end Rat

end DescentRegime
