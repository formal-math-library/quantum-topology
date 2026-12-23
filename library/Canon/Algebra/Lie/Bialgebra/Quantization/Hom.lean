import Canon.Algebra.Lie.Bialgebra.Quantization

/-!
# Morphisms of quantized universal enveloping algebras, in coefficients

A linear map `U(g)⟦h⟧ → U(g')⟦h⟧` over the ring of formal power series is the sequence of its
coefficients. It is a morphism of quantized universal enveloping algebras when it respects the
four structure maps; it then respects the antipodes, as every morphism of bialgebras between
Hopf algebras does.

* `QUEAlgebra.IsHom`: the predicate.
-/

noncomputable section

universe u v w

open scoped TensorProduct

open FormalLinearMap (seriesComp seriesTensor)

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {g' : Type w} [LieRing g'] [LieAlgebra k g']

/-- The sequence `F` of linear maps `U(g) → U(g')`, read as the map `U(g)⟦h⟧ → U(g')⟦h⟧` that
has these coefficients, is a morphism from `A` to `A'`: it respects the multiplication, the
unit, the comultiplication and the counit.

See more: egno-tensor-categories p.134
Convention: a morphism of QUE algebras is a homomorphism of topological bialgebras over the formal power series ring, given by its coefficients; no condition is put on its term of index `0`. -/
structure QUEAlgebra.IsHom (A : QUEAlgebra k g) (A' : QUEAlgebra k g')
    (F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g') : Prop where
  /-- `F (a * b) = F a * F b`. -/
  map_mul : seriesComp F A.mul = seriesComp A'.mul (seriesTensor F F)
  /-- `F 1 = 1`. -/
  map_unit : seriesComp F A.unit = A'.unit
  /-- `(F ⊗ F) ∘ Δ = Δ' ∘ F`. -/
  map_comul : seriesComp (seriesTensor F F) A.comul = seriesComp A'.comul F
  /-- `ε' ∘ F = ε`. -/
  map_counit : seriesComp A'.counit F = A.counit

end
