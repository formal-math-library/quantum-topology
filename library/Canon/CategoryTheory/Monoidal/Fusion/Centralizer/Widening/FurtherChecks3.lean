import Canon.CategoryTheory.Monoidal.Fusion.Centralizer
import Canon.CategoryTheory.Monoidal.Fusion.Centralizer.Widening.FurtherChecks2

namespace CategoryTheory.CentralizerFurtherChecks3

open MonoidalCategory

universe w v u

/-- In a fusion category `C` over a field `k` in which the unit and every simple object are
absolutely simple, for every choice `ψ : X ≅ X**` and all simple classes `X`, `Y`, the
denominator `d₋(X) d₊(Y)` of the `S̃`-matrix entry `s̃_XY`
(cited in the module as DGNO Definition 2.27, formula (11), and EGNO Definition 8.19.1,
formula (8.69)) is nonzero, in the module
`Canon.CategoryTheory.Monoidal.Fusion.Centralizer`. -/
theorem sTildeMatrix_denominator_ne_zero (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsAbsolutelySimple k (𝟙_ C)] (h : IsFusionCategory k C)
    (hs : ∀ X : C, Simple X → IsAbsolutelySimple k X) :
    ∀ (ψ : DoubleDualIso C) (i j : SimpleClass C),
      IsAbsolutelySimple.scalar k (ψ.dimMinus i.1.out) *
        IsAbsolutelySimple.scalar k (ψ.dimPlus j.1.out) ≠ 0 :=
  fun ψ i j => BraidedCategory.scalar_dimMinus_mul_scalar_dimPlus_ne_zero ψ h hs i j

end CategoryTheory.CentralizerFurtherChecks3
