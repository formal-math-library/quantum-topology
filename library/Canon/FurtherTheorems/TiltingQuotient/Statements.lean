import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Canon.RootSystem.MaxCoxeter
import Canon.RootSystem.Semisimple
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.SplittingFamily
import Canon.Tilting.Category

/-!
# The quotient of the tilting modules is a finite semisimple spherical category

For a finite-dimensional semisimple Lie algebra and a complex root of unity `ζ` of odd order, the
quotient of the tilting modules of the restricted quantum group at `ζ` by the negligible morphisms
is semisimple in the sense of Barrett and Westbury: finitely many simple objects split every space
of morphisms, and the sum of the squares of their dimensions is not zero.
-/

namespace FurtherTheorems.TiltingQuotient

open CategoryTheory MonoidalCategory QuantumGroup Tilting

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **The quotient of the tilting modules by the negligible morphisms is a finite semisimple
spherical category of non-zero dimension.** Let `C` be the Cartan datum of a finite-dimensional
semisimple Lie algebra, and let the quantum parameter `ζ` be a complex root of unity whose order is
at least the Coxeter number of the Lie algebra, the greatest of the Coxeter numbers of its simple
factors, odd, and not divisible by `3` if the Lie algebra has a factor of type `G₂`.  The tilting
modules of the restricted quantum group at `ζ` are closed under duals and tensor products and
contain the unit, so that they form a pivotal monoidal category, and this category is spherical.
Its quotient by the tensor ideal of negligible morphisms is a finite semisimple spherical category
over `ℂ`: there is a finite set `J` of simple objects of the quotient, no two of them isomorphic,
such that for all objects `X` and `Y` composition is a bijection from the direct sum over `a ∈ J`
of the spaces `(X ⟶ a) ⊗ (a ⟶ Y)` onto `X ⟶ Y`.  The dimension of the quotient is the sum of the
squares of the dimensions of the members of `J`, and it is not zero.

Catalogue: qt-thm-w-part-tilting-modular-1 -/
theorem isFiniteSemisimpleSpherical_quotient_negligible (hC : C.IsSemisimple) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hh : C.maxCoxeterNumber ≤ orderOf ζ) (hodd : Odd (orderOf ζ))
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      IsSpherical (isTilting C ζ).FullSubcategory ∧
      ∃ _ : IsAdditiveSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient,
        IsFiniteSemisimpleSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
        (∃ J : Finset (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient,
          IsSimpleSplittingFamily ℂ (fun a : J => a.1) ∧
          IsAdditiveSpherical.categoryDim ℂ
              (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient • 𝟙 (𝟙_ _) =
            ∑ a ∈ J, PivotalCategoryB.dim a ≫ PivotalCategoryB.dim a) ∧
        IsAdditiveSpherical.categoryDim ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≠ 0 :=
  sorry

end FurtherTheorems.TiltingQuotient
