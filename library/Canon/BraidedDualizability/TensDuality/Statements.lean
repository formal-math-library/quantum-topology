/-
The Morita 3-category of tensor categories is 1-dualizable.
-/
import Canon.BraidedDualizability.TensDuality
import Canon.BraidedDualizability.TensUnit
import Canon.PrTensor.MultiplicationOpposite

/-!
# Tens is 1-dualizable

The symmetric monoidal Morita 3-category `Tens` of tensor categories in the presentable
setting has a dual for every object, its multiplication opposite. Products of objects and
composites of 1-morphisms are given by presentations, and the statement asserts with the duals
that these presentations exist and that the product with the category of vector spaces changes no
object.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

/-- `Tens` is 1-dualizable: over any field `k`, every two tensor categories in the
presentable setting have a Deligne–Kelly product that is a tensor category, composable
bimodule categories have a relative Deligne–Kelly product as their composite, every two
bimodule categories have a Deligne–Kelly product over products of their sources and targets,
every tensor category is presented as its own product with the unit object `Vect` on either
side (which functor presents it is not fixed), and every tensor category `C` has a dual,
namely its multiplication opposite `C^mop`: an
evaluation and a coevaluation, bimodule categories, whose two zigzags are equivalent to
identity bimodule categories.

Catalogue: qt-thm-w-step-tens-is-1-dualizable

Convention: Tens is its cells as presented by `TensCat`, `BimodCatB`, `Product`, `Composite` and `ExternalProduct`, with unit `tensUnit`; a dual is one in its homotopy category (`TensDuality`), so its higher coherence does not enter -/
theorem tens_oneDualizable (k : Type u) [Field k] :
    (∀ C D : TensCat k, ∃ E : TensCat k, Nonempty (TensCat.Product C D E)) ∧
      (∀ (A B C : TensCat k) (M : BimodCatB A B) (N : BimodCatB B C),
        ∃ Q : BimodCatB A C, Nonempty (BimodCatB.Composite M N Q)) ∧
      (∀ (A₁ A₂ A B₁ B₂ B : TensCat k) (M : BimodCatB A₁ B₁) (N : BimodCatB A₂ B₂)
        (TA : TensCat.Product A₁ A₂ A) (TB : TensCat.Product B₁ B₂ B),
        ∃ P : BimodCatB A B, Nonempty (BimodCatB.ExternalProduct M N TA TB P)) ∧
      (∀ C : TensCat k, Nonempty (TensCat.Product C (tensUnit k) C) ∧
        Nonempty (TensCat.Product (tensUnit k) C C)) ∧
      ∀ C : TensCat k, Nonempty (TensDuality C C.mulOpposite) :=
  sorry

end BraidedDualizability
