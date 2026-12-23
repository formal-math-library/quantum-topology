/-
The Serre automorphism of a fully dualizable object of a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The Serre automorphism

Let `X` be an object of a symmetric monoidal bicategory with a dual `X^∨` and an evaluation
`ev : X ⊗ X^∨ → 1`.  When the evaluation has a right adjoint `ev^R : 1 → X ⊗ X^∨`, as it does
for a fully dualizable `X`, the *Serre automorphism* of `X` is the endomorphism

`X → X ⊗ 1 → X ⊗ (X ⊗ X^∨) → (X ⊗ X) ⊗ X^∨ → (X ⊗ X) ⊗ X^∨ → X ⊗ (X ⊗ X^∨) → X ⊗ 1 → X`

which creates a pair `X ⊗ X^∨` by `ev^R`, interchanges the two copies of `X` by the braiding
and evaluates the given `X` against the new `X^∨`.

## Main definitions

* `SymMonBicat.AdjointDualPair C`: a dual pair of `C` with a right adjoint of its evaluation.
* `SymMonBicat.AdjointDualPair.serre D`: the Serre automorphism of the left object of `D`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

open MonoidalBicategory

variable (C : SymMonBicat.{w, v, u})

/-- The data from which the Serre automorphism of an object `X` of a symmetric monoidal
bicategory is formed: a dual pair `(X, X^∨, ev, coev, α, β)` with left object `X`, whose
evaluation is `ev : X ⊗ X^∨ → 1`, and a right adjoint `ev^R : 1 → X ⊗ X^∨` of the evaluation,
with the adjunction `ev ⊣ ev^R`.  A fully dualizable object has such data.

See more: schommer-pries-dualizability-low-dimensional p.31
Convention: the dual, its evaluation and coevaluation with their two cusp isomorphisms, and the right adjoint of the evaluation with its adjunction are chosen data; the ambient bicategory is not asked to be fully dualizable. -/
structure AdjointDualPair where
  /-- The dual pair, whose left object is `X` and whose right object is the dual `X^∨`. -/
  pair : C.monoidal.DualPair
  /-- The right adjoint `ev^R : 1 → X ⊗ X^∨` of the evaluation. -/
  evR : C.monoidal.tensorUnit.unit ⟶ C.monoidal.tensorObj pair.left pair.right
  /-- The adjunction `ev ⊣ ev^R`. -/
  adj : pair.ev ⊣ evR

namespace AdjointDualPair

variable {C}

/-- The *Serre automorphism* `S_X : X → X` of the left object `X` of a dual pair whose
evaluation `ev : X ⊗ X^∨ → 1` has the right adjoint `ev^R : 1 → X ⊗ X^∨`: the composite

`X → X ⊗ 1 → X ⊗ (X ⊗ X^∨) → (X ⊗ X) ⊗ X^∨ → (X ⊗ X) ⊗ X^∨ → X ⊗ (X ⊗ X^∨) → X ⊗ 1 → X`

of the inverse of the right unitor, `X ⊗ ev^R`, the inverse of the associator, `τ ⊗ X^∨` for
the braiding `τ : X ⊗ X → X ⊗ X`, the associator, `X ⊗ ev`, and the right unitor.  A pair
`X ⊗ X^∨` is created by `ev^R`, the two copies of `X` are interchanged, and the given `X` is
evaluated against the new `X^∨`.

See more: schommer-pries-dualizability-low-dimensional p.31
Convention: the source's composite `(1 ⊗ ev) ∘ (τ ⊗ 1) ∘ (1 ⊗ ev^R)` between the unit isomorphisms is taken with the two associators that it leaves out; the 1-cell is formed in the chosen dual pair with the chosen right adjoint `ev^R`. -/
def serre (D : C.AdjointDualPair) : D.pair.left ⟶ D.pair.left :=
  C.monoidal.tensorUnit.rInvApp D.pair.left ≫
    C.monoidal.tensorHom (𝟙 D.pair.left) D.evR ≫
    C.monoidal.assocInvApp D.pair.left D.pair.left D.pair.right ≫
    C.monoidal.tensorHom (C.symmetric.braiding.bApp D.pair.left D.pair.left) (𝟙 D.pair.right) ≫
    C.monoidal.assocApp D.pair.left D.pair.left D.pair.right ≫
    C.monoidal.tensorHom (𝟙 D.pair.left) D.pair.ev ≫
    C.monoidal.tensorUnit.rApp D.pair.left

end AdjointDualPair

end CategoryTheory.Bicategory.SymMonBicat
