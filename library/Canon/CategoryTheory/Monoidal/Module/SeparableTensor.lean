import Canon.CategoryTheory.Linear.Semisimple
import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Mathlib.FieldTheory.Perfect

/-!
# Separable tensor categories

A finite semisimple tensor category `T` over a perfect field is a module category over its
enveloping category `P = T ⊠ Tᵐᵒᵖ`, by tensoring on the two sides. It is separable when the
canonical algebra of this module category, the internal endomorphisms in `P` of the unit object
of `T`, is a separable algebra.

## Main definitions

* `CategoryTheory.IsSeparableTensorCategory k T`: `T` is a separable tensor category over `k`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A linear monoidal category `T` over a field `k` is a **separable tensor category** when `k`
is perfect, `T` is a finite semisimple tensor category, and the canonical algebra of `T` in the
Deligne tensor product `P = T ⊠ Tᵐᵒᵖ` of `T` with its monoidal opposite, for the action
`(X ⊠ Y) ⊙ₗ V ≅ (X ⊗ V) ⊗ Y` of `P` on `T`, is separable: its multiplication has a section
that is a morphism of bimodules.

See more: dsps-dualizable-tensor-categories p.57
See more: dsps-dualizable-tensor-categories p.16
See more: brochier-jordan-snyder-dualizability p.50
See more: dsps-dualizable-tensor-categories p.57
Convention: the Deligne tensor product and the canonical algebra are determined only up to equivalence and isomorphism, so the definition asks for one enveloping category with its action and canonical algebra; the product is taken in the universes of `T`; outside the setting of a finite semisimple tensor category over a perfect field no category is separable; the unit object need not be simple. -/
def IsSeparableTensorCategory (k : Type w) [Field k] (T : Type u) [Category.{v} T] [Abelian T]
    [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T] : Prop :=
  PerfectField k ∧ IsFiniteTensorCategory k T ∧ IsSemisimpleCategory T ∧
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
      (E : EnvelopingCategory k T P) (_ : MonoidalLeftAction P T) (A : Mon P),
      E.IsCanonicalAlgebra A ∧ MonObj.IsSeparable A.X

end CategoryTheory
