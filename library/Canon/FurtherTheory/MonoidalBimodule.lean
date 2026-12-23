/-
Monoidal bimodules over two braided monoidal categories, with a given right module.
-/
import Canon.FurtherTheory.MonoidalRightModule
import Canon.TensorCat.Centralizer

/-!
# Monoidal bimodules on a monoidal right module

For linear braided monoidal categories `A` and `B`, a monoidal `A`–`B`-bimodule is a linear
monoidal category `P` with a linear right exact braided monoidal functor to its Drinfeld centre
from the Deligne product of `A`, with the reversed braiding, and `B`. Such a functor is a pair of
functors of this kind on the two factors whose values centralise each other: a monoidal right
module over `B` and a monoidal left module over `A`.

* `FurtherTheory.MonoidalBimodule A S`: the monoidal `A`–`B`-bimodules on `P` whose monoidal right
  `B`-module is `S`. Given by one functor on pairs, and together with `P`, monoidal bimodules are
  the `TensorCat.CentralBimodule`s.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

universe w v u v₁ u₁ v₂ u₂

set_option linter.checkUnivs false in
/-- Let `S` make the linear monoidal category `P` a monoidal right module over `B`. The structure
of a monoidal `A`–`B`-bimodule on `P` with this right module: a linear right exact braided monoidal
functor to the Drinfeld centre of `P` from `A` with the reversed braiding, each of whose values
centralises every value of `S`.

Between finite categories this is the source's single functor on the Deligne product of `A`, with
the reversed braiding, and `B`: each linear right exact braided monoidal functor on it is given by
such a pair, unique up to isomorphism (`FurtherTheory.MonoidalBimodule.exists_of_deligneFunctor`),
and each pair gives one, unique up to isomorphism
(`FurtherTheory.MonoidalBimodule.exists_deligneFunctor`).

See more: kong-zheng-center-functor-fully p.18
Convention: the functor on the Deligne product of `A` and `B` is recorded by its restrictions to the two factors, the second being `S`; its braidedness is theirs and the trivial double braiding of their values. Finiteness of the source's categories is dropped. -/
structure MonoidalBimodule {k : Type w} [Field k] (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] {braiding : BraidedCategory A}
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    {_ : BraidedCategory B} {P : LinearMonoidalCat.{w, v, u} k} (S : MonoidalRightModule k B P)
    extends @MonoidalRightModule k _ A _ _ _ _ (reverseBraiding A) P where
  /-- The values of the two functors centralise each other. -/
  centralize : ∀ (a : A) (b : B), Centralize (S.functor.obj b) (functor.obj a)

end FurtherTheory

end
