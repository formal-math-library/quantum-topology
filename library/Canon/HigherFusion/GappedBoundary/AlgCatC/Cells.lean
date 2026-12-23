/-
Tensor categories in the sense of Freed and Teleman and their bimodule categories: the objects
and 1-morphisms of the Morita 3-category of finitely cocomplete linear categories.
-/
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Objects and 1-morphisms of `Alg₁(Cat_k)`

`Cat_k` is the 2-category of essentially small `k`-linear categories with finite colimits,
right exact linear functors and natural transformations, with the Deligne–Kelly product. An
algebra object in it is a tensor category in the sense of Freed and Teleman: rigidity,
semisimplicity and simplicity of the unit are not part of the notion.

* `HigherFusion.TensorCatC k`: a tensor category, an object of `Alg₁(Cat_k)`.
* `HigherFusion.BimodCatC k A B`: a bimodule category, a 1-morphism `A → B`; as in Freed and
  Teleman, `B` acts on the left and `A` on the right.
* `HigherFusion.BimodCatC.regular A`: the identity 1-morphism of `A`.
* `HigherFusion.TensorCatC.vect k`: finite-dimensional vector spaces, the unit object.
* `HigherFusion.BimodCatC.IsLeftRegular M`: the 1-morphism `M : vect k → A` is `A` as a left
  module category over itself.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

/-- A tensor category over a field `k`, an object of the Morita 3-category `Alg₁(Cat_k)`: an
essentially small `k`-linear category with all finite colimits and a monoidal structure whose
tensor product is linear and right exact in each variable. Duals of objects, abelianness and
conditions on the unit object are not required.

Convention: any field k (source: ℂ); the tensor product is given as a right exact bilinear functor of two variables, which by the universal property is a right exact linear functor out of the Deligne–Kelly product.

See more: freed-teleman-gapped-boundary-3d p.4
See more: freed-teleman-gapped-boundary-3d p.5 -/
structure TensorCatC (k : Type w) [Field k] where
  /-- The type of objects. -/
  carrier : Type (w + 1)
  [category : Category.{w} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [hasFiniteColimits : HasFiniteColimits carrier]
  [essentiallySmall : EssentiallySmall.{w} carrier]
  /-- The tensor product is right exact and linear in each variable. -/
  tensor_bilinear : TensorCat.IsRightExactBilinear k (curriedTensor carrier)

namespace TensorCatC

variable {k : Type w} [Field k]

instance instCategory (A : TensorCatC k) : Category.{w} A.carrier := A.category

instance instPreadditive (A : TensorCatC k) : Preadditive A.carrier := A.preadditive

instance instLinear (A : TensorCatC k) : Linear k A.carrier := A.linear

instance instMonoidalCategory (A : TensorCatC k) : MonoidalCategory A.carrier := A.monoidal

instance instHasFiniteColimits (A : TensorCatC k) : HasFiniteColimits A.carrier :=
  A.hasFiniteColimits

instance instEssentiallySmall (A : TensorCatC k) : EssentiallySmall.{w} A.carrier :=
  A.essentiallySmall

/-- The tensor product of a tensor category is additive in each variable. -/
instance instMonoidalPreadditive (A : TensorCatC k) : MonoidalPreadditive A.carrier :=
  TensorCat.monoidalPreadditive_of_isRightExactBilinear k A.carrier A.tensor_bilinear

/-- The tensor product of a tensor category is `k`-linear in each variable. -/
instance instMonoidalLinear (A : TensorCatC k) : MonoidalLinear k A.carrier :=
  TensorCat.monoidalLinear_of_isRightExactBilinear k A.carrier A.tensor_bilinear

/-- The category of finite-dimensional vector spaces over `k` with the tensor product over `k`,
the unit object of `Alg₁(Cat_k)`.

See more: freed-teleman-gapped-boundary-3d p.5 -/
noncomputable def vect (k : Type w) [Field k] : TensorCatC k where
  carrier := FGModuleCat.{w} k
  tensor_bilinear := TensorCat.isRightExactBilinear_curriedTensor_of_rigid k _
    TensorCat.fgModuleCat_nonempty_rigidCategory

end TensorCatC

/-- A bimodule category between tensor categories, a 1-morphism `A → B` of `Alg₁(Cat_k)`: an
essentially small `k`-linear category with finite colimits, a left action of `B` and a right
action of `A`, each linear and right exact in each variable, with a middle associator between
the two actions.

Convention: a 1-morphism from A to B is a (B, A)-bimodule category, as in Freed–Teleman; Douglas–Schommer-Pries–Snyder use the opposite order.

See more: freed-teleman-gapped-boundary-3d p.4 -/
structure BimodCatC (k : Type w) [Field k] (A B : TensorCatC k) where
  /-- The type of objects. -/
  carrier : Type (w + 1)
  [category : Category.{w} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [hasFiniteColimits : HasFiniteColimits carrier]
  [essentiallySmall : EssentiallySmall.{w} carrier]
  [leftAction : MonoidalLeftAction B.carrier carrier]
  [rightAction : MonoidalRightAction A.carrier carrier]
  [bimodule : TensorCat.BimoduleCategory B.carrier A.carrier carrier]
  /-- The left action is right exact and linear in each variable. -/
  leftAction_bilinear :
    TensorCat.IsRightExactBilinear k (MonoidalLeftAction.curriedAction B.carrier carrier)
  /-- The right action is right exact and linear in each variable. -/
  rightAction_bilinear :
    TensorCat.IsRightExactBilinear k (MonoidalRightAction.curriedAction A.carrier carrier)

namespace BimodCatC

variable {k : Type w} [Field k] {A B : TensorCatC k}

instance instCategory (M : BimodCatC k A B) : Category.{w} M.carrier := M.category

instance instPreadditive (M : BimodCatC k A B) : Preadditive M.carrier := M.preadditive

instance instLinear (M : BimodCatC k A B) : Linear k M.carrier := M.linear

instance instHasFiniteColimits (M : BimodCatC k A B) : HasFiniteColimits M.carrier :=
  M.hasFiniteColimits

instance instEssentiallySmall (M : BimodCatC k A B) : EssentiallySmall.{w} M.carrier :=
  M.essentiallySmall

instance instMonoidalLeftAction (M : BimodCatC k A B) :
    MonoidalLeftAction B.carrier M.carrier :=
  M.leftAction

instance instMonoidalRightAction (M : BimodCatC k A B) :
    MonoidalRightAction A.carrier M.carrier :=
  M.rightAction

instance instBimoduleCategory (M : BimodCatC k A B) :
    TensorCat.BimoduleCategory B.carrier A.carrier M.carrier :=
  M.bimodule

/-- The identity 1-morphism of a tensor category `A`: the category `A`, acted on from both
sides by the tensor product, with the associator as middle associator.

See more: freed-teleman-gapped-boundary-3d p.4 -/
def regular (A : TensorCatC k) : BimodCatC k A A where
  carrier := A.carrier
  leftAction_bilinear := A.tensor_bilinear
  rightAction_bilinear := ⟨A.tensor_bilinear.2, A.tensor_bilinear.1⟩

/-- A 1-morphism `M` from the unit object to a tensor category `A` is the regular left
`A`-module: its underlying left `A`-module category is equivalent to `A` acting on itself by
the tensor product, by a right exact linear module functor.

Convention: a relation, no action of vector spaces on `A` is chosen; the action of `vect k`, through the linear structure, is not part of the comparison.

See more: freed-teleman-gapped-boundary-3d p.9 -/
def IsLeftRegular (M : BimodCatC k (TensorCatC.vect k) A) : Prop :=
  ∃ (e : M.carrier ≌ A.carrier) (_ : e.functor.LeftLinear A.carrier),
    TensorCat.IsRightExactLinear k e.functor

end BimodCatC

end HigherFusion
