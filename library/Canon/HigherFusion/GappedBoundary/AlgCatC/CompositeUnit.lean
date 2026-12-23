/-
The unit laws of composition in the Morita 3-category of finitely cocomplete categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite
import Canon.Lemmas.TensorCat.BimoduleBalancedUnit
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.BimoduleBalancedAction

/-!
# The unit laws of composition in `Alg₁(Cat_k)`

* `HigherFusion.BimodCatC.Composite.leftUnit`, `HigherFusion.BimodCatC.Composite.rightUnit`:
  a 1-morphism is its composite with an identity, through the actions.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace BimodCatC.Composite

variable {A B : TensorCatC k}

/-- `M : A → B` is the composite of `M` and the identity of `B`, through the left action of
`B` on `M`. -/
def leftUnit (M : BimodCatC k A B) : Composite M (regular B) M where
  functor := BalancedFunctor.ofLeftAction k B.carrier M.carrier M.leftAction_bilinear
  isRelativeDeligneKellyProduct :=
    ⟨M.hasFiniteColimits, fun _ _ _ _ _ =>
      BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence M.leftAction_bilinear⟩
  leftLinear :=
    BalancedFunctor.ofLeftAction.leftLinear k B.carrier M.carrier M.leftAction_bilinear
  rightLinear :=
    BalancedFunctor.ofLeftAction.rightLinear k B.carrier A.carrier M.carrier
      M.leftAction_bilinear
  isBimoduleBalanced :=
    BalancedFunctor.isBimoduleBalanced_ofLeftAction k B.carrier A.carrier M.carrier
      M.leftAction_bilinear

/-- `M : A → B` is the composite of the identity of `A` and `M`, through the right action of
`A` on `M`. -/
def rightUnit (M : BimodCatC k A B) : Composite (regular A) M M where
  functor := BalancedFunctor.ofRightAction k A.carrier M.carrier M.rightAction_bilinear
  isRelativeDeligneKellyProduct :=
    ⟨M.hasFiniteColimits, fun _ _ _ _ _ =>
      BalancedFunctor.ofRightAction_postcompFunctor_isEquivalence M.rightAction_bilinear⟩
  leftLinear :=
    BalancedFunctor.ofRightAction.leftLinear k B.carrier A.carrier M.carrier
      M.rightAction_bilinear
  rightLinear :=
    BalancedFunctor.ofRightAction.rightLinear k A.carrier M.carrier M.rightAction_bilinear
  isBimoduleBalanced :=
    BalancedFunctor.isBimoduleBalanced_ofRightAction k B.carrier A.carrier M.carrier
      M.rightAction_bilinear

end BimodCatC.Composite

end HigherFusion
