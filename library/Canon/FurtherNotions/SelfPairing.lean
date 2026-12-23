import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.InfinityCat.EnvelopingAlgebra.Trace
import Canon.InfinityCat.EnvelopingAlgebra.TraceFunctor

/-!
# The trace of a monoidal presentable infinity-category as a pairing over its enveloping algebra

The trace, or Hochschild homology category, of a monoidal presentable infinity-category `C` is the
pairing `C ⊗_{C ⊗ C^op} C` of `C` with itself as a bimodule.  Its universal functor leaves the bar
construction of `C` and `C` over `C ⊗ C^op`, where `C ⊗ C^op` acts by multiplication from the left
and from the right.

## Main definitions

* `FurtherNotions.IsSelfPairing q U S x p r l P`: the functor `P` exhibits `x` as the pairing of `S`
  with itself over its enveloping algebra `p`.
-/

universe w u

open CategoryTheory SSet Simplicial Limits InfinityCat FurtherTheory

namespace FurtherNotions

/-- The functor `P` is the universal functor out of the bar construction `M ×_A N` of the pairing
`x` of the algebra `S` with itself, where `N` is `S` as a bimodule, read through `U`. -/
def IsSelfPairing.Through {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
    (S : assNerve.{u + 1} ⟶ V) (x : V _⦋0⦌) {A M N T : SSet.{u}} (p : A ⟶ NDelta.{u} 1)
    (r : M ⟶ A) (l : N ⟶ A) (P : pullback r l ⟶ T) : Prop :=
  IsSelfBimodule q U S p l ∧ ∃ c, IsHochschildTrace q S c ∧ c.app _ barConeApex = x ∧
    IsConeFunctor (c ≫ U) p r l P

/-- Let `V` be the symmetric monoidal infinity-category `Pr^L` of presentable infinity-categories,
or that of those which are linear over a commutative algebra `B` in `Pr^L`, with the tensor product
over `B`.  It is given as `q`, with its functor `U` to `Pr^L`.  An associative algebra `S` in `V` is
a monoidal presentable infinity-category `C`.  The functor `P` *exhibits `x` as the trace* of `C`,
or Hochschild homology category, `C ⊗_{C ⊗ C^op} C`: it is the universal functor out of the bar
construction `M ×_A N`, in which `A` is the monoidal infinity-category `C ⊗ C^op` and `N` is `C`, on
which the two factors act by multiplication from the left and from the right.  The value `x` is the
relative tensor product of the right and the left module `C` over `C ⊗ C^op`
(`FurtherNotions.exists_isRelativeTensorProduct_of_isSelfPairing`).  The unit of `Pr^L` is its own trace
(`FurtherNotions.LinearPresentable.exists_isSelfPairing_unit`), and so is `B` among the `B`-linear ones
(`FurtherNotions.LinearPresentable.exists_isSelfPairing_base`).

The identification of `M ×_A N` with the bar construction of `C` may be any equivalence over
`N(Δᵒᵖ)`, as in `InfinityCat.IsConeFunctor`.  The trace of sheaves on a perfect stack does not
depend on this: `DerivedGeometry.Prestack.exists_trace_identification`.

See more: standard; ben-zvi-francis-nadler-integral-transforms p.37 ; ben-zvi-francis-nadler-integral-transforms p.5 ; ben-zvi-francis-nadler-integral-transforms p.36 ; lurie-ha p.734
Convention: in Pr^L itself, as in the source, or among those linear over B, as the source works relative to a ring k, and in no other V; given up to equivalence, with its universal functor from the bar construction M ×_A N, as in Lurie's Lemma 4.8.4.3. -/
structure IsSelfPairing {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
    (S : assNerve.{u + 1} ⟶ V) (x : V _⦋0⦌) {A M N T : SSet.{u}} (p : A ⟶ NDelta.{u} 1)
    (r : M ⟶ A) (l : N ⟶ A) (P : pullback r l ⟶ T) : Prop where
  /-- The functor `P` is a colimit cone `S ⊗_{S ⊗ S^op} S` with the value `x`. -/
  through : IsSelfPairing.Through q U S x p r l P
  /-- The infinity-category `V` is `Pr^L`, or it consists of those that are linear over some `B`. -/
  isLinearPresentable : IsLinearPresentable q U

end FurtherNotions
