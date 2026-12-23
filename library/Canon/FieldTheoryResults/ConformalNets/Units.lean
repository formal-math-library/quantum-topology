/-
The trivial finite net and the identity defect as a functor.
-/
import Canon.FieldTheoryResults.ConformalNets.Basic
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialFinite
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect

/-!
# Units of the category of nets

The trivial net is a finite conformal net, the unit for the tensor product. The identity defect of
a conformal net is a defect, and it depends functorially on the net: it is the horizontal identity
of the 3-category.

## Main definitions

* `FieldTheoryResults.ConformalNets.FiniteNet.trivial`: the trivial finite net.
* `FieldTheoryResults.ConformalNets.Defect.identity`: the identity defect of a finite conformal net.
* `FieldTheoryResults.ConformalNets.identityFunctor`: the horizontal identity, from nets to defects.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The trivial net as a finite conformal net. -/
def FiniteNet.trivial : FiniteNet :=
  ⟨Net.trivial, Net.isConformal_trivial, isFinite_netTrivial⟩

/-- The identity defect of a finite conformal net, as a defect between finite nets. -/
def Defect.identity (A : FiniteNet) : Defect A A where
  net := BicolouredNet.identity A.net
  isDefect := A.isConformal.isDefect_identity
  separable I := A.isConformal.separable I.oriented

/-- The horizontal identity, a functor from nets to defects: a net goes to its identity defect and
an isomorphism of nets to its value on intervals with the colours forgotten.

See more: bdh-conformal-nets-iv p.11 -/
def identityFunctor : FiniteNet ⥤ DefectObj where
  obj A := ⟨A, A, Defect.identity A⟩
  map α :=
    { src := α
      tgt := α
      iso :=
        { hom := fun I => α.hom I.oriented
          bijective := fun I => α.bijective I.oriented
          natural := fun f x => α.natural f.oriented x
          natural_white := fun _ x => α.natural _ x
          natural_black := fun _ x => α.natural _ x } }

end FieldTheoryResults.ConformalNets
