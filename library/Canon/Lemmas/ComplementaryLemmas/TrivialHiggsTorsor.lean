import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.Torsor
import Canon.Lemmas.ComplementaryLemmas.TrivialHiggsFibre

/-!
# The trivial Higgs torsor

On a nonempty scheme over a field, a representation `V` of an affine group gives the sum of `dim V`
copies of the structure sheaf with Higgs field zero. This is a Higgs torsor.

## Main results

* `ComplementaryLemmas.TrivialHiggsTorsor.trivialTorsor`: the trivial Higgs torsor.
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.TrivialHiggsTorsor

variable {X : Scheme.{u}} [Nonempty X] (H : X.HilbertPolynomialData) (A : Type u) [CommRing A]
  [HopfAlgebra H.baseField A]

attribute [local instance] modulesMonoidalCategory modulesSymmetricCategory

/-- The trivial Higgs torsor: `V` goes to the sum of `dim V` copies of the structure sheaf, with
Higgs field zero. -/
def trivialTorsor : HiggsTorsor H A where
  toFunctor := fibre H A (RingHom.id H.baseField)
  linear := ⟨fun f c => map_smul H A (RingHom.id H.baseField) c f⟩
  isHiggsBundle := isHiggsBundle H A (RingHom.id H.baseField)
  strict := isLocallyFree_cokernel H A (RingHom.id H.baseField)

end ComplementaryLemmas.TrivialHiggsTorsor
