/-
The Harish-Chandra pair of an affine group and its Lie algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# The Harish-Chandra pair of an affine group and its Lie algebra

Each affine group, given by its regular functions, forms a Harish-Chandra pair with its own Lie
algebra, on which it acts by the adjoint representation.
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K : Type*} [Field k] [Group K] (S : RegularFunctions k K)

/-- The pair of the Lie algebra of an affine group and the group. -/
def ownPair : LieAlgebra.HarishChandraPair k (PointDerivation k S.Ring) K where
  regular := S
  Ad := S.adjoint.toHomUnits
  map_lie κ := PointDerivation.adjoint_bracket (S.eval κ)
  lieAlgebra := ⊤
  lieEquiv := LieSubalgebra.topEquiv.symm
  lieEquiv_adjoint _ _ := rfl
  exists_hasDerivative ξ hξ := by
    obtain ⟨f, hf⟩ := not_forall.1 fun h ↦ hξ (PointDerivation.ext h)
    exact ⟨(PointDerivation.toForm k S.Ring).flip f, hf, S.hasDerivative_adjoint f⟩

end ComplementaryLemmas.RegularFunctions
