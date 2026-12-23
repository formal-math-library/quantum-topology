import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.InfinityCat.CorrespondenceFamily
import Canon.LanglandsStatement.LocalSystemPoints

/-!
# The family of sheaves on spectral spaces

Representations spread over the powers of a curve act on quasi-coherent sheaves on local systems: a
representation is pulled back to local systems with the points at which it acts, and tensored with
the sheaf there.  The quasi-coherent sheaves on the spaces involved, one category for each colour of
the operad of Hecke actions, form a family with pullback and tensor product along the operations,
and this is the action.

## Main definitions

* `LanglandsStatement.spectralFamily X W`: the family, with `proj`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The sheaves on the spectral spaces**, as a family over the operators of Hecke actions: over
a Hecke colour the sheaves on tuples with a point of `W` on their formal neighbourhood, over the
module those on local systems with a tuple, over a scalar the modules, and along an operation
pullback and tensor product.  For `W = pt/G` the sheaves of the first kind are the representations
spread over a power of the curve, and the family is their local action on those of the second
(Proof of the geometric Langlands conjecture II, H.6.1).  `X` is any scheme over any field `k`; in
the source it is a smooth and complete curve over an algebraically closed field of characteristic
zero.

See more: gaitsgory-outline-gl2 p.33 ; glc-i-construction-functor p.10
Convention: an auxiliary family: sheaves on the spaces of (4.1), for each term (X^I)_dR of Ran(X), with pullback and tensor product. There is no push-forward, the edges determine it: from V, M to p^*N they are maps ev^*V ⊗ p^*M → p^*N, so (id × p)_!(ev^*V ⊗ p^*M) → N. W is any prestack, pt/G in the source. -/
def spectralFamily : SSet.{u + 1} :=
  correspondenceFamily
    (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W)
    (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)

/-- The family lies over the operators of Hecke actions, for any `X`, `k` and `W` as above.

See more: gaitsgory-outline-gl2 p.33
Convention: the structure map of the family, which keeps the colours and operations and forgets the sheaves. -/
def spectralFamily.proj : spectralFamily X W ⟶ nerve HeckeActionOperad.{u + 1} :=
  correspondenceFamily.proj _ _ _

end LanglandsStatement

end
