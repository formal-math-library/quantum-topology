import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints

/-!
# The sheaves on the spaces of bundles on formal neighbourhoods, over the operations

The quasi-coherent sheaves on the spaces on which representations live, one category for each
colour of the factorisation operad, form a family with pullback and tensor product along the
operations.  A local system of a group acting on the bundles twists it.  In this file `X` is any
scheme over any field of characteristic zero, where the sources have a smooth complete curve.

## Main definitions

* `LanglandsStatement.representationFamily X W`: the family, with `proj` and `twist`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Limits

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- **The categories of representations over tuples**, as a family over the operators: over a
colour of Hecke kind the quasi-coherent sheaves on the tuples of points with a map to `W` from
the de Rham stack of their formal neighbourhood, over one of base kind the crystals on tuples,
and along an operation pullback and tensor product: the tensor product is that of the two
restrictions from the union of two tuples to either of them.  The sheaves on the prestack of such
maps over the Ran space are the limit of the objects over the powers of `X`, which is any scheme
over any field of characteristic zero; the sources have a smooth complete curve.

See more: glc-ii-kac-moody-fle p.288 ; gaitsgory-outline-gl2 p.32 ; glc-i-construction-functor p.10
Convention: T is the space of maps to W from de Rham discs, for W = pt/G local systems on discs and so Rep(G); S runs over the powers X^I and disjointness loci, diagonals restrict, joins give the lax products; base colours carry crystals on tuples; QCoh over Ran and push-forward along union are not formed. -/
abbrev representationFamily (W : Prestack k) : SSet.{u + 1} :=
  sheafFamily (representationPoints.toOperation X W) (representationPoints.toAlgebras X W)

/-- The projection to the operators: a sheaf goes to the tuple of colours over which it lives.  It
is a coCartesian fibration, and so carries the restrictions and tensor products of the family.

See more: glc-ii-kac-moody-fle p.288 ; gaitsgory-outline-gl2 p.32 ; glc-i-construction-functor p.10
Convention: the lax factorisation structure is read through the plain projection to the operators, a coCartesian fibration: transport along joins tensors the restrictions; colours are powers X^I and disjointness loci, of Hecke or base kind; it is not one monoidal category over Ran(X). -/
abbrev representationFamily.proj (W : Prestack k) :
    representationFamily X W ⟶ nerve FactorisationOperad.{u + 1} :=
  sheafFamily.proj _ _

/-- **The twist of representations by a local system**, for an action `m` of `V` on `W`: pullback
along the map that moves the bundle at each point of a neighbourhood by the value of `τ` there.  For
an action the twists compose as the values of the local systems do.

See more: glc-i-construction-functor p.10
Convention: the source's case is a local system of the centre of G acting on pt/G; here m may be any map over the algebras, and no law of an action is asked of it. -/
def representationFamily.twist {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    representationFamily X W ⟶ representationFamily X W :=
  sheafFamily.pullback (representationTwist X m τ).left
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ))))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ))))

/-- The twist lies over the operators. -/
lemma representationFamily.twist_proj {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    representationFamily.twist X m τ ≫ representationFamily.proj X W =
      representationFamily.proj X W :=
  sheafFamily.pullback_proj _ _ _

end LanglandsStatement

end
