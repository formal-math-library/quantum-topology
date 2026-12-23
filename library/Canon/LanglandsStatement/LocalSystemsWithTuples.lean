import Canon.DerivedGeometry.PrestackProduct
import Canon.DerivedGeometry.Ran
import Canon.LanglandsStatement.LocalSystem
import Canon.LanglandsStatement.RanPrestack

/-!
# Local systems with a finite set or a tuple of points

For a prestack `W` a point of `Maps(X_dR, W) × Ran(X)` over an animated algebra is a map from `X_dR`
to `W` together with a finite set of points of `X`, both over that algebra.  With a set `ι` it is
such a map with a tuple of points of `X` indexed by `ι`.  These products are building blocks of
spectral localisation: on them local systems are evaluated at the points of a tuple, and those for
non-empty finite `ι` have the colimit `Maps(X_dR, W) × Ran(X)`.

## Main definitions

* `LanglandsStatement.localSystemsWithTuples X W`: the prestack `Maps(X_dR, W) × Ran(X)`, and with a
  set `ι` as last argument `Maps(X_dR, W) × (X^ι)_dR`;
* `LanglandsStatement.forgetTuple X W`: its projection to `Maps(X_dR, W)`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The product `Maps(X_dR, W) × Ran(X)` of prestacks.  If a set `ι` is given, it is the product
`Maps(X_dR, W) × (X^ι)_dR` instead, the local systems with a tuple of points: for non-empty finite
`ι` this is the restriction of the product with `Ran(X)` along `(X^ι)_dR ⟶ Ran(X)`, and that product
is the colimit of these blocks along the maps `tupleChange` of surjections.  Other sets `ι` lie
outside the source.  `W` is any prestack, in the source `pt/G`, so that the first factor is
`LocSys`, and `X` is any scheme over any commutative ring `k`, in the source a smooth complete curve
over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: the second factor is Ran(X). A set ι, an addition outside the source's notion, gives (X^ι)_dR, for non-empty finite ι a term of Ran(X) = colim (X^I)_dR. Any prestack W (source: pt/G), any scheme X over any ring (source: a curve over a field); strict fibre product over animated algebras, maps first. -/
def localSystemsWithTuples (ι : Option (Type u) := none) : Prestack k :=
  Prestack.prod (localSystems X W) <|
    match ι with
    | none => Prestack.ranSpace X
    | some ι => tuplesDeRham X ι

/-- The projection `id × p` of `Maps(X_dR, W) × Ran(X)` to `Maps(X_dR, W)`.  If a set `ι` is given,
it is the projection of `Maps(X_dR, W) × (X^ι)_dR`, which forgets the tuple of points: for non-empty
finite `ι` this is `id × p` restricted along `(X^ι)_dR ⟶ Ran(X)`.  Other sets `ι` lie outside the
source.  `W` is any prestack, in the source `pt/G`, and `X` is any scheme over any commutative ring
`k`, in the source a smooth complete curve over an algebraically closed field of characteristic
zero.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: this is the source's id × p. A set ι, an addition outside the source's notion, gives the projection of Maps(X_dR, W) × (X^ι)_dR, for non-empty finite ι a restriction of id × p. Any prestack W (source: pt/G), any scheme X over any ring (source: a curve over a field). -/
def forgetTuple (ι : Option (Type u) := none) :
    localSystemsWithTuples X W ι ⟶ localSystems X W :=
  Prestack.prod.fst _ _

end LanglandsStatement

end
