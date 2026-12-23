import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.Framed
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.Extension

/-!
# Stabilisation of framed bordisms and restriction of framed field theories

A framed bordism of dimension `n` gives a framed bordism of dimension `n + 1`, its product
with an open interval, and so the framed bordisms of dimension `n`, with no non-identity
morphisms above dimension `n`, map to the framed bordisms of dimension `n + 1`. A field
theory of dimension `n + 1` restricts along this map to a field theory of dimension `n`; a
field theory of dimension `n` extends to dimension `n + 1` when it is such a restriction.

## Main definitions

* `HigherBord.PBordFrGamma.IsStabilisation ι`: the map `ι` of `Γ`-objects, from the framed
  `n`-dimensional bordisms extended by a constant last direction to the framed
  `(n + 1)`-dimensional bordisms, is the stabilisation.
* `HigherBord.PBordFrGamma.IsRestriction Z' Z`: the framed field theory `Z` of dimension `n` is
  the restriction of the framed field theory `Z'` of dimension `n + 1` along the stabilisation,
  up to equivalence.
-/

universe u

open CategoryTheory Opposite Bundle HigherCat
open scoped Simplicial

namespace HigherBord

/-- The product with an open interval of a point of the graph of a framed family of
`n`-dimensional bordisms: for a triple of a point of the family, a vertical tangent vector at
it and the image of the vector under the framing, and for a new coordinate `t` of the point
and a new coordinate `τ` of the vector, the triple of the point with last box coordinate `t`,
the vector with last box coordinate `τ` and the image with last coordinate `τ`. -/
noncomputable def PBordFrGamma.IsStabilisation.graphPoint {n l : ℕ}
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n l) (t τ : ℝ) :
    GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l :=
  (((z.1.1.1, Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t, z.1.1.2.2),
      (z.1.2.1, Fin.snoc (α := fun _ => ℝ) z.1.2.2 τ)),
    ⟨PUnit.unit, WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp z.2.2) τ)⟩)

/-- The simplex `q` of the framed `(n + 1)`-dimensional bordisms is the product with the open
unit interval of the simplex `p` of the framed `n`-dimensional bordisms, extended by a
constant last direction: a family of tuples of framed bordisms `M ⊆ ℝ^∞ × ℝ^n` and the family
of their products `M × (0, 1) ⊆ ℝ^∞ × ℝ^(n+1)` with the open unit interval in the new last
box coordinate. That is:

* in each of the first `n` directions the intervals of `q` are those of `p`;
* in the last direction all the intervals of `q` are the interval from `0` to `1`;
* each entry of the tuple `q` has as graph the set of the triples of a point `(x, t)`, a
  vector `(w, τ)` and the value `(e, τ)`, for `(x, w, e)` in the graph of the same entry of
  `p`, a number `t` strictly between `0` and `1` and a real number `τ`: its manifold is the
  product of that of `p` with the open interval, and its framing is the sum of the framing of
  `p` and the identity of the new tangent direction. -/
def PBordFrGamma.IsStabilisation.IsProduct {n m : ℕ} {L : Fin (n + 1) → SimplexCategory}
    {l : ℕ}
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op L))
      _⦋l⦌)
    (q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj (op L)) _⦋l⦌) : Prop :=
  (∀ i : Fin n, q.1.1 i.castSucc = p.1.1 i) ∧
    (∀ j s, (q.1.1 (Fin.last n)).a j s = 0 ∧ (q.1.1 (Fin.last n)).b j s = 1) ∧
    ∀ β, q.1.2 β =
      {z | ∃ z₀ ∈ p.1.2 β, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ τ : ℝ,
        z = PBordFrGamma.IsStabilisation.graphPoint z₀ t τ}

/-- The map `ι` of `Γ`-objects from the framed `n`-dimensional bordisms, extended by a
constant last direction, to the framed `(n + 1)`-dimensional bordisms is the stabilisation:
it sends a family of tuples of framed bordisms `M ⊆ ℝ^∞ × ℝ^n` to the family of their products
`M × (0, 1) ⊆ ℝ^∞ × ℝ^(n+1)` with the open unit interval in the new last box coordinate.
That is, for every simplex `p` of every level of every value of the source, with image `q`:

* in each of the first `n` directions the intervals of `q` are those of `p`;
* in the last direction all the intervals of `q` are the interval from `0` to `1`;
* each entry of the tuple `q` has as graph the set of the triples of a point `(x, t)`, a
  vector `(w, τ)` and the value `(e, τ)`, for `(x, w, e)` in the graph of the same entry of
  `p`, a number `t` strictly between `0` and `1` and a real number `τ`: its manifold is the
  product of that of `p` with the open interval, and its framing is the sum of the framing of
  `p` and the identity of the new tangent direction.

A simplex is given by its intervals and the graphs of its entries, so at most one map is the
stabilisation. A field theory of dimension `n + 1` restricts along it to one of dimension `n`;
this is the relation `HigherBord.PBordFrGamma.IsRestriction`.

Convention: the map of subsection 10.2 for framed theories, one dimension at a time: `M ↦ M × (0, 1)`, the framing stabilised by the identity of the new direction (Remark 10.6); the domain is extended constantly instead of truncating the codomain (adjoint).

See more: calaque-scheimbauer-infinity-n-cobordisms p.73
See more: dsps-dualizable-tensor-categories p.23 -/
def PBordFrGamma.IsStabilisation {n : ℕ}
    (ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)) : Prop :=
  ∀ (m : ℕ) (L : Fin (n + 1) → SimplexCategory) (l : ℕ)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op L))
      _⦋l⦌),
    PBordFrGamma.IsStabilisation.IsProduct p (((ι.app m).app (op L)).app (op ⦋l⦌) p)

/-- The framed field theory `Z'` of dimension `n + 1` extends the framed field theory `Z` of
dimension `n`: the restriction of `Z'` to the framed bordisms of dimension at most `n` is `Z` up
to equivalence.  A framed `n`-dimensional bordism is such a bordism by its product with the open
unit interval, the framing being extended by the identity of the new direction
(`HigherBord.PBordFrGamma.IsStabilisation`); there is exactly one map of `Γ`-objects doing
this, so the relation involves no choice.  The composite of `Z'` with it and `Z` are equivalent
objects of the symmetric monoidal functors from the extended framed `n`-dimensional bordisms
to `B`.

Both theories take values in the same `B`, a functor from Segal's category `Γ` to
`(n + 1)`-uple simplicial spaces.  By the adjunction of extension and truncation a map to `B`
from bordisms extended by a constant last direction is a map from the bordisms to the
truncation `τ_n B`, so `Z` is a field theory of dimension `n` with values in `τ_n B`.

See more: brochier-jordan-snyder-dualizability p.10
Convention: "extends" of Corollary 1.14 (3): the framed `(n+1)`-theory, restricted to framed `n`-bordisms, their framings stabilised by the identity of the new direction, is the framed `n`-theory up to equivalence; maps out of uncompleted bordisms, extended constantly, replace maps to truncations of `B`. -/
def PBordFrGamma.IsRestriction {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (Z' : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) B).Obj)
    (Z : (symmMonoidalFun ((PBordFrGamma n n ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) ⋙
        NUpleSimplicialSpace.extensionFunctor n) B).Obj) : Prop :=
  ∃ ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1),
    PBordFrGamma.IsStabilisation ι ∧
      IsEquivalentObj _
        (NUpleSimplicialSpace.objMap (symmMonoidalFun.precomp
          (A := (PBordFrGamma n n ⋙
            (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) ⋙
              NUpleSimplicialSpace.extensionFunctor n)
          (Functor.whiskerRight ι
            ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0})) B) Z') Z

end HigherBord
