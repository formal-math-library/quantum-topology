/-
Multiplicative cohomology theories.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Multiplicative cohomology theories

A multiplicative cohomology theory is a generalized cohomology theory `A` on pairs of
topological spaces with products `Aⁿ(X, Y) × Aᵐ(X, Z) ⟶ Aⁿ⁺ᵐ(X, Y ∪ Z)` for subsets `Y` and `Z`
of a space `X` that are both open or one of which is empty.  The products are biadditive,
natural, associative and graded commutative, they have a unit `1` in `A⁰(X)`, and they are
compatible with the connecting homomorphisms `δ : Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y)`:
`δ(u · i*(v)) = δ(u) · v`.

The pair of a space `X` and a subset `Y` is Mathlib's `TopPair.ofSubset Y`, and the group
`Aⁿ(X)` is the group of the pair of the empty subset.

## Main definitions

* `TopPair.subsetMap f h`: the map of pairs `(X', Y') ⟶ (X, Y)` given by a map `f : X' ⟶ X`
  that sends `Y'` into `Y`.
* `TopPair.AdmitsProduct Y Z`: the subsets `Y` and `Z` are both open, or one of them is empty.
* `TopPair.MultiplicativeCohomologyTheory`: a multiplicative cohomology theory.
-/

universe u

open CategoryTheory Opposite Topology

namespace TopPair

/-- The map of pairs `(X', Y') ⟶ (X, Y)` given by a map of spaces `f : X' ⟶ X` that sends the
subset `Y'` of `X'` into the subset `Y` of `X`: it is `f` on the spaces and the restriction of
`f` on the subspaces. -/
def subsetMap {X' X : TopCat.{u}} (f : X' ⟶ X) {Y' : Set X'} {Y : Set X}
    (h : Set.MapsTo f Y' Y) : ofSubset Y' ⟶ ofSubset Y :=
  TopPair.ofHom f (TopCat.ofHom ⟨h.restrict f Y' Y, f.hom.continuous.restrict h⟩)

/-- The subsets `Y` and `Z` of a space are both open, or one of them is empty: the pairs of
subsets for which a multiplicative cohomology theory has a product. -/
def AdmitsProduct {X : TopCat.{u}} (Y Z : Set X) : Prop :=
  IsOpen Y ∧ IsOpen Z ∨ Y = ∅ ∨ Z = ∅

/-- A **multiplicative cohomology theory**: a generalized cohomology theory `A` with products
`Aⁿ(X, Y) × Aᵐ(X, Z) ⟶ Aⁿ⁺ᵐ(X, Y ∪ Z)`, `(u, v) ↦ uv`, for every space `X`, all subsets `Y` and
`Z` of `X` that are both open or one of which is empty, and all integers `n` and `m`.  The
products are biadditive, and

* they are natural: `f*(uv) = f*(u) f*(v)` for a map `f : X' ⟶ X` with `f(Y') ⊆ Y` and
  `f(Z') ⊆ Z`, where `Y'` and `Z'` are again both open or one of them is empty;
* they are associative, whenever both sides are defined;
* every space `X` has an element `1` of `A⁰(X)` with `1u = u1 = u`, and `f*(1) = 1` for every
  map `f`;
* they are graded commutative: `uv = (-1)ⁿᵐ vu` for `u` in `Aⁿ(X, Y)` and `v` in `Aᵐ(X, Z)`;
* they are compatible with the connecting homomorphisms: for a subset `Y` of `X` with inclusion
  `i` and the connecting homomorphism `δ : Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y)` of the triple `∅ ⊆ Y ⊆ X`,
  `δ(u · i*(v)) = δ(u) · v` for `u` in `Aⁿ(Y)` and `v` in `Aᵐ(X)`.

Here `Aⁿ(X)` is `Aⁿ(X, ∅)`.  With `Y` and `Z` empty the products make the groups `Aⁿ(X)` a
graded commutative ring `A*(X)`, and every map `f` induces a homomorphism of graded rings.

See more: lurie-elliptic-survey p.2
See more: lurie-elliptic-survey p.2
Convention: a pair `(X, Y)` is `TopPair.ofSubset Y`, so `Aⁿ(X)` is `Aⁿ` of `TopPair.ofSubset ∅`; the product is indexed by a set `W` and a degree `k` with proofs of `Y ∪ Z = W` and `n + m = k`, so that the laws compare elements of one group. -/
structure MultiplicativeCohomologyTheory extends GeneralizedCohomologyTheory.{u} where
  /-- The product `Aⁿ(X, Y) × Aᵐ(X, Z) ⟶ Aᵏ(X, W)`, where `W = Y ∪ Z` and `k = n + m`. -/
  mul {X : TopCat.{u}} {Y Z W : Set X} {n m k : ℤ} (h : AdmitsProduct Y Z) (hW : Y ∪ Z = W)
    (hk : n + m = k) :
    (A n).obj (op (ofSubset Y)) →+ (A m).obj (op (ofSubset Z)) →+ (A k).obj (op (ofSubset W))
  /-- Naturality: `f*(uv) = f*(u) f*(v)`. -/
  map_mul {X' X : TopCat.{u}} (f : X' ⟶ X) {Y' Z' W' : Set X'} {Y Z W : Set X} {n m k : ℤ}
    (h' : AdmitsProduct Y' Z') (h : AdmitsProduct Y Z) (hW' : Y' ∪ Z' = W') (hW : Y ∪ Z = W)
    (hk : n + m = k) (hY : Set.MapsTo f Y' Y) (hZ : Set.MapsTo f Z' Z)
    (hfW : Set.MapsTo f W' W) (u : (A n).obj (op (ofSubset Y)))
    (v : (A m).obj (op (ofSubset Z))) :
    ((A k).map (subsetMap f hfW).op).hom (mul h hW hk u v) =
      mul h' hW' hk (((A n).map (subsetMap f hY).op).hom u)
        (((A m).map (subsetMap f hZ).op).hom v)
  /-- Associativity: `(uv)w = u(vw)`, whenever both sides are defined. -/
  mul_assoc {X : TopCat.{u}} {Y Z V YZ ZV W : Set X} {n m l nm ml k : ℤ}
    (h₁ : AdmitsProduct Y Z) (h₂ : AdmitsProduct YZ V) (h₃ : AdmitsProduct Z V)
    (h₄ : AdmitsProduct Y ZV) (hYZ : Y ∪ Z = YZ) (hW : YZ ∪ V = W) (hZV : Z ∪ V = ZV)
    (hW' : Y ∪ ZV = W) (e₁ : n + m = nm) (e₂ : nm + l = k) (e₃ : m + l = ml) (e₄ : n + ml = k)
    (u : (A n).obj (op (ofSubset Y))) (v : (A m).obj (op (ofSubset Z)))
    (w : (A l).obj (op (ofSubset V))) :
    mul h₂ hW e₂ (mul h₁ hYZ e₁ u v) w = mul h₄ hW' e₄ u (mul h₃ hZV e₃ v w)
  /-- The unit `1` of `A⁰(X)`. -/
  one (X : TopCat.{u}) : (A 0).obj (op (ofSubset (∅ : Set X)))
  /-- `1u = u`. -/
  one_mul {X : TopCat.{u}} {Y : Set X} {n : ℤ} (h : AdmitsProduct ∅ Y) (hW : ∅ ∪ Y = Y)
    (hk : 0 + n = n) (u : (A n).obj (op (ofSubset Y))) : mul h hW hk (one X) u = u
  /-- `u1 = u`. -/
  mul_one {X : TopCat.{u}} {Y : Set X} {n : ℤ} (h : AdmitsProduct Y ∅) (hW : Y ∪ ∅ = Y)
    (hk : n + 0 = n) (u : (A n).obj (op (ofSubset Y))) : mul h hW hk u (one X) = u
  /-- `f*(1) = 1`. -/
  map_one {X' X : TopCat.{u}} (f : X' ⟶ X) (h : Set.MapsTo f (∅ : Set X') (∅ : Set X)) :
    ((A 0).map (subsetMap f h).op).hom (one X) = one X'
  /-- Graded commutativity: `uv = (-1)ⁿᵐ vu`. -/
  mul_comm {X : TopCat.{u}} {Y Z W : Set X} {n m k : ℤ} (h : AdmitsProduct Y Z)
    (h' : AdmitsProduct Z Y) (hW : Y ∪ Z = W) (hW' : Z ∪ Y = W) (hk : n + m = k)
    (hk' : m + n = k) (u : (A n).obj (op (ofSubset Y))) (v : (A m).obj (op (ofSubset Z))) :
    mul h hW hk u v = ((n * m).negOnePow : ℤ) • mul h' hW' hk' v u
  /-- Compatibility with the connecting homomorphisms: `δ(u · i*(v)) = δ(u) · v`. -/
  δ_mul {X : TopCat.{u}} (Y : Set X) {n m k : ℤ} (hk : n + m = k) (hk' : n + 1 + m = k + 1)
    (h : AdmitsProduct (∅ : Set (TopCat.of ↥Y)) ∅) (h' : AdmitsProduct Y ∅)
    (hW : (∅ : Set (TopCat.of ↥Y)) ∪ ∅ = ∅) (hW' : Y ∪ ∅ = Y)
    (hi : Set.MapsTo (ofSubset Y).map (∅ : Set (TopCat.of ↥Y)) (∅ : Set X))
    (u : (A n).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y)))))
    (v : (A m).obj (op (ofSubset (∅ : Set X)))) :
    (δ k (ofSubset (∅ : Set (TopCat.of ↥Y))).map (ofSubset Y).map (isEmbedding_map _)
        (isEmbedding_map _)).hom
        (mul h hW hk u (((A m).map (subsetMap (ofSubset Y).map hi).op).hom v)) =
      mul h' hW' hk' ((δ n (ofSubset (∅ : Set (TopCat.of ↥Y))).map (ofSubset Y).map
        (isEmbedding_map _) (isEmbedding_map _)).hom u) v

end TopPair
