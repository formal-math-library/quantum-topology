/-
The quantum cluster X-variety of a feed (Fock and Goncharov).
-/
import Canon.Cluster.QuantumTorusCat
import Canon.Cluster.SaturatedCoordinateGroupoid
import Mathlib.CategoryTheory.Opposites

/-!
# The quantum cluster X-variety

Fock and Goncharov understand the quantum space `X_q` of a feed `i` as a functor from the
saturated coordinate groupoid `Ĝ` of `i` to the category `QPos*` of quantum positive spaces,
the opposite of the category `QTor*` of quantum torus algebras: a class of feeds goes to the
quantum torus algebra of its feed, a feed isomorphism to the relabelling of the generators, and
a mutation in a direction `k` to the quantum mutation, the homomorphism of skew fields of
fractions with `X' k ↦ (X k)⁻¹` and, for `j ≠ k` and `s = sgn (ε j k)`,
`X' j ↦ X j * ∏_{a = 1}^{|ε j k|} (1 + q_k ^ (2 * a - 1) * (X k) ^ (-s)) ^ (-s)`, where
`q_k = q ^ (1 / d k)`.

That these rules respect the relations of the groupoid is a proposition of the source. So the
functor is not constructed here: `Cluster.IsQuantumXVariety i F` says that a given functor `F`
follows the rules, which determine it.

## Main definitions

* `Cluster.IsQuantumXVariety.mutationImage`: the right-hand sides of the quantum mutation
  formula.
* `Cluster.IsQuantumXVariety.isoHom`, `Cluster.IsQuantumXVariety.mutationHom`: the morphisms of
  the saturated coordinate groupoid given by a feed isomorphism and by a mutation.
* `Cluster.IsQuantumXVariety i F`: the functor `F` is the quantum cluster X-variety of the feed
  `i`.
-/

noncomputable section

namespace Cluster

open CategoryTheory Opposite

/-- A feed, whose multipliers are positive integers, as a feed with rational multipliers: the
same matrix and the same multipliers. -/
def Feed.toRationalFeed {I : Type*} [Finite I] (f : Feed I) : RationalFeed I where
  ε := f.ε
  d k := f.d k
  d_pos k := Nat.cast_pos.2 (f.d_pos k)
  skew := f.skew

namespace IsQuantumXVariety

open SaturatedCoordinateGroupoid

/-- The factor `∏_{a = 1}^{|e|} (1 + qk ^ (2 * a - 1) * x ^ (-sgn e)) ^ (-sgn e)` of the quantum
mutation formula, for elements `qk` and `x` of a division ring and an integer `e`: the product
over `a = 1, …, |e|` of the elements `1 + qk ^ (2 * a - 1) * x` if `e` is negative, and of the
inverses of the elements `1 + qk ^ (2 * a - 1) * x⁻¹` if `e` is positive. It is `1` if
`e = 0`. -/
def mutationFactor {D : Type*} [DivisionRing D] (qk x : D) (e : ℤ) : D :=
  ((List.range' 1 e.natAbs).map fun a : ℕ =>
    (1 + qk ^ (2 * a - 1) * x ^ (-e.sign)) ^ (-e.sign)).prod

open Classical in
/-- The image of the generator `X' j` of the mutated feed under the quantum mutation in the
direction `k` of the feed `f`, as an expression in an element `t`, in the part of
`q ^ (1 / N)`, and elements `X j`, in the part of the generators, of a division ring: it is
`(X k)⁻¹` if `j = k`, and otherwise it is
`X j * ∏_{a = 1}^{|ε j k|} (1 + q_k ^ (2 * a - 1) * (X k) ^ (-sgn (ε j k))) ^ (-sgn (ε j k))`,
where `q_k = q ^ (1 / d k)` is the power of `t` of exponent `N / d k`, for the least common
multiple `N` of the multipliers. -/
def mutationImage {I : Type*} [Finite I] (f : Feed I) {D : Type*} [DivisionRing D] (t : D)
    (X : I → D) (k j : I) : D :=
  if j = k then (X k)⁻¹
  else X j * mutationFactor (t ^ (Feed.QuantumTorus.lcmD f / f.d k)) (X k) (f.ε j k)

variable {i : IndexedFeed.{0}}

/-- The morphism of the saturated coordinate groupoid between two classes given by a feed
isomorphism `σ` between their representatives: the class of the one-letter composite. -/
def isoHom (c c' : SaturatedCoordinateGroupoid i)
    (σ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsIsomorphism (representative c').2 σ) : c ⟶ c' :=
  InducedCategory.homMk ((Quotient.functor SaturatedRel).map (isoPath σ h))

/-- The morphism of the saturated coordinate groupoid between two classes given by a mutation
`μ` in a direction `k` between their representatives: the class of the one-letter composite. -/
def mutationHom (c c' : SaturatedCoordinateGroupoid i) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) : c ⟶ c' :=
  InducedCategory.homMk ((Quotient.functor SaturatedRel).map (mutationPath k μ h))

/-- The homomorphism of skew fields of fractions that a functor `F` to the opposite of `QTor*`
attaches to a morphism `w` from a class `c` to a class `c'`, when `F` sends every class `c` to
the quantum torus algebra of a feed `t c` on the index set of the representative of `c`: the
homomorphism from the skew field of `t c'` to that of `t c` underlying `F.map w`. -/
def torusMap (F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ)
    (t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1)
    (hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩)
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') :
    (t c').SkewField →+* (t c).SkewField :=
  Feed.TorusHom.toRingHom (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')).unop

end IsQuantumXVariety

open SaturatedCoordinateGroupoid IsQuantumXVariety Feed.SkewField in
/-- The functor `F`, from the saturated coordinate groupoid `Ĝ` of the feed `i` to the category
`QPos*` of quantum positive spaces, the opposite of the category `QTor*`, is the *quantum
cluster X-variety* `X_q` of `i`. The multipliers of the feeds are positive integers. The
functor sends every class of feeds to the quantum torus algebra of the representative feed of
the class. It sends the morphism given by a feed isomorphism `σ` from a feed with generators
`X j` to a feed with generators `X' j` to the homomorphism of skew fields of fractions, from
that of the second feed to that of the first, that relabels the generators, `X' (σ j) ↦ X j`.
It sends the morphism given by a mutation `μ` in a direction `k` to the quantum mutation: the
homomorphism with `X' (μ k) ↦ (X k)⁻¹` and, for `j ≠ k` and `s = sgn (ε j k)`,
`X' (μ j) ↦ X j * ∏_{a = 1}^{|ε j k|} (1 + q_k ^ (2 * a - 1) * (X k) ^ (-s)) ^ (-s)`, where
`q_k = q ^ (1 / d k)`. Both fix `q ^ (1 / N)`, for the least common multiple `N` of the
multipliers. As the morphisms of `Ĝ` are composites of these, `F` sends each of them to the
corresponding composite.

See more: fock-goncharov-cluster-ensembles p.36
See more: fock-goncharov-cluster-ensembles p.35
See more: fock-goncharov-quantum-dilogarithm p.14
Convention: a predicate on functors, as the source proves that its rules define one (Proposition 3.8); the homomorphisms fix `q ^ (1 / N)`, the source's algebras being algebras over its ring; `q_k` is `(q ^ (1 / N)) ^ (N / d k)`; a feed with a multiplier that is not an integer has none. -/
def IsQuantumXVariety (i : IndexedFeed.{0})
    (F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ) : Prop :=
  ∃ t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1,
    (∀ c, (t c).toRationalFeed = (representative c).2) ∧
      ∃ hobj : ∀ c, F.obj c = op ⟨(representative c).1, t c⟩,
        (∀ c c' σ h, torusMap F t hobj (isoHom c c' σ h) (qRoot (t c')) = qRoot (t c) ∧
          ∀ j, torusMap F t hobj (isoHom c c' σ h) (X (t c') (σ j)) = X (t c) j) ∧
        ∀ c c' k μ h,
          torusMap F t hobj (mutationHom c c' k μ h) (qRoot (t c')) = qRoot (t c) ∧
            ∀ j, torusMap F t hobj (mutationHom c c' k μ h) (X (t c') (μ j)) =
              mutationImage (t c) (qRoot (t c)) (X (t c)) k j

end Cluster
