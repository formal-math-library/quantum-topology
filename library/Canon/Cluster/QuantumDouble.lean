/-
The quantum double of a feed (Fock and Goncharov).
-/
import Canon.Cluster.QuantumXVariety

/-!
# The quantum double

Fock and Goncharov attach to a feed `i = (I, ε, d)` the quantum torus algebra `D_i` with
generators `B k` and `X k`, for `k` in `I`, in which `q_k⁻¹ * X k * B k = q_k * B k * X k` for
`q_k = q ^ (1 / d k)`, `q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` for
`ε̂ k l = ε k l / d l`, and the other pairs of generators commute. To a mutation of feeds in a
direction `k` they attach an isomorphism between the skew fields of fractions of these algebras,
the quantum mutation: the monomial map of the mutation followed by the conjugation by the ratio
`Ψ (X k) / Ψ (X̃ k)` of quantum dilogarithms of parameter `q_k`, where
`X̃ k = X k * ∏ l, B l ^ ε k l`. The quantum double `D_q` is the quantum space glued from the
algebras `D_i` along the quantum mutations: a functor from the saturated coordinate groupoid
`Ĝ` of `i` to the category `QPos*` of quantum positive spaces, the opposite of the category
`QTor*` of quantum torus algebras.

The algebra `D_i` is the quantum torus algebra of a feed on two copies of `I`,
`Cluster.IsQuantumDouble.doubleFeed`. The conjugation is computed by the source on the
generators (its Lemma 3.2), and the resulting formulas are used here. That the rules respect
the relations of the groupoid is a theorem of the source, so the functor is not constructed:
`Cluster.IsQuantumDouble i F` says that a given functor `F` follows the rules, which determine
it.

## Main definitions

* `Cluster.IsQuantumDouble.doubleFeed f`: the feed on two copies of the index set whose
  quantum torus algebra is `D_i`, with its generators `Cluster.IsQuantumDouble.B f k` and
  `Cluster.IsQuantumDouble.X f k` and the monomials `Cluster.IsQuantumDouble.monomialB f a` in
  the generators `B k`.
* `Cluster.IsQuantumDouble.mutationImageB`: the right-hand sides of the quantum mutation
  formula for the generators `B k`; those for the generators `X k` are the formulas
  `Cluster.IsQuantumXVariety.mutationImage` of the quantum cluster X-variety.
* `Cluster.IsQuantumDouble i F`: the functor `F` is the quantum double of the feed `i`.
-/

noncomputable section

namespace Cluster

open CategoryTheory Opposite

namespace IsQuantumDouble

open SaturatedCoordinateGroupoid

section Torus

variable {I : Type*} [Finite I]

open Classical in
/-- The feed of the quantum torus algebra `D_i` of the double of a feed `f = (I, ε, d)`: the
feed on two copies of `I`, the first copy for the generators `B k` and the second for the
generators `X k`. Both copies carry the multipliers `d`. The entries of its matrix are `0` at
`(B k, B l)`, the entries `ε k l` at `(X k, X l)`, and `1` at `(X k, B k)`, `-1` at
`(B k, X k)`, `0` at `(X k, B l)` and `(B l, X k)` for `k ≠ l`. Its quantum torus algebra has
the relations `q_k⁻¹ * X k * B k = q_k * B k * X k` with `q_k = q ^ (1 / d k)`,
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k`, and all other pairs of generators
commute. -/
def doubleFeed (f : Feed I) : Feed (I ⊕ I) where
  ε := Matrix.fromBlocks 0 (-1) 1 f.ε
  d := Sum.elim f.d f.d
  d_pos := by
    rintro (k | k) <;> exact f.d_pos k
  skew := by
    rintro (k | k) (l | l)
    · simp
    · by_cases h : k = l
      · subst h
        simp [neg_div]
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
    · by_cases h : k = l
      · subst h
        simp [neg_div]
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
    · simpa using f.skew k l

/-- The generator `B k` of the quantum torus algebra of the double of a feed, in its skew field
of fractions. -/
def B (f : Feed I) (k : I) : (doubleFeed f).SkewField :=
  Feed.SkewField.X (doubleFeed f) (Sum.inl k)

/-- The generator `X k` of the quantum torus algebra of the double of a feed, in its skew field
of fractions. -/
def X (f : Feed I) (k : I) : (doubleFeed f).SkewField :=
  Feed.SkewField.X (doubleFeed f) (Sum.inr k)

/-- The monomial `∏ l, B l ^ a l` in the generators `B l` of the quantum torus algebra of the
double of a feed, in the skew field of fractions: the element of the basis of the quantum torus
algebra over the Laurent polynomials in `q ^ (1 / N)` attached to the exponents `a l` of the
generators `B l`. The generators `B l` commute with each other, and it is the product of their
powers `(B l) ^ (a l)`. -/
def monomialB (f : Feed I) (a : I → ℤ) : (doubleFeed f).SkewField :=
  Skein.QuantumTorus.toFractionField Feed.laurentRoot (doubleFeed f).torusForm
    (Skein.QuantumTorus.e Feed.laurentRoot (doubleFeed f).torusForm (Sum.elim a 0))

/-- The factor `(1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹` of the image of the generator `B' k`
under the quantum mutation in the direction `k`, for elements `qk`, in the part of `q_k`, `x`,
in the part of `X k`, and `y`, in the part of `X̃ k`, of a division ring. -/
def mutationFactorB {D : Type*} [DivisionRing D] (qk x y : D) : D :=
  (1 + qk * y) * (1 + qk * x)⁻¹

open Classical in
/-- The image of the generator `B' j` of the mutated feed under the quantum mutation of the
double in the direction `k` of the feed `f = (I, ε, d)`, as an expression in an element `t`, in
the part of `q ^ (1 / N)`, a function `Bm`, in the part of the monomials `a ↦ ∏ l, B l ^ a l`
in the generators `B l`, and elements `X j`, in the part of the generators `X j`, of a division
ring. It is `B j`, the monomial of the basis vector of `j`, if `j ≠ k`, and for `j = k` it is
`(1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹ * ((B k)⁻¹ * B⁻ k)`, where
`X̃ k = X k * ∏ l, B l ^ ε k l`, `B⁻ k = ∏_{l : ε k l < 0} B l ^ (-ε k l)` and
`q_k = q ^ (1 / d k)` is the power of `t` of exponent `N / d k`, for the least common multiple
`N` of the multipliers. -/
def mutationImageB (f : Feed I) {D : Type*} [DivisionRing D] (t : D) (Bm : (I → ℤ) → D)
    (X : I → D) (k j : I) : D :=
  if j = k then
    mutationFactorB (t ^ (Feed.QuantumTorus.lcmD f / f.d k)) (X k) (X k * Bm (f.ε k)) *
      Bm fun l => max (-f.ε k l) 0 - (Pi.single k 1 : I → ℤ) l
  else Bm (Pi.single j 1)

end Torus

variable {i : IndexedFeed.{0}}

/-- The homomorphism of skew fields of fractions that a functor `F` to the opposite of `QTor*`
attaches to a morphism `w` from a class `c` to a class `c'`, when `F` sends every class `c` to
the quantum torus algebra of the double of a feed `t c` on the index set of the representative
of `c`: the homomorphism from the skew field of the double of `t c'` to that of the double of
`t c` underlying `F.map w`. -/
def torusMap (F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ)
    (t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') :
    (doubleFeed (t c')).SkewField →+* (doubleFeed (t c)).SkewField :=
  Feed.TorusHom.toRingHom (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')).unop

end IsQuantumDouble

open SaturatedCoordinateGroupoid IsQuantumDouble IsQuantumXVariety Feed.SkewField in
/-- The functor `F`, from the saturated coordinate groupoid `Ĝ` of the feed `i` to the category
`QPos*` of quantum positive spaces, the opposite of the category `QTor*`, is the *quantum
double* `D_q` of `i`. The multipliers of the feeds are positive integers. The functor sends
every class of feeds to the quantum torus algebra `D` of the representative feed `(I, ε, d)`
of the class: the algebra with generators `B k` and `X k`, for `k` in `I`, and a central
`q ^ (1 / N)`, for the least common multiple `N` of the multipliers, in which
`q_k⁻¹ * X k * B k = q_k * B k * X k` with `q_k = q ^ (1 / d k)`,
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` with `ε̂ k l = ε k l / d l`, and all
other pairs of generators commute; its involution fixes the generators and inverts
`q ^ (1 / N)`. The functor sends the morphism given by a feed isomorphism `σ`, from a feed with
generators `B j`, `X j` to a feed with generators `B' j`, `X' j`, to the homomorphism of skew
fields of fractions, from that of the second feed to that of the first, that relabels the
generators, `B' (σ j) ↦ B j` and `X' (σ j) ↦ X j`. It sends the morphism given by a mutation
`μ` in a direction `k` to the quantum mutation: the monomial map of the mutation followed by the
conjugation by the ratio `Ψ (X k) / Ψ (X̃ k)` of quantum dilogarithms of parameter `q_k`, where
`X̃ k = X k * ∏ l, B l ^ ε k l`. This is the homomorphism with `B' (μ j) ↦ B j` for `j ≠ k`,
`B' (μ k) ↦ (1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹ * (B k)⁻¹ * ∏_{l : ε k l < 0} B l ^ (-ε k l)`,
`X' (μ k) ↦ (X k)⁻¹` and, for `j ≠ k` and `s = sgn (ε j k)`,
`X' (μ j) ↦ X j * ∏_{a = 1}^{|ε j k|} (1 + q_k ^ (2 * a - 1) * (X k) ^ (-s)) ^ (-s)`. Both kinds
of homomorphisms fix `q ^ (1 / N)`. As the morphisms of `Ĝ` are composites of these, `F` sends
each of them to the corresponding composite; the automorphisms of a class, the saturated
cluster modular group, thus act on the skew field of the class. Every homomorphism commutes
with the involutions, as the morphisms of `QTor*` do.

See more: fock-goncharov-quantum-dilogarithm p.6
See more: fock-goncharov-quantum-dilogarithm p.5
See more: fock-goncharov-quantum-dilogarithm p.10
Convention: a predicate on functors, as the source proves that its rules define one; the quantum mutation is given on the generators (the source's Lemma 3.2 after the monomial map); the maps fix `q ^ (1 / N)`, and `q_k` is its power `N / d k`; a feed with a multiplier that is not an integer has none. -/
def IsQuantumDouble (i : IndexedFeed.{0})
    (F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ) : Prop :=
  ∃ t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1,
    (∀ c, (t c).toRationalFeed = (representative c).2) ∧
      ∃ hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))),
        (∀ c c' σ h,
          IsQuantumDouble.torusMap F t hobj (isoHom c c' σ h) (qRoot (doubleFeed (t c'))) =
              qRoot (doubleFeed (t c)) ∧
            ∀ j, IsQuantumDouble.torusMap F t hobj (isoHom c c' σ h) (B (t c') (σ j)) =
                B (t c) j ∧
              IsQuantumDouble.torusMap F t hobj (isoHom c c' σ h) (IsQuantumDouble.X (t c') (σ j)) =
                IsQuantumDouble.X (t c) j) ∧
        ∀ c c' k μ h,
          IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h)
              (qRoot (doubleFeed (t c'))) = qRoot (doubleFeed (t c)) ∧
            ∀ j, IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (B (t c') (μ j)) =
                mutationImageB (t c) (qRoot (doubleFeed (t c))) (monomialB (t c))
                  (IsQuantumDouble.X (t c)) k j ∧
              IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h)
                  (IsQuantumDouble.X (t c') (μ j)) =
                mutationImage (t c) (qRoot (doubleFeed (t c))) (IsQuantumDouble.X (t c)) k j

end Cluster
