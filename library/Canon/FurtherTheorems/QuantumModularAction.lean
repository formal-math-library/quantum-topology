/-
Mapping classes acting on the quantised moduli spaces of framed local systems.
-/
import Canon.Cluster.QuantumDouble
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation
import Canon.Surface.IdealTriangulation.Moves
import Canon.Surface.MarkedMappingClassGroup

/-!
# Quantum mutations and mapping classes

An ideal triangulation of a surface gives a feed, and the feed gives two quantum tori: the quantum
`X`-torus and the torus of the quantum double.  The quantum `X`-space and the quantum double are
glued from these tori along the quantum mutations.  This file has the composites of the quantum
mutations as automorphisms of the two spaces, and the action of the mapping classes on the moduli
space of framed local systems, of which the quantum `X`-space is a deformation.

## Main definitions

* `FurtherTheorems.QuantumModularAction.QuantumMap f g`: the maps between the quantum tori of feeds.
* `FurtherTheorems.QuantumModularAction.IsQuantumMutation`: a quantum mutation.
* `FurtherTheorems.QuantumModularAction.QuantumAut i`: the automorphisms of the quantum `X`-space and
  of the quantum double of a feed.
* `FurtherTheorems.QuantumModularAction.IsClusterTransformationMap`: the automorphism which belongs to
  a cluster transformation, a composite of quantum mutations.
* `FurtherTheorems.QuantumModularAction.triangulationFeed T m`: the feed of an ideal triangulation.
* `FurtherTheorems.QuantumModularAction.IsQuantumFlip T T' e φ`: the quantum mutation of a flip.
* `FurtherTheorems.QuantumModularAction.IsPentagon T d d'`: the diagonals of an ideal pentagon.
* `FurtherTheorems.QuantumModularAction.IsMappingClassImage φ L L'`: the action of the mapping
  classes on framed local systems.
-/

noncomputable section

namespace FurtherTheorems.QuantumModularAction

open CategoryTheory Opposite Cluster

section Feeds

variable {I J : Type} [Finite I] [Finite J]

/-- The quantum `X`-torus of a feed and the torus of its quantum double, as objects of the
category `QPos*`, the opposite of the category `QTor*` of quantum torus algebras. -/
abbrev quantumTori (f : Feed I) : QuantumTorusCatᵒᵖ × QuantumTorusCatᵒᵖ :=
  (op (.of f), op (.of (IsQuantumDouble.doubleFeed f)))

/-- The **maps between the quantum tori** of two feeds, from those of `f` to those of `g`: a map of
the quantum `X`-tori together with one of the tori of the quantum doubles.  A map of quantum tori is
given by its pullback in the other direction, a homomorphism of `*`-algebras over `ℚ` between the
skew fields of fractions which is subtraction-free.

See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.26
Convention: the quantum `X`-torus and the torus of the quantum double are taken together. -/
abbrev QuantumMap (f : Feed I) (g : Feed J) : Type :=
  quantumTori f ⟶ quantumTori g

/-- The pullback of rational functions under the first part of a map between the quantum tori of
two feeds, the map between their quantum `X`-tori. -/
abbrev pullbackX {f : Feed I} {g : Feed J} (φ : QuantumMap f g) :
    g.SkewField →+* f.SkewField :=
  Feed.TorusHom.toRingHom φ.1.unop

/-- The pullback of rational functions under the second part of a map between the quantum tori of
two feeds, the map between the tori of their doubles. -/
abbrev pullbackD {f : Feed I} {g : Feed J} (φ : QuantumMap f g) :
    (IsQuantumDouble.doubleFeed g).SkewField →+* (IsQuantumDouble.doubleFeed f).SkewField :=
  Feed.TorusHom.toRingHom φ.2.unop

open Feed.SkewField IsQuantumXVariety IsQuantumDouble in
/-- The map `φ`, from the quantum tori of the feed `f = (I, ε, d)` to those of the feed `g`, is the
**quantum mutation** in the direction `k`.  The bijection `μ` of the index sets is a mutation of
`f` in this direction, with the value `g`.  The two parts of `φ` are given by the pullbacks of the
generators, which are denoted by `X'` and `B'` for `g`.  With `q_k = q ^ (1 / d k)`, both pullbacks
send `X' (μ k)` to `(X k)⁻¹` and, for `j ≠ k` and `s = sgn (ε j k)`, they send `X' (μ j)` to
`X j * ∏_{a = 1}^{|ε j k|} (1 + q_k ^ (2 * a - 1) * (X k) ^ (-s)) ^ (-s)`.  The second one, for the
double, sends `B' (μ j)` to `B j` for `j ≠ k`, and `B' (μ k)` to
`(1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹ * (B k)⁻¹ * ∏_{l : ε k l < 0} B l ^ (-ε k l)`, where
`X̃ k = X k * ∏ l, B l ^ ε k l`.  Both fix `q ^ (1 / N)`, for the least common multiple `N` of the
multipliers.

See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.25
Convention: given on the generators (Lemma 3.2 after the monomial map), by the formulas of `Cluster.IsQuantumXVariety` and `Cluster.IsQuantumDouble`; a map of quantum spaces goes against its pullback; the mutations of both spaces are one map of pairs. -/
def IsQuantumMutation (f : Feed I) (g : Feed J) (k : I) (μ : I ≃ J) (φ : QuantumMap f g) : Prop :=
  f.toRationalFeed.IsMutation g.toRationalFeed k μ ∧
    pullbackX φ (qRoot g) = qRoot f ∧
    pullbackD φ (qRoot (doubleFeed g)) = qRoot (doubleFeed f) ∧
    ∀ j, pullbackX φ (Feed.SkewField.X g (μ j)) =
        mutationImage f (qRoot f) (Feed.SkewField.X f) k j ∧
      pullbackD φ (IsQuantumDouble.X g (μ j)) =
        mutationImage f (qRoot (doubleFeed f)) (IsQuantumDouble.X f) k j ∧
      pullbackD φ (B g (μ j)) =
        mutationImageB f (qRoot (doubleFeed f)) (monomialB f) (IsQuantumDouble.X f) k j

open Feed.SkewField IsQuantumDouble in
/-- The map `φ`, from the quantum tori of the feed `f` to those of the feed `g`, relabels the
generators: the bijection `σ` is a feed isomorphism, and the generators of `g` with the index `σ j`
are pulled back to those of `f` with the index `j`. -/
def IsQuantumRelabelling (f : Feed I) (g : Feed J) (σ : I ≃ J) (φ : QuantumMap f g) : Prop :=
  f.toRationalFeed.IsIsomorphism g.toRationalFeed σ ∧
    pullbackX φ (qRoot g) = qRoot f ∧
    pullbackD φ (qRoot (doubleFeed g)) = qRoot (doubleFeed f) ∧
    ∀ j, pullbackX φ (Feed.SkewField.X g (σ j)) = Feed.SkewField.X f j ∧
      pullbackD φ (IsQuantumDouble.X g (σ j)) = IsQuantumDouble.X f j ∧
      pullbackD φ (B g (σ j)) = B f j

/-- The map `φ`, from the quantum tori of the feed `f` to those of the feed `g`, is the composite
of the quantum mutations in the directions of the list, the first one first and each with the
identity bijection, and of the relabelling by `σ`. -/
def IsQuantumComposite (g : Feed I) (σ : Equiv.Perm I) :
    ∀ f : Feed I, List I → QuantumMap f g → Prop
  | f, [], φ => IsQuantumRelabelling f g σ φ
  | f, k :: ks, φ => ∃ (h : Feed I) (α : QuantumMap f h) (β : QuantumMap h g),
      IsQuantumMutation f h k (Equiv.refl I) α ∧ IsQuantumComposite g σ h ks β ∧ α ≫ β = φ

/-- The **automorphisms of the quantum `X`-space and of the quantum double** of the feed `i`: the
pairs of an automorphism of the quantum `X`-torus of `i` and one of the torus of its double, in the
category of quantum positive spaces.  They are given by the pullbacks of rational functions, which
are subtraction-free automorphisms of the skew fields of fractions commuting with the involutions.

See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.26
Convention: a quantum space is a functor on the feeds equivalent to `i`, and the group of `i` acts on it by automorphisms of its value at `i`; the two spaces are taken together. -/
def QuantumAut (i : Feed I) : Type :=
  Aut (quantumTori i)

/-- The automorphisms of the quantum spaces of a feed form a group: `a * b` is `b` followed by
`a`. -/
instance QuantumAut.instGroup (i : Feed I) : Group (QuantumAut i) :=
  inferInstanceAs (Group (Aut (quantumTori i)))

/-- The automorphism `a` of the quantum spaces of the feed `i` is the **map of the cluster
transformation** from `i` to itself which consists of the mutations in the directions of the list
`ks`, the first one first, and of the relabelling by `π`: it is the composite of the quantum
mutations and of this relabelling.  The last feed becomes `i` when its index `π j` is renamed `j`,
for every `j`, and `a` pulls the generators `X j` and `B j` back to the generators with the index
`π j` of the last feed, written in the generators of `i`.

See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.26 -/
def IsClusterTransformationMap (i : Feed I) (ks : List I) (π : Equiv.Perm I) (a : QuantumAut i) :
    Prop :=
  IsQuantumComposite i π.symm i ks (Iso.hom a)

end Feeds

section Triangulations

variable {S F E : Type*} [TopologicalSpace S]

/-- The **feed of an ideal triangulation** `T`, for the group `SL_m`.  Its indices are the inner
vertices of the `m`-triangulation of `T`, its matrix is the exchange matrix
`Cluster.mTriangulationExchange` and its multipliers are `1`.  The corners of the faces, which lie
at punctures and special points, are not vertices of the `m`-triangulation here.

See more: fock-goncharov-quantum-dilogarithm p.47
See more: fock-goncharov-moduli-local-systems p.29
Convention: there are no frozen indices, as in feeds of the first source (its p.12): the vertices on boundary intervals are left out. -/
def triangulationFeed [Fintype F] (T : Surface.IdealTriangulation S F E) (m : ℕ) :
    Feed (InnerVertex T.side m) where
  ε := mTriangulationExchange T m
  d _ := 1
  d_pos _ := one_pos
  skew u w := by
    simp [GarsideBaxter.DonaldsonThomas.mTriangulationExchange_skew T u w]

/-- The vertex `v` of the `2`-triangulation of `T` is the one on the edge `e`. -/
def IsOnEdge (T : Surface.IdealTriangulation S F E) (v : InnerVertex T.side 2) (e : E) : Prop :=
  ∃ (f : F) (k : Fin 3) (p : TriangleVertex 2),
    T.side f k = e ∧ faceWeight p (k + 2) = 0 ∧ v.1 = Quot.mk _ (f, p)

/-- The map `φ`, from the quantum tori of the ideal triangulation `T` to those of `T'`, is the
**quantum mutation attached to the flip** of the edge `e`, for the group `SL₂`.  The flip exchanges
the diagonal `e` of the square formed by the two faces at `e`, which are different, and gives `T'`;
the map `φ` is the quantum mutation in the direction of the vertex on `e`.  The vertices on edges
with the same name correspond to each other, and the new diagonal has the name `e` of the old one.

See more: fock-goncharov-quantum-dilogarithm p.47
Convention: the `(m - 1) ^ 2` mutations of the source are one for `m = 2`. -/
def IsQuantumFlip {F : Type} [Fintype F] [DecidableEq F] (T T' : Surface.IdealTriangulation S F E)
    (e : E) (φ : QuantumMap (triangulationFeed T 2) (triangulationFeed T' 2)) : Prop :=
  (∃ f₁ k₁ f₂ k₂, f₁ ≠ f₂ ∧ T.side f₁ k₁ = e ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) ∧
    ∃ d μ, IsOnEdge T d e ∧ (∀ v c, IsOnEdge T v c → IsOnEdge T' (μ v) c) ∧
      IsQuantumMutation (triangulationFeed T 2) (triangulationFeed T' 2) d μ φ

/-- The internal edges `d` and `d'` of the ideal triangulation `T` are the two diagonals of an
**ideal pentagon**: they are different, and the pentagon consists of three different faces, `d`
being a common side of the first two and `d'` one of the last two.  An edge is given by the vertex
of the `2`-triangulation on it.

See more: fock-goncharov-quantum-dilogarithm p.47
Convention: sides of the pentagon may be glued to one another in the surface. -/
def IsPentagon (T : Surface.IdealTriangulation S F E) (d d' : InnerVertex T.side 2) : Prop :=
  d ≠ d' ∧ ∃ f : Fin 3 → F, Function.Injective f ∧
    (∃ p r, d.1 = Quot.mk _ (f 0, p) ∧ d.1 = Quot.mk _ (f 1, r)) ∧
    ∃ p r, d'.1 = Quot.mk _ (f 1, p) ∧ d'.1 = Quot.mk _ (f 2, r)

end Triangulations

section Moduli

open scoped Manifold ContDiff
open FockGoncharov

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Finset S} {K : Type*} [Field K] {m : ℕ}

/-- The framed local system `L'` is the **image of `L` under the mapping class** `φ`: it is
isomorphic to the transport of `L` by a diffeomorphism of this class.

See more: fock-goncharov-moduli-local-systems p.47
See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.14 -/
def IsMappingClassImage (φ : Surface.MarkedMod o (P : Set S)) (L L' : FramedLocalSystem K m P) :
    Prop :=
  ∃ (h : Surface.markedDiffeoGroup o (P : Set S)) (hP : ∀ x, (h : S ≃ₜ S) x ∈ P ↔ x ∈ P),
    QuotientGroup.mk h = φ ∧ (L.pushforward h hP).IsIsomorphic L'

end Moduli

end FurtherTheorems.QuantumModularAction
