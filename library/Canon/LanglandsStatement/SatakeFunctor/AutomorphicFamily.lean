import Canon.LanglandsStatement.SatakeFunctor.CrystalFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# Half-twisted crystals on the local Hecke spaces, over the operations

Over an operation and an animated algebra `A` the space has the chains of modifications with
roots over `(π₀ A)_red`, so its sheaves are crystals.  Where there is one run of steps, as over
the identity of a colour of Hecke kind, changing the sign of its root is an automorphism of every
point, and the half-twisted crystals are those on which it is negation.

The sources have a connected reductive group and a smooth projective curve over an algebraically
closed field of characteristic zero.  Here the group is any affine algebraic group and `X` any
proper scheme over a field, which has characteristic zero where there are crystals.

## Main definitions

* `LanglandsStatement.automorphicPoints k H X`: the spaces, with `toOperation` and `toAlgebras`.
* `LanglandsStatement.automorphicFamily k H X`: the family of half-twisted crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The operation and the algebra of a chain with roots. -/
def RootedChainPoint.toBase : RootedChainPoint.{u, u + 1} k H X ⥤ OperationWithAlgebra k :=
  (RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation).prod'
    (RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra)

/-- The local Hecke spaces with square roots, for all operations and all animated algebras at
once: the spaces on which the crystals of geometric Satake live.  A point over an operation and `A`
is a tuple of points of the curve over `(π₀ A)_red`, a chain of bundles on the discs around them
with modifications off their graphs, one for each step of the operation, and square roots of the
relative determinants of the adjoint bundles.  It is the space of convolution of the source with
roots added and the first bundle not trivialised.

Over one step at a rational point of the curve the points are the double cosets of the group of
loops by the group over the disc, that is, the points of the local Hecke stack; each has the sign of
its root as an automorphism.  For a connected reductive group on a smooth projective curve the map
to the operations and the algebras is a left fibration: the strict fibre product that defines it is
one up to homotopy, and its fibres are the groupoids of chains over `(π₀ A)_red`.  The sources have
such a group and curve over a field of characteristic zero; here `k` is any field, `X` any proper
scheme and the group, with functions `H`, any affine algebraic group.

See more: glc-ii-kac-moody-fle p.16 ; zhu-intro-affine-grassmannians p.43 ; glc-i-construction-functor p.9
Convention: local Hecke stacks L⁺G\LG/L⁺G with gerbes of roots and their convolutions, a left fibration for reductive G; de Rham form, through reduced rings; over the identity of a colour of Hecke kind with one cluster, pairs of bundles on the disc with a modification and a root, over one of base kind tuples. -/
def automorphicPoints : Over (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) :=
  Over.mk (pullback.fst (reducedChains (k := k)) (nerveMap (RootedChainPoint.toBase k H X)))

/-- The operation of a point. -/
abbrev automorphicPoints.toOperation :
    (automorphicPoints k H X).left ⟶ nerve FactorisationOperation.{u + 1} :=
  (automorphicPoints k H X).hom ≫ fst _ _

/-- The algebra of a point. -/
abbrev automorphicPoints.toAlgebras : (automorphicPoints k H X).left ⟶ animatedAlgebras k :=
  (automorphicPoints k H X).hom ≫ snd _ _

/-- The chains of modifications of a chain of points. -/
abbrev automorphicPoints.toChains :
    (automorphicPoints k H X).left ⟶ nerve (RootedChainPoint.{u, u + 1} k H X) :=
  pullback.snd (reducedChains (k := k)) (nerveMap (RootedChainPoint.toBase k H X))

variable {k H X}

/-- The chain has exactly one run of steps, so one root, and the morphism changes the sign of
that root and nothing else. -/
def RootedChainPoint.IsNegation {A : RootedChainPoint.{u, u + 1} k H X} (f : A ⟶ A) : Prop :=
  Nonempty (RootSet A.chain.operation) ∧ Subsingleton (RootSet A.chain.operation) ∧
    f.chain = ChainPoint.Hom.id A.chain ∧
    ∀ {D D' : RootSet A.chain.operation} (h : RootSet.IsComap f.chain.operation D D')
      (e : D = D') (x : A.root D), f.root h x = -A.rootCast e x

variable [CharZero k]

/-- A loop of dg points at a point with one root that changes the sign of that root and is
constant on the operation and on the algebras: the non-trivial automorphism in the gerbe of
square roots.  As in `automorphicPoints`, the group is any affine algebraic group and `X` any proper
scheme.

See more: glc-ii-kac-moody-fle p.16 ; glc-i-construction-functor p.9
Convention: the action of minus one of the group of order two on the roots, as a loop at each dg point with a single root, as are those over the identity of a colour of Hecke kind; points over longer chains have a sign for each step and no such loop. -/
def IsNegationLoop (e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌) : Prop :=
  let z := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e
  let S := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
  let R := (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e
  (automorphicPoints k H X).hom.app _ z = S.σ 0 (S.δ 1 ((automorphicPoints k H X).hom.app _ z)) ∧
    R = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 R) ∧
    ∃ (A : RootedChainPoint.{u, u + 1} k H X) (f : A ⟶ A), RootedChainPoint.IsNegation f ∧
      (automorphicPoints.toChains k H X).app _ z = ComposableArrows.mk₁ f

/-- The crystals on the local Hecke spaces with square roots, twisted or not, over the operators:
over a tuple of colours a family of crystals on the spaces of its colours, and along an operation
pullback and tensor product to the space of its chains of modifications.  For a connected reductive
group on a smooth projective curve the transport along an operation is the convolution of the
source: the crystals are pulled back to the chains, their tensor product is taken and pushed forward
by the left adjoint of pullback (`SatakeTheory.LocalHecke.exists_crystalTransport`).

Over one colour of Hecke kind these are the D-modules on the local Hecke stack of the group, from
which the source's spherical category takes those with the half twist.  Convolution is there by what
maps out of it: along two steps an edge from two crystals to a third is a map from the tensor
product of their pullbacks to the pullback of the third, on the space of chains of two steps.  Where
the pullback has a left adjoint, that is a map from the image of that tensor product under it.

See more: glc-ii-kac-moody-fle p.25 ; zhu-intro-affine-grassmannians p.43 ; glc-i-construction-functor p.9
Convention: all D-modules on L⁺G\LG/L⁺G (GLC II, 1.5.1) with roots, the half twist being asked only in `automorphicFamily`; as quasi-coherent sheaves on dg points over reduced rings; no bundle trivialised; a family over the operations: convolution is given by the maps out of it, no push-forward is in the data. -/
abbrev localHeckeSheaves (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] :
    SSet.{u + 1} :=
  sheafFamily (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)

/-- A sheaf over a tuple of colours is half-twisted when, at every point over each colour of
Hecke kind, the loop that changes the sign of the root acts on the module by negation.  The parts
of a tuple are the identities of its colours, so each such point has one root.  As in
`automorphicPoints`, the group is any affine algebraic group and `X` any proper scheme.

See more: glc-ii-kac-moody-fle p.25 ; glc-ii-kac-moody-fle p.16 ; glc-i-construction-functor p.9
Convention: a sheaf of the space with roots on which the non-trivial element of the group of order two acts by minus one; asked at dg points, as a homotopy to negation. -/
def IsHalfTwisted (x : (localHeckeSheaves k H X) _⦋0⦌) : Prop :=
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let P := partPoints ω x.1
  let q : P ⟶ _ := pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω
  let r : P ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X) :=
    pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω
  ∀ e : P _⦋1⦌, q.app _ e = (nerve (SubOperation FactorisationOperad.toFinPtd x.1)).σ 0
      ((nerve (SubOperation FactorisationOperad.toFinPtd x.1)).δ 1 (q.app _ e)) →
    IsNegationLoop (r.app _ e) →
    Prestack.IsNegationEdge
      ((r ≫ pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ (P.δ 1 e))
      (x.2.1.app _ (P.δ 1 e)) (x.2.1.app _ e)

variable (k H X)

/-- **The half-twisted crystals on the local Hecke spaces**, over the operations of the
factorisation operad: over a colour of Hecke kind the crystals on the pairs of bundles with a
modification and a square root of the relative determinant on which changing the sign of the
root is negation, over one of base kind the crystals on tuples.  An edge over an operation maps
the tensor product of the pullbacks of the inputs to the pullback of the output, on the space of
its chains; every such edge between two half-twisted objects belongs to the family.  As in
`automorphicPoints`, the group is any affine algebraic group and `X` any proper scheme.

See more: glc-ii-kac-moody-fle p.25 ; zhu-intro-affine-grassmannians p.43 ; glc-i-construction-functor p.9
Convention: the twist is asked of objects, as homotopies to negation at dg points; edges are all those between such objects. -/
def automorphicFamily : (localHeckeSheaves k H X).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | IsHalfTwisted x}

/-- The projection of the half-twisted crystals to the operators: a sheaf goes to the tuple of
colours over which it lives.

See more: glc-i-construction-functor p.10 ; lurie-ha p.173 -/
abbrev automorphicFamily.proj :
    (automorphicFamily k H X : SSet.{u + 1}) ⟶ nerve FactorisationOperad.{u + 1} :=
  (automorphicFamily k H X).ι ≫ sheafFamily.proj _ _

end LanglandsStatement
