import Canon.ClassicalLanglands.Pinning
import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Satake functors

A Satake functor is a map, over the operators of the factorisation operad, from the sheaves on
the spaces of bundles on formal neighbourhoods to the half-twisted crystals on the local Hecke
spaces.  An operation with base inputs is the action of crystals on tuples, one with a single
input a restriction to diagonals or to disjoint loci, one with several Hecke inputs convolution
on the clusters and exterior product between them; locally coCartesian edges are their values.

## Main definitions

* `LanglandsStatement.IsSatakeMap P Pd η S`: `S` is a Satake functor.
* `LanglandsStatement.HasSatakeValues P Pd η S`: `S` has the properties of a Satake functor, without
  being asked to be fully faithful on representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ))
  {BG : Prestack k} (η : classifyingPoints k Hd ⟶ BG.obj)

/-- A map of simplicial sets carries the locally coCartesian edges for `p` to such edges
for `q`. -/
def PreservesLocallyCoCartesianEdges {A B S : SSet.{u}} (p : A ⟶ S) (q : B ⟶ S) (Φ : A ⟶ B) :
    Prop :=
  ∀ e, IsLocallyCoCartesianEdge p e → IsLocallyCoCartesianEdge q (Φ.app _ e)

/-- A map of families over a base that carries locally coCartesian edges to such edges and over
each vertex preserves small colimits. -/
def PreservesValuesAndColimits {A B S : SSet.{u + 1}} (p : A ⟶ S) (q : B ⟶ S) (Φ : A ⟶ B) :
    Prop :=
  ∃ h : Φ ≫ q = p, PreservesLocallyCoCartesianEdges p q Φ ∧
    ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ h s)

/-- Over the colours of base kind a map from the categories of representations to the half-twisted
crystals is the identity of the crystals on tuples. -/
def IsIdentityOnTuples
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) : Prop :=
  representationPullback X BG ≫ S ≫ (automorphicFamily k H X).ι = automorphicPullback H X

/-- Under an assignment of values to objects, a representation of the power of the dual group
goes to an object that is perverse on the Grassmannian after the shift by the number of points, as
the dualising crystal of the power of the curve is. -/
def SendsRepresentationsToPerverse [SmoothOfRelativeDimension 1 X.hom]
    (f : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k H X) _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (V : PowerRepresentation k Hd (n + 1)) F,
    IsGivenByRepresentation X η n V F → ∀ hM, ∃ N,
      IsShift _ (-(n + 1 : ℤ)) (grassmannianRestriction (n := n) (f F) hM) N ∧
        IsPerverseOnGrassmannian N

/-- Under an assignment of values to objects, the irreducible representation of highest weight
`μ` goes to the simple perverse crystal of the orbit of `μ` at every rational point. -/
def SendsIrreducibleToSimple
    (f : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k H X) _⦋0⦌) : Prop :=
  ∀ (V : FDComod.{u, u} k Hd) (μ : Module.Dual ℤ Λ) F, Simple V → Pd.IsHighestWeight V μ →
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F →
      ∀ hM x, IsSimpleOfWeightAt P (f F) hM x μ.toAddMonoidHom

/-- Under an assignment of values to objects, the trivial representation goes to the delta
crystal at the unit. -/
def SendsTrivialToDelta
    (f : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k H X) _⦋0⦌) : Prop :=
  ∀ (V : FDComod.{u, u} k Hd) F, Module.finrank k V = 1 → (∀ v, V.coact v = v ⊗ₜ[k] 1) →
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F →
      ∀ hM x, IsDeltaAtUnit P (f F) hM x

/-- At one moving point, a map from the categories of representations is fully faithful on the
finite-dimensional representations of the dual group: it takes the homotopy classes of maps between
two of them bijectively to those between their values. -/
def IsFullyFaithfulOnRepresentations {D : SSet.{u + 1}} (S : representationFamily X BG ⟶ D) :
    Prop :=
  ∀ (V W : FDComod.{u, u} k Hd) F G,
    IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F →
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule W) G →
        Function.Bijective ((SSet.hoFunctor.map S).toFunctor.map (X := .mk F) (Y := .mk G))

/-- The map `η` exhibits `BG` as the stack `pt/Ǧ` for the Langlands dual `Ǧ = Spec Hd` of the group
`G = Spec H`: both groups are connected and reductive, the given Borel subgroups and maximal tori
extend to pinnings that are dual to each other, and `BG` is the classifying stack of `Ǧ`. -/
def IsDualClassifyingStack (η : classifyingPoints k Hd ⟶ BG.obj) : Prop :=
  (HopfAlgebra.IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H)) ∧
    (HopfAlgebra.IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd)) ∧
    (∃ (Q : HopfAlgebra.Pinning k H Λ) (Qd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)),
      Q.toBorelTorus = P ∧ Qd.toBorelTorus = Pd ∧ Q.IsDual Qd) ∧
    IsClassifyingStack k Hd η

/-- **A Satake functor** on a smooth proper curve `X`: the predicate that a given map of families
over the operators of the factorisation operad, from the sheaves on the spaces of bundles of `pt/Ǧ`
to the half-twisted crystals on the local Hecke spaces of `G`, is one.  On a smooth projective curve
with a square root of its canonical bundle, a map that is the identity on tuples is a Satake functor
and constant along the curve if and only if it is naturally equivalent to the functor of the source,
which the geometric Satake equivalence at a point gives
(`SatakeTheory.isSatakeMap_and_isSpread_iff`).  Over one moving point the functor of the source is
that equivalence, spread along the curve as a monoidal functor
(`SatakeTheory.isNaiveSatake_iff_isCarriedTo`).  Up to natural equivalence over the operators the
Satake functors are the twists of that functor by the local systems of the centre of the dual group
(`SatakeTheory.isSatakeMap_iff_exists_twist`).  The results on Hecke functors and on the Langlands
functor are proved for every Satake functor, so for that of the source as well
(`LanglandsStatement.hecke_functors_act_proved`, `LanglandsStatement.coarseFunctor_proved`,
`LanglandsStatement.langlandsForTori_proved`, `LanglandsStatement.mainEquivalence_proved`).

Convention: target half-twisted (Remark 1.1.6): local Hecke space, global by pullback; monoidal: locally coCartesian edges carry X^I-linearity, diagonals, convolution, ⊠, coherently; cocharacters of T are characters of T^∨; Satake values required: μ to its orbit (Sat^nv∘Chevalley); unique up to central twist 

The groups `G = Spec H` and `Ǧ = Spec Hd` are connected, reductive and dual to each other, and `η`
exhibits the prestack `BG` as `pt/Ǧ`.  A Satake functor is the identity on the crystals on tuples,
carries the values of the operations to their values and preserves colimits colour by colour.  It is
normalised as in the geometric Satake equivalence of one point: finite-dimensional representations
go to perverse objects on the Beilinson–Drinfeld Grassmannians, shifted by the number of points,
irreducible ones to the simple crystals of their highest weights on each affine Grassmannian, and
the trivial one to the delta crystal at the unit.  The last clause, that at one moving point the
functor is fully faithful on finite-dimensional representations, restricts nothing: on a smooth
projective curve it follows from the others (`SatakeTheory.isSatakeMap_of_hasSatakeValues`).  That a
Satake functor exists is a theorem (`SatakeTheory.existsUnique_isNaiveSatake`) and no part of the
definition.  A cocharacter of the torus of `G` is a character of that of the dual group.  The values
are half-twisted, so that the representations of `Ǧ` themselves act on half-twisted sheaves on the
space of bundles; on untwisted ones it would be their twist by a gerbe.

See more: glc-i-construction-functor p.10 ; gaitsgory-outline-gl2 p.35 ; zhu-intro-affine-grassmannians p.69 ; gaitsgory-outline-gl2 p.37 ; zhu-intro-affine-grassmannians p.81 ; zhu-intro-affine-grassmannians p.42 -/
def IsSatakeMap [SmoothOfRelativeDimension 1 X.hom]
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) : Prop :=
  let value : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k H X) _⦋0⦌ :=
    fun F => (S ≫ (automorphicFamily k H X).ι).app _ F
  PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X) S ∧
    IsIdentityOnTuples S ∧
    SendsRepresentationsToPerverse η value ∧
    SendsIrreducibleToSimple P Pd η value ∧
    SendsTrivialToDelta P η value ∧
    IsDualClassifyingStack P Pd η ∧
    IsFullyFaithfulOnRepresentations η S

/-- The map `S` *has the values of a Satake functor* (`IsSatakeMap`): it has all its properties but
that nothing is asked of it on maps between representations.  So it is the identity on the crystals
on tuples, carries the values of the operations to their values, preserves colimits colour by colour
and takes representations to perverse objects, irreducible ones to the simple crystals of their
highest weights and the trivial one to the delta crystal at the unit.  On a smooth projective curve
these properties suffice: every such map is a Satake functor
(`SatakeTheory.isSatakeMap_of_hasSatakeValues`).

See more: glc-i-construction-functor p.10 ; gaitsgory-outline-gl2 p.35 ; zhu-intro-affine-grassmannians p.69
Convention: as for `IsSatakeMap`, without full faithfulness on representations, which the source does not ask. -/
def HasSatakeValues [SmoothOfRelativeDimension 1 X.hom]
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) : Prop :=
  let value : (representationFamily X BG) _⦋0⦌ → (localHeckeSheaves k H X) _⦋0⦌ :=
    fun F => (S ≫ (automorphicFamily k H X).ι).app _ F
  PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X) S ∧
    IsIdentityOnTuples S ∧
    SendsRepresentationsToPerverse η value ∧
    SendsIrreducibleToSimple P Pd η value ∧
    SendsTrivialToDelta P η value ∧
    IsDualClassifyingStack P Pd η

end LanglandsStatement

end
