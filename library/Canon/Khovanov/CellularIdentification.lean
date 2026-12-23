/-
The identification of the cohomology of a Khovanov spectrum that its cells induce.
-/
import Canon.Burnside.CellularClass
import Canon.Khovanov.Homology
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The identification induced by the cells of a Khovanov spectrum

A Khovanov spectrum comes with cells: the realisation of a spatial refinement of the Khovanov
functor is filtered by the weight of the vertices of the cube, and the part over a vertex `v` is
a wedge of spheres, one for every Khovanov generator over `v`.  The cells say which linear
isomorphisms from the reduced cohomology modulo 2 of the spectrum to Khovanov homology over the
field with two elements are induced by matching them with the generators.

* `KhovanovB.IsGeneratorMatching D o J F e`: the bijections `e` of the sets of `F` with the
  generators are those that a Khovanov functor asks for.
* `KhovanovB.IsCellularIdentification o R e Φ`: the family `Φ` of isomorphisms is the one
  induced by the bijection of the cells of the realisation of `R` with the Khovanov generators.
-/

open CategoryTheory Burnside

namespace KhovanovB

/-- The bijections `e` match the sets of the functor `F` with the Khovanov generators with
quantum grading in `J` as a Khovanov functor asks: they carry the correspondences of the edges
to the Khovanov differential and respect the ladybug matching on the faces.  A functor is a
Khovanov functor (`KhovanovB.IsBurnsideFunctor`) exactly when it has such bijections.  In detail, a generator over the
vertex `s` is a labelling of the circles of the state `s`, `false` for `1 = x₊` and `true` for
`x = x₋`, of shifted quantum grading in `J`; on an edge the correspondence has one element from
`x` to `y` if the generator of `x` occurs in the differential of that of `y` and none otherwise;
on a ladybug face, pairs with the same composite have middle generators that agree on the
circles that the ladybug matching matches.

See more: lawson-lipshitz-sarkar-burnside p.32
Convention: the bijections that the source makes identities are data, with the edge values and ladybug rule that fix its functor up to isomorphism by its Lemma 4.5; for a set J of quantum gradings only the generators with grading in J are used. -/
def IsGeneratorMatching (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0})
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J}) : Prop :=
  (∀ (s : D.State) (c : D.Crossing), s c = false →
    ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
      Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
        if differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0
        else 1) ∧
  ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
    ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
          LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
      (f₂ : (⟨⟨Function.update s a true⟩⟩ :
          LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
          LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
      (g₂ : (⟨⟨Function.update s b true⟩⟩ :
          LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
      (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
      ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
        (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂

/-- The spectrum with the cells of a spatial refinement `R` of a functor on the cube of the
oriented diagram `(D, o)`: the realisation of `R`, formally desuspended once for every negative
crossing.  For a Khovanov functor it is a Khovanov spectrum. -/
abbrev cellSpectrum {D : Diagram.PD} (o : D.Orientation) {k : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    (R : SpatialRefinement F k) : Topology.FormalSuspension.{0} :=
  R.realization.suspend
    (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))

/-- The family `Φ` is **the identification induced by matching cells with generators**.  The
bijections `e` match the sets of `F` with the Khovanov generators of quantum grading `j`, so
the cells of the realisation of `R` correspond to these generators.  The condition is that
`Φ i` sends every class `y` of degree `i` of the spectrum to the homology class of a cycle `a`
of the Khovanov complex which, read on the cells through `e`, is a cellular cochain that
represents `y`.  The degree `i` of the spectrum is the degree `k + m` of the space of the
realisation for `m = i + n₋`, the height of the generators in the bracket. -/
def IsCellularIdentification {D : Diagram.PD} (o : D.Orientation) {j : ℤ} {k : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
    (R : SpatialRefinement F k)
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)})
    (Φ : ∀ i : ℤ, (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
      homology (ZMod 2) D o i j) : Prop :=
  IsGeneratorMatching D o {j} F e ∧
    ∀ (i : ℤ) (y : (cellSpectrum o R).reducedCohomology (ZMod 2) (ZMod 2) i),
      ∃ a : ↥(LinearMap.ker (differential (ZMod 2) D) ⊓ bracketPiece (ZMod 2) D
          (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
          (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
            2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)),
        Φ i y = Submodule.Quotient.mk a ∧
          ∀ (m : ℕ) (hm : ((k + m : ℕ) : ℤ) + (cellSpectrum o R).degree = i),
            R.RepresentsCellular m (fun v x => a.1 ⟨v.1.vertex, (e v.1.vertex x).1⟩)
              (Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2)
                (cellSpectrum o R) hm y)

end KhovanovB
