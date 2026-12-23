/-
What the first and the second Reidemeister move allow in their holes, between disoriented
smoothings.
-/
import Canon.BarNatan.OrientedTangle
import Canon.ClarkMorrisonWalker.StepEntry

/-!
# The first and the second Reidemeister move

The chain map that adds a curl goes to the resolution of the curl along the directions, which cuts
a circle off the strand: at a negative curl the circle bounds a disc beside the strand, at a
positive one there are two terms, with a dot on that disc or on the strand.  The chain map that
passes one strand over another goes to the two smoothings of the bigon that differ at its
crossings: with coefficient one where both resolutions follow the directions, with a sign and a
seam from each crossing to the other where both go against them.  The maps in the opposite
directions are homotopy inverses of these.

## Main definitions

* `ClarkMorrisonWalker.IsStateSurfaceClass`: a morphism is the class of a state surface, dotted or
  not.
* `ClarkMorrisonWalker.IsKinkMap`: the chain maps of a first move that adds a curl.
* `ClarkMorrisonWalker.IsBigonMap`: the chain maps of a second move that adds a bigon.
-/

open BarNatan CategoryTheory Sum
open BarNatan.OrientedTangleDiagram (strand kink parallel bigon)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R]

variable (R) in
/-- The price of the dot on the strand against the dot on the circle in the map that adds the curl
`kink b a` with a positive crossing: `ω⁻²` if the fringe at the curl points to the circle, `ω²` if
away from it. -/
def kinkDotCoeff (ω : Rˣ) (a : Bool) : R :=
  if a then ((ω⁻¹ : Rˣ) : R) ^ 2 else (ω : R) ^ 2

/-- The coefficient of the map that adds the bigon `bigon a c` into the state `w` of the bigon.
The map has coefficient one in each state when the negative crossing comes first, so this is one
times the sign of the reordering map to that order: `-1` to the number of pairs of crossings, both
resolved in the disoriented way, that the renumbering with the negative crossing first reverses.
Crossing `0` is the positive one for `a = c` and the negative one for `a ≠ c`. -/
noncomputable def bigonCoeff (R : Type) [CommRing R] (a c : Bool) (w : (bigon a c).State) : R :=
  let negativeFirst : Equiv.Perm (Fin (bigon a c).numCrossings) :=
    if (bigon a c).sign ⟨0, Nat.two_pos⟩ = 1 then Fin.revPerm else Equiv.refl _
  (cubeInvSign inferInstance (LinearOrder.lift' negativeFirst negativeFirst.injective)
    fun i => decide (w i ≠ decide ((bigon a c).sign i ≠ 1)) : ℤ)

open Classical in
/-- An auxiliary construction: a morphism is **the class of a state surface**, that is of the
surface `stateSurface` between the smoothings of two diagrams at two states with the seams of
`mate` and the joins `join`, either without dots or, for a given point, with one dot on the region
through the piece of smoothing on which that point lies.

See more: none, an auxiliary predicate of the library on which no page has a definition.
Convention: an auxiliary special case of the source's morphisms, the surfaces of which its chain maps are combinations; a dot stands for half a handle; a point lies on exactly one piece, so at most one morphism is meant, and none unless `mate` pairs the marks. -/
def IsStateSurfaceClass {ω : Rˣ} {P : Diagram.PD} {o : P.Orientation} {s : P.State}
    {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
    (mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s')
    (join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
      (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop)
    (dot : Option ((P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops)))
    (x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s')) : Prop :=
  ∃ h : IsSeamPairing (Diagram.PD.stateMate mate),
    let Y := Diagram.PD.stateSurface h join
    match dot with
    | none => x = DisCob.ofSurface Y
    | some p => ∃ e, LiftRel (P.LiesOnPiece o s) (P'.LiesOnPiece o' s') p e ∧
        x = DisCob.ofSurface (Y.withDots (Pi.single (Y.regionOf (endPiece Y.seamOf e)) 1))

section Maps

variable {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- The **chain maps of a first move that adds a curl** inside a diagram: into the resolution of
the curl along the directions, for every state outside, the product outside times a disc on the
circle of the curl beside the strand, at a positive curl in two terms: with a dot on the disc, less
`ω⁻²` or `ω²` times that with a dot on the strand, as the fringe at the curl points to the circle
or away from it; all other entries are zero.

See more: clark-morrison-walker-functoriality p.19 ; clark-morrison-walker-functoriality p.20 ; clark-morrison-walker-functoriality p.70
Convention: of each figure's two maps the one adding the curl, either sign and side, its crossing first; dart 1 of the curl lies on the circle cut off, dart 0 on the strand, and `a` says that the fringe points to the circle; components as derived in the proof; a dot is half a handle; ring, `ω` general. -/
def IsKinkMap (b a : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    (φ : recordComplex R ω (D.composite (withActive (strand a) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (kink b a) T) (m := m') J' ν' hJ')) : Prop :=
  ∀ s t,
    let allowed := AgreesOutside (strand a) (kink b a) T s t ∧
      ∀ c, holeState (kink b a) T t c = decide ((kink b a).sign c ≠ 1)
    let term := IsStateSurfaceClass (R := R) (ω := ω)
      (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t))
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
    let dotAt (c : Fin (kink b a).numCrossings) (i : ZMod 4) :=
      some (inr (inl ((holeCrossing (kink b a) T).symm (inl c), i)))
    (allowed ∧
      (((∀ c, (kink b a).sign c ≠ 1) ∧ term none (chainEntry φ s t)) ∨
        ∃ c y z, (kink b a).sign c = 1 ∧ term (dotAt c 1) y ∧ term (dotAt c 0) z ∧
          chainEntry φ s t = y - kinkDotCoeff R ω a • z)) ∨
      (¬ allowed ∧ chainEntry φ s t = 0)

/-- The **chain maps of a second move that adds a bigon** inside a diagram: into the two
smoothings of the bigon that differ at its two crossings, for every state outside, the surface
with a seam from each mark to the mark of the other kind at the other crossing, times the product
outside.  In the source's numbering, negative crossing first, both coefficients are one; for the
other numbering the map is the one so defined followed by the reordering map that exchanges the
two crossings, so where both are resolved in the disoriented way the coefficient is minus one.
All other entries are zero.

See more: clark-morrison-walker-functoriality p.20 ; clark-morrison-walker-functoriality p.21 ; clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.71 ; clark-morrison-walker-functoriality p.72
Convention: the tuck maps of Figures 10, 11: each of the four has two undotted surfaces of coefficient 1, the delooping factors 1/(2ω), 1/2 of pp.71–72 cancelling in the maps displayed there; for a = c crossing `0` is positive, so the reordering map of p.18 follows, -1 where both are disoriented. -/
def IsBigonMap (a c : Bool)
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) []}
    {m J ν hJ m' J' ν' hJ'}
    (φ : recordComplex R ω (D.composite (withActive (parallel a c) T) (m := m) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (bigon a c) T) (m := m') J' ν' hJ')) : Prop :=
  ∀ s t,
    let w := holeState (bigon a c) T t
    let allowed := AgreesOutside (parallel a c) (bigon a c) T s t ∧ ∀ i, w (Fin.rev i) = !w i
    (allowed ∧ ∃ y, IsStateSurfaceClass (R := R) (ω := ω)
        (actMate D T J ν hJ J' ν' hJ' (Sum.map id fun x => (Fin.rev x.1, !x.2)) (a := s) (a' := t))
        (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) none y ∧
      chainEntry φ s t = bigonCoeff R a c w • y) ∨
      (¬ allowed ∧ chainEntry φ s t = 0)

end Maps

end ClarkMorrisonWalker
