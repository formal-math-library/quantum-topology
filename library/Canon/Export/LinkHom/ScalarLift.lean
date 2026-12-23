/-
Scalar multiples of lifts of formal chain maps, and the weight of a colouring.
-/
import Canon.Export.LinkHom.LiftOfValueOne
import Canon.Lemmas.BarNatan.BracketHom

/-!
# Lifts up to a given scalar

Chain maps between disoriented complexes that are a given scalar times the image of a chain map
between Khovanov brackets, and the number of circles of the oriented resolution of colour `true`,
which fixes the phase of such a scalar.

## Main definitions

* `Export.IsEntryLift`: entries that are a scalar times lifts of formal entries.
* `Export.IsScalarLift`: a scalar times the lift of a chain map between brackets.
* `Export.colourWeight`: the number of circles coloured `true`.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A chain map of disoriented complexes is, entry by entry, **`c` times a lift of formal
entries**: between any two states its entry is `c` times the formal entry, read without dots,
oriented alternately and carried through the two comparisons.

See more: clark-morrison-walker-functoriality p.61
Convention: formal entries are Bar-Natan's cobordisms modulo his relations, read in the domain of `alternatingFunctor` without dots; between states of different degrees the chain map has the entry zero, and so must then the multiple of the formal entry; equality is on the nose. -/
def IsEntryLift {X Y : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (κ' : FormalComparison R ω Y) (c : R) (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (f : ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) : Prop :=
  ∀ a a', chainEntry φ a a' =
    c • ((κ.iso a).inv ≫
      (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (f a a') ≫ (κ'.iso a').hom)

/-- A chain map `φ` of disoriented complexes is, under two comparisons, **`c` times the lift** of a
chain map `ψ` between the Khovanov brackets, regarded modulo the local relations: `ψ` is given by
entries between the states of the two diagrams, and each entry of `φ` is `c` times that of `ψ`,
oriented alternately and carried through the comparisons.

See more: clark-morrison-walker-functoriality p.61 ; bar-natan-tangles-cobordisms p.30
Convention: the lift is the source's `Alt` of a chain map between its isomorphisms `Alt [L]_U ≅ [L]_D` at the two ends, on the nose and not up to homotopy; `c` is any scalar. The crossings of both brackets are ordered by their numbers, the states by the orders that index their columns. -/
def IsScalarLift {X Y : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (κ' : FormalComparison R ω Y) {so : LinearOrder (Fin X.numCrossings → Bool)}
    {so' : LinearOrder (Fin Y.numCrossings → Bool)} (c : R)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (ψ : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')) : Prop :=
  ∃ (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hf : IsChainMap X Y f), ψ = bracketMap X Y so so' f hf ∧
      IsEntryLift κ κ' c φ f

/-- The **weight** of a colour of the points of a link diagram: the number of circles of the
oriented resolution all whose points are coloured `true`.

See more: rasmussen-slice-genus p.4 ; clark-morrison-walker-functoriality p.62
Convention: for a colour that is one on each circle it counts the circles coloured `true`, those of Lee's colour `b`. -/
noncomputable def colourWeight (X : OrientedTangleDiagram []) (k : CodePoint X.toCode → Bool) :
    ℕ :=
  Nat.card {l : (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop //
    loopColour X (X.toCode.1.orientedState X.toCode.2) k l = true}

end Export
