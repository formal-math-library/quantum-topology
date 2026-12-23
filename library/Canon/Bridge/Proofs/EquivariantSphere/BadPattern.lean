/-
Patterns of bad spheres and the exchange of two of them.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Region
import Canon.Bridge.Proofs.SmithConjecture.Engine.Crossing
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting

/-!
# Patterns of bad spheres

A placed pattern is realised by a trace whose points on the edges are its places and whose arcs
join partners.  A pattern is bad when it is connected and some realisation has a bad fill.  The
exchange of two bad patterns whose chords cross gains a share of the corner at a crossing.

## Main definitions

* `EquivariantSphere.chordSet`: the straight trace of a placed pattern.
* `EquivariantSphere.Realises`, `EquivariantSphere.IsBadPattern`: bad patterns.
* `EquivariantSphere.Crosses`, `EquivariantSphere.IsGainBound`, `EquivariantSphere.HasExchange`:
  the exchange.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K L : TetraComplex V}

/-- The place of a point of a placed pattern in the polyhedron. -/
def place (u : Finset V × ℤ → ℝ) (x : Finset V × ℤ) : V → ℝ :=
  location x.1 (u x)

/-- The union of the straight arcs of a placed pattern. -/
def chordSet (P : K.Pattern) (u : Finset V × ℤ → ℝ) : Set (V → ℝ) :=
  ⋃ i ∈ P.incidences, segment ℝ (place u i.2) (place u (P.partner i.1 i.2))

/-- The trace `τ` has the points of the placed pattern on the edges and arcs between partners. -/
structure Realises (T : Set (Finset V)) (P : K.Pattern) (u : Finset V × ℤ → ℝ)
    (τ : Set (V → ℝ)) : Prop where
  edge_points : τ ∩ skeleton T 2 = place u '' P.pts
  partner_mem : ∀ F x, P.IsIncidence F x →
    place u (P.partner F x) ∈ connectedComponentIn (τ ∩ cell F) (place u x)
  meets_rim : ∀ F : Finset V, F.card = 3 → ∀ p ∈ τ ∩ cell F,
    (connectedComponentIn (τ ∩ cell F) p ∩ rim F).Nonempty

/-- A connected full pattern with a realisation whose fill is a bad sphere. -/
def IsBadPattern (T : Set (Finset V)) (K : TetraComplex V) (P : K.Pattern) : Prop :=
  IsFull T P ∧ P.IsConnected ∧ ∃ u τ, IsPlacing P u ∧ IsTrace T τ ∧ Realises T P u τ ∧
    HasBadFill T τ

/-- The point `p` is an end of the chord from `a` to `b` of the triangle `F` or a crossing of it
with a chord of the placed pattern `Q`. -/
def IsMark (Q : L.Pattern) (v : Finset V × ℤ → ℝ) (F : Finset V) (a b p : V → ℝ) : Prop :=
  p = a ∨ p = b ∨ ∃ z, Q.IsIncidence F z ∧
    IsCrossing F a b (place v z) (place v (Q.partner F z)) p

/-- Chords of two placed patterns cross at `p` in the triangle `F`. -/
def CrossAt (P : K.Pattern) (u : Finset V × ℤ → ℝ) (Q : L.Pattern) (v : Finset V × ℤ → ℝ)
    (F : Finset V) (x z : Finset V × ℤ) (p : V → ℝ) : Prop :=
  P.IsIncidence F x ∧ Q.IsIncidence F z ∧
    IsCrossing F (place u x) (place u (P.partner F x)) (place v z) (place v (Q.partner F z)) p

/-- Every corner between two marks of crossing chords costs at least `g`. A crossing is given by
its coordinates on the triangle alone, so the marks are to differ from it there. -/
def IsGainBound (P : K.Pattern) (u : Finset V × ℤ → ℝ) (Q : L.Pattern)
    (v : Finset V × ℤ → ℝ) (g : ℝ) : Prop :=
  ∀ F x z p, CrossAt P u Q v F x z p →
    ∀ a, IsMark Q v F (place u x) (place u (P.partner F x)) a → (∃ w ∈ F, a w ≠ p w) →
      ∀ b, IsMark P u F (place v z) (place v (Q.partner F z)) b → (∃ w ∈ F, b w ≠ p w) →
        g ≤ cornerCost F a p b

/-- Two placed members of `C` in general position with crossing chords give a member of less
weight, or of no more weight and with less energy by the gain. -/
def HasExchange (C : ∀ K : TetraComplex V, K.Pattern → Prop) : Prop :=
  ∀ (K L : TetraComplex V) (P : K.Pattern) (u : Finset V × ℤ → ℝ) (Q : L.Pattern)
    (v : Finset V × ℤ → ℝ), C K P → C L Q → IsPlacing P u → IsPlacing Q v →
    HasNoReturn P → HasNoReturn Q →
    (∀ x ∈ P.pts, ∀ z ∈ Q.pts, place u x ≠ place v z) →
    (∃ F x z p, CrossAt P u Q v F x z p) → ∀ g, IsGainBound P u Q v g →
      ∃ (M : TetraComplex V) (R : M.Pattern) (w : Finset V × ℤ → ℝ), C M R ∧ IsPlacing R w ∧
        (R.weight < max P.weight Q.weight ∨
          R.weight ≤ max P.weight Q.weight ∧ energy R w + g ≤ max (energy P u) (energy Q v))

end EquivariantSphere

end
