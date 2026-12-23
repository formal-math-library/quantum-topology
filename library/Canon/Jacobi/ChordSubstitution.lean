/-
Substitution of two-legged series for the chords of chord diagrams.
-/
import Canon.Jacobi.TwoLegged
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.GluingPairing
import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Substitution of two-legged series for chords

A series `β` of connected open diagrams with two legs can be put in the place of a chord.  Doing
so at every chord of a chord diagram gives a series of Jacobi diagrams on the circle.  That there
is exactly one linear map with these values on the chord diagrams is a theorem; here it is
described by a predicate.  The strut puts each chord back.

## Main definitions

* `Jacobi.openStrut`: the strut, in the completed space of open diagrams.
* `Jacobi.IsPerChordSubstitution β Φ`: the map `Φ` puts `β` once in the place of every chord.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- The circle with `2 n` points in their order, and from each point `p` an edge to a free leg
with the colour `c p`. -/
def chordFrame {n : ℕ} (c : Fin (2 * n) → Fin n) : TangleDiagram (Unit ⊕ Colour n) where
  V := Empty
  L := Fin (2 * n) ⊕ Fin (2 * n)
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin (2 * n)) (Fin (2 * n)))
      pair_pair := by rintro (⟨v, _⟩ | p | p) <;> first | exact v.elim | rfl
      pair_ne := by rintro (⟨v, _⟩ | p | p) <;> first | exact v.elim | simp }
  legs := Sum.elim (fun _ => (List.finRange (2 * n)).map Sum.inl)
    fun i => ((List.finRange (2 * n)).filter fun p => c p = i).map Sum.inr
  legs_nodup := by
    rintro (u | i)
    · exact (List.nodup_finRange _).map Sum.inl_injective
    · exact ((List.nodup_finRange _).filter _).map Sum.inr_injective
  legs_disjoint := by
    rintro (u | i) (u' | i') h a ha hb <;>
      simp only [Sum.elim_inl, Sum.elim_inr, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at ha hb <;>
      obtain ⟨p, hp, rfl⟩ := ha <;> obtain ⟨p', hp', e⟩ := hb
    · exact h rfl
    · exact Sum.inr_ne_inl e
    · exact Sum.inl_ne_inr e
    · obtain rfl := Sum.inr_injective e
      exact h (by rw [← hp.2, ← hp'.2])
  legs_cover a := by
    obtain p | p := a
    · exact ⟨Sum.inl (), by simp⟩
    · exact ⟨Sum.inr (c p), by simp⟩
  linked_leg v := v.elim

variable (k : Type*) [Field k] [CharZero k]

namespace TangleDiagram

/-- An open diagram with all its legs at the colour `i`. -/
def colourLegs {n : ℕ} (i : Colour n) (D : TangleDiagram Unit) : TangleDiagram (Colour n) where
  V := D.V
  L := D.L
  graph := D.graph
  legs j := if j = i then D.legs () else []
  legs_nodup j := by
    split_ifs
    · exact D.legs_nodup ()
    · exact List.nodup_nil
  legs_disjoint j j' h a ha hb := by
    split_ifs at ha hb with h₁ h₂
    · exact h (h₁.trans h₂.symm)
    all_goals simp at ha hb
  legs_cover a := by
    obtain ⟨⟨⟩, h⟩ := D.legs_cover a
    exact ⟨i, by simpa using h⟩
  linked_leg := D.linked_leg

end TangleDiagram

/-- The linear map that puts all legs of an open diagram at the colour `i`. -/
def atChord {n : ℕ} (i : Colour n) : OpenSpace k →ₗ[k] TangleSpace k (colourKinds n) :=
  TangleSpace.lift (fun D => of k (colourKinds n) (D.colourLegs i))
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := h
      refine of_iso ⟨f, g, hg, fun j => ?_⟩
      change List.Perm (if j = i then E.legs () else [])
        ((if j = i then D.legs () else []).map g)
      split_ifs
      · exact hl ()
      · exact List.Perm.nil)
    (fun D v _ _ hij => of_swapSlots (D.colourLegs i) v hij)
    (fun D v w hD hvw => of_ihx (D.colourLegs i) hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

/-- The kinds of the sites of `Jacobi.chordFrame`: a circle and `n` free colours. -/
abbrev frameKinds (n : ℕ) : Unit ⊕ Colour n → SiteKind :=
  Sum.elim (fun _ => SiteKind.circle) fun _ => SiteKind.asterisk

theorem frameKinds_inr (n : ℕ) (y : Colour n) :
    frameKinds n (Sum.inr y) = SiteKind.asterisk ∨
      (frameKinds n (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton (Colour n)) :=
  Or.inl rfl

/-- Gluing a diagram with coloured legs into the frame of the word `c`. -/
def frameGluing {n : ℕ} (c : Fin (2 * n) → Fin n) :
    TangleSpace k (colourKinds n) →ₗ[k] ClosedSpace k :=
  gluingPairing k (frameKinds n) (frameKinds_inr n) (of k (frameKinds n) (chordFrame c))

/-- The **strut** `s` in the completed space `B` of open Jacobi diagrams: the diagram of degree one
that consists of one edge and two univalent vertices. To put it in the place of every edge changes
nothing, by theorem `Jacobi.edgeMap_openStrut`. The open diagrams modulo the strut are the Jacobi
diagrams on a circle modulo one chord, by theorem `Jacobi.exists_algEquiv_openStrut`.

See more: cdm-vassiliev-book p.152
Convention: it is read in the completed space, as the series whose only term is the strut. -/
def openStrut : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.ofHomogeneous _ 1
    ⟨of k _ SmallDiagram.strut, of_mem_degreePart k _ SmallDiagram.strut⟩

/-- The part of degree `N` of a chord diagram of `n` chords with `β` in the place of each chord:
the sum over the ways of choosing for each chord the degree of a term of `β`, with `N` in all, the
two ways of joining each term to the two ends of its chord being averaged. -/
def substitutedChords (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    {n : ℕ} (c : Fin (2 * n) → Fin n) (N : ℕ) : ClosedSpace k :=
  ((2 : k) ^ n)⁻¹ • frameGluing k c
    (∑ d ∈ Finset.Nat.antidiagonalTuple n N,
      (List.ofFn fun i => atChord k i (GradedCompletion.component _ (d i) β)).prod)

/-- The linear map `Φ` of the completed space `A(S¹)` of Jacobi diagrams on the circle is the
**substitution of `β` for chords**, for a series `β` of connected open diagrams with two legs: it
keeps the filtration by degree, and a chord diagram goes to the sum of the diagrams obtained by
putting, in the place of each of its chords, a term of `β`, with its two legs at the two ends of
the chord.  It is Lescop's `χ ∘ Ψ ∘ χ⁻¹`, where `χ` is the symmetrization and `Ψ` puts `β` into the
edges of open diagrams, by `Jacobi.isPerChordSubstitution_iff_exists_edges`.  With `n` chords a word
`c` of length `2 n` in the `n` names of chords describes the diagram.  For `β = s + β'`, `s` the
strut, each chord is kept or replaced by a term of `β'`.  Every series `β` of diagrams with two legs
has exactly one such map (`Jacobi.exists_isPerChordSubstitution`,
`Jacobi.IsPerChordSubstitution.unique`).

See more: ohtsuki-problems-invariants p.60
Convention: the map is on `A(S¹)` before the one-term relation; the two placements of the legs of a term are averaged, legs in `B` being unordered; `β` is meant to be two-legged, and of any other series only the terms with two legs enter, the gluing vanishing on the others; existence and uniqueness are theorems. -/
def IsPerChordSubstitution
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) : Prop :=
  (∀ N, ∀ x ∈ GradedCompletion.degreeGE _ N, Φ x ∈ GradedCompletion.degreeGE _ N) ∧
  ∀ (n : ℕ) (c : Fin (2 * n) → Fin n)
    (h : ChordDiagram.IsCode fun _ : Fin 1 => List.ofFn fun p => (c p : ℕ))
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))),
    GradedCompletion.component _ n x =
        ofChordSpace k (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk _ h)) →
      (∀ d, d ≠ n → GradedCompletion.component _ d x = 0) →
        ∀ N, GradedCompletion.component _ N (Φ x) = substitutedChords k β c N

end Jacobi
