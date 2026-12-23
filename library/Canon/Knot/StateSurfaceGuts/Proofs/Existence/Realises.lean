/-
The chords of a disc system realised by the sections of a fibred submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal

/-!
# Realisation of the chords

A normal submanifold realises the chords of a disc system when a component of its section can be
chosen for each chord, and one for each disc of a cylinder, joined in the balls as the partners
and the cylinders are.  Components need not be unique: a side of a polygon may also carry a
parallel strip, which holds the gap of a facial chord unless all chords joined to it have single
partners.

## Main definitions

* `SkeinStructure.Guts.Realises`.
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The submanifold `C` realises the chords of `D`: components of its sections are chosen for the
chords and for the cylinders, those of partners and of consecutive discs in one region, the gaps
of facial chords in theirs. -/
def Realises (D : DiscSystem P m) (C : Set X) : Prop :=
  ∃ a : D.Chord → closedBall (0 : ℂ) 1,
    (∀ c ∈ D.chords, c.fst ∈ D.meetingEdges C c.disc (a c) ∧
      c.snd ∈ D.meetingEdges C c.disc (a c)) ∧
    (∀ c ∈ D.chords, a c.swap ∈ connectedComponentIn (D.middleTrace C c.disc) (a c)) ∧
    (∀ c ∈ D.chords, (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc →
      range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) (a c)) ∧
    (∀ c ∈ D.chords, ∀ d ∈ D.chords, ∀ b b', DiscSystem.Partner c b d b' →
      D.side d.disc b' (a d) ∈ D.region C (D.side c.disc b (a c))) ∧
    ∀ γ, D.IsCylinder γ → ∃ z : ℤ → closedBall (0 : ℂ) 1,
      (∀ n, D.polygon γ n ⊆ D.meetingEdges C (γ n).1 (z n)) ∧
      (∀ n, D.side (γ (n + 1)).1 (!(γ (n + 1)).2) (z (n + 1)) ∈
        D.region C (D.side (γ n).1 (γ n).2 (z n))) ∧
      ∀ n, ∀ j ∈ D.polygon γ n, ∀ k ∈ D.polygon γ n, ∀ h : j ≠ k,
        (⟨(γ n).1, j, k, h⟩ : D.Chord) ∈ D.chords →
        (∀ d, D.Joined ⟨(γ n).1, j, k, h⟩ d → ∀ b, (DiscSystem.partners d b).Subsingleton) →
        a ⟨(γ n).1, j, k, h⟩ ∈ connectedComponentIn (D.middleTrace C (γ n).1) (z n)

end SkeinStructure.Guts

end
