/-
Codes with s_A + s_B = n + 2 are built from alternating codes by connected sums.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.TuraevGenus.Separation

/-!
# Connected sums of alternating codes and the equality `s_A + s_B = n + 2`

For a connected code with `n` crossings `s_A + s_B ≤ n + 2`.  A connected alternating code reaches
the bound, and a connected sum reaches it exactly when both summands do.  Conversely a code that
reaches the bound is alternating or is not prime, so it is a connected sum of two smaller codes
that reach it.

* `Diagram.PD.HasMaxCircles`: connected, with `s_A + s_B = n + 2`.
* `Diagram.PD.hasMaxCircles_of_isAlternating`, `Diagram.PD.HasMaxCircles.connectSum`,
  `Diagram.PD.HasMaxCircles.of_iso`: the bound is reached by connected alternating codes and kept
  by connected sums and relabellings.
* `Diagram.PD.HasMaxCircles.induction`: every code that reaches the bound is obtained in this way.
-/

namespace Diagram

namespace PD

/-- A connected code with `n` crossings whose all-`A` and all-`B` states have together `n + 2`
circles, the largest possible number. -/
structure HasMaxCircles (D : PD) : Prop where
  isConnected : D.IsConnected
  numCircles_add :
    D.numCircles (fun _ => false) + D.numCircles (fun _ => true) = D.numCrossings + 2

variable {D D' D₁ D₂ : PD}

/-- The conditions on a relabelled code are those on the code. -/
theorem HasMaxCircles.of_iso (h : D.Iso D') (hD : D'.HasMaxCircles) : D.HasMaxCircles := by
  obtain ⟨e, r, hi⟩ := (iso_iff D D').1 h
  have h1 := (D'.isConnected_iff_numPieces_add_loops.1 hD.isConnected)
  refine ⟨D.isConnected_iff_numPieces_add_loops.2 ?_, ?_⟩
  · rw [hi.numPieces_eq, hi.1]; exact h1
  · have hA := hi.numCircles_eq fun _ => false
    have hB := hi.numCircles_eq fun _ => true
    have hn := hi.numCrossings_eq
    have := hD.numCircles_add
    omega

/-- A connected alternating code reaches the bound: its state circles bound its regions. -/
theorem hasMaxCircles_of_isAlternating (hc : D.IsConnected) (ha : D.IsAlternating) :
    D.HasMaxCircles := by
  refine ⟨hc, ?_⟩
  have h := ha.numCircles_stateOf_add D.isPlanar hc
  rw [LinkPoly.stateOf_empty, LinkPoly.stateOf_univ, Fintype.card_fin] at h
  exact h

/-- A connected sum of two codes that reach the bound reaches it. -/
theorem HasMaxCircles.connectSum {a : D₁.Dart} {b : D₂.Dart} (h₁ : D₁.HasMaxCircles)
    (h₂ : D₂.HasMaxCircles) : (D₁.connectSum a D₂ b).HasMaxCircles := by
  refine ⟨isConnected_connectSum h₁.isConnected h₂.isConnected, ?_⟩
  have h := numCircles_connectSum_const_add (a := a) (b := b)
  have hn : (D₁.connectSum a D₂ b).numCrossings = D₁.numCrossings + D₂.numCrossings := rfl
  have e1 := h₁.numCircles_add
  have e2 := h₂.numCircles_add
  omega

/-- If a connected sum of two connected codes reaches the bound, both summands do. -/
theorem HasMaxCircles.of_connectSum {a : D₁.Dart} {b : D₂.Dart}
    (h : (D₁.connectSum a D₂ b).HasMaxCircles) (h₁ : D₁.IsConnected) (h₂ : D₂.IsConnected) :
    D₁.HasMaxCircles ∧ D₂.HasMaxCircles := by
  have h0 := numCircles_connectSum_const_add (a := a) (b := b)
  have hn : (D₁.connectSum a D₂ b).numCrossings = D₁.numCrossings + D₂.numCrossings := rfl
  have e := h.numCircles_add
  have b1 := h₁.numCircles_add_numCircles_le
  have b2 := h₂.numCircles_add_numCircles_le
  exact ⟨⟨h₁, by omega⟩, ⟨h₂, by omega⟩⟩

/-- **A code that reaches the bound is a connected sum of alternating codes.**  A property of
codes that holds for the connected alternating codes and passes from two codes to a relabelling
of a connected sum of them holds for every connected code with `s_A + s_B = n + 2`. -/
theorem HasMaxCircles.induction {motive : PD → Prop}
    (of : ∀ D : PD, D.IsConnected → D.IsAlternating → motive D)
    (sum : ∀ (D D₁ D₂ : PD) (a : D₁.Dart) (b : D₂.Dart), motive D₁ → motive D₂ →
      D.Iso (D₁.connectSum a D₂ b) → motive D)
    (h : D.HasMaxCircles) : motive D := by
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases ha : D.IsAlternating
    · exact of D h.isConnected ha
    · have hp : ¬ D.IsPrime := fun hp =>
        ha (hp.isAlternating_of_numCircles_add h.isConnected h.numCircles_add)
      obtain ⟨D₁, D₂, a, b, c₁, c₂, p₁, p₂, hi⟩ :=
        exists_iso_connectSum_of_not_isPrime h.isConnected hp
      obtain ⟨m₁, m₂⟩ := (HasMaxCircles.of_iso hi h).of_connectSum c₁ c₂
      obtain ⟨e, r, hi'⟩ := (iso_iff _ _).1 hi
      have hsum : D₁.numCrossings + D₂.numCrossings = D.numCrossings := hi'.numCrossings_eq
      exact sum D D₁ D₂ a b (ih _ (by omega) m₁ rfl) (ih _ (by omega) m₂ rfl) hi.symm

end PD

end Diagram
