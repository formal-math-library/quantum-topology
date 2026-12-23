/-
Turaev genus zero and alternating diagrams: proof.
-/
import Canon.Diagram.TuraevGenus.Statements
import Canon.Lemmas.Diagram.ConnectSumAlternating
import Canon.Lemmas.TuraevGenus.RibbonGraph

/-!
# Turaev genus zero and alternating diagrams: proof
-/

namespace Diagram

namespace PD

/-- For a connected diagram the Turaev genus is the genus of the Turaev surface, it vanishes for
alternating diagrams, a prime diagram of genus zero is alternating, and the diagrams of genus zero
are the diagrammatic connected sums of alternating diagrams; proved.

Route: the source proves the version for links: the state circles of an alternating diagram bound
its regions (`Diagram.PD.hasMaxCircles_of_isAlternating`), and by its lemma on the all-`A` state a
link has an alternating projection to the Turaev surface.  Departure: that projection is another
diagram, so the converse for a given diagram is proved combinatorially.  The genus of the all-`A`
ribbon graph is the Turaev genus, its boundary circles being the all-`B` circles
(`Diagram.PD.genus_allARibbonGraph`).  Genus zero means `s_A + s_B = c + 2`
(`Diagram.PD.IsConnected.turaevGenus_eq_zero_iff_numCircles`), the equality case of the dual state
lemma, which is read on the signed Tait graph: the positive and the negative edges have additive
rank, so at every arc that is not alternating the graph separates and a second arc lies between the
same two regions (`Diagram.PD.IsPrime.isAlternating_of_numCircles_add`).  Cutting along such a pair
of arcs and induction give the connected sum (`Diagram.PD.HasMaxCircles.induction`), and a connected
sum of diagrams of genus zero has genus zero (`Diagram.PD.HasMaxCircles.connectSum`). -/
theorem turaevGenus_eq_zero_iff_proved (D : PD) (hc : D.IsConnected) :
    (0 ≤ D.turaevGenus ∧
      2 * D.turaevGenus =
        2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
          D.numCircles (fun _ : Fin D.numCrossings => true) ∧
      (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
      ∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
        ((D.allARibbonGraph χ hχ).genus : ℤ) = D.turaevGenus) ∧
      (D.IsAlternating → D.turaevGenus = 0) ∧
      (D.IsPrime → D.turaevGenus = 0 → D.IsAlternating) ∧
      (D.IsPrime → (D.turaevGenus = 0 ↔ D.IsAlternating)) ∧
      (D.turaevGenus = 0 ↔
        D.IsConnectedSumOf fun D' => D'.IsConnected ∧ D'.IsAlternating) := by
  have halt : D.IsAlternating → D.turaevGenus = 0 := fun ha =>
    hc.turaevGenus_eq_zero_iff_numCircles.2 (hasMaxCircles_of_isAlternating hc ha).numCircles_add
  have hprime : D.IsPrime → D.turaevGenus = 0 → D.IsAlternating := fun hp h0 =>
    hp.isAlternating_of_numCircles_add hc (hc.turaevGenus_eq_zero_iff_numCircles.1 h0)
  refine ⟨⟨D.turaevGenus_nonneg, hc.two_mul_turaevGenus, D.exists_isCheckerboardColouring,
    fun χ hχ => D.genus_allARibbonGraph hχ⟩, halt, hprime, fun hp => ⟨hprime hp, halt⟩,
    fun h0 => ?_, fun h => ?_⟩
  · exact HasMaxCircles.induction (motive := IsConnectedSumOf fun D' =>
        D'.IsConnected ∧ D'.IsAlternating)
      (fun _ h₁ h₂ => .of ⟨h₁, h₂⟩ (Iso.refl _)) (fun _ _ _ a b h₁ h₂ hi => .sum a b h₁ h₂ hi)
      ⟨hc, hc.turaevGenus_eq_zero_iff_numCircles.1 h0⟩
  · refine hc.turaevGenus_eq_zero_iff_numCircles.2 (HasMaxCircles.numCircles_add ?_)
    clear halt hprime hc
    induction h with
    | of h e => exact HasMaxCircles.of_iso e (hasMaxCircles_of_isAlternating h.1 h.2)
    | sum a b _ _ hi ih₁ ih₂ => exact HasMaxCircles.of_iso hi (ih₁.connectSum ih₂)

end PD

end Diagram
