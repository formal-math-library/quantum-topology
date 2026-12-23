/-
Coloured homology with empty boxes is the Khovanov homology of the cable.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovBridge

/-!
# Empty boxes give the homology of the cable

With the identity tangle in every box the complex of a coloured diagram is the complex of the
crossings of the cable, so its homology, with the shifts by the signs of these crossings, is
Khovanov's homology of the cable oriented along the diagram.

## Main results

* `Diagram.PD.nonempty_colouredHomology_curlPow_zero_linearEquiv`: the comparison.
-/

open CategoryTheory BarNatan

noncomputable section

namespace Diagram

namespace PD

variable {P : PD} {o : P.Orientation}

/-- A crossing of a cable directed along the diagram has the sign of the crossing it replaces. -/
theorem sign_cable_eq_sign_cableTriple (m : P.Component → ℕ) (oE : (P.cable m).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) (c : (P.cable m).Crossing) :
    (P.cable m).sign oE c = P.sign o (P.cableTriple m c).1 := by
  unfold sign
  rw [hoE, hoE]
  rfl

/-- **With empty boxes** the coloured homology is the Khovanov homology of the cable. -/
theorem nonempty_colouredHomology_curlPow_zero_linearEquiv {k : ℕ} (e : P.Component ≃ Fin k)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (oE : (P.cable (colourMult e n)).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (colourMult e n) x.1).1, x.2)) (i q : ℤ) :
    Nonempty (boxedHomology e n hn cut (fun l => curlPow ℚ (n l) 0)
        (fun l => boundedAbove_curlPow ℚ (n l) 0) i q ≃ₗ[ℚ]
      KhovanovB.homology ℚ (P.cable (colourMult e n)) oE i q) := by
  obtain ⟨φ⟩ := nonempty_colouredHomology_identityBoxes (R := ℚ) e n hn cut i q
  obtain ⟨ψ⟩ := ArcDiagram.nonempty_homology_boundedAboveOperation_linearEquiv
    (P.cable (colourMult e n)) (ArcDiagram.isDrawable_ofPD _)
    (fun c => boundedAbove_crossingBracket ℚ ((P.cable (colourMult e n)).oddOver c))
    (i + cableNumNegative P o (colourMult e n))
    (q - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n))
  have hsign : ∀ u : ℤ, (Finset.univ.filter fun c : Fin (P.cable (colourMult e n)).numCrossings =>
      (P.cable (colourMult e n)).sign oE c = u) =
        Finset.univ.filter fun c : (P.cable (colourMult e n)).Crossing =>
          P.sign o (P.cableTriple (colourMult e n) c).1 = u := fun u =>
    Finset.filter_congr fun c _ => by rw [sign_cable_eq_sign_cableTriple _ oE hoE]
  have key : ∀ a b, a = i + (cableNumNegative P o (colourMult e n) : ℤ) →
      b = q - cableNumPositive P o (colourMult e n) +
        2 * (cableNumNegative P o (colourMult e n) : ℤ) →
      Nonempty (boxedHomology e n hn cut (fun l => curlPow ℚ (n l) 0)
        (fun l => boundedAbove_curlPow ℚ (n l) 0) i q ≃ₗ[ℚ]
          KhovanovB.bracketHomology ℚ (P.cable (colourMult e n)) a b) := by
    rintro a b rfl rfl
    exact ⟨φ.toLinearEquiv.trans ψ⟩
  exact key _ _ (by rw [hsign]; rfl) (by rw [hsign, hsign]; rfl)

end PD

end Diagram

end
