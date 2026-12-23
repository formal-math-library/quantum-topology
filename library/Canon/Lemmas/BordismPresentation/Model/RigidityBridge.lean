/-
Rigidity from Frobeniusators which are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.Build

/-!
# Rigidity from mapping cylinders

Time reversal inverts every mapping cylinder.  So a 2-cell of the bordism bicategory which is the
mapping cylinder of an isomorphism of bordisms is invertible with its reversal as inverse, as the
Rigidity relations ask of both Frobeniusators.

## Main results

* `BordismPresentation.Model.exists_iso_of_eq_ofDiffeo`: the invertibility.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

/-- A mapping cylinder is invertible, and its inverse is its time reversal. -/
theorem exists_iso_of_eq_ofDiffeo {m : ℕ} {X Y : CobBicat m} {f g : X ⟶ Y} {a : f ⟶ g}
    (h : ∃ p : CollarDiffeo (M := X.as) (N := Y.as) f g, a = Class.ofDiffeo p) :
    ∃ φ : f ≅ g, φ.hom = a ∧ φ.inv = (cellReversal m).rev a := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨mapCyl p, rfl, (cellReverse_mapCyl p).symm⟩

end BordismPresentation.Model
