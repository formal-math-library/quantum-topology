/-
Pivotality in the bordism bicategory from opened legs which are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.Build

/-!
# Pivotality from the opened legs

In the built data of the circle the closing half of a cut bubble is the time reversal of the
opening half.  So it is invertible with its reversal as inverse as soon as the opening half is
the class of a mapping cylinder.

## Main results

* `BordismPresentation.Model.firstLegOpen_eq`, `secondLegOpen_eq`: the opening halves as `ε†`
  followed by the whiskered cell which opens one cylinder.
* `BordismPresentation.Model.BuildInput.exists_iso_firstLegClose`,
  `BuildInput.exists_iso_secondLegClose`: the two Pivotality hypotheses of the assembly.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

section Normal

universe w v u₁

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The opening half on the first leg is `ε†`, then the cell which opens the first of the two
cylinders put before `m`, whiskered by `Δ`. -/
theorem firstLegOpen_eq :
    firstLegOpen D = D.epsilonDagger ≫ D.comul ◁ ((λ_ D.mul).inv ≫
      ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor D.muDagger (𝟙 (𝟙 D.obj))) ▷ D.mul) := by
  simp only [firstLegOpen, bicategoricalComp]
  bicategory

/-- The opening half on the second leg is `ε†`, then the cell which opens the second of the two
cylinders put before `m`, whiskered by `Δ`. -/
theorem secondLegOpen_eq :
    secondLegOpen D = D.epsilonDagger ≫ D.comul ◁ ((λ_ D.mul).inv ≫
      ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.muDagger) ▷ D.mul) := by
  simp only [secondLegOpen, bicategoricalComp]
  bicategory

end Normal

variable {m : ℕ} {X Y : CobBicat m}

/-- If the time reversal of a cell is a mapping cylinder, the cell is invertible with its
reversal as inverse. -/
theorem exists_iso_of_cellReverse_eq_ofDiffeo {f g : X ⟶ Y} {η : g ⟶ f}
    (p : CollarDiffeo (M := X.as) (N := Y.as) f g) (h : cellReverse η = Class.ofDiffeo p) :
    ∃ φ : g ≅ f, φ.hom = η ∧ φ.inv = cellReverse η := by
  refine ⟨(mapCyl p).symm, ?_, h.symm⟩
  rw [← cellReverse_cellReverse η, h]
  exact (cellReverse_mapCyl p).symm

namespace BuildInput

variable (I : BuildInput)

/-- If the opening half on the first leg is a mapping cylinder, the closing half is invertible
with its reversal as inverse. -/
theorem exists_iso_firstLegClose
    (h : ∃ p, firstLegOpen I.data = Class.ofDiffeo (M := circle) (N := circle) p) :
    ∃ φ : _ ≅ _, φ.hom = firstLegClose I.data ∧
      φ.inv = (cellReversal 1).rev (firstLegClose I.data) := by
  obtain ⟨p, hp⟩ := h
  exact exists_iso_of_cellReverse_eq_ofDiffeo (X := circleObj) (Y := circleObj) p
    ((CellReversal.rev_firstLegClose I.data (cellReversal 1) rfl rfl).trans hp)

/-- If the opening half on the second leg is a mapping cylinder, the closing half is invertible
with its reversal as inverse. -/
theorem exists_iso_secondLegClose
    (h : ∃ p, secondLegOpen I.data = Class.ofDiffeo (M := circle) (N := circle) p) :
    ∃ φ : _ ≅ _, φ.hom = secondLegClose I.data ∧
      φ.inv = (cellReversal 1).rev (secondLegClose I.data) := by
  obtain ⟨p, hp⟩ := h
  exact exists_iso_of_cellReverse_eq_ofDiffeo (X := circleObj) (Y := circleObj) p
    ((CellReversal.rev_secondLegClose I.data (cellReversal 1) rfl rfl).trans hp)

end BuildInput

end BordismPresentation.Model
