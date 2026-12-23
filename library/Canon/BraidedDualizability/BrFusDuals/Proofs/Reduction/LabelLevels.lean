/-
Adjoints in the homotopy bicategories of a presented space from adjoints of labels.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsReach
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsThree
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedLevels

/-!
# Adjoints from labels

The three homotopy bicategories of a presented space receive the bicategories of its labels,
and each 1-morphism between labelled objects is isomorphic to a labelled one.

## Main results

* `BraidedDualizability.oneComparison`, `twoComparison`, `threeComparison`
* `BraidedDualizability.exists_adjunctions_oneBicat`, `exists_adjunctions_twoBicat`: adjoints of
  labels give adjoints between labelled objects.
-/

universe v u

open CategoryTheory

namespace BraidedDualizability

open HigherCat HigherCat.NUpleSimplicialSpace PrTensor Reading
open scoped Bicategory

/-- The comparison of a complete 2-fold space with its homotopy bicategory, at a named length of
indices. -/
noncomputable abbrev Reading.markedComparisonTwo {X : NUpleSimplicialSpace.{v} 2}
    (hX : IsCompleteNFoldSegal X) : Comparison (n := 0) hX (levelHomotopyBicatTwo hX.1.1) :=
  markedComparison (n := 0) hX

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)

/-- The comparison of a presented space with its homotopy bicategory of 1- and 2-morphisms. -/
noncomputable abbrev oneComparison : Comparison P.complete (OneBicat P) :=
  markedComparison P.complete

/-- The comparison one level down, between two labelled objects. -/
noncomputable abbrev twoComparison (X Y : S.Obj) :
    Comparison (isComplete_oneHom P X Y) (TwoBicat P X Y) :=
  markedComparison (isComplete_oneHom P X Y)

/-- The comparison two levels down, between two labelled 1-morphisms. -/
noncomputable abbrev threeComparison {X Y : S.Obj} (C D : S.One X Y) :
    Comparison (n := 0) (isComplete_twoHom P C D) (ThreeBicat P C D) :=
  markedComparisonTwo (isComplete_twoHom P C D)

/-- Adjoints of labelled 1-morphisms give those of all 1-morphisms between labelled objects. -/
theorem exists_adjunctions_oneBicat
    {X Y : S.Obj} (h : ∀ f : (⟨X⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶ ⟨Y⟩,
      (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f))
    (F : oneBicatObj P X ⟶ oneBicatObj P Y) :
    (∃ G, Nonempty (F ⊣ G)) ∧ ∃ G, Nonempty (G ⊣ F) :=
  (oneLabels P).exists_adjunctions (oneComparison P) (essSurj_markedHom P.complete)
    (exists_iso_oneLabel P) (i := X) (j := Y) h F

/-- Adjoints of labelled 2-morphisms give those of all 2-morphisms between labelled ones. -/
theorem exists_adjunctions_twoBicat {X Y : S.Obj}
    {C D : S.One X Y} (h : ∀ f : (⟨C⟩ : (twoLabels P X Y).Bicat (twoComparison P X Y)) ⟶ ⟨D⟩,
      (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f))
    (F : twoBicatObj P C ⟶ twoBicatObj P D) :
    (∃ G, Nonempty (F ⊣ G)) ∧ ∃ G, Nonempty (G ⊣ F) :=
  (twoLabels P X Y).exists_adjunctions (twoComparison P X Y)
    (essSurj_markedHom (isComplete_oneHom P X Y)) (exists_iso_twoLabel P) (i := C) (j := D) h F

end BraidedDualizability
