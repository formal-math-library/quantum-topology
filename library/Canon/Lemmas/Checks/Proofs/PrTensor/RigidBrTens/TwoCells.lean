/-
Adjoints of the 2-morphisms of a space presented as the cp-rigid braided tensor categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.LoopDetection

/-!
# Adjoints of the 2-morphisms of `RigidBrTens`

* `BraidedDualizability.RigidSpace.exists_adjunctions_twoLabel`: labelled 2-morphisms have
  adjoints.
* `BraidedDualizability.RigidSpace.admitsAdjointCells_two`: so have all 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

universe v u

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor
open scoped Bicategory

namespace BraidedDualizability.RigidSpace

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsRigidBrTens)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

include hS

/-- The labelled 2-morphisms of a presented `RigidBrTens` have both adjoints. -/
theorem exists_adjunctions_twoLabel {X Y : S.Obj}
    {i j : (twoLabels P X Y).Bicat (twoComparison P X Y)} (f : i ⟶ j) :
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) := by
  obtain ⟨⟨g, -, h⟩, g', -, h'⟩ := RigidField.exists_adjunctions_two P (twoComparison P X Y)
    (fun F ↦ hS.2.2.2 F) hS (fun _ hM ↦ hM) X.2 Y.2 f ((twoLabels P X Y).label _ f).2
  exact ⟨⟨g, h⟩, g', h'⟩

include P in
/-- **The 2-morphisms of a presented `RigidBrTens` have adjoints.** -/
theorem admitsAdjointCells_two : AdmitsAdjointCells ((A.obj (1 : ℕ)).cells 2) :=
  admitsAdjointCells_two_of_twoBicat P fun F ↦
    exists_adjunctions_twoBicat P (fun f ↦ exists_adjunctions_twoLabel hS P f) F

end BraidedDualizability.RigidSpace
