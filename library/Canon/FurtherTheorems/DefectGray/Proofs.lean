/-
The Gray category with duals of a defect theory is linear.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevComp
import Canon.Lemmas.DefectTQFT.Gray.DualsOfPieces
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.Slide.HalfTurn
import Canon.Lemmas.FurtherTheorems.DefectGray.SphereIso
import Canon.FurtherTheorems.DefectGray.Statements

/-!
# The Gray category with duals of a defect theory is linear

## Main results

* `FurtherTheorems.DefectGray.tZ_isLinear_proved`.
-/

noncomputable section

namespace FurtherTheorems.DefectGray

open CategoryTheory DefectTQFT

universe v u

/-- The Gray category with duals of a defect theory of dimension three is linear.

Route: the 3-morphisms are the values of the theory on spheres. The theory sends disjoint unions of
spheres to tensor products, so the compositions of 3-morphisms, which are its values on balls
without smaller balls, are linear in each argument (`Presentation.cellOperations`,
`FurtherTheory.GrayRealisation.isLinear`); the equations between these balls give the laws of a Gray
category (`Presentation.isCoherent`) and those of its duals
(`DualPresentation.isLinearGrayCategoryWithDuals_of`). Departure: a reading and representing
diagrams are constructed (`exists_adjacencyReading`, `nonempty_dualPresentation`). -/
theorem tZ_isLinear_proved (k : Type v) [Field k] (D : DefectTQFT.DefectData.{u} 3) :
    Nonempty (AdjacencyReading D) ∧ ∀ A : AdjacencyReading D,
      Nonempty (DualPresentation A) ∧
        ∀ (P : DualPresentation A) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided],
          (∀ {a b} {f g : (P.dualOperations Z).Hom₁ a b} (X Y : (P.dualOperations Z).Hom₂ f g),
            ∃ S : DefectObj D, Nonempty (S ≅ decoratedSphere X Y) ∧
              ModuleCat.of k ((P.dualOperations Z).Hom₃ X Y) = Z.obj S) ∧
          (P.dualOperations Z).IsLinearGrayCategory ∧
            (P.dualOperations Z).IsLinearGrayCategoryWithDuals := by
  refine ⟨exists_adjacencyReading D, fun A => ⟨nonempty_dualPresentation A, fun P Z _ => ?_⟩⟩
  have hP := P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph
  exact ⟨fun X Y => ⟨P.sphere X Y, nonempty_iso_decoratedSphere (P.sphereChart X Y), rfl⟩,
    Presentation.isLinearGrayCategory_operations hP Z,
    P.isLinearGrayCategoryWithDuals_of hP (fun X Y => P.coevBall_comp X Y)
      (fun hB _ _ _ _ X Y => P.isTurnedShell_mate hB X Y) Z⟩

end FurtherTheorems.DefectGray

end
