/-
The bordisms of a presentation.
-/
import Canon.DefectTQFT.Gray.Evaluation
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Gray.BordismsCoherent
import Canon.Lemmas.DefectTQFT.Gray.Builder.Realisation
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# The operations of a presentation

The operations of a presentation are those that a theory gives to its Gray bordisms. So the
equations between these bordisms make the operations a linear Gray category.

## Main results

* `DefectTQFT.Presentation.isLinearGrayCategory_operations`.
-/

open CategoryTheory

noncomputable section

universe v u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- Coherent bordisms of a presentation give a linear Gray category for every theory. -/
theorem Presentation.isLinearGrayCategory_operations {P : Presentation glyph}
    (h : P.grayBordisms.IsCoherent) {k : Type v} [Field k]
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    (P.cellOperations Z).IsLinearGrayCategory :=
  (h.operations (Z := Z)).isLinearGrayCategory

end DefectTQFT
