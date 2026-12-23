import Canon.CobordismGeneral.Values.Proofs.Classes.FirstFamily
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapClasses

/-!
# The regular boxes of the old data with the boundary of the cube

Read in the last two directions, a face of the cube times old data is the face of the old data.
So old data with the boundary of the cube have regular boxes as soon as their faces over the two
regular boxes of the pair have no critical points.

## Main results

* `CobordismGeneral.Values.lastFace_toLastTwo_cubeSide`
* `CobordismGeneral.Values.hasRegularBoxes_cubeSide`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation (cubeOld lastFace)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {t : LowerSet (Local.Face 1 Local.pairIndex)}

/-- Read in the last two directions, a face keeps its last part. -/
theorem lastFace_toLastTwo_cubeSide {s : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t) :
    ∀ (j : ℕ) {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part s).toDiagram.obj d).obj l),
    lastFace j (Local.face (((toLastTwo j (cubeSide hst j)).app d).app l z).1) = Local.face z.1
  | 0, _, _, _ => rfl
  | j + 1, _, _, z => lastFace_toLastTwo_cubeSide hst j z

section

open Simplicial

variable {j : ℕ} {X : Local.Diagram (j + 2)} {R V : Local.Sub X}

/-- A face over one of the two regular boxes of the old data. -/
def IsOverRegularBox (G : Local.Face 1 (Generation.cubePairIndex j)) : Prop :=
  lastFace j G ≤ Local.embFace (q := Local.unitIndex)
      (Local.boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 Local.unitIndex) ∨
    lastFace j G ≤ Local.embFace (q := Local.unitIndex)
      (Local.boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 Local.unitIndex)

/-- **Regular boxes from the faces over them.** -/
theorem hasRegularBoxes_cubeSide (h : R ≤ V) (u : (Local.part (cubeOld j)).toDiagram ⟶ V.toDiagram)
    (hmem : ∀ {d : Local.Index (j + 2)} (z : ((Local.part (cubeOld j)).toDiagram.obj d) _⦋0⦌),
      IsOverRegularBox (Local.face z.1) → R.Mem ((u.app d).app (op ⦋0⦌) z).1) :
    HasRegularBoxes
      (toLastTwo j (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫ u))
      (Functor.whiskerLeft (lastTwo j) (Local.Sub.homOfLE h)) := by
  refine hasRegularBoxes_whiskerLeft_homOfLE h _ fun α β hf hαβ ↦ hmem _ ?_
  have e := lastFace_toLastTwo_cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j
    (d := Local.Index.mk 1 (cellIndex 1 1)) (l := op ⦋0⦌) ⟨pairFace α β, hf⟩
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ((e.trans ((congrArg Local.face hl).trans
      (Local.face_faceHom_comp _ _ gl))).le.trans (Local.embFace_mono _ _ (Local.le_topFace _)))
  · exact Or.inr ((e.trans ((congrArg Local.face hr).trans
      (Local.face_faceHom_comp _ _ gr))).le.trans (Local.embFace_mono _ _ (Local.le_topFace _)))

end

end CobordismGeneral.Values
