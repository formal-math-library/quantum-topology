/-
The regular images of the square right of the cut, as oriented members.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SaddleMembers

/-!
# The regular members beside a saddle

Every image of the square right of the cut is carried by moving the heights to a member which
stands still, so it is joined to a degenerate member among the oriented bordisms.

## Main results

* `FusionFieldTheory.Extension.exists_π₀_mk_rightSquare_member`: **the square right of the cut.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Sites.Exchange
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

/-- A natural map keeps components of images. -/
private theorem π₀_mk_map_app_eq {A B : Local.Diagram 2} (c : A ⟶ B) {d d₁ d' : Local.Index 2}
    {f : d ⟶ d'} {g : d₁ ⟶ d'} {x : (A.obj d) _⦋0⦌} {y : (A.obj d₁) _⦋0⦌}
    (h : SSet.π₀.mk ((A.map f).app (op ⦋0⦌) x) = SSet.π₀.mk ((A.map g).app (op ⦋0⦌) y)) :
    SSet.π₀.mk ((B.map f).app (op ⦋0⦌) ((c.app d).app (op ⦋0⦌) x)) =
      SSet.π₀.mk ((B.map g).app (op ⦋0⦌) ((c.app d₁).app (op ⦋0⦌) y)) := by
  have hn : ∀ {d d' : Local.Index 2} (f : d ⟶ d') (y : (A.obj d) _⦋0⦌),
      (B.map f).app (op ⦋0⦌) ((c.app d).app (op ⦋0⦌) y) =
        (c.app d').app (op ⦋0⦌) ((A.map f).app (op ⦋0⦌) y) := fun f y ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality f) (op ⦋0⦌)) y).symm
  rw [hn, hn]
  exact (SSet.mapπ₀_mk (c.app d') _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk (c.app d') _))

/-- A member of the saddles with an edge to one which stands still is, oriented and under maps of
labels, joined to a degenerate member. -/
theorem exists_π₀_mk_oriented_of_edge {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m')
    {x : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m (cellIndex 1 1))) _⦋0⦌}
    {x' : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex 1 1))) _⦋0⦌}
    (hx : (Generation.saddleSub.toDiagram.map (labelIndex φ (cellIndex 1 1))).app (op ⦋0⦌) x = x')
    (E : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex 1 1))) _⦋1⦌)
    (d : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex 1 0))) _⦋0⦌)
    (h₁ : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex 1 1))).δ 1 E = x')
    (h₀ : (Generation.saddleSub.toDiagram.obj (Local.Index.mk m' (cellIndex 1 1))).δ 0 E =
      (Generation.saddleSub.toDiagram.map (secondIndex m' 1
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d) :
    ∃ d₀, SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (labelIndex φ (cellIndex 1 1))).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌) x)) =
      SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap m' (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) := by
  have hθ : secondIndex m' 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) =
      cellMap m' (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl))
  refine ⟨(saddleOriented.app _).app (op ⦋0⦌) d, ?_⟩
  rw [← hθ]
  exact π₀_mk_map_app_eq saddleOriented
    ((congrArg SSet.π₀.mk hx).trans (SSet.π₀.sound (SSet.Edge.mk E h₁ h₀)))

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j : Fin 2)

/-- **Images of the square right of the cut** are joined to degenerate members. -/
theorem exists_π₀_mk_rightSquare_member (φ : twoLabel ⟶ oneLabel) :
    ∃ d₀, SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (labelIndex φ (cellIndex 1 1))).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
          (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id (rightLabels j)))) =
      SSet.π₀.mk (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d₀) := by
  refine exists_π₀_mk_oriented_of_edge φ
    (map_label_rightSquare (f' := fun i ↦ (rightLabels j i).bind (labelFun φ)) φ fun _ ↦ rfl)
    (rightSquare hv j progress rightLines le_rightLines OrderHom.id
      (fun i ↦ (rightLabels j i).bind (labelFun φ)))
    (rightSquare hv j (atEnd 0) rightLines le_rightLines (OrderHom.const _ 0)
      (fun i ↦ (rightLabels j i).bind (labelFun φ)))
    (map_simplex_rightSquare _ fun x ↦ progress_map 1 x) ?_
  exact (map_simplex_rightSquare _ fun x ↦ progress_map 0 x).trans
    (map_second_rightSquare_end _).symm

end FusionFieldTheory.Extension
