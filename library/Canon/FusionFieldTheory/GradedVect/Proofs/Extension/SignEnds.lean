/-
The ends of the elbows in the rows of a sign are idle.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignElbows

/-!
# The ends of the elbows of a sign

The far end of the elbow in a row of a sign has no sheet, so its curve is the image of itself along
the map of one label through no label.  A boundary from the unit to the unit there, with such a
pin, is the image of an endomorphism of the unit over no label, so it is the identity up to
isomorphism.

## Main results

* `FusionFieldTheory.Extension.labelCut_signEnd`: the curve of the end of an elbow.
* `FusionFieldTheory.Extension.nonempty_iso_id_of_noLabel_boundary`: **boundaries at no sheet.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (saddleSub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites.Exchange (labelIndex firstIndex secondIndex labelFun rightSquare
  rightMember sideSign abs_sideSign_le atStart map_first_rightSquare_one map_label_rightMember)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension

variable {v : Fin 2 → Fin 2 → ℝ} (hv : LinearIndependent ℝ v) (j i : Fin 2)

/-- The curve at the far end of the second component of a row right of the cut, when the sheet
there has no label in it, is fixed by every map of one label. -/
theorem labelCut_signEnd (g : oneLabel ⟶ oneLabel) {f : Fin 3 → Option (Fin 2)}
    (hf : (f 2).bind (labelFun sndLabel) = none) :
    let c := cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (labelCut sndLabel
      ((rowCurves 2 1).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
        ((saddleSub.toDiagram.map (secondIndex 2 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app
          (op ⦋0⦌) (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f)))))
    labelCut g c = c := by
  intro c
  let β := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  let x₁ := rightMember hv (sideSign 0 j) (abs_sideSign_le j) (atStart 0) OrderHom.id
    fun _ ↦ f 2
  let x₀ := rightMember hv (sideSign 0 j) (abs_sideSign_le j) (atStart 0) OrderHom.id
    fun _ ↦ (none : Option (Fin 1))
  have hmap : cellMap 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌) =
      firstIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0 :=
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun q ↦ by fin_cases q <;> rfl))
  have hc : c = (rowCurves 1 0).app (op ⦋0⦌) ((saddleOriented.app _).app (op ⦋0⦌)
      ((saddleSub.toDiagram.map (secondIndex 1 0 β)).app (op ⦋0⦌) x₀)) := by
    refine (labelCut_cutsAt sndLabel _ _).symm.trans (Eq.trans (congrArg (labelCut sndLabel) ?_)
      (labelCut_rowCurves_secondRow sndLabel i x₁
        (map_label_rightMember sndLabel fun _ ↦ hf.symm) rfl))
    let y := (saddleSub.toDiagram.map (secondIndex 2 1 β)).app (op ⦋0⦌)
      (rightSquare hv j (atStart 0) rightLines le_rightLines OrderHom.id f)
    have h := app_comp_eq (rowCurves_map 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
      ((saddleOriented.app _).app (op ⦋0⦌) y)
    rw [hmap] at h
    have h' := app_comp_eq (saddleOriented.naturality
      (firstIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0)) y
    refine h.symm.trans (congrArg ((rowCurves 2 0).app (op ⦋0⦌)) (h'.symm.trans
      (congrArg ((saddleOriented.app _).app (op ⦋0⦌)) ?_)))
    refine (app_comp_eq ((saddleSub.toDiagram.map_comp _ _).symm.trans ((congrArg
      saddleSub.toDiagram.map ?_).trans (saddleSub.toDiagram.map_comp
        (firstIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 1) (secondIndex 2 0 β)))) _).trans
          (congrArg ((saddleSub.toDiagram.map (secondIndex 2 0 β)).app (op ⦋0⦌))
            (map_first_rightSquare_one rfl rfl))
    exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun q ↦ by fin_cases q <;> rfl))
  rw [hc]
  exact labelCut_rowCurves_secondRow g i x₀ (map_label_rightMember g fun _ ↦ rfl) rfl

variable {F : Local.Diagram 1} {M : Local.Diagram 2}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {U : ∀ m : SegalGamma, LabelBicat hM m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hM g).obj (U m) = U m')
  {u : ∀ m : ℕ, levelPoint (pinned (labelCells M m)) 0}
  (huN : ∀ {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m'), labelPin g (u m) = u m')

include hU huN in
/-- **A boundary from the unit to the unit at a curve and a pin which come from no label is the
identity up to isomorphism.** -/
theorem nonempty_iso_id_of_noLabel_boundary (t : oneLabel ⟶ noLabel) (z : noLabel ⟶ oneLabel)
    {c : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌} (hc : labelCut (t ≫ z) c = c)
    {x : levelPoint (pinned (labelCells M 1)) 0} (hx : labelPin (t ≫ z) x = x)
    {f : U oneLabel ⟶ U oneLabel} (hf : IsBoundary W (u 1) c x f.edge) :
    Nonempty (f ≅ 𝟙 _) := by
  let f₀ : U noLabel ⟶ U noLabel := (labelHom hM t (hU t) (hU t)).obj f
  have hf₁ : IsBoundary W (u 1) c x ((labelHom hM z (hU z) (hU z)).obj f₀).edge := by
    have h := (hf.map_label t).map_label z
    rw [huN, huN, labelCut_labelCut rfl, hc, labelPin_labelPin rfl, hx] at h
    refine (congrArg (IsBoundary W (u 1) c x) ?_).mpr h
    exact (edge_labelHom hM z _ _ f₀).trans (congrArg (mapPoint _) (edge_labelHom hM t _ _ f))
  rw [hf.eq hf₁]
  exact (unique_cell_gammaZero hM f₀ (𝟙 _)).1.map fun e ↦
    (labelHom hM z (hU z) (hU z)).mapIso e ≪≫ labelHomId hM z (hU z)

end FusionFieldTheory.Extension
