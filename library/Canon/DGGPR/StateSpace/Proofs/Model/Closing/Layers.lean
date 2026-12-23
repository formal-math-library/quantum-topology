/-
Stacking of the layers of a closing.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Figures

/-!
# The layers of a closing

The drawing of a closing has four layers below its middle height and one above.  Any five
diagrams, between any rows, stack in this way.

## Main results

* `FieldTheoryResults.DGGPR.exists_layers`: the figure and the value of the stack.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat
open DefectTQFT.HandlebodyModel (layerMap differentiable_layerMap)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C]

/-- A layer of a layer is a layer. -/
theorem map_layerMap_layerMap (F : Figure C) (a b c d : ℝ) :
    (F.map (layerMap c d)).map (layerMap a b) = F.map (layerMap (a + b * c) (b * d)) := by
  rw [Figure.map_map (differentiable_layerMap c d) (differentiable_layerMap a b)]
  congr 1
  funext p
  simp only [Function.comp_apply, layerMap]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  ring

/-- A squeeze is a layer. -/
theorem squeeze_eq_layerMap (top : Bool) : squeeze top = layerMap (level top / 2) (1 / 2) := by
  funext p
  simp only [squeeze, layerMap]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  ring

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Five layers** stack to a diagram with their figures at their heights and the composite of
their values. -/
theorem exists_layers (hθ : IsRibbon θ) {E P Q M M' Z : Boundary C} (hE : E.IsCentred)
    (hP : P.IsCentred) (hQ : Q.IsCentred) (hM : M.IsCentred) (hN : M'.IsCentred)
    (hZ : Z.IsCentred) (D₁ : Diagram E P) (S : Diagram P Q) (L : Diagram Q M)
    (D₄ : Diagram M M') (D₅ : Diagram M' Z) :
    ∃ H : Diagram E Z,
      H.figure = D₁.figure.map (layerMap 0 (1 / 4)) ⊔
        (S.figure.map (layerMap (1 / 4) (1 / 8)) ⊔
          (L.figure.map (layerMap (3 / 8) (1 / 16)) ⊔
            D₄.figure.map (layerMap (7 / 16) (1 / 16)))) ⊔
        D₅.figure.map (layerMap (1 / 2) (1 / 2)) ∧
      H.presentedVal hθ hE hZ = (D₁.presentedVal hθ hE hP ≫ S.presentedVal hθ hP hQ ≫
        L.presentedVal hθ hQ hM ≫ D₄.presentedVal hθ hM hN) ≫
          D₅.presentedVal hθ hN hZ := by
  obtain ⟨U, hU⟩ := L.exists_isStack D₄
  obtain ⟨V, hV⟩ := S.exists_isStack U
  obtain ⟨T, hT⟩ := D₁.exists_isStack V
  obtain ⟨H, hH⟩ := T.exists_isStack D₅
  refine ⟨H, ?_, by rw [hH.presentedVal_eq hθ hE hN hZ, hT.presentedVal_eq hθ hE hP hN,
    hV.presentedVal_eq hθ hP hQ hN, hU.presentedVal_eq hθ hQ hM hN]⟩
  have hfig : ∀ {A B B' : Boundary C} {F : Diagram A B} {F' : Diagram B B'}
      {F'' : Diagram A B'}, F.IsStack F' F'' → F''.figure =
        F.figure.map (layerMap 0 (1 / 2)) ⊔ F'.figure.map (squeeze true) := fun h => by
    rw [show layerMap 0 (1 / 2) = squeeze false by simp [squeeze_eq_layerMap, level]]
    exact Prod.ext h.1 h.2
  rw [hfig hH, hfig hT, hfig hV, hfig hU]
  simp only [Figure.map_sup, squeeze_eq_layerMap true, map_layerMap_layerMap, level, if_true]
  norm_num

end FieldTheoryResults.DGGPR

end
