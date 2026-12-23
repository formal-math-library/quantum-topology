import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Turn
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.TurningPair
import Canon.Lemmas.RibbonDiagram.CouponArrows
import Canon.Lemmas.RibbonDiagram.ZeroColour
import Canon.Lemmas.TensorCat.Shimizu.ImageClosed

/-!
# The coupon by which a red edge turns blue

A red edge turns blue beside a blue edge of a projective colour when a coupon is put on that edge.

## Main definitions

* `DGGPR.turned`: the expression with the coupon.

## Main results

* `DGGPR.strandColours_turned`, `DGGPR.exists_arrow_turned`: its colours and its coupon.
* `DGGPR.exists_comp_bottomLegs`: the coupon gives the integral.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB
open Lyubashenko (bottomRow bottomLegs powPoint)

noncomputable section

universe v u

namespace DGGPR

open LabelColour

/-- The colours of an expression that is continued to the column. -/
theorem Spanning.mem_strandColours_of_mem_columnFigure {K : Type u} [Category.{v} K]
    [MonoidalCategory K] [RightRigidCategory K] {X Y : FreeMonoidalCategory (K × Bool)}
    (E : RibbonDiagramB K X Y) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K}
    (hz : z ∈ (Spanning.columnFigure E).1) : z.2.2.2 ∈ strandColours E := by
  obtain ⟨(hz | hz) | hz, -⟩ := hz
  · refine strandColours_source E (colours_cylinder_subset X ?_)
    rw [← Figure.colours_map (Spanning.shift (-1))]
    exact ⟨z, hz, rfl⟩
  · exact colours_figure_subset_strandColours E ⟨z, hz, rfl⟩
  · refine strandColours_target E (colours_cylinder_subset Y ?_)
    rw [← Figure.colours_map (Spanning.shift 1)]
    exact ⟨z, hz, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {P V : C}

section

variable (c : (blue V : LabelColour (Fin 2) C) ⟶
  RibbonDiagramB.obj (bottomRow 1 (fun _ => red C 0) (blue V)))

/-- A red edge ends beside a coupon `c` on the blue edge, which begins a new one. -/
def turned : RibbonDiagramB (LabelColour (Fin 2) C) (turnRow V) (turnRow V) :=
  ((RibbonDiagramB.id (.of (red C 0, true))).tensor
    (.coupon (.of (blue V, true)) (bottomRow 1 (fun _ => red C 0) (blue V)) c)).comp
      (joinArc (red C 0) (blue V))

/-- The colours of the edges. -/
theorem strandColours_turned : strandColours (turned c) ⊆ {red C 0, blue V} := by
  have ht : ∀ X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool),
      endColours (X ⊗ Y) = endColours X ∪ endColours Y := endColours_tensor
  have hu : endColours (𝟙_ (FreeMonoidalCategory (LabelColour (Fin 2) C × Bool))) = ∅ :=
    endColours_unit
  simp only [turned, joinArc, bottomRow, nestedCap, dualRow, strandColours, endColours_tensor, ht,
    hu, endColours_of]
  intro W
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_empty_iff_false]
  tauto

/-- The only coupon. -/
theorem exists_arrow_turned {c₀ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => P) V)}
    (hc : ∀ X, c.app ⟨![P, X]⟩ = c₀)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (LabelColour (Fin 2) C)}
    (hw : w ∈ (turned c).figure.2) : ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨![P, X]⟩) = f := by
  have h : w.2 ∈ (turned c).figure.arrows := ⟨w, hw, rfl⟩
  rw [arrows_figure] at h
  have e : w.2 = Arrow.mk ((rowIso (.of (blue V, true))).hom ≫ c ≫
      (rowIso (bottomRow 1 _ _)).inv) := by
    simpa [turned, joinArc, nestedCap, dualRow, couponArrows] using h
  refine ⟨Arrow.mk ((rowIso (.of (V, true))).hom ≫ c₀ ≫ (rowIso (bottomRow 1 _ _)).inv),
    fun X => ?_⟩
  rw [e, ← hc X]
  rfl

end

/-- A morphism as part of a family. -/
theorem exists_family [Preadditive C] (c₀ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => P) V)) :
    ∃ c : (blue V : LabelColour (Fin 2) C) ⟶
      RibbonDiagramB.obj (bottomRow 1 (fun _ => red C 0) (blue V)), ∀ X, c.app ⟨![P, X]⟩ = c₀ := by
  classical
  let c' : ∀ Y : Fin 2 → C, V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => Y 0) V) := fun Y =>
    if h : P = Y 0 then h ▸ c₀ else 0
  exact ⟨Discrete.natTrans fun Y => c' Y.as, fun X => dif_pos rfl⟩

/-- **The morphism `Λ` beside a projective object** factors through each leg of the coend that is an
epimorphism. -/
theorem exists_comp_bottomLegs [BraidedCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (Λ : 𝟙_ C ⟶ F) (P : C) [Epi (TensorCat.toRightCoendLeg i P)] (hV : Projective V) :
    ∃ c₀ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => P) V),
      c₀ ≫ bottomLegs i 1 (fun _ => P) V = (λ_ V).inv ≫ powPoint Λ 1 ▷ V := by
  have := TensorCat.epi_whiskerRight_of_rightRigid (TensorCat.toRightCoendLeg i P) V
  obtain ⟨f, hf⟩ := Projective.factors ((λ_ V).inv ≫ Λ ▷ V) (TensorCat.toRightCoendLeg i P ▷ V)
  refine ⟨f, ?_⟩
  calc
    _ = (f ≫ TensorCat.toRightCoendLeg i P ▷ V) ≫ F ◁ (λ_ V).inv ≫ (α_ F (𝟙_ C) V).inv := by
      rw [Category.assoc, ← tensorHom_def_assoc]
      rfl
    _ = (λ_ V).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ▷ V := by
      rw [hf]
      monoidal

end DGGPR

end
