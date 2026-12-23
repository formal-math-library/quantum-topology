/-
The rows of pinned squares.
-/
import Canon.CobordismGeneral.Values.Proofs.CapGood.FibreEdges
import Canon.FusionFieldTheory.Proofs.Boundary.ConstantRims

/-!
# The rows of pinned squares

In an injectively fibrant diagram the two rows of a pinned square form a Kan fibration. So every
cell between two pinned edges has the class of a pinned square whose rows are exactly these.

## Main results

* `FusionFieldTheory.fibration_arrowEndsMap_hoPullbackFunctor`: ends of arrows of homotopy fibre
  products of simplicial spaces.
* `FusionFieldTheory.fibration_arrowEndsMap_pinned`: **the rows of pinned squares.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory
open CobordismLow CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open CobordismGeneral.Values (fibration_lift_vertexPower_map)

noncomputable section

namespace FusionFieldTheory

/-- Ends of arrows of homotopy fibre products form fibrations when those of the three spaces
do. -/
theorem fibration_arrowEndsMap_hoPullbackFunctor {A B C : SimplicialObject SSet.{0}} (f : A ⟶ C)
    (g : B ⟶ C) [hA : Fibration (arrowEndsMap A)] [hB : Fibration (arrowEndsMap B)]
    [hC : Fibration (arrowEndsMap C)] : Fibration (arrowEndsMap (hoPullbackFunctor f g)) :=
  have : Fibration (squareColumns (A ⋙ Functor.const SimplexCategoryᵒᵖ) (op ⦋0⦌)) := hA
  have : Fibration (squareColumns (B ⋙ Functor.const SimplexCategoryᵒᵖ) (op ⦋0⦌)) := hB
  have : Fibration (squareColumns (C ⋙ Functor.const SimplexCategoryᵒᵖ) (op ⦋0⦌)) := hC
  CobordismGeneral.Values.fibration_squareColumns_hoPullbackRows
    (Functor.whiskerRight f (Functor.const SimplexCategoryᵒᵖ))
    (Functor.whiskerRight g (Functor.const SimplexCategoryᵒᵖ)) (op ⦋0⦌)

/-- The diagonal of a discrete simplicial set is a Kan fibration. -/
theorem fibration_lift_id_id_discrete (S : Type) :
    Fibration (lift (𝟙 (discrete.{0}.obj S)) (𝟙 (discrete.{0}.obj S))) := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]
  intro _ _ _ hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {t u} sq ↦ ?_⟩
  have h₀ : t = Λ[n + 1, i].ι ≫ u ≫ fst _ _ := by simpa using sq.w =≫ fst _ _
  have h₁ : t = Λ[n + 1, i].ι ≫ u ≫ snd _ _ := by simpa using sq.w =≫ snd _ _
  have e : u ≫ fst _ _ = u ≫ snd _ _ := discrete_hom_ext_horn i (h₀.symm.trans h₁)
  refine ⟨⟨{ l := u ≫ fst _ _, fac_left := h₀.symm, fac_right := ?_ }⟩⟩
  ext : 1
  · simp
  · simpa using e

/-- The power by the vertices of the interval is the product. -/
theorem isIso_lift_vertexPower_π (A : SSet.{0}) :
    IsIso (lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))) := by
  refine ⟨vertexPower.lift (op ⦋1⦌) (![fst A A, snd A A] : Fin 2 → (A ⊗ A ⟶ A)),
    vertexPower.hom_ext fun v => ?_, ?_⟩
  · rw [Category.assoc, Category.id_comp, vertexPower.lift_π]
    change Fin 2 at v
    fin_cases v
    · exact lift_fst _ _
    · exact lift_snd _ _
  · ext : 1 <;> simp [vertexPower.lift_π]

/-- Maps into the power by the vertices of the interval are pairs. -/
theorem fibration_lift_of_vertexPower {E A : SSet.{0}} (φ : Fin 2 → (E ⟶ A))
    [Fibration (vertexPower.lift (op ⦋1⦌) φ)] : Fibration (lift (φ 0) (φ 1)) := by
  have := isIso_lift_vertexPower_π A
  have h : lift (φ 0) (φ 1) = vertexPower.lift (op ⦋1⦌) φ ≫
      lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2)) := by
    rw [comp_lift, vertexPower.lift_π, vertexPower.lift_π]
  rw [h]
  infer_instance

variable {Z : Local.Diagram 2}

/-- The ends of the arrows of the rows at a fixed first index form fibrations. -/
theorem fibration_arrowEndsMap_cells (hF : Canon.IsInjectivelyFibrant Z) (a : ℕ) :
    Fibration (arrowEndsMap (diagramCells Z _⦋a⦌)) :=
  have h := Boundary.fibration_vertexLeg_rows hF 1 a 1
  @fibration_lift_of_vertexPower _ _ (fun v : Fin 2 =>
    (diagramCells Z _⦋a⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op) h

/-- **The rows of pinned squares** form a Kan fibration. -/
theorem fibration_arrowEndsMap_pinned (hF : Canon.IsInjectivelyFibrant Z) :
    Fibration (arrowEndsMap (pinned (diagramCells Z) _⦋1⦌)) := by
  have := fibration_arrowEndsMap_cells hF 1
  have := fibration_arrowEndsMap_cells hF 0
  have : Fibration (arrowEndsMap ((vertexRows (diagramCells Z _⦋0⦌)) _⦋1⦌)) :=
    fibration_lift_vertexPower_map (op ⦋1⦌)
      ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op)
      ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op)
  have : Fibration (lift (𝟙 ((Bridge.discreteSpace (levelPoint (diagramCells Z) 0)) _⦋1⦌))
      (𝟙 ((Bridge.discreteSpace (levelPoint (diagramCells Z) 0)) _⦋1⦌))) :=
    fibration_lift_id_id_discrete _
  have : Fibration (arrowEndsMap
      ((vertexRows (discreteSpace (levelPoint (diagramCells Z) 0))) _⦋1⦌)) :=
    fibration_lift_vertexPower_map (op ⦋1⦌) (𝟙 _) (𝟙 _)
  exact fibration_arrowEndsMap_hoPullbackFunctor _ _

end FusionFieldTheory

end
