import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartReading
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.RegularLift

/-!
# The targets with adjoint elbows at graded vector spaces

The part with duals on the classes with adjoints of a presented 3-category of finite tensor
categories contains every `Vec_G` and, over an algebraically closed field, every `Vec_G^ω`. In the
model of its truncation to two directions the cup is left adjoint to the cap there.

## Main results

* `FusionFieldTheory.exists_separableTarget`: **the target at `Vec_G`**.
* `FusionFieldTheory.exists_separableTarget_twisted`: **the target at `Vec_G^ω`**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open CobordismLow.Slices (HasAdjointElbows)
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory

namespace SeparablePart

/-- The cells of degree one, read in the model of the truncation. -/
abbrev toModelCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (A.obj (1 : ℕ)).cells 1 ⟶ labelCells (model (A ⋙ truncation 2 1)) 1 :=
  (truncationCells (A.obj (1 : ℕ))).hom ≫
    Bridge.cellsMap 1 ((Extension.toModel (A ⋙ truncation 2 1)).app (1 : ℕ))

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {ι : D ⟶ A}
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  (hD₂ : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))

/-- An object of the part over a label is read as the object of that label. -/
theorem targetMap_objMark_eq_pt {C : FinTensorCat.{0, 0, 1} k} {d : (D.obj (1 : ℕ)).Obj}
    (hd : ((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d = P.obj C) :
    (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
        ⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)⟩ =
      (labelReading P hA₂).pt C :=
  congrArg MarkedBicat.mk ((hom_app_map_apply _ _).trans
    (congrArg _ ((hom_app_map_apply _ _).trans (congrArg _ hd))))

end SeparablePart

open SeparablePart

variable {k : Type} [Field k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)

/-- **The target at `Vec_G`**: the part with duals on the classes with adjoints of a presented
3-category, a union of components containing the arrows between its points, with an object over
`Vec_G` at which, in the model of the truncation to two directions, the cup is left adjoint to the
cap, and to which every unit has a 1-morphism over the regular boundary. -/
theorem exists_separableTarget (hA : IsSymmetricMonoidalComplete A) (G : Type) [Group G]
    [Finite G] :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj)
      (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          HasEdgesIn (generatedEdges (separableEdges P) (adjointEdges P)) m K z) ∧
      (∀ a, ContainsArrows ((Bridge.cellsMap 1
        ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a)) ∧
      IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
      SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) =
        SSet.π₀.mk (P.obj (gradedVect k G)) ∧
      (∀ (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
        (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌),
        ∃ (f : Codiagonal.unitLabel p hC oneLabel ⟶
            ⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)⟩)
          (i : (Extension.targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
            (Codiagonal.unitLabel p hC oneLabel) ⟶
              (labelReading P hA₂).pt (FinTensorCat.vect k))
          (j : (labelReading P hA₂).pt (gradedVect k G) ⟶
            (Extension.targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
              ⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)⟩),
          IsInvertible i ∧ IsInvertible j ∧ Nonempty ((Extension.targetMap hC hA₂
              (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map f ≅
            i ≫ (labelReading P hA₂).one (vectRegular (gradedVect k G)) ≫ j)) ∧
      ∀ {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0},
        SSet.π₀.mk x =
            SSet.π₀.mk (mapPoint (toModelCells D) (objMark (D.obj (1 : ℕ)) d)) →
          HasAdjointElbows (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) x := by
  obtain ⟨D, ι, hι, hD, hd⟩ := exists_separablePart P hA
  have hS := isClosedEdges_separableEdges P
  have hA₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA
  have hC₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hD
  obtain ⟨d, hd'⟩ := mem_range_of_idClass_mem hS (adjointEdges_subset P) (fun m K => (hι m K).2)
    (idClass_mem_separableEdges P (isSplitSeparable_gradedVect (k := k) G))
  exact ⟨D, ι, d, hC₂, hι, containsArrows_part hι, hD, hd,
    congrArg SSet.π₀.mk hd',
    fun hA₂ p => exists_regularLift P (isClosedEdges_generatedEdges hS (adjointEdges_subset P)) hι
      (fun _ h => .of h) (.id (idClass_mem_separableEdges P isSplitSeparable_vect)) hC₂ hA₂
      (isSplitSeparable_gradedVect G) p (targetMap_objMark_eq_pt P hA₂ hC₂ hd'),
    fun hx => hasAdjointElbows_part P
      (isClosedEdges_generatedEdges hS (adjointEdges_subset P)) hι (fun _ h => .of h)
      (fun _ hC => .id (idClass_mem_separableEdges P hC)) hA₂
      (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd)
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hA₂) G
      (targetMap_objMark_eq_pt P hA₂ hC₂ hd') hx⟩

/-- **The target at `Vec_G^ω`**: over an algebraically closed field, the part with duals on the
classes with adjoints of a presented 3-category, a union of components, with an object over
`Vec_G^ω` at which, in the model of the truncation to two directions, the cup is left adjoint to
the cap, and to which every unit has a 1-morphism over the regular boundary. -/
theorem exists_separableTarget_twisted [IsAlgClosed k] (hA : IsSymmetricMonoidalComplete A)
    {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj)
      (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          HasEdgesIn (generatedEdges (separableEdges P) (adjointEdges P)) m K z) ∧
      (∀ a, ContainsArrows ((Bridge.cellsMap 1
        ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a)) ∧
      IsSymmetricMonoidalComplete D ∧ HasDuals D ∧
      SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) =
        SSet.π₀.mk (P.obj (VecG.finTensorCat k ω)) ∧
      (∀ (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
        (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌),
        ∃ (f : Codiagonal.unitLabel p hC oneLabel ⟶
            ⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)⟩)
          (i : (Extension.targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
            (Codiagonal.unitLabel p hC oneLabel) ⟶
              (labelReading P hA₂).pt (FinTensorCat.vect k))
          (j : (labelReading P hA₂).pt (VecG.finTensorCat k ω) ⟶
            (Extension.targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
              ⟨mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)⟩),
          IsInvertible i ∧ IsInvertible j ∧ Nonempty ((Extension.targetMap hC hA₂
              (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map f ≅
            i ≫ (labelReading P hA₂).one (vectRegular (VecG.finTensorCat k ω)) ≫ j)) ∧
      ∀ {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0},
        SSet.π₀.mk x =
            SSet.π₀.mk (mapPoint (toModelCells D) (objMark (D.obj (1 : ℕ)) d)) →
          HasAdjointElbows (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) x := by
  obtain ⟨D, ι, hι, hD, hd⟩ := exists_separablePart P hA
  have hS := isClosedEdges_separableEdges P
  have hA₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA
  have hC₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hD
  obtain ⟨d, hd'⟩ := mem_range_of_idClass_mem hS (adjointEdges_subset P) (fun m K => (hι m K).2)
    (idClass_mem_separableEdges P (isSplitSeparable_finTensorCat_vecG (k := k) ω))
  exact ⟨D, ι, d, hC₂, hι, containsArrows_part hι, hD, hd,
    congrArg SSet.π₀.mk hd',
    fun hA₂ p => exists_regularLift P (isClosedEdges_generatedEdges hS (adjointEdges_subset P)) hι
      (fun _ h => .of h) (.id (idClass_mem_separableEdges P isSplitSeparable_vect)) hC₂ hA₂
      (isSplitSeparable_finTensorCat_vecG ω) p (targetMap_objMark_eq_pt P hA₂ hC₂ hd'),
    fun hx => hasAdjointElbows_twisted_part P
      (isClosedEdges_generatedEdges hS (adjointEdges_subset P)) hι (fun _ h => .of h)
      (fun _ hC => .id (idClass_mem_separableEdges P hC)) hA₂
      (CobordismGeneral.Slices.hasDuals_truncation one_le_two hd)
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hA₂) ω
      (targetMap_objMark_eq_pt P hA₂ hC₂ hd') hx⟩

end FusionFieldTheory
