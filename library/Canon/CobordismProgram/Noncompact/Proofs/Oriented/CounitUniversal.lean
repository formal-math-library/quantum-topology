import Canon.CobordismGeneral.Values.Proofs.Reverse.Classes
import Canon.CobordismGeneral.Values.Proofs.Reverse.Maps
import Canon.CobordismGeneral.Values.Proofs.Reverse.Model
import Canon.CobordismGeneral.Values.Proofs.Targets.Truncation
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersShape
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.MinimumToUpper
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.ReversedPairs

/-!
# Universal caps of theories read backwards

A theory on a diagram read backwards gives, read backwards again, a theory with values in the
target read backwards.  Its strict form in the model takes a cap with a unit exactly where the
strict form of the theory has a square with a counit: restricted to minima it has a universal cap
exactly when at one corner in the component of the cap its values are a square carrying a counit.

## Main results

* `CobordismProgram.Oriented.back_coherentNatIso`: reading backwards, in strict maps.
* `CobordismProgram.Oriented.mk_mem_universalCapClasses_iff`: universal caps at any corner.
* `CobordismProgram.Oriented.mk_mem_universalCapClasses_back_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (Index pairCorner capClasses classesOver)
open CobordismLow.DimensionTwo.DualPart
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Sites (cornerCap)
open CobordismLow.Slices (directionSimplices)
open CobordismGeneral.Values (revTarget revReading revComparison revAdjunction revIndexInvolution
  revIndex_map_revIndex_map isSymmetricMonoidalComplete_revTarget IsCounitSquare unitCorners
  isInjectivelyFibrant_revIndex isSymmetricMonoidalComplete_curry_revIndex
  isUnitCorner_revIndex_iff)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Oriented

/-- Reading backwards twice moves no index. -/
theorem revAdjunction_unit_app (d : Index 2) :
    (revAdjunction (1 : Fin 2)).unit.app d = 𝟙 d := by
  have h : backIndex.map ((revAdjunction (1 : Fin 2)).unit.app d) = 𝟙 _ :=
    (Category.comp_id _).symm.trans ((revAdjunction (1 : Fin 2)).left_triangle_components d)
  exact (revIndex_map_revIndex_map (1 : Fin 2) _).symm.trans
    ((congrArg backIndex.map h).trans (backIndex.map_id _))

/-- Maps out of a diagram read backwards are, at each index, maps out of the diagram. -/
theorem adjointIso_inv_app {W A : Local.Diagram 2} {l : SimplexCategoryᵒᵖ}
    (x : (mapSpace (backIndex ⋙ W) A).obj l) (d : Index 2) :
    NatTrans.app (((Canon.mapSpace.adjointIso
        ((revAdjunction (1 : Fin 2)).whiskerLeft SSet.{0}) W A).inv).app l x) d =
      NatTrans.app x d := by
  change (W.map ((revAdjunction (1 : Fin 2)).unit.app d) ▷ _) ≫ NatTrans.app x (backIndex.obj d) = _
  rw [revAdjunction_unit_app]
  exact (congrArg (fun u ↦ u ▷ _ ≫ NatTrans.app x (backIndex.obj d)) (W.map_id d)).trans
    ((congrArg (· ≫ NatTrans.app x (backIndex.obj d)) (id_whiskerRight _ _)).trans
      (Category.id_comp _))

/-- The values of maps out of a diagram read backwards. -/
theorem adjointIso_inv_app_apply {W A : Local.Diagram 2} {l : SimplexCategoryᵒᵖ}
    (x : (mapSpace (backIndex ⋙ W) A).obj l) (d : Index 2) (p) :
    (NatTrans.app (((Canon.mapSpace.adjointIso
        ((revAdjunction (1 : Fin 2)).whiskerLeft SSet.{0}) W A).inv).app l x) d).app (op ⦋0⦌) p =
      (NatTrans.app x d).app (op ⦋0⦌) p :=
  ConcreteCategory.congr_hom (congr_arg (fun t : W.obj d ⊗ SSet.stdSimplex.obj l.unop ⟶
    A.obj (backIndex.obj d) ↦ t.app (op ⦋0⦌)) (adjointIso_inv_app x d)) p

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **Reading backwards, in strict maps into the models.** -/
theorem back_coherentNatIso (U : Index 2 ⥤ SSet.{0}) :
    back U (Functor.uncurry.obj C) ≫
        (coherentNatIso U (backIndex ⋙ Functor.uncurry.obj C)).hom =
      (coherentNatIso (backIndex ⋙ U) (Functor.uncurry.obj C)).hom ≫
        revReading (1 : Fin 2) C U := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    NatTrans.ext (funext fun j ↦ ?_)
  change _ = NatTrans.app ((((Canon.mapSpace.adjointIso
      ((revAdjunction (1 : Fin 2)).whiskerLeft SSet.{0}) U (Local.model C)).inv).app l)
      ((coherentNatIso (backIndex ⋙ U) (Functor.uncurry.obj C)).hom.app l φ)) j ≫
    (revComparison (1 : Fin 2) C).app j
  rw [adjointIso_inv_app]
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Canon.InjectiveReplacement.Family.ext' fun m σ a ↦ ?_
  change SSet.yonedaEquiv.symm z ▷ _ ≫ (exchange _ _ _).hom ≫ U.map a ▷ _ ≫
      U.map ((revIndexInvolution (1 : Fin 2)).inv.app σ.left) ▷ _ ≫ φ.1 m (σ ⋙ backIndex) =
    SSet.yonedaEquiv.symm z ▷ _ ≫ (exchange _ _ _).hom ≫
      U.map (backIndex.map (backIndex.map a)) ▷ _ ≫ φ.1 m (σ ⋙ backIndex)
  have e : a ≫ (revIndexInvolution (1 : Fin 2)).inv.app σ.left = backIndex.map (backIndex.map a) :=
    (Category.comp_id a).trans (revIndex_map_revIndex_map (1 : Fin 2) a).symm
  refine congrArg (fun u ↦ SSet.yonedaEquiv.symm z ▷ _ ≫ (exchange _ _ _).hom ≫ u) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.1 m (σ ⋙ backIndex)) ?_)
  exact (comp_whiskerRight _ _ _).symm.trans
    (congrArg (fun u ↦ u ▷ _) ((U.map_comp _ _).symm.trans (congrArg U.map e)))

variable {C}

/-- **Universal caps are read at any corner in the component of the cap.** -/
theorem mk_mem_universalCapClasses_iff (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) (y : (Local.part pairCorner).toDiagram ⟶ minimumSub.toDiagram)
    (hy : Canon.IsHomotopic (mapSpace.precomp y (Local.model C))
      (mapSpace.precomp (cornerCap s) (Local.model C)))
    (x : (coherentNat minimumSub.toDiagram (Functor.uncurry.obj C)) _⦋0⦌) :
    SSet.π₀.mk x ∈ universalCapClasses hC s ↔
      IsUnitCorner ((mapSpace.precomp y (Local.model C)).app _
          ((coherentNatIso minimumSub.toDiagram (Functor.uncurry.obj C)).hom.app _ x))
        (Local.isSymmetricMonoidalComplete_curry_model hC) := by
  let e := coherentNatIso minimumSub.toDiagram (Functor.uncurry.obj C)
  have hx : e.inv.app _ (e.hom.app _ x) = x := by
    rw [← NatTrans.comp_app_apply, e.hom_inv_id]
    rfl
  have h₁ : SSet.π₀.mk x ∈ universalCapClasses hC s ↔
      SSet.π₀.mk (e.hom.app _ x) ∈ classesOver (cornerCap s) (capClasses hC) := by
    constructor
    · rintro ⟨c, hc, hcx⟩
      obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
      rw [SSet.mapπ₀_mk] at hcx
      have := congrArg (SSet.mapπ₀ e.hom) hcx
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, e.inv_hom_id] at this
      exact Eq.subst (motive := (· ∈ classesOver (cornerCap s) (capClasses hC))) this hc
    · exact fun h ↦ ⟨_, h, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hx)⟩
  rw [h₁, Local.mk_mem_classesOver, ← hy.π₀_mk_eq (e.hom.app _ x)]
  refine ⟨fun ⟨o, ho, hu⟩ ↦ hu.of_π₀_eq ?_ ho, fun h ↦ ⟨_, rfl, h⟩⟩
  exact Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)

/-- **A theory read backwards has a universal cap exactly when its values on a corner in the
component of the cap carry a counit.** -/
theorem mk_mem_universalCapClasses_back_iff (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) (y : (Local.part pairCorner).toDiagram ⟶ minimumSub.toDiagram)
    (hy : ∀ G, Canon.IsHomotopic (mapSpace.precomp y G) (mapSpace.precomp (cornerCap s) G))
    {U : Index 2 ⥤ SSet.{0}} (g : minimumSub.toDiagram ⟶ U)
    (φ : (coherentNat (backIndex ⋙ U) (Functor.uncurry.obj C)) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.precomp g (backIndex ⋙ Functor.uncurry.obj C)).app _
        ((back U (Functor.uncurry.obj C)).app _ φ)) ∈
      universalCapClasses (isSymmetricMonoidalComplete_revTarget (1 : Fin 2) hC) s ↔
    IsCounitSquare (Y := diagramCells (Local.model C))
      (isSegalSpace_cells_row (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      ((NatTrans.app ((coherentNatIso (backIndex ⋙ U) (Functor.uncurry.obj C)).hom.app _ φ)
        (Local.Index.mk 1 (cellIndex 1 1))).app _
          (((y ≫ g).app _).app _ ⟨boxFace, boxFace_mem⟩, mapSpace.idSimplex (op ⦋0⦌)))
      ((NatTrans.app ((coherentNatIso (backIndex ⋙ U) (Functor.uncurry.obj C)).hom.app _ φ)
        (Local.Index.mk 1 (cellIndex 2 0))).app _
          (((y ≫ g).app _).app _ ⟨topFace, topFace_mem⟩, mapSpace.idSimplex (op ⦋0⦌))) := by
  have hM := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hZ := isSymmetricMonoidalComplete_curry_revIndex (1 : Fin 2)
    (Local.isSymmetricMonoidalComplete_curry_model hC)
  let hC' := isSymmetricMonoidalComplete_revTarget (1 : Fin 2) hC
  let G := Functor.uncurry.obj C
  let χ := (Canon.mapSpace.adjointIso ((revAdjunction (1 : Fin 2)).whiskerLeft SSet.{0}) U
    (Local.model C)).inv.app _ ((coherentNatIso (backIndex ⋙ U) G).hom.app _ φ)
  let o := (mapSpace.precomp (y ≫ g) (backIndex ⋙ Local.model C)).app _ χ
  have key : (mapSpace.precomp y (Local.model ((revTarget (1 : Fin 2)).obj C))).app _
        ((coherentNatIso minimumSub.toDiagram (backIndex ⋙ G)).hom.app _
          ((coherentNat.precomp g (backIndex ⋙ G)).app _ ((back U G).app _ φ))) =
      (mapSpace.postcomp _ (revComparison (1 : Fin 2) C)).app _ o := by
    have h₁ := ConcreteCategory.congr_hom
      (congr_arg (fun t : coherentNat U (backIndex ⋙ G) ⟶ _ ↦ t.app (op ⦋0⦌))
        (precomp_coherentNatIso g (backIndex ⋙ G)))
      ((back U G).app _ φ)
    have h₂ := ConcreteCategory.congr_hom
      (congr_arg (fun t : coherentNat (backIndex ⋙ U) G ⟶ _ ↦ t.app (op ⦋0⦌))
        (back_coherentNatIso C U)) φ
    refine (congrArg ((mapSpace.precomp y _).app (op ⦋0⦌)) (h₁.trans
      (congrArg ((mapSpace.precomp g _).app (op ⦋0⦌)) h₂))).trans ?_
    refine NatTrans.ext (funext fun d ↦ ?_)
    change y.app d ▷ _ ≫ g.app d ▷ _ ≫ NatTrans.app χ d ≫ (revComparison (1 : Fin 2) C).app d =
      ((y ≫ g).app d ▷ _ ≫ NatTrans.app χ d) ≫ (revComparison (1 : Fin 2) C).app d
    simp only [NatTrans.comp_app, comp_whiskerRight, Category.assoc]
  refine (mk_mem_universalCapClasses_iff hC' s y (hy _) _).trans
    (Iff.trans (Iff.of_eq (congrArg (fun v ↦ IsUnitCorner v
      (Local.isSymmetricMonoidalComplete_curry_model hC')) key)) ?_)
  have hw := CobordismGeneral.Values.mapπ₀_preimage_unitCorners (revComparison (1 : Fin 2) C) hZ
    (Local.isSymmetricMonoidalComplete_curry_model hC') (isInjectivelyFibrant_revIndex 1 hM)
    (CobordismGeneral.Values.isLevelwiseWeakEquivalence_revComparison 1 C)
  have h₁ : IsUnitCorner ((mapSpace.postcomp _ (revComparison (1 : Fin 2) C)).app _ o)
        (Local.isSymmetricMonoidalComplete_curry_model hC') ↔ IsUnitCorner o hZ := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.postcomp _ _⟩
    have hm : SSet.π₀.mk o ∈ unitCorners hZ := by
      rw [← hw, Set.mem_preimage, SSet.mapπ₀_mk]
      exact ⟨_, rfl, h⟩
    exact CobordismGeneral.Values.isUnitCorner_of_mem_unitCorners
      (isInjectivelyFibrant_revIndex 1 hM) hZ hm
  refine h₁.trans ((isUnitCorner_revIndex_iff
    (Local.isSymmetricMonoidalComplete_curry_model hC) hZ o).trans (Iff.of_eq ?_))
  refine congrArg₂ (IsCounitSquare (Y := diagramCells (Local.model C)) _ _) ?_ ?_
  · exact adjointIso_inv_app_apply ((coherentNatIso (backIndex ⋙ U) G).hom.app _ φ) _ _
  · exact adjointIso_inv_app_apply ((coherentNatIso (backIndex ⋙ U) G).hom.app _ φ) _ _

end CobordismProgram.Oriented

end
