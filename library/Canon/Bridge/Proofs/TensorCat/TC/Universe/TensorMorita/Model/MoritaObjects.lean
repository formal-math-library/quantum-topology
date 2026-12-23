import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.MoritaCells
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Objects of the space of a diagram of strings

Every component of objects of the space of a diagram of strings is that of an object of the diagram,
and the ends of a string over a point give one component. So every component is that of a finite
tensor category of cell data, and the unit is that of vector spaces.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace GammaSpace TensorMoritaDiagram

/-- A vertex at the vanishing index as an object of the injectively fibrant replacement. -/
noncomputable abbrev GammaSpace.replaceObject (Y : GammaSpace.{w} 3)
    (v : (Y.obj (SegalGamma.mk 1, op (MultiSimplex.zero 3))) _⦋0⦌) :
    (GammaSpace.level (InjectiveReplacement.obj Y) 1).Object :=
  ((InjectiveReplacement.unit Y).app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌) v

/-- Replacement respects components of objects. -/
theorem GammaSpace.π₀_mk_replaceObject (Y : GammaSpace.{w} 3)
    {v v' : (Y.obj (SegalGamma.mk 1, op (MultiSimplex.zero 3))) _⦋0⦌}
    (h : SSet.π₀.mk v = SSet.π₀.mk v') :
    SSet.π₀.mk (replaceObject Y v) = SSet.π₀.mk (replaceObject Y v') :=
  congrArg (SSet.mapπ₀ ((InjectiveReplacement.unit Y).app
    (SegalGamma.mk 1, op (MultiSimplex.zero 3)))) h

/-- A lift to a classification takes an anchored object to the object at its image. -/
theorem GammaSpace.discreteLift_anchorObj {X A W : GammaSpace.{w} 3} (i : Fin 3)
    (f : X.anchored ⟶ A) (g : GammaSpace.classify i A ⟶ W)
    (hT : HasConstantObjects i (constantPart X.vertexSets {0, 1}))
    [∀ k, SSet.Quasicategory ((directionVertices i (A.level 1)).obj k)]
    (x : (X.level 1).Object) :
    Object.map ((Functor.curry.map (discreteLift f hT ≫ g)).app (SegalGamma.mk 1)) (anchorObj x) =
      (g.app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌)
        (classifyObject i (X := A.level 1)
          (Object.map ((Functor.curry.map f).app (SegalGamma.mk 1)) (anchorObj x))) :=
  congrArg ((g.app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌))
    (discreteLift_object f hT (SegalGamma.mk 1) _)

/-- Anchored objects include as objects. -/
theorem GammaSpace.anchoredInclusion_anchorObj {X Y : GammaSpace.{w} 3} (g : X ⟶ Y)
    (x : (X.level 1).Object) :
    Object.map ((Functor.curry.map (X.anchoredInclusion ≫ g)).app (SegalGamma.mk 1)) (anchorObj x) =
      Object.map ((Functor.curry.map g).app (SegalGamma.mk 1)) x :=
  congrArg ((g.app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌))
    (ofVertices_app_zero _ _)

namespace TensorMoritaDiagram

variable {P : TensorMoritaDiagram.{w}} (hS₁ : IsSegalAlong 1 (P.replacedStrings.level 1))
  (hS₀ : IsSegalAlong 0 (P.replacedColumns.level 1))

include hS₁ hS₀

/-- The image of an anchored object is the object of the two classifications at it. -/
theorem anchoredMap_anchorObj (x : (P.stringSpace.level 1).Object) :
    have := quasicategory_directionVertices hS₁
    have := quasicategory_directionVertices hS₀
    Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1)) (anchorObj x) =
      replaceObject P.edgeStage (classifyObject 0 (X := P.replacedColumns.level 1)
        (replaceObject P.columnStage (classifyObject 1 (X := P.replacedStrings.level 1)
          (replaceObject P.stringSpace x)))) := by
  have := quasicategory_directionVertices hS₁
  have := quasicategory_directionVertices hS₀
  exact (discreteLift_anchorObj (A := P.replacedColumns) 0 _ _ _ x).trans
    (congrArg (fun w ↦ replaceObject P.edgeStage
        (classifyObject 0 (X := P.replacedColumns.level 1) w))
      ((discreteLift_anchorObj (A := P.replacedStrings) 1 _ _ _ x).trans
        (congrArg (fun w ↦ replaceObject P.columnStage
            (classifyObject 1 (X := P.replacedStrings.level 1) w))
          (anchoredInclusion_anchorObj _ x))))

omit hS₀ in
/-- The ends of a string over a point give one component after classification. -/
theorem π₀_mk_classifyObject_string (h : P.IsStringDiagram) (f : P.cat 1 0 1) :
    have := quasicategory_directionVertices hS₁
    SSet.π₀.mk (classifyObject 1 (X := P.replacedStrings.level 1)
        (replaceObject P.stringSpace
          (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f)
              : (P.stringSpace.level 1).Object))) =
      SSet.π₀.mk (classifyObject 1 (X := P.replacedStrings.level 1)
        (replaceObject P.stringSpace
          (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f)
              : (P.stringSpace.level 1).Object))) := by
  have := quasicategory_directionVertices hS₁
  let z₀ := MultiSimplex.zero 3
  let T : P.stringSpace.level 1 ⟶ P.replacedStrings.level 1 :=
    (Functor.curry.map (InjectiveReplacement.unit P.stringSpace)).app (SegalGamma.mk 1)
  let F : (P.stringSpace.level 1).direction 1 z₀ ⟶ (P.replacedStrings.level 1).direction 1 z₀ :=
    Functor.whiskerLeft _ T
  let g : ((columnSpace (P.column (SegalGamma.mk 1) (op (z₀ 0))) (op (z₀ 2))) _⦋1⦌) _⦋0⦌ :=
    objPoint f
  have hend : ∀ j : Fin 2,
      (((P.stringSpace.level 1).direction 1 z₀).δ j).app (op ⦋0⦌)
          (((P.stringDirectionIso 1 z₀).hom.app (op ⦋1⦌)).app _ g) =
        degenerate (show (P.stringSpace.level 1).Object from
          objPoint ((P.restrB 1 0 (SimplexCategory.δ j)).obj f))
          ((directionFunctor 1 z₀).obj ⦋0⦌) := fun j ↦
    (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
      (show _ = (P.restrB 1 0 (SimplexCategory.δ j)).obj f from rfl)).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans
          (congrArg objPoint (restr_zero_obj _ _ _)))))
  have hend' : ∀ j : Fin 2, (((P.replacedStrings.level 1).direction 1 z₀).δ j).app (op ⦋0⦌)
      ((F.app (op ⦋1⦌)).app _ (((P.stringDirectionIso 1 z₀).hom.app (op ⦋1⦌)).app _ g)) =
      objectVertex 1 (X := P.replacedStrings.level 1) (replaceObject P.stringSpace
        (objPoint ((P.restrB 1 0 (SimplexCategory.δ j)).obj f) : (P.stringSpace.level 1).Object))
        (op z₀) := fun j ↦
    ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.naturality (SimplexCategory.δ j).op) _) _).symm.trans
        (congrArg ((F.app (op ⦋0⦌)).app _) (hend j))).trans (map_degenerate T _ _)
  exact π₀_mk_classifyObject_eq_of_isInvertibleEdge hS₁ _
    (((h.isInvertibleEdge_point 1 _ g).map (P.stringDirectionIso 1 z₀).hom).map F)
    (hend' 1) (hend' 0)

/-- Every component of objects is that of an object of the diagram of strings. -/
theorem exists_π₀_mk_anchoredMap (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p))
    (z : (P.moritaSpace.level 1).Object) :
    ∃ x : P.cat 1 0 0, SSet.π₀.mk
      (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint x : (P.stringSpace.level 1).Object))) = SSet.π₀.mk z := by
  have := quasicategory_directionVertices hS₁
  have := quasicategory_directionVertices hS₀
  let j : SegalGamma × (MultiSimplex 3)ᵒᵖ := (SegalGamma.mk 1, op (MultiSimplex.zero 3))
  have surj : ∀ (Y : GammaSpace.{w} 3)
      (w : (GammaSpace.level (InjectiveReplacement.obj Y) 1).Object),
      ∃ v, SSet.π₀.mk (replaceObject Y v) = SSet.π₀.mk w := fun Y w ↦ by
    obtain ⟨c, hc⟩ :=
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y j).bijective_mapπ₀.2 (SSet.π₀.mk w)
    obtain ⟨v, rfl⟩ := c.mk_surjective
    exact ⟨v, hc⟩
  obtain ⟨w, hw⟩ := surj P.edgeStage z
  obtain ⟨v, rfl⟩ := exists_classifyObject (i := 0) (X := P.replacedColumns.level 1) w
  obtain ⟨c, hc⟩ := surj P.columnStage v
  obtain ⟨u, rfl⟩ := exists_classifyObject (i := 1) (X := P.replacedStrings.level 1) c
  obtain ⟨s, hs⟩ := surj P.stringSpace u
  obtain ⟨x, rfl⟩ : ∃ x : P.cat 1 0 0, (objPoint x : (P.stringSpace.level 1).Object) = s :=
    ⟨(ComposableArrows.obj' (show ComposableArrows (Core (ComposableArrows (P.cat 1 0 0) 0)) 0
      from s) 0).of.obj (0 : Fin 1), ComposableArrows.ext₀
        (congrArg Core.mk (ComposableArrows.ext₀ rfl))⟩
  refine ⟨x, ?_⟩
  refine (congrArg SSet.π₀.mk (anchoredMap_anchorObj hS₁ hS₀ _)).trans ?_
  refine Eq.trans (π₀_mk_replaceObject P.edgeStage ?_) hw
  refine π₀_mk_classifyObject_of_π₀ (Y := P.replacedColumns.level 1)
    ((InjectiveReplacement.isInjectivelyFibrant hK).gammaLevel (SegalGamma.mk 1)) hS₀ ?_
  refine Eq.trans (π₀_mk_replaceObject P.columnStage ?_) hc
  exact π₀_mk_classifyObject_of_π₀ (Y := P.replacedStrings.level 1)
    ((InjectiveReplacement.isInjectivelyFibrant P.kanComplex_stringSpace).gammaLevel
      (SegalGamma.mk 1)) hS₁ hs

/-- The ends of a string over a point give one component of objects. -/
theorem π₀_mk_anchoredMap_string (h : P.IsStringDiagram)
    (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p)) (f : P.cat 1 0 1) :
    SSet.π₀.mk (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f) :
          (P.stringSpace.level 1).Object))) =
      SSet.π₀.mk (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f) :
          (P.stringSpace.level 1).Object))) := by
  have := quasicategory_directionVertices hS₁
  have := quasicategory_directionVertices hS₀
  refine (congrArg SSet.π₀.mk (anchoredMap_anchorObj hS₁ hS₀ _)).trans
    (Eq.trans ?_ (congrArg SSet.π₀.mk (anchoredMap_anchorObj hS₁ hS₀ _)).symm)
  refine π₀_mk_replaceObject P.edgeStage ?_
  refine π₀_mk_classifyObject_of_π₀ (Y := P.replacedColumns.level 1)
    ((InjectiveReplacement.isInjectivelyFibrant hK).gammaLevel (SegalGamma.mk 1)) hS₀ ?_
  exact π₀_mk_replaceObject P.columnStage
    (π₀_mk_classifyObject_string hS₁ h f)

end TensorMoritaDiagram

namespace TensorMoritaCellData

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} (d : TensorMoritaCellData k P)

attribute [local instance] BimoduleCategory.regular

/-- Every component of objects is that of a finite tensor category. -/
theorem surjective_obj_moritaCells (h : P.IsStringDiagram)
    (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p))
    (hS₁ : IsSegalAlong 1 (P.replacedStrings.level 1))
    (hS₀ : IsSegalAlong 0 (P.replacedColumns.level 1)) :
    Function.Surjective fun C : FiniteTensorCat.{w, w, w + 1} k ↦ SSet.π₀.mk
        (d.moritaCells.obj C) := by
  intro c
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨x, hx⟩ := exists_π₀_mk_anchoredMap hS₁ hS₀ hK z
  obtain ⟨C, f, hf₁, hf₀⟩ := d.exists_obj x
  refine ⟨C, ?_⟩
  have := π₀_mk_anchoredMap_string hS₁ hS₀ h hK f
  rw [hf₁, hf₀] at this
  exact this.symm.trans hx

end TensorMoritaCellData

end Canon
