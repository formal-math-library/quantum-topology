import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.CoherentReindexEval

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

/-!
# The ends of the paths in the value of a lift on a cut disc

The paths that `CobordismProgram.IsCutDiscValue` composes have the ends that composites need.

## Main results

* `CobordismProgram.discEdge_source`: the value on a disc starts where the path of its source does.
* `CobordismProgram.cutPath_source`: the path of a cut starts at the long edge of the value on it.
* `CobordismProgram.paths_end`: the moving paths end at one moving point.
* `CobordismProgram.circlePath_target`: the two paths end at one point, the value on the circle.
-/

namespace CobordismProgram

noncomputable section

/-- The map of the interval given by a point of a path space has the ends of the path. -/
theorem intervalVertex_pathMap {Z : SSet.{0}} (P : (pathSpace Z) _⦋0⦌) (i : Fin 2) :
    SSet.yonedaEquiv (intervalVertex i ≫ pathMap P) = (pathSpace.ev Z i).app _ P := by
  have h : intervalVertex i ≫ pathMap P = SSet.yonedaEquiv.symm P ≫ pathSpace.ev Z i := by
    rw [pathSpace.comp_ev, pathMap, pathSpace.incl, ← Category.assoc]
    congr 1
    ext : 1
    · rw [Category.assoc, lift_fst, Category.comp_id, lift_fst]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The ends of the image of a path. -/
theorem yonedaEquiv_pathMap_comp {Z Z' : SSet.{0}} (P : (pathSpace Z) _⦋0⦌) (i : Fin 2)
    (φ : Z ⟶ Z') :
    SSet.yonedaEquiv (intervalVertex i ≫ pathMap P ≫ φ) =
      φ.app _ ((pathSpace.ev Z i).app _ P) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, intervalVertex_pathMap]

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))
  (hC : IsSymmetricMonoidalComplete C) (x : (circleLifts E C hC) _⦋0⦌)
  (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
  (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)

/-- The top of the shape of a 2-morphism with unital sides. -/
abbrev cTop : Ends × UnitalArrowShape := (none, ⟨(1, none), Or.inl rfl⟩)
/-- The source face of a 2-morphism with unital sides. -/
abbrev cLow : Ends × UnitalArrowShape := (some 0, ⟨(1, none), Or.inl rfl⟩)

/-- The map from the top to the source face. -/
def topArrow : cTop ⟶ cLow :=
  Prod.mkHom (fromCenter (some 0)) (𝟙 _)

/-- The map of indices from a composable pair to its composite. -/
abbrev longEdge :
    (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op fun _ => ⦋1⦌) :=
  Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
    (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))

/-- The paths from the source of a disc start at the sources of the values on it. -/
theorem discPaths_start :
    evalEdge (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow k ≫
        pathSpace.ev _ 0 ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op =
      coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0})) (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k ≫
        (C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op ≫
          (pairLevels (C.obj (1 : ℕ)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
  have hΓ : (C.map (unitalCellIndex.map topArrow).1).app (unitalCellIndex.obj cTop).2 = 𝟙 _ := by
    have h1 : (unitalCellIndex.map topArrow).1 = 𝟙 _ :=
      (ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ))).map_id 1
    rw [h1]
    exact congrArg
      (fun η : C.obj (unitalCellIndex.obj cTop).1 ⟶ C.obj (unitalCellIndex.obj cTop).1 =>
      η.app (unitalCellIndex.obj cTop).2) (C.map_id (unitalCellIndex.obj cTop).1)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (evalEdge_ev_zero _ _))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans (congrArg (· ≫ _) (?_ : _ = (C.obj (1 : ℕ)).map (unitalCellIndex.map topArrow).2))
    ?_
  · exact (congrArg (· ≫ _) hΓ).trans (Category.id_comp _)
  show _ = _ ≫ (C.obj (1 : ℕ)).map (Quiver.Hom.op ((consFunctor 1).map
    (Prod.mkHom (𝟙 ⦋1⦌) (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((⦋1⦌, fun _ => ⦋0⦌) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋1⦌, fun _ => ⦋1⦌))))
  refine ((C.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
    ((C.obj (1 : ℕ)).map_comp _ _))
  exact Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The source of the disc value is the start of its path to the circle value. -/
theorem discEdge_source (Ψ : (cellFamilies E C) _⦋0⦌) :
    edgeSource (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k).app _ Ψ)) =
      SSet.yonedaEquiv (intervalVertex 0 ≫ pathMap ((evalEdge
        (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) (topArrow) k).app _ Ψ) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op) := by
  refine Eq.trans ?_ (yonedaEquiv_pathMap_comp _ _ _).symm
  exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Ψ)
    (discPaths_start E C k)).symm

/-- The source of a family of 2-morphisms at a disc is its value at the lower face. -/
theorem cellFace_evalAt (w : UnitalArrowShape) :
    cellFace E C 0 ≫ coherentNat.evalAt
        (F := (Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) w k =
      coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) (some 0, w) k ≫
        (Functor.uncurry.obj C).map ((heightFace 0).app w) := by
  have e1 := coherentNat.postcomp_evalAt
    (F := Prod.sectR (C := Ends) (some 0) UnitalArrowShape ⋙
      (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (Functor.whiskerRight (heightFace 0) (Functor.uncurry.obj C)) w k
  have e2 := coherentNat.reindex_evalAt (Prod.sectR (C := Ends) (some 0) UnitalArrowShape)
    ((Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (unitalCellIndex ⋙ Functor.uncurry.obj C) w k
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t => coherentNat.reindex (Prod.sectR (C := Ends) (some 0) UnitalArrowShape)
      _ _ ≫ t) e1).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (fun t => t ≫ (Functor.uncurry.obj C).map ((heightFace 0).app w)) e2)))

/-- The values of a theory on the boundary circles at a disc are its values at the circle. -/
theorem theoryFace_evalAt (w : UnitalArrowShape) :
    theoryFace E C 0 ≫ coherentNat.evalAt
        (F := (Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}))
        (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) w k =
      coherentNat.evalAt (F := objectsDiagram (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) (unitalArrowIndex.obj w)
        (withCell (A := oneDimensional E) (d := unitalArrowIndex.obj w)
          (((discFace E 0).app w).app _ k)) := by
  have e1 := coherentNat.precomp_evalAt
    (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) (discFace E 0) w k
  have e2 := coherentNat.reindex_evalAt unitalArrowIndex
    (Functor.uncurry.obj (oneDimensional E))
    (Functor.uncurry.obj (C ⋙ truncation 1 1)) w (((discFace E 0).app w).app _ k)
  have e3 := coherentNat.precomp_evalAt
    (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) (oneCell (oneDimensional E))
    (unitalArrowIndex.obj w) (((discFace E 0).app w).app _ k)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => coherentNat.precomp (oneCell (oneDimensional E)) _ ≫ t)
    ((Category.assoc _ _ _).trans ((congrArg (fun t => coherentNat.reindex unitalArrowIndex _ _ ≫ t)
      e1).trans e2))).trans ?_
  exact e3

/-- At a cut of the circle of a disc the two paths end at the value on the circle, for every
simplex of pairs. -/
theorem paths_end
    (h : (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    circleLifts.theory E C hC ≫ evalEdge (F := objectsDiagram (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) longEdge
        (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T) ≫
        pathSpace.ev _ 1 =
      circleLifts.family E C hC ≫
        evalEdge (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
          (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow k ≫ pathSpace.ev _ 1 := by
  let w : UnitalArrowShape := ⟨(1, none), Or.inl rfl⟩
  have hcell : ((objectsDiagram (oneDimensional E)).map longEdge).app
        (op ⦋0⦌) (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T) =
      withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋1⦌))
        (((discFace E 0).app w).app _ k) := by
    refine Prod.ext ?_ (congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _))
    refine Eq.trans ?_ h
    exact congrArg (fun η : (oneDimensional E).obj (1 : ℕ) ⟶ (oneDimensional E).obj (1 : ℕ) =>
      (ConcreteCategory.hom ((η.app _ ≫ ((oneDimensional E).obj (1 : ℕ)).map _).app (op ⦋0⦌))) T)
      ((oneDimensional E).map_id (1 : ℕ))
  have hp := congrArg (fun t => t ≫ CartesianMonoidalCategory.fst _ _ ≫
        coherentNat.evalAt (F := (Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}))
          (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) w k)
      (pullback.condition (f := lift (cellFace E C 0) (cellFace E C 1))
        (g := lift (theoryFace E C 0) (theoryFace E C 1)))
  simp only [Category.assoc, lift_fst_assoc] at hp
  rw [cellFace_evalAt, theoryFace_evalAt] at hp
  have hid : (Functor.uncurry.obj C).map ((heightFace 0).app w) = 𝟙 _ :=
    (Functor.uncurry.obj C).map_id _
  refine ((congrArg (circleLifts.theory E C hC ≫ ·) (evalEdge_ev_one
    (F := objectsDiagram (oneDimensional E)) (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
    longEdge (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)))).trans ?_
  refine Eq.trans ?_ ((congrArg (circleLifts.family E C hC ≫ ·)
    (evalEdge_ev_one (F := (Functor.const (Ends × UnitalArrowShape)).obj
        (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow k))).symm
  rw [hcell]
  exact hp.symm.trans (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _)))

/-- The paths of the disc and of the cut end at one point. -/
theorem circlePath_target
    (h : (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    (pathSpace.ev _ 1).app _ ((evalEdge
        (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow k).app _
        ((circleLifts.family E C hC).app _ x)) =
      (pathSpace.ev _ 1).app _ ((evalEdge (F := objectsDiagram (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
        (Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) :
            (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _) ⟶ ((1 : ℕ), op fun _ => ⦋1⦌))
        (withCell (A := oneDimensional E)
          (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)).app _ ((circleLifts.theory E C hC).app _ x)) := by
  exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) x)
    (paths_end E C hC k T h)).symm

/-- The paths of a cut start at the long edges of the values on it. -/
theorem cutPaths_start :
    evalEdge (F := objectsDiagram (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) longEdge
        (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T) ≫
        pathSpace.ev _ 0 ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op =
      symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) (op fun _ => ⦋2⦌) T ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op ≫
          ((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌) := by
  have hΓ : (Functor.uncurry.obj (C ⋙ truncation 1 1)).map longEdge =
      (C.obj (1 : ℕ)).map ((appendZeroFunctor 1 1).map (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)).op := by
    show ((C ⋙ truncation 1 1).map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [(C ⋙ truncation 1 1).map_id]
    exact Category.id_comp _
  have h : (C.obj (1 : ℕ)).map ((appendZeroFunctor 1 1).map (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)).op ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op =
      (C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op ≫
        ((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌) := by
    show _ = _ ≫ (C.obj (1 : ℕ)).map (Quiver.Hom.op ((consFunctor 1).map
      (Prod.mkHom (SimplexCategory.δ 1) (fun _ => 𝟙 ⦋0⦌) :
        ((⦋1⦌, fun _ => ⦋0⦌) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋2⦌, fun _ => ⦋0⦌))))
    refine ((C.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
      ((C.obj (1 : ℕ)).map_comp _ _))
    exact Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (evalEdge_ev_zero _ _))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  rw [hΓ]
  exact congrArg (coherentNat.evalAt (F := objectsDiagram (oneDimensional E))
    (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _)
    (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T) ≫ ·) h

/-- The path of the cut starts at the long edge of the value on the cut. -/
theorem cutPath_source :
    (((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (cutValue E C hC x T) =
      SSet.yonedaEquiv
        (intervalVertex 0 ≫ pathMap ((evalEdge (F := objectsDiagram (oneDimensional E))
        (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
        (Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) :
            (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _) ⟶ ((1 : ℕ), op fun _ => ⦋1⦌))
        (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)).app _
          ((circleLifts.theory E C hC).app _ x)) ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op) := by
  refine Eq.trans ?_ (yonedaEquiv_pathMap_comp _ _ _).symm
  exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    ((circleLifts.theory E C hC).app _ x)) (cutPaths_start E C T)).symm

end

end CobordismProgram
