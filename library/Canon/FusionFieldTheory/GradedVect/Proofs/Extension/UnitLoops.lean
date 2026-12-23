/-
The loops at the end of the right side of a cap.
-/
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Closure
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CapAdjoint

/-!
# The last side of the right short edge when the unit has no higher loops

The last side of the square of a theory of sliced bordisms on the right short edge of the sheared
cap is at an end, so the theory has no label there: it is an edge over the empty label. So the
loops of edges with the ends of that side are connected as soon as the loops of endomorphisms of
the unit object are, at the identity.

* `FusionFieldTheory.Extension.π₀_mk_upperEdge_end`: the last side is that of the empty label.
* `FusionFieldTheory.Extension.loopsConnected_fibrePoint_identityEdge`: loops of the target.
* `FusionFieldTheory.Extension.loopsConnected_fibrePoint_upperEdge_end`: the loops at the last
  side.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherCat.Bridge HigherBord Canon.Bordism HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part part_mono Sub.homOfLE pairCorner cornerSides cornerSides_le
  cornerBoundary_le boundary)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (forgetLast appendLast appendLastAdjunction slicedType)
open CobordismGeneral.Generation (cubeIndex cubeWith cubeCorner cubePairIndex)
open CobordismGeneral.Values
open FusionFieldTheory.Converse (LoopsConnected loopsConnected_iff_of_isWeakEquivalence)
open Canon (mapSpace)
open HigherCat.NUpleSimplicialSpace (objMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The index of an edge of the first direction with the label of the given size. -/
abbrev edgeCellIndex (m : ℕ) : Local.Index 3 :=
  (appendLast 2).obj (Local.Index.mk m (cellIndex 1 0))

/-- The index of an object with the label of the given size. -/
abbrev pointCellIndex (m : ℕ) : Local.Index 3 :=
  (appendLast 2).obj (Local.Index.mk m (cellIndex 0 0))

/-- The degenerate edge of a point over the empty label, among the edges over one label. -/
def identityIndex : pointCellIndex 0 ⟶ edgeCellIndex 1 :=
  (appendLast 2).map (Prod.mkHom (SegalGamma.unitHom (1 : ℕ))
    (show cellIndex 1 0 ⟶ cellIndex 0 0 from fun i ↦ match i with
      | 0 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
      | 1 => 𝟙 _).op)

/-- A morphism of indices which forgets the label factors through the empty label. -/
theorem exists_factor_emptyLabel {d : Local.Index 3} {p : Fin 3 → SimplexCategory}
    (f : Local.Index.mk 1 p ⟶ d) (h : f.1 = Semiadditive.zeroMap _ _) :
    ∃ g : Local.Index.mk 1 p ⟶ (((0 : ℕ) : SegalGamma), d.2),
      f = g ≫ Prod.mkHom (Semiadditive.zeroMap _ d.1) (𝟙 _) :=
  ⟨Prod.mkHom (Semiadditive.zeroMap _ _) f.2,
    Prod.ext (h.trans (Semiadditive.zeroMap_comp _).symm) (Category.comp_id _).symm⟩

/-- The index of a short edge of the top is that of a square with last index zero. -/
theorem shortEdgeIndex :
    (lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0)) =
      (appendLast 2).obj (Local.Index.mk 1 (cellIndex 1 1)) :=
  (sliceIndex (j := 0) _).trans planeEdgeIndex

/-- The vertices of a face moved along equal indices. -/
theorem vertexMap_eqToHom_comp {d d' d'' : Local.Index 3} {k : Fin 3 → SimplexCategory}
    (z : Local.Index.mk 1 k ⟶ d) (h : d = d') (t : d' ⟶ d'') (i : Fin 3)
    (q : Fin ((d''.2.unop i).len + 1)) :
    Local.vertexMap (z ≫ eqToHom h ≫ t) i q = Local.vertexMap z i
      (Fin.cast (congrArg (fun c : Local.Index 3 ↦ (c.2.unop i).len + 1) h).symm
        ((t.2.unop i).toOrderHom q)) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- The face of the right short edge times the cube at its last end. -/
def endFace : ((part (cubeWith 1 pairCorner cornerSides)).toDiagram.obj (edgeCellIndex 1)) _⦋0⦌ :=
  ((part (cubeWith 1 pairCorner cornerSides)).toDiagram.map (eqToHom shortEdgeIndex ≫
      (appendLast 2).map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((𝟙 ⦋1⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))))).app (op ⦋0⦌)
    (((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app (op ⦋0⦌)
      (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) upperElement))

/-- The last end is at an end. -/
theorem isEndFace_endFace :
    IsEndFace 1
      (Local.face (endFace.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ edgeCellIndex 1)) := by
  have h : endFace.1 = prefixHom 1 upperElement.1 ≫ eqToHom shortEdgeIndex ≫
      (appendLast 2).map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((𝟙 ⦋1⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))) :=
    congrArg (· ≫ _) (cubeUnit_cubeSide_val _ 1 _ (op ⦋0⦌) upperElement)
  rw [h]
  refine isEndFace_of_lastFace (Or.inr fun x hx ↦ Finset.mem_singleton.2 ?_)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
  rw [vertexMap_eqToHom_comp]
  fin_cases q
  rfl

/-- The last side of the square is the value at that face. -/
theorem upperEdge_end_ofHom
    (f : forgetLast 2 ⋙ fieldBord (slicedType 2) ⟶ Local.model C) :
    (((diagramCells (appendLast 2 ⋙ Local.model C) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌))
        (planeEdge (upperEdge (mapSpace.ofHom f))) =
      (f.app _).app (op ⦋0⦌) (((shearedSides 0).app _).app (op ⦋0⦌) endFace) := by
  rw [upperEdge, mapSpace.precomp_ofHom, readSides_ofHom]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((shearedSides 0 ≫ f).naturality (eqToHom shortEdgeIndex ≫ (appendLast 2).map _))
      (op ⦋0⦌)) _).symm
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans 
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans ?_)
  change _ = ((Local.model C).map _).app (op ⦋0⦌) (((shearedSides 0 ≫ f).app _).app (op ⦋0⦌) _)
  refine ConcreteCategory.congr_hom (NatTrans.congr_app ?_ (op ⦋0⦌)) _
  refine Eq.trans ?_ (((Local.model C).map_comp _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((Local.model C).map_comp _ _).symm.trans (congrArg (Local.model C).map (eqToHom_trans _ _))

/-- A composite of maps of diagrams on a vertex. -/
theorem comp_app_app {N : ℕ} {A B E : Local.Diagram N} (η : A ⟶ B) (θ : B ⟶ E)
    (D : Local.Index N) (z : (A.obj D) _⦋0⦌) :
    ((η ≫ θ).app D).app (op ⦋0⦌) z = (θ.app D).app (op ⦋0⦌) ((η.app D).app (op ⦋0⦌) z) :=
  rfl

/-- An inclusion of parts of a diagram keeps the cells. -/
theorem homOfLE_app_val {N : ℕ} {F : Local.Diagram N} {S T : Local.Sub F} (h : S ≤ T)
    {D : Local.Index N} (z : (S.toDiagram.obj D) _⦋0⦌) :
    (((Sub.homOfLE h).app D).app (op ⦋0⦌) z).1 = z.1 :=
  rfl

/-- The sides given by a vertex take the values of the vertex on faces. -/
theorem vertexSides_app_apply {n : ℕ} {x : ((forgetLast (n + 1) ⋙ fieldBord
      (slicedType (n + 1))).obj (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _)) {D : Local.Index (n + 2)}
    (z : ((part (cubeWith n pairCorner cornerSides)).toDiagram.obj D) _⦋0⦌) :
    ((vertexSides hx).app D).app (op ⦋0⦌) z = (cubeSidesValue (SSet.const x)
      (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ D)).app (op ⦋0⦌)
        (CobordismLow.Slices.pointVertex (op ⦋0⦌)) := by
  rw [vertexSides]
  refine (comp_app_app _ (cubeSidesAt hx) D z).trans ((cubeSidesAt_app hx _).trans ?_)
  exact congrArg (fun u : Local.Index.mk 1 (cubePairIndex n) ⟶ D ↦ (cubeSidesValue (SSet.const x)
    u).app (op ⦋0⦌) (CobordismLow.Slices.pointVertex (op ⦋0⦌))) (homOfLE_app_val _ z)

/-- At an end the sheared sides have no label. -/
theorem shearedSides_of_isEndFace {D : Local.Index 3}
    (z : ((part (cubeWith 1 pairCorner cornerSides)).toDiagram.obj D) _⦋0⦌)
    (hz : IsEndFace 1 (Local.face (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ D))) :
    ((shearedSides 0).app D).app (op ⦋0⦌) z =
      ((forgetLast 2 ⋙ fieldBord (slicedType 2)).map (cubeClip 1 ≫ unlabel _ ≫
        (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ D))).app (op ⦋0⦌) (shearedVertex 0) := by
  refine (vertexSides_app_apply (isEmptyAtEnds_shearedVertex (j := 0)) z).trans ?_
  have hS : cubeSidesValue (F := forgetLast 2 ⋙ fieldBord (slicedType 2))
      (SSet.const (shearedVertex 0) : (Δ[0] : SSet.{0}) ⟶ _)
        (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ D) =
      SSet.const (shearedVertex 0) ≫ (forgetLast 2 ⋙ fieldBord (slicedType 2)).map
        (cubeClip 1 ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ D)) := by
    unfold cubeSidesValue
    split
    · exact isEmptyAtEnds_shearedVertex _ _ hz
    · rfl
  refine (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (CobordismLow.Slices.pointVertex (op ⦋0⦌)))
    (hS.trans (SSet.const_comp _ _))).trans ?_
  simp [SSet.const]

/-- Morphisms through the forgetting of the label have no label. -/
theorem fst_unlabel_comp {d d' : Local.Index 3} {p : Fin 3 → SimplexCategory}
    (f : d' ⟶ Local.Index.mk 1 p) (g : Local.Index.mk 1 p ⟶ d) :
    (f ≫ unlabel p ≫ g).1 = Semiadditive.zeroMap _ _ := by
  change f.1 ≫ (Semiadditive.zeroMap _ _ ≫ g.1) = _
  rw [Semiadditive.zeroMap_comp, Semiadditive.comp_zeroMap]

/-- **The values of a theory at an end come from the empty label.** -/
theorem π₀_mk_app_shearedSides_of_isEndFace (hC : IsSymmetricMonoidalComplete C)
    (f : forgetLast 2 ⋙ fieldBord (slicedType 2) ⟶ Local.model C) {D : Local.Index 3}
    (z : ((part (cubeWith 1 pairCorner cornerSides)).toDiagram.obj D) _⦋0⦌)
    (hz : IsEndFace 1 (Local.face (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ D)))
    (p : ((Local.model C).obj (((0 : ℕ) : SegalGamma), D.2)) _⦋0⦌) :
    SSet.π₀.mk ((f.app D).app (op ⦋0⦌) (((shearedSides 0).app D).app (op ⦋0⦌) z)) =
      SSet.π₀.mk (((Local.model C).map
        (Prod.mkHom (Semiadditive.zeroMap _ D.1) (𝟙 D.2))).app (op ⦋0⦌) p) := by
  let k := cubeClip 1 ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ D)
  obtain ⟨g, hg⟩ := exists_factor_emptyLabel k (fst_unlabel_comp _ _)
  rw [shearedSides_of_isEndFace z hz]
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality k) (op ⦋0⦌)) (shearedVertex 0))).trans ?_
  rw [NatTrans.comp_app_apply, hg, Functor.map_comp, NatTrans.comp_app_apply]
  refine (SSet.mapπ₀_mk _ _).symm.trans (Eq.trans (congrArg _ ?_) (SSet.mapπ₀_mk _ _))
  have := Dualizable.subsingleton_π₀_gammaZero (D := Functor.curry.obj (Local.model C))
    (Local.isSymmetricMonoidalComplete_curry_model hC) D.2
  exact @Subsingleton.elim _ this _ _

/-- **The last side of the square on the right short edge has no label.** -/
theorem π₀_mk_upperEdge_end (hC : IsSymmetricMonoidalComplete C)
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌)
    (p : ((Local.model C).obj (pointCellIndex 0)) _⦋0⦌) :
    SSet.π₀.mk ((((diagramCells (appendLast 2 ⋙ Local.model C) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)) (planeEdge (upperEdge r))) =
      SSet.π₀.mk (((Local.model C).map identityIndex).app (op ⦋0⦌) p) := by
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective r
  let g₀ : pointCellIndex 0 ⟶ (((0 : ℕ) : SegalGamma), (edgeCellIndex 1).2) :=
    Prod.mkHom (𝟙 _) (identityIndex).2
  have hid : identityIndex = g₀ ≫ Prod.mkHom (Semiadditive.zeroMap _ (edgeCellIndex 1).1) (𝟙 _) :=
    Prod.ext
      ((Subsingleton.elim (α := Semiadditive.origin ⟶ _) _ _).trans (Category.id_comp _).symm)
      (Category.comp_id _).symm
  rw [upperEdge_end_ofHom]
  refine (π₀_mk_app_shearedSides_of_isEndFace hC f endFace isEndFace_endFace
    (((Local.model C).map g₀).app (op ⦋0⦌) p)).trans ?_
  rw [hid, Functor.map_comp, NatTrans.comp_app_apply]

/-- The indices of arrows and objects of the first direction are those of edges and points. -/
theorem curryIndex_eq :
    ((((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) : Local.Index 3) =
        edgeCellIndex 1 ∧
      ((((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))) : Local.Index 3) =
        pointCellIndex 1 := by
  constructor <;> exact Prod.ext rfl (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))

/-- A vertex pushed along three maps. -/
theorem const_comp_comp_eq {A B D E F : SSet.{0}} (f : A ⟶ B) (g : B ⟶ D) (t : D ⟶ E)
    (a : E ⟶ F) (p : A _⦋0⦌) {k : A ⟶ F} (key : (f ≫ g ≫ t) ≫ a = k) :
    ((SSet.const (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) p)) : Δ[0] ⟶ D) ≫ t) ≫ a =
      SSet.const (k.app (op ⦋0⦌) p) := by
  rw [← key, SSet.const_comp, SSet.const_comp]
  simp only [NatTrans.comp_app_apply]

/-- **Loops of the target at an identity.** The loops of edges of the model with the ends of the
identity edge of a point over the empty label are connected when those of the arrow space of the
target are, at the identity of that point. -/
theorem loopsConnected_fibrePoint_identityEdge (hC : IsSymmetricMonoidalComplete C)
    (p : (C.obj (0 : ℕ)).Obj)
    (h : LoopsConnected
      ((C.obj (1 : ℕ)).homSpace (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p)
        (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p)).core
      ((C.obj (1 : ℕ)).idHom (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p))) :
    ∃ p' : ((Local.model C).obj (pointCellIndex 0)) _⦋0⦌,
      LoopsConnected _ (fibrePoint
        (squareColumns (diagramCells (appendLast 2 ⋙ Local.model C)) (op ⦋0⦌))
        (((Local.model C).map identityIndex).app (op ⦋0⦌) p')) := by
  let M := Local.model C
  let X := C.obj (1 : ℕ)
  let η : Functor.uncurry.obj C ⟶ M := Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)
  have hF : Canon.IsInjectivelyFibrant M :=
    Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hη : ∀ d, HigherCat.IsWeakEquivalence (η.app d) := fun d ↦
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ d)
  let e₁ := (curryIndex_eq).1
  let e₀ := (curryIndex_eq).2
  have ez : ((((0 : ℕ) : SegalGamma), op (zeroIndex 3)) : Local.Index 3) = pointCellIndex 0 :=
    Prod.ext rfl (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))
  refine ⟨(M.map (eqToHom ez)).app (op ⦋0⦌) ((η.app (((0 : ℕ) : SegalGamma), op (zeroIndex 3))).app
    (op ⦋0⦌) p), ?_⟩
  let a : (X.curry _⦋1⦌).obj (op (zeroIndex 2)) ⟶
      (diagramCells (appendLast 2 ⋙ M) _⦋1⦌) _⦋0⦌ :=
    η.app (((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) ≫
      M.map (eqToHom e₁)
  let b : (X.curry _⦋0⦌).obj (op (zeroIndex 2)) ⟶
      (diagramCells (appendLast 2 ⋙ M) _⦋0⦌) _⦋0⦌ :=
    η.app (((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))) ≫
      M.map (eqToHom e₀)
  let ends := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let f := squareColumns (diagramCells (appendLast 2 ⋙ M)) (op ⦋0⦌)
  let x : X.Obj := objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p
  have hside : ∀ v : Fin 2,
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op (zeroIndex 2)) ≫ b =
        a ≫ vertexApp (diagramCells (appendLast 2 ⋙ M)) (op ⦋1⦌) (op ⦋0⦌) v := by
    intro v
    let q : ((((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) : Local.Index 3)
        ⟶
        (((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))) :=
      Prod.mkHom (𝟙 _) ((consFunctor 2).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 _) :
          ((⦋0⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 2))).op
    have hq : (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op (zeroIndex 2)) =
        (Functor.uncurry.obj C).map q := by
      simp [q, X]
      rfl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.map (eqToHom e₀))
      ((congrArg (· ≫ η.app _) hq).trans (η.naturality q))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (η.app _ ≫ ·) ((M.map_comp _ _).symm.trans (Eq.trans (congrArg M.map ?_)
      (M.map_comp _ _)))
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    · simp [q]
    · fin_cases i <;> simp [q] <;> rfl
  have h₁ : ends.app (op (zeroIndex 2)) ≫ (b ⊗ₘ b) = a ≫ f := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, f, lift_fst]
      exact hside 0
    · simp only [Category.assoc, f, lift_snd]
      exact hside 1
  let σ : (Δ[0] : SSet.{0}) ⟶ _ :=
    (X.objPoint x).app (op (zeroIndex 2)) ≫ (X.curry.σ 0).app (op (zeroIndex 2))
  let g : (Δ[0] : SSet.{0}) ⟶ _ := (lift (X.objPoint x) (X.objPoint x)).app (op (zeroIndex 2))
  have hσ : σ ≫ ends.app (op (zeroIndex 2)) = g := by
    have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      fun j => Subsingleton.elim _ _
    have h' : X.objPoint x ≫ X.curry.σ 0 ≫ ends = lift (X.objPoint x) (X.objPoint x) := by
      ext : 1 <;> simp [ends, SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]
    exact (Category.assoc _ _ _).trans (congrArg (fun t => t.app (op (zeroIndex 2))) h')
  -- the identity goes to the identity edge
  let s := ((Local.model C).map identityIndex).app (op ⦋0⦌) ((M.map (eqToHom ez)).app (op ⦋0⦌)
    ((η.app (((0 : ℕ) : SegalGamma), op (zeroIndex 3))).app (op ⦋0⦌) p))
  have hs : σ ≫ a = SSet.const s := by
    let w : ((((0 : ℕ) : SegalGamma), op (zeroIndex 3)) : Local.Index 3) ⟶
        (((1 : ℕ) : SegalGamma), op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :=
      Prod.mkHom (SegalGamma.unitHom (1 : ℕ))
        (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op
    let t : (X.curry _⦋0⦌).obj (op (zeroIndex 2)) ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex 2)) :=
      (X.curry.σ 0).app (op (zeroIndex 2))
    have hw : (C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3)) ≫
        X.map (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op ≫ t =
          (Functor.uncurry.obj C).map w := by
      refine congrArg ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3)) ≫ ·) ?_
      exact (X.map_comp _ _).symm.trans
        (congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
    have hidx : w ≫ eqToHom e₁ = eqToHom ez ≫ identityIndex := by
      refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      · simp [w, identityIndex]
      · fin_cases i <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    have key : ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3)) ≫
        X.map (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op ≫ t) ≫ a =
          η.app (((0 : ℕ) : SegalGamma), op (zeroIndex 3)) ≫ M.map (eqToHom ez) ≫
            M.map identityIndex := by
      rw [hw, ← Functor.map_comp, ← hidx, Functor.map_comp]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.map (eqToHom e₁))
        (η.naturality w)).trans (Category.assoc _ _ _))
    exact const_comp_comp_eq
      ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3)))
      (X.map (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op) t a p key
  have hg : g ≫ (b ⊗ₘ b) = 𝟙 _ ≫ SSet.const (f.app (op ⦋0⦌) s) :=
    (congrArg (· ≫ (b ⊗ₘ b)) hσ.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (σ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) hs).trans ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))))
  have hX := hC.2 (1 : ℕ)
  have := kanComplex_stdSimplex_zero.{0}
  have hK := fun a c => hF.kanComplex_obj ((appendLast 2).obj (Local.Index.mk 1 (cellIndex a c)))
  have : SSet.KanComplex ((diagramCells (appendLast 2 ⋙ M) _⦋1⦌) _⦋0⦌) := hK 1 0
  have : SSet.KanComplex ((diagramCells (appendLast 2 ⋙ M) _⦋0⦌) _⦋0⦌) := hK 0 0
  have := kanComplex_tensor ((diagramCells (appendLast 2 ⋙ M) _⦋0⦌) _⦋0⦌)
    ((diagramCells (appendLast 2 ⋙ M) _⦋0⦌) _⦋0⦌)
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op (zeroIndex 2))) := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op (zeroIndex 2))) := hX.2.1 _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op (zeroIndex 2)))
    ((X.curry _⦋0⦌).obj (op (zeroIndex 2)))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex 2))) := this
  have := kanComplex_hoPullback f (SSet.const (f.app (op ⦋0⦌) s) : Δ[0] ⟶ _)
  have := kanComplex_hoPullback (ends.app (op (zeroIndex 2))) g
  have : SSet.KanComplex (X.homSpace x x).core := this
  have ha : HigherCat.IsWeakEquivalence a :=
    (hη _).comp (isWeakEquivalence_of_isIso (M.mapIso (eqToIso e₁)).hom)
  have hb : HigherCat.IsWeakEquivalence b :=
    (hη _).comp (isWeakEquivalence_of_isIso (M.mapIso (eqToIso e₀)).hom)
  refine (loopsConnected_iff_of_isWeakEquivalence
    (hoPullback.map (f := ends.app (op (zeroIndex 2)))
      (g := g)
      (f' := f) (g' := SSet.const (f.app (op ⦋0⦌) s)) a (𝟙 _) (b ⊗ₘ b) h₁ hg :
        (X.homSpace x x).core ⟶ _)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ha (isWeakEquivalence_id _)
      (isWeakEquivalence_tensorHom_of_kanComplex hb hb) _ _) ?_).1 h
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  exact (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ hs (Category.comp_id _))

/-- **The loops at the last side of the right short edge.** If the loops of endomorphisms of the
unit object are connected at the identity, so are those of edges with the ends of the last side of
the square of a theory of sliced bordisms on the right short edge of the sheared cap. -/
theorem loopsConnected_fibrePoint_upperEdge_end (hC : IsSymmetricMonoidalComplete C)
    (hπ : ∀ p : (C.obj (0 : ℕ)).Obj, LoopsConnected
      ((C.obj (1 : ℕ)).homSpace (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p)
        (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p)).core
      ((C.obj (1 : ℕ)).idHom (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) p)))
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌) :
    LoopsConnected _ (fibrePoint
      (squareColumns (diagramCells (appendLast 2 ⋙ Local.model C)) (op ⦋0⦌))
      (((diagramCells (appendLast 2 ⋙ Local.model C) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (planeEdge (upperEdge r)))) := by
  have hF : Canon.IsInjectivelyFibrant (Local.model C) :=
    Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hK := fun a c => hF.kanComplex_obj ((appendLast 2).obj (Local.Index.mk 1 (cellIndex a c)))
  have : SSet.KanComplex ((diagramCells (appendLast 2 ⋙ Local.model C) _⦋1⦌) _⦋0⦌) := hK 1 0
  have : SSet.KanComplex ((diagramCells (appendLast 2 ⋙ Local.model C) _⦋0⦌) _⦋0⦌) := hK 0 0
  have := kanComplex_tensor ((diagramCells (appendLast 2 ⋙ Local.model C) _⦋0⦌) _⦋0⦌)
    ((diagramCells (appendLast 2 ⋙ Local.model C) _⦋0⦌) _⦋0⦌)
  obtain ⟨p, -⟩ := (hC.1.2 0 (op (zeroIndex 3))).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (Limits.Pi.lift fun i : Fin 0 ↦ i.elim0)))
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
  obtain ⟨p', hp'⟩ := loopsConnected_fibrePoint_identityEdge hC p (hπ p)
  exact loopsConnected_fibrePoint_of_π₀_eq _ (π₀_mk_upperEdge_end hC r p').symm hp'

end FusionFieldTheory.Extension
