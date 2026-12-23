/-
The edges on the top of the boundary of an oriented theory as arrows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ArrowImageMap
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeImage
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OuterVertices
import Canon.FusionFieldTheory.Proofs.Extension.EdgeLift

/-!
# The edges on the top as arrows

The first direction of the sheared cap is that of the cube, and over one of its ends a theory of
sliced bordisms only sees bordisms without points. So if an oriented theory is a point on these,
both short edges on the top have degenerate ends in the first direction, at one object.

* `FusionFieldTheory.Extension.exists_hasDegenerateEnds_boundarySlices`: **the ends.**
* `FusionFieldTheory.Extension.exists_edgeLifts_boundarySlices`: **the lifts** of the
  two edges to the arrows of one object.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open HigherCat.Bridge (levelPoint)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part pairCorner cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Generation (cubeWith cubePairIndex)
open CobordismGeneral.Values
open FusionFieldTheory.TwoDim (orientedEmpty pointDiagram)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

variable (D) in
/-- A target in three directions, as the value of its diagram at one label. -/
abbrev threeFold : NUpleSimplicialSpace.{0} 3 :=
  (Functor.curry.obj (lastThree 0 ⋙ Local.model D)).obj (1 : ℕ)

/-- A face over a vertex of the first direction is at an end. -/
theorem isEndFace_of_len_eq_zero {d : Local.Index 3} (h : (d.2.unop 0).len = 0)
    (z : Local.Index.mk 1 (cubePairIndex 1) ⟶ d) : IsEndFace 1 (Local.face z) := by
  obtain ⟨t, ht⟩ : ∃ t, (Local.face z).1 0 ⊆ {t} :=
    ⟨Local.vertexMap z 0 0, fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have hi := i.2
      exact Finset.mem_singleton.2 (congrArg _ (Fin.ext (show (i : ℕ) = 0 by omega)))⟩
  change Fin 2 at t
  fin_cases t
  exacts [Or.inl ht, Or.inr (Or.inl ht)]

/-- The values of a map out of the cube on the edges of the top, moved. -/
theorem map_readSides_ofHom
    (g : (part (cubeWith 1 pairCorner cornerSides)).toDiagram ⟶ Local.model D)
    {k : Fin 3 → SimplexCategory} (χ : op ((consFunctor 2).obj (⦋1⦌, cellIndex 1 0)) ⟶ op k)
    (z : ((part cornerSides).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌) :
    ∃ w : ((part (cubeWith 1 pairCorner cornerSides)).toDiagram.obj (Local.Index.mk 1 k)) _⦋0⦌,
      ((threeFold D).map χ).app (op ⦋0⦌) (readSides (mapSpace.ofHom g) z) =
        (g.app _).app (op ⦋0⦌) w := by
  let m : (lastTwo 1).obj (Local.Index.mk 1 (cellIndex 1 0)) ⟶ Local.Index.mk 1 k :=
    eqToHom (sliceIndex (j := 0) _) ≫ (𝟙 _, χ)
  refine ⟨((part (cubeWith 1 pairCorner cornerSides)).toDiagram.map m).app (op ⦋0⦌)
    (((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app (op ⦋0⦌)
      (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌) z)), ?_⟩
  rw [readSides_ofHom]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (g.naturality m) (op ⦋0⦌)) _).symm
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Local.model D).map_comp _ _) (op ⦋0⦌)) _).symm

/-- A map out of the cube which is constant over the ends of the first direction reads the edges
of the top as edges with degenerate ends. -/
theorem exists_hasDegenerateEnds_readSides
    (g : (part (cubeWith 1 pairCorner cornerSides)).toDiagram ⟶ Local.model D)
    (hg : ∀ {d : Local.Index 3}, (d.2.unop 0).len = 0 →
      ∀ a b, (g.app d).app (op ⦋0⦌) a = (g.app d).app (op ⦋0⦌) b) :
    ∃ x : (threeFold D).Obj, ∀ z,
      HasDegenerateEnds x x (op (cellIndex 1 0)) (readSides (mapSpace.ofHom g) z) := by
  let ι : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, cellIndex 1 0) :=
    fun _ ↦ SimplexCategory.const _ _ 0
  let x : (threeFold D).Obj := ((threeFold D).map ι.op).app (op ⦋0⦌)
      (readSides (mapSpace.ofHom g) lowerElement)
  refine ⟨x, fun z ↦ ?_⟩
  have key : ∀ c : Fin 2,
      ((threeFold D).map ((consFunctor 2).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ c, 𝟙 _) :
          ((⦋0⦌, cellIndex 1 0) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
            (⦋1⦌, cellIndex 1 0))).op).app (op ⦋0⦌) (readSides (mapSpace.ofHom g) z) =
      ((threeFold D).map (toZero ((consFunctor 2).obj (⦋0⦌, cellIndex 1 0))).op).app (op ⦋0⦌)
        x := by
    intro c
    obtain ⟨a, ha⟩ := map_readSides_ofHom g _ z
    obtain ⟨b, hb⟩ := map_readSides_ofHom g (ι.op ≫ (toZero _).op) lowerElement
    refine ha.trans ((hg (d := Local.Index.mk 1 _) rfl a b).trans (hb.symm.trans ?_))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((threeFold D).map_comp ι.op (toZero _).op) (op ⦋0⦌)) _
  exact hasDegenerateEnds_of_map (key 0) (key 1)

/-- **The edges of the top have degenerate ends.** If an oriented theory is a point on all
bordisms without points, both short edges on the top of its boundary have, in the first
direction, degenerate ends at one object. -/
theorem exists_hasDegenerateEnds_boundarySlices
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    {p : (mapSpace pointDiagram (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    (hempty : (mapSpace.precomp orientedEmpty.ι _).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) _).app (op ⦋0⦌) p) :
    ∃ x : (threeFold D).Obj,
      HasDegenerateEnds x x (op (cellIndex 1 0)) (lowerEdge (boundarySlices W)) ∧
      HasDegenerateEnds x x (op (cellIndex 1 0)) (upperEdge (boundarySlices W)) := by
  obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective (raisedTheory D W)
  obtain ⟨x, hx⟩ := exists_hasDegenerateEnds_readSides
    (shearedSides 0 ≫ Functor.whiskerLeft (forgetLast 2) (signMap 1) ≫ f) fun hd a b ↦
      app_eq_app_of_precomp_toPoint orientedEmpty.ι W hempty hf
        ⟨_, signMap_shearedSides_mem_orientedEmpty a (isEndFace_of_len_eq_zero hd _)⟩
        ⟨_, signMap_shearedSides_mem_orientedEmpty b (isEndFace_of_len_eq_zero hd _)⟩
  have e : (mapSpace.precomp (shearedSides 0) (Local.model D)).app (op ⦋0⦌) (boundarySlices W) =
      mapSpace.ofHom (shearedSides 0 ≫ Functor.whiskerLeft (forgetLast 2) (signMap 1) ≫ f) := by
    rw [boundarySlices_eq, ← hf, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  have h : ∀ z, HasDegenerateEnds x x (op (cellIndex 1 0))
      (readSides ((mapSpace.precomp (shearedSides 0) _).app (op ⦋0⦌) (boundarySlices W)) z) :=
    fun z ↦ (congrArg (fun s ↦ HasDegenerateEnds x x (op (cellIndex 1 0)) (readSides s z)) e).mpr
      (hx z)
  exact ⟨x, h lowerElement, h upperElement⟩

/-- The comparison with the model is a levelwise weak equivalence. -/
theorem isWeakEquivalence_spaceUnit (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((spaceUnit D).app m).app K) :=
  (isWeakEquivalence_of_isIso _).comp
    ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, K)))

section Lifts

/-- The faces of lifts of cells over one edge are the lifts of their faces. -/
theorem levelMap_degenerateLift {M : NUpleSimplicialSpace.{0} 3} {x y x' y' : M.Obj}
    (γ : SSet.Edge x x') (γ' : SSet.Edge y y')
    {z z' : ((M.curry.obj (op ⦋1⦌)).obj (op (cellIndex 1 0))) _⦋0⦌}
    (h : HasDegenerateEnds x y (op (cellIndex 1 0)) z)
    (h' : HasDegenerateEnds x y (op (cellIndex 1 0)) z') (θ θ' : ⦋0⦌ ⟶ ⦋1⦌)
    (hz : ((M.curry.obj (op ⦋1⦌)).map
        ((cellIndexFunctor 1 2).map (Prod.mkHom θ (𝟙 (⦋0⦌ : SimplexCategory)))).op).app (op ⦋0⦌)
          z' =
      ((M.curry.obj (op ⦋1⦌)).map
        ((cellIndexFunctor 1 2).map (Prod.mkHom θ' (𝟙 (⦋0⦌ : SimplexCategory)))).op).app (op ⦋0⦌)
          z) :
    HigherCat.Bridge.levelMap (W := (M.homSpace x' y').cells 1) θ (degenerateLift γ γ' h') =
      HigherCat.Bridge.levelMap (W := (M.homSpace x' y').cells 1) θ' (degenerateLift γ γ' h) :=
  let f : ∀ _ : ⦋0⦌ ⟶ ⦋1⦌, op (cellIndex 1 0) ⟶ op (cellIndex 0 0) := fun θ ↦
    ((cellIndexFunctor 1 2).map (Prod.mkHom θ (𝟙 (⦋0⦌ : SimplexCategory)))).op
  (map_degenerateLift γ γ' h' (f θ) (h'.map (f θ)) rfl).trans
    (map_degenerateLift γ γ' h (f θ') (h'.map (f θ)) hz.symm).symm

variable (hD : IsSymmetricMonoidalComplete D)

variable (D) in
/-- An object of a target read in the model. -/
abbrev modelObj (o : (D.obj oneLabel).Obj) : (threeFold D).Obj :=
  NUpleSimplicialSpace.objMap ((spaceUnit D).app oneLabel : D.obj oneLabel ⟶ threeFold D) o

variable (D) in
/-- The cells of the arrows of an object with itself read in the model. -/
abbrev modelCellsMap (o : (D.obj oneLabel).Obj) :
    ((D.obj oneLabel).homSpace o o).cells 1 ⟶
      ((threeFold D).homSpace (modelObj D o) (modelObj D o)).cells 1 :=
  HigherCat.Bridge.cellsMap 1 (NUpleSimplicialSpace.homSpaceMap
    ((spaceUnit D).app oneLabel : D.obj oneLabel ⟶ threeFold D) o o)

/-- The arrows of an object in the model are complete. -/
theorem isCompleteNFoldSegal_modelObj (hD : IsSymmetricMonoidalComplete D)
    (o : (D.obj oneLabel).Obj) :
    IsCompleteNFoldSegal ((threeFold D).homSpace (modelObj D o) (modelObj D o)) :=
  isCompleteNFoldSegal_homSpace ((Local.isSymmetricMonoidalComplete_curry_model hD).2 oneLabel) _ _

/-- Forgotten, the cells in the model are those of the target read in the model. -/
theorem modelCellsMap_comp_forgetCells (o : (D.obj oneLabel).Obj) :
    modelCellsMap D o ≫ forgetCells (𝟙 (Functor.curry.obj (lastThree 0 ⋙ Local.model D)))
        (modelObj D o) (modelObj D o) =
      forgetCells (Z := lastThree 0 ⋙ Local.model D) (spaceUnit D) o o :=
  (cellsMap_comp_forgetCells (spaceUnit D) (𝟙 _) o o).trans
    (congrArg (fun σ ↦ forgetCells (Z := lastThree 0 ⋙ Local.model D) σ o o) (Category.comp_id _))

/-- Every object of the model is joined to one read from the target. -/
theorem exists_edge_modelObj (hD : IsSymmetricMonoidalComplete D) (x : (threeFold D).Obj) :
    ∃ o : (D.obj oneLabel).Obj, Nonempty (SSet.Edge x (modelObj D o)) := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_spaceUnit (D := D) oneLabel
    (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have : SSet.KanComplex ((threeFold D).obj (op (zeroIndex 3))) :=
    ((Local.isSymmetricMonoidalComplete_curry_model hD).2 oneLabel).2.1 _
  exact ⟨o, HigherCat.nonempty_edge_of_π₀_mk_eq _ hc.symm⟩

/-- The arrows of an object in the model are those of the target, up to weak equivalence. -/
theorem isWeakEquivalence_modelCellsMap (hD : IsSymmetricMonoidalComplete D)
    (o : (D.obj oneLabel).Obj) (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((modelCellsMap D o).app a).app b) :=
  isWeakEquivalence_homSpaceMapOfEq_app
    ((spaceUnit D).app oneLabel : D.obj oneLabel ⟶ threeFold D) rfl rfl
    (fun K ↦ (hD.2 oneLabel).2.1 K.unop)
    (fun K ↦ ((Local.isSymmetricMonoidalComplete_curry_model hD).2 oneLabel).2.1 K.unop)
    (fun K ↦ isWeakEquivalence_spaceUnit oneLabel K) _

variable (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
  (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)

include hD in
/-- **The lifts of the edges of the top.** If an oriented theory is a point on all bordisms
without points, both short edges on the top of its boundary lift, along one path of objects, to
the arrows of one object read in the model, where their ends agree crosswise. -/
theorem exists_edgeLifts_boundarySlices
    {p : (mapSpace pointDiagram (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    (hempty : (mapSpace.precomp orientedEmpty.ι _).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) _).app (op ⦋0⦌) p)
    (hend : HigherCat.Bridge.endOf (upperEdge (boundarySlices W)) =
      HigherCat.Bridge.startOf (lowerEdge (boundarySlices W))) :
    ∃ (o : (D.obj oneLabel).Obj) (x : (threeFold D).Obj) (γ : SSet.Edge x (modelObj D o))
      (hl : HasDegenerateEnds x x (op (cellIndex 1 0)) (lowerEdge (boundarySlices W)))
      (hu : HasDegenerateEnds x x (op (cellIndex 1 0)) (upperEdge (boundarySlices W))),
      HigherCat.Bridge.startOf
          (W := ((threeFold D).homSpace (modelObj D o) (modelObj D o)).cells 1)
          (degenerateLift γ γ hu) =
        HigherCat.Bridge.endOf
          (W := ((threeFold D).homSpace (modelObj D o) (modelObj D o)).cells 1)
          (degenerateLift γ γ hl) ∧
      HigherCat.Bridge.endOf
          (W := ((threeFold D).homSpace (modelObj D o) (modelObj D o)).cells 1)
          (degenerateLift γ γ hu) =
        HigherCat.Bridge.startOf
          (W := ((threeFold D).homSpace (modelObj D o) (modelObj D o)).cells 1)
          (degenerateLift γ γ hl) := by
  obtain ⟨x, hl, hu⟩ := exists_hasDegenerateEnds_boundarySlices W hempty
  obtain ⟨o, ⟨γ⟩⟩ := exists_edge_modelObj hD x
  have hs := levelMap_degenerateLift γ γ hl hu (SimplexCategory.δ (1 : Fin 2))
    (SimplexCategory.δ (0 : Fin 2)) (startOf_upperEdge (boundarySlices W))
  have ht := levelMap_degenerateLift γ γ hl hu (SimplexCategory.δ (0 : Fin 2))
    (SimplexCategory.δ (1 : Fin 2)) hend
  exact ⟨o, x, γ, hl, hu, hs, ht⟩

end Lifts

end FusionFieldTheory.Extension
