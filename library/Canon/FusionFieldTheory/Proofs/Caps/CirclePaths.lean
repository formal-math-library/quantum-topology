import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapElbows
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapGood
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapLower
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleEdge
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence

/-!
# The circle of one colour on the sides of the corner

Paths of maps out of part of the configuration give paths of their values at its faces, naturally
in the faces.  On the sides of the corner the circle of a theory of one colour has the lower elbow
on the left short edge and the upper elbow on the right one.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.facePath`: the values at a face, as a map of spaces.
* `CobordismLow.Slices.cellValue_circleSides_left`, `cellValue_circleSides_right`: the short
  edges.
* `CobordismLow.Slices.exists_unit_cellValue_circleSides`: off the top it has no label.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono cornerSides cornerLeft cornerLeft_le cornerSides_le
  cornerBoundary_le)
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} {s : LowerSet (Local.Face 1 Local.pairIndex)} {a b : ℕ}
  (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
  (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s)

variable (Z) in
/-- The values at a face of the maps out of part of the configuration, as a map of spaces. -/
def facePath : mapSpace (part s).toDiagram Z ⟶ (diagramCells Z _⦋a⦌) _⦋b⦌ :=
  mapSpace.precomp (Slices.elementMap (F := (part s).toDiagram)
    (d := Local.Index.mk 1 (cellIndex a b)) ⟨pairFace α β, h⟩) Z ≫
      (valueAt Z (Local.Index.mk 1 (cellIndex a b))).hom

/-- At a map it is the value at the face. -/
theorem facePath_app (y : (mapSpace (part s).toDiagram Z) _⦋0⦌) :
    (facePath Z α β h).app (op ⦋0⦌) y = cellValue y α β h :=
  congrArg (fun t : ((part s).toDiagram.obj (Local.Index.mk 1 (cellIndex a b))) _⦋0⦌ =>
      (y.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Slices.elementMap_app_id (F := (part s).toDiagram)
      (d := Local.Index.mk 1 (cellIndex a b)) ⟨pairFace α β, h⟩)

/-- Paths at faces are natural in the face. -/
theorem facePath_map {a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (h' : Local.face (d := Local.Index.mk 1 (cellIndex a' b)) (pairFace (θ ≫ α) β) ∈ s) :
    facePath Z α β h ≫ ((diagramCells Z).map θ.op).app (op ⦋b⦌) =
      facePath Z (θ ≫ α) β h' := by
  let g : Local.Index.mk 1 (cellIndex a b) ⟶ Local.Index.mk 1 (cellIndex a' b) :=
    Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((θ, 𝟙 ⦋b⦌) : ((⦋a'⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))
  refine (Category.assoc _ _ _).trans ?_
  show _ ≫ (valueAt Z _).hom ≫ Z.map g = _
  rw [← precomp_valueAt, ← Category.assoc, ← mapSpace.precomp_comp]
  refine congrArg (fun t => mapSpace.precomp t Z ≫ (valueAt Z _).hom) ?_
  refine (Slices.corepMap_elementMap _ _).trans ?_
  refine congrArg (Slices.elementMap (F := (part s).toDiagram)) (Subtype.ext ?_)
  show pairFace α β ≫ g = pairFace (θ ≫ α) β
  rw [pairFace_comp, Category.id_comp]

/-- The value of a map at a face is its image of the face. -/
theorem cellValue_ofHom (f : (part s).toDiagram ⟶ Z) :
    cellValue (mapSpace.ofHom f) α β h =
      (f.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) ⟨pairFace α β, h⟩ :=
  rfl

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Slices

variable {Z : Local.Diagram 2}
  (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Directions) ⟶ Z) (y : Directions)

/-- The circle of one colour on the sides. -/
abbrev plainCircle : (mapSpace (part cornerSides).toDiagram Z) _⦋0⦌ :=
  (mapSpace.precomp circleSides Z).app (op ⦋0⦌)
    (mapSpace.ofHom
      (Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Directions y)) ≫ u))

/-- On its left part it is that of a theory on the lower half. -/
theorem exists_lowerSides_plainCircle :
    ∃ x : colouredFields lowerDirections ⟶ Z,
      x = Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections) ≫
        recolour (ContinuousMap.const Directions y)) ≫ u ∧
      (mapSpace.precomp (Local.Sub.homOfLE (part_mono cornerLeft_le)) Z).app (op ⦋0⦌)
          (plainCircle u y) =
        (mapSpace.precomp lowerSides Z).app (op ⦋0⦌) (mapSpace.ofHom x) := by
  refine ⟨_, rfl, ?_⟩
  rw [plainCircle, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom]
  refine congrArg mapSpace.ofHom ?_
  rw [Functor.whiskerLeft_comp, Category.assoc, reassoc_of% lowerSides_comp_recolour]

/-- **Its left short edge is the lower elbow.** -/
theorem cellValue_circleSides_left :
    cellValue (plainCircle u y) (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (cornerLeft_le pairFace_mem_cornerLeft) =
      lowerCell u (ContinuousMap.const ℝ y) := by
  obtain ⟨x, hx, h⟩ := exists_lowerSides_plainCircle u y
  refine Eq.trans ?_ ((congrArg (fun t => cellValue t _ _ pairFace_mem_cornerLeft) h).trans
    ((cellValue_lowerSides x).trans ?_))
  · rfl
  · subst hx
    refine (curveCell_comp _ u _).trans (congrArg (curveCell u) ?_)
    rfl

/-- The right short edge, as a face of the sides. -/
theorem pairFace_mem_cornerSides_right :
    Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))
      (pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ cornerSides := by
  have hne : ∀ x, (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)).toOrderHom x ≠ 1 := by decide
  have h1 : (1 : Fin 4) ∉
      (Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))
      (pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))).1 0 := fun h ↦ by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h
    exact hne q hq
  exact ⟨⟨pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)),
    fun ⟨_, ha, _⟩ ↦ h1 (ha (Finset.mem_insert_self _ _))⟩,
    fun ⟨_, ha, _⟩ ↦ h1 (ha (Finset.mem_insert_self _ _))⟩

/-- The right short edge is the edge of the corner. -/
theorem cornerEdge_app_cellRead :
    (cornerEdge.app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌)
        (cellRead 1 1) =
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1), pairFace_mem_cornerSides_right⟩ := by
  let b := mapSpace.ofHom (part Local.pairCorner).ι
  refine Subtype.ext ((edgeOf_cornerTop_one_two b).symm.trans ?_)
  exact (map_fst_cellValue b _ (h' := pairFace_mem_corner (by decide) (by decide)
    (Or.inr (by decide)))).trans ((cellValue_congr b
      (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) rfl
      (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans rfl)

/-- **Its right short edge is the upper elbow.** -/
theorem cellValue_circleSides_right :
    cellValue (plainCircle u y) (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) pairFace_mem_cornerSides_right =
      upperCell u (ContinuousMap.const ℝ y) := by
  let d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)
  have hface := cornerEdge_app_cellRead
  rw [plainCircle, mapSpace.precomp_ofHom, cellValue_ofHom, ← hface]
  have e : DimensionOne.dualBase.arrow ≫ linePairing = elementMap lineArrowVertex :=
    pushout.inl_desc _ _ _
  have k : (cornerEdge ≫ circleSides ≫
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Directions y)) ≫ u) =
      Functor.whiskerLeft forgetLast (DimensionOne.dualBase.arrow ≫ linePairing) ≫
        Functor.whiskerLeft forgetLast (recolour upperColour ≫
          recolour (partColours upperDirections) ≫
            recolour (ContinuousMap.const Directions y)) ≫ u := by
    rw [reassoc_of% cornerEdge_comp_circleSides, capUpperPairing]
    simp only [Functor.whiskerLeft_comp, Category.assoc]
  have k' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app k d) (op ⦋0⦌))
    (cellRead 1 1)
  simp only [NatTrans.comp_app] at k'
  rw [e] at k'
  refine k'.trans (Eq.symm ?_)
  exact (congrArg (curveCell u) (congrArg ((recolour (ContinuousMap.const ℝ y)).app _ |>.app _)
    (elementMap_app_id lineArrowVertex).symm)).trans
    (curveCell_app_generator u (elementMap lineArrowVertex ≫ recolour (ContinuousMap.const ℝ y)))

/-- **Off the top it is read from no label.** -/
theorem exists_unit_cellValue_circleSides {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)) (pairFace α β) ∈
      cornerSides) (hn : ¬ OnTop (pairFace α β)) :
    ∃ w, (Z.map ((SegalGamma.unitHom oneLabel, 𝟙 _) :
        Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex a b) ⟶
          Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))).app (op ⦋0⦌) w =
      cellValue (plainCircle u y) α β h := by
  let X := Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Directions y)) ≫ u
  let z := pairFace α β
  let g : Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex a b) ⟶
      Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b) := (SegalGamma.unitHom oneLabel, 𝟙 _)
  let k : Local.Index.mk 1 Local.pairIndex ⟶
      Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex a b) :=
    (SegalGamma.ofFun (m' := 0) ![0], (dropLabel Local.pairIndex ≫ z).2)
  have e : dropLabel Local.pairIndex ≫ z = k ≫ g := by
    refine index_hom_ext ?_ fun _ _ ↦ rfl
    refine (Semiadditive.valuesEquiv _ _).injective (funext fun γ ↦ ?_)
    obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  refine ⟨(X.app _).app (op ⦋0⦌)
    (((colouredFields Directions).map k).app (op ⦋0⦌) (plainExtension circleEdge)), ?_⟩
  rw [plainCircle, mapSpace.precomp_ofHom, cellValue_ofHom]
  show _ = (X.app _).app (op ⦋0⦌)
    ((circleSides.app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))).app (op ⦋0⦌)
      (⟨z, h⟩ : ((part cornerSides).toDiagram.obj _) _⦋0⦌))
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (X.naturality g) (op ⦋0⦌)) _).symm).trans
    (congrArg ((X.app _).app (op ⦋0⦌)) (Eq.symm ?_))
  refine (sidesAt_app circleEdge (plainExtension circleEdge)
    (map_topTriangle_plainExtension circleEdge) map_constEnd_circleEdge
    (⟨z, cornerSides_le h⟩ : ((part Local.cornerBoundary).toDiagram.obj
      (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))) _⦋0⦌)).trans ?_
  rw [sidesValue, if_neg hn, NatTrans.comp_app_apply, HigherCat.const_app_vertex, e,
    Functor.map_comp, NatTrans.comp_app_apply]
  rfl

end CobordismLow.Slices
