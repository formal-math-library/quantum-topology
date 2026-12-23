import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedReading
import Canon.CobordismGeneral.Values.Proofs.Cap.SidesBottom
import Canon.CobordismGeneral.Values.Proofs.CapGood.Cells
import Canon.CobordismGeneral.Values.Proofs.CapShapes.Sides
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapEdges

/-!
# The cells shared by a cap and the caps of one dimension less

The two short edges on the top of a cap are cubes in the sides, and the square and the top triangle
of a cap of one dimension less are faces of its cube times the corner, whether it is read forwards
or backwards.  Each of them is the face with the given vertices and all of the cube.

## Main definitions

* `CobordismGeneral.Values.leftEdgePoint j`: the left short edge in the left sides.
* `CobordismGeneral.Values.boxPoint j`, `topPoint j`: the square and the top of a cap of one
  dimension less.

## Main results

* `CobordismGeneral.Values.prefixHom_faceHom`, `prefixHom_faceHom_cubeBox`: the cube in front of a
  face.
* `CobordismGeneral.Values.exists_rightEdgePoint`: the right short edge is the reversed square.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono pairCorner pairIndex cornerLeft cornerLeft_le cornerSides_le
  cornerBoundary cornerBoundary_le corep)
open CobordismLow.Slices (edgeIndex edgeVertices)
open CobordismGeneral.Slices (forgetLast appendLast appendLastAdjunction)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubeBox cubeIndex cubeWith cubeCorner
  cubeCornerBoundary cubeCornerBoundary_le cornerCube cubeUnit_cubeAll_val)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

/-- A face of vertices followed by a transport. -/
theorem vertexIndex_comp_eqToHom {N r : ℕ} {p q q' : Fin N → SimplexCategory} (g : q ⟶ p)
    (h : q = q') :
    Local.vertexIndex r g ≫ eqToHom (congrArg (Local.Index.mk r) h) =
      Local.vertexIndex r (eqToHom h.symm ≫ g) := by
  subst h
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp]

/-- An index with one label and a cube in front. -/
theorem lastTwo_obj_prefix (j : ℕ) (q : Fin 2 → SimplexCategory) :
    (lastTwo j).obj (Local.Index.mk 1 q) = Local.Index.mk 1 (prefixIndex j q) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fixIndex (.mk 1) (j + 2)).obj ih

/-- An index with one label and a cube in front, for a square. -/
theorem lastTwo_obj_unitIndex (j : ℕ) :
    (lastTwo j).obj (Local.Index.mk 1 Local.unitIndex) = Local.Index.mk 1 (cubeIndex (j + 2)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (fixIndex (.mk 1) (j + 2)).obj ih).trans
      (Prod.ext rfl (congrArg op (funext fun i ↦ by induction i using Fin.cases <;> rfl)))

/-- A face with the cube in front, before transport. -/
theorem prefixHom_succ_eqToHom {j : ℕ} {p : Fin 2 → SimplexCategory} {d : Local.Index 2}
    {D : Local.Index (j + 2)} (z : Local.Index.mk 1 p ⟶ d)
    (f : Local.Index.mk 1 (prefixIndex j p) ⟶ D) (e : D = (lastTwo j).obj d)
    (h : prefixHom j z = f ≫ eqToHom e) :
    prefixHom (j + 1) z = (fixIndex (.mk 1) (j + 2)).map f ≫
      eqToHom (congrArg (fixIndex (.mk 1) (j + 2)).obj e) := by
  subst e
  rw [eqToHom_refl, Category.comp_id] at h
  subst h
  rw [eqToHom_refl, Category.comp_id]
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  induction i using Fin.cases <;> rfl

/-- **The cube in front of a face.** -/
theorem prefixHom_faceHom {q : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((pairIndex i).len + 1)) (j : ℕ) :
    prefixHom j (Local.faceHom v (Function.Embedding.refl (Fin 1))) =
      Local.faceHom (prefixVertices j v) (Function.Embedding.refl (Fin 1)) ≫
        eqToHom (lastTwo_obj_prefix j q).symm := by
  induction j with
  | zero => exact (Category.comp_id _).symm
  | succ j ih =>
    rw [prefixHom_succ_eqToHom _ _ _ ih]
    refine congrArg (· ≫ eqToHom _) (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    induction i using Fin.cases <;> rfl

/-- The cube in front of a square. -/
theorem prefixHom_faceHom_cubeBox (v : ∀ i, Fin 2 ↪o Fin ((pairIndex i).len + 1)) (j : ℕ) :
    prefixHom j (Local.faceHom (q := Local.unitIndex) v (Function.Embedding.refl (Fin 1))) =
      Local.faceHom (q := cubeIndex (j + 2)) (cubeBox j v) (Function.Embedding.refl (Fin 1)) ≫
        eqToHom (lastTwo_obj_unitIndex j).symm := by
  induction j with
  | zero => exact (Category.comp_id _).symm
  | succ j ih =>
    have hq : cubeIndex (j + 1 + 2) =
        (consIndex (.mk 1) (j + 2)).obj (cubeIndex (j + 2)) :=
      funext fun i ↦ by induction i using Fin.cases <;> rfl
    rw [prefixHom_succ_eqToHom _ _ _ ih,
      ← eqToHom_trans (show Local.Index.mk 1 (cubeIndex (j + 1 + 2)) =
          (fixIndex (.mk 1) (j + 2)).obj (Local.Index.mk 1 (cubeIndex (j + 2))) from
            congrArg (Local.Index.mk 1) hq)
        (congrArg (fixIndex (.mk 1) (j + 2)).obj (lastTwo_obj_unitIndex j).symm),
      ← Category.assoc]
    refine congrArg (· ≫ eqToHom _) ?_
    rw [Local.faceHom_refl (q := cubeIndex (j + 1 + 2)) _
      (fun i ↦ SimplexCategory.Hom.mk (cubeBox (j + 1) v i).toOrderHom) (fun _ _ ↦ rfl),
      vertexIndex_comp_eqToHom _ hq]
    refine Prod.ext (congrArg Prod.fst (Local.faceHom_refl (r := 1) (q := cubeIndex (j + 2))
      (cubeBox j v) (fun i ↦ SimplexCategory.Hom.mk (cubeBox j v i).toOrderHom) fun _ _ ↦ rfl) :)
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    change _ = (eqToHom hq.symm ≫ fun i ↦ SimplexCategory.Hom.mk (cubeBox (j + 1) v i).toOrderHom :
      (consIndex (.mk 1) (j + 2)).obj (cubeIndex (j + 2)) ⟶ _) i
    rw [Pi.comp_apply, Functor.eqToHom_proj]
    induction i using Fin.cases <;> exact (Category.id_comp _).symm

/-- The unit of appending a zero transports indices. -/
theorem appendLastAdjunction_unit_app {m : ℕ} (d : Local.Index m) :
    ∃ e : d = (forgetLast m).obj ((appendLast m).obj d),
      (appendLastAdjunction m).unit.app d = eqToHom e := by
  refine ⟨((congrArg (fun k ↦ (d.1, op k))
    (Functor.congr_obj (appendZeroFunctor_comp_initFunctor m) d.2.unop)).symm :),
    ?_⟩
  refine Prod.ext ?_ ?_
  · rw [eqToHom_fst]
    rfl
  rw [eqToHom_snd]
  change ((CobordismLow.Slices.initAppendAdjunction m).counit.app d.2.unop).op = _
  rw [CobordismLow.Slices.initAppendAdjunction, eqToHom_app, eqToHom_op]

/-- The vertices of the left short edge. -/
def leftEdgeVertices : ∀ i : Fin 2, Fin ((edgeIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  fun i ↦ match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![1, 2] : Fin 2 → Fin 4) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (![1] : Fin 1 → Fin 3) fun i j hij ↦
      absurd hij (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)

/-- The index of an edge, written as a cell. -/
theorem edgeIndex_eq_cellIndex : edgeIndex = DualPart.cellIndex 1 0 :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- **The left short edge times the cube**, in the left sides. -/
def leftEdgePoint (j : ℕ) : ((part (cubeWith j pairCorner cornerLeft)).toDiagram.obj
    ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 0)))) _⦋0⦌ :=
  ((cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) j).app _).app (op ⦋0⦌)
    (((cubeUnit j (part cornerLeft).toDiagram).app _).app (op ⦋0⦌)
      (⟨_, CobordismLow.Slices.pairFace_mem_cornerLeft⟩ :
        ((part cornerLeft).toDiagram.obj (Local.Index.mk 1 (DualPart.cellIndex 1 0))) _⦋0⦌))

/-- The left short edge is the face with its vertices. -/
theorem leftEdgePoint_val (j : ℕ) :
    ∃ e, (leftEdgePoint j).1 =
      Local.faceHom (prefixVertices j leftEdgeVertices) (Function.Embedding.refl (Fin 1)) ≫
        eqToHom e := by
  have h : (pairFace (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) =
      Local.faceHom leftEdgeVertices (Function.Embedding.refl (Fin 1)) ≫
        eqToHom (congrArg (Local.Index.mk 1) edgeIndex_eq_cellIndex) := by
    rw [Local.faceHom_refl leftEdgeVertices
      (fun i ↦ SimplexCategory.Hom.mk (leftEdgeVertices i).toOrderHom) (fun _ _ ↦ rfl),
      vertexIndex_comp_eqToHom _ edgeIndex_eq_cellIndex]
    refine congrArg (Local.vertexIndex 1) (funext fun i ↦ ?_)
    rw [Pi.comp_apply, Functor.eqToHom_proj]
    fin_cases i <;> refine Eq.trans ?_ (Category.id_comp _).symm <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))
  refine ⟨(lastTwo_obj_prefix j edgeIndex).symm.trans (congrArg (lastTwo j).obj
    (congrArg (Local.Index.mk 1) edgeIndex_eq_cellIndex)), ?_⟩
  refine (cubeUnit_cubeSide_val _ j _ _ _).trans ((congrArg (prefixHom j) h).trans ?_)
  rw [prefixHom_comp, prefixHom_faceHom, eqToHom_map, Category.assoc, eqToHom_trans]

/-- The edge times the cube of a map read on the cube is the face of the map. -/
theorem cubeEdge_app_cubeEdgeCorep {n : ℕ} {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (g : Local.Index.mk 1 (prefixIndex n edgeIndex) ⟶ d) :
    ((cubeEdge n).app d).app l (((cubeEdgeCorep n).app d).app l g) =
      Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) ≫ g :=
  congrArg (Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) ≫ ·)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.hom_inv_id (cubeEdgeCorep n)) d) l) g)

/-- **The right short edge times the cube** is the cube in the sides, read at a transport. -/
theorem exists_rightEdgePoint (j : ℕ) :
    ∃ e : Local.Index.mk 1 (cubeIndex (j + 1)) = (forgetLast (j + 1)).obj
        ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 0))),
      ((cubeEdge j).app _).app (op ⦋0⦌) (eqToHom e) =
        prefixHom j (pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) := by
  let e₀ : Local.Index.mk 1 (prefixIndex j edgeIndex) =
      (lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 0)) :=
    (lastTwo_obj_prefix j edgeIndex).symm.trans (congrArg (lastTwo j).obj
      (congrArg (Local.Index.mk 1) edgeIndex_eq_cellIndex))
  refine ⟨(congrArg (Local.Index.mk 1) (prefixIndex_edgeIndex_castSucc j)).symm.trans
    (congrArg (forgetLast (j + 1)).obj e₀), ?_⟩
  have hc : ((cubeEdgeCorep j).app _).app (op ⦋0⦌) (eqToHom e₀) =
      eqToHom ((congrArg (Local.Index.mk 1) (prefixIndex_edgeIndex_castSucc j)).symm.trans
        (congrArg (forgetLast (j + 1)).obj e₀)) := by
    refine (initCorep_app (l := op ⦋0⦌) _ (eqToHom e₀)).trans ?_
    rw [initRead, eqToHom_map]
    exact eqToHom_trans _ _
  rw [← hc]
  refine (cubeEdge_app_cubeEdgeCorep (eqToHom e₀)).trans ?_
  have h : pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
      Local.faceHom edgeVertices (Function.Embedding.refl (Fin 1)) ≫
        eqToHom (congrArg (Local.Index.mk 1) edgeIndex_eq_cellIndex) := by
    rw [Local.faceHom_refl edgeVertices
      (fun i ↦ SimplexCategory.Hom.mk (edgeVertices i).toOrderHom) (fun _ _ ↦ rfl),
      vertexIndex_comp_eqToHom _ edgeIndex_eq_cellIndex]
    refine congrArg (Local.vertexIndex 1) (funext fun i ↦ ?_)
    rw [Pi.comp_apply, Functor.eqToHom_proj]
    fin_cases i <;> refine Eq.trans ?_ (Category.id_comp _).symm <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))
  rw [h, prefixHom_comp, prefixHom_faceHom, eqToHom_map, Category.assoc]
  exact congrArg (_ ≫ ·) (eqToHom_trans _ _).symm

/-- A face read in one direction more, forwards. -/
theorem truncatedElement_val {t : LowerSet (Local.Face 1 pairIndex)} (d : Local.Index 2)
    (z : ((part t).toDiagram.obj d) _⦋0⦌) :
    ∃ e, (((cubeAll t j).app _).app (op ⦋0⦌) (truncatedElement d z)).1 =
      prefixHom j z.1 ≫ eqToHom e := by
  obtain ⟨e, he⟩ := appendLastAdjunction_unit_app ((lastTwo j).obj d)
  refine ⟨e, ?_⟩
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((cubeAll t j).naturality _) (op ⦋0⦌)) _)).trans ?_
  exact (congrArg (· ≫ _) (cubeUnit_cubeAll_val t j d (op ⦋0⦌) z)).trans
    (congrArg (prefixHom j z.1 ≫ ·) he)

/-- A face read in one direction more, backwards. -/
theorem reversedElement_val {t : LowerSet (Local.Face 1 pairIndex)} (d : Local.Index 2)
    (z : ((part t).toDiagram.obj d) _⦋0⦌) :
    ∃ e, (((cubeAll t j).app _).app (op ⦋0⦌) (reversedElement d z)).1 =
      prefixHom j z.1 ≫ eqToHom e := by
  obtain ⟨e, he⟩ := appendLastAdjunction_unit_app ((lastTwo j).obj d)
  refine ⟨e, ?_⟩
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((cubeAll t j).naturality _) (op ⦋0⦌)) _)).trans ?_
  refine (congrArg (· ≫ _) (cubeUnit_cubeAll_val t j d (op ⦋0⦌) z)).trans
    (congrArg (prefixHom j z.1 ≫ ·) ?_)
  rw [he, eqToHom_map]
  rfl

/-- The square read forwards or backwards is the cube times the square of the corner. -/
theorem exists_cornerCube_point (j : ℕ) :
    ∃ e, prefixHom j (boxElement).1 = Local.faceHom (q := cubeIndex (j + 2))
      (cubeBox j Local.cornerVertices) (Function.Embedding.refl (Fin 1)) ≫ eqToHom e := by
  have hu : Local.unitIndex = DualPart.cellIndex 1 1 :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h : (boxElement).1 = Local.faceHom (q := Local.unitIndex) Local.cornerVertices
      (Function.Embedding.refl (Fin 1)) ≫ eqToHom (congrArg (Local.Index.mk 1) hu) := by
    rw [Local.faceHom_refl (q := Local.unitIndex) Local.cornerVertices
      (fun i ↦ SimplexCategory.Hom.mk (Local.cornerVertices i).toOrderHom) (fun _ _ ↦ rfl),
      vertexIndex_comp_eqToHom _ hu]
    refine congrArg (Local.vertexIndex 1) (funext fun i ↦ ?_)
    rw [Pi.comp_apply, Functor.eqToHom_proj]
    fin_cases i <;> refine Eq.trans ?_ (Category.id_comp _).symm <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))
  refine ⟨(lastTwo_obj_unitIndex j).symm.trans
    (congrArg (lastTwo j).obj (congrArg (Local.Index.mk 1) hu)), ?_⟩
  rw [h, prefixHom_comp, prefixHom_faceHom_cubeBox, eqToHom_map, Category.assoc, eqToHom_trans]

/-- **The square of a cap of one dimension less**, read forwards in one direction more. -/
def boxPoint (j : ℕ) : ((forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram).obj
    ((appendLast (j + 2)).obj ((lastTwo j).obj
      (Local.Index.mk 1 (DualPart.cellIndex 1 1))))) _⦋0⦌ :=
  ((cubeAll pairCorner j).app _).app (op ⦋0⦌) (truncatedElement _ boxElement)

/-- The square is the cube times the square of the corner. -/
theorem boxPoint_val (j : ℕ) :
    ∃ e, (boxPoint j).1 = Local.faceHom (q := cubeIndex (j + 2))
      (cubeBox j Local.cornerVertices) (Function.Embedding.refl (Fin 1)) ≫ eqToHom e := by
  obtain ⟨e, he⟩ := truncatedElement_val (j := j) _ boxElement
  obtain ⟨e', he'⟩ := exists_cornerCube_point j
  exact ⟨e'.trans e, he.trans ((congrArg (· ≫ eqToHom e) he').trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans e' e))))⟩

/-- The top triangle misses the square. -/
theorem topElement_mem_cornerBoundary :
    Local.face (d := Local.Index.mk 1 (DualPart.cellIndex 2 0)) (topElement).1 ∈
      cornerBoundary := by
  refine ⟨topElement.2, fun h ↦ ?_⟩
  obtain ⟨-, -, h₁⟩ := h
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h₁ (Finset.mem_insert_self _ _))
  exact (by decide : ∀ _ : Fin 1, (1 : Fin 3) ≠ 0) q hq

/-- **The top of a cap of one dimension less**, in its boundary. -/
def topPoint (j : ℕ) : ((forgetLast (j + 2) ⋙ (part (cubeCornerBoundary j)).toDiagram).obj
    ((appendLast (j + 2)).obj ((lastTwo j).obj
      (Local.Index.mk 1 (DualPart.cellIndex 2 0))))) _⦋0⦌ :=
  ((cubeSide cornerBoundary_le j).app _).app (op ⦋0⦌)
    (truncatedElement _ (⟨_, topElement_mem_cornerBoundary⟩ :
      ((part cornerBoundary).toDiagram.obj (Local.Index.mk 1 (DualPart.cellIndex 2 0))) _⦋0⦌))

/-- The top is the face of the top triangle. -/
theorem topPoint_val (j : ℕ) :
    ∃ e, (topPoint j).1 = prefixHom j (topElement).1 ≫ eqToHom e := by
  obtain ⟨e, he⟩ := appendLastAdjunction_unit_app
    ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 2 0)))
  refine ⟨e, ?_⟩
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((cubeSide cornerBoundary_le j).naturality _) (op ⦋0⦌)) _)).trans ?_
  exact (congrArg (· ≫ _) (cubeUnit_cubeSide_val _ j _ (op ⦋0⦌) _)).trans
    (congrArg (prefixHom j (topElement).1 ≫ ·) he)

end CobordismGeneral.Values
