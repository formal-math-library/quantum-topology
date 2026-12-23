/-
Triangles of rows along paths of curves cut in two with empty outer cuts.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveRegular
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.EmptyFirst
import Canon.FusionFieldTheory.Proofs.Extension.StillFrames
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Frames of triangles of rows

Let curves without points have constant cells at one pinned point and go to one point under a
map of diagrams. A triangle of pinned rows over curves cut in two, pinned at the point on its
outer cuts where these curves have no point, moves along any path of curves to such a triangle at
the end. The cells of the paths of the two short rows paste to a cell of the long rows which
carries the values on these at every boundary of the point.

## Main results

* `FusionFieldTheory.Extension.exists_triangleFrame_of_π₀_eq`: **the frame.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines)
open scoped Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (δ σ const)

/-- **The frame of a triangle of rows.** Along a path of curves cut in two whose outer cuts have
no point, a pinned triangle at the point there moves to one over the end, and the cells of its
short sides paste to a cell of its long sides which carries their values at every boundary of the
point. -/
theorem exists_triangleFrame_of_π₀_eq {Z : Local.Diagram 2}
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)} {φ : forgetLast ⋙ curves ⟶ Z}
    {p : levelPoint (pinned (diagramCells Z)) 0}
    (hφ : (Rotation.emptyPart (frameType 1 1)).ι.app (lineIndex 1 ⦋0⦌) ≫ curveCells φ 1 0 0 =
      SSet.const (imageAt (pinnedι _) p))
    {κ κ' : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌} (hκ : SSet.π₀.mk κ = SSet.π₀.mk κ')
    (h₀ : (Rotation.emptyPart (frameType 1 1)).Mem (cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ))
    (h₂ : (Rotation.emptyPart (frameType 1 1)).Mem (cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ))
    {L : levelPoint (pinned (diagramCells Z)) 2}
    (hL : imageAt (pinnedι _) L = (curveCells φ 1 2 0).app (op ⦋0⦌) κ)
    (hL₀ : levelMap (const ⦋0⦌ ⦋2⦌ 0) L = p) (hL₂ : levelMap (const ⦋0⦌ ⦋2⦌ 2) L = p) :
    ∃ L' : levelPoint (pinned (diagramCells Z)) 2,
      imageAt (pinnedι _) L' = (curveCells φ 1 2 0).app (op ⦋0⦌) κ' ∧
      levelMap (const ⦋0⦌ ⦋2⦌ 0) L' = p ∧ levelMap (const ⦋0⦌ ⦋2⦌ 2) L' = p ∧
      ∃ (w₀ : (isMarked_label hZ oneLabel).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 1)
          (edgeOf (pinned (diagramCells Z)) L' 0 1))
        (w₁ : (isMarked_label hZ oneLabel).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2)
          (edgeOf (pinned (diagramCells Z)) L' 1 2)),
        IsIso w₀ ∧ IsIso w₁ ∧
        ∀ {e a : LabelBicat hZ oneLabel} {l l' : a ⟶ a}
          (hl : edgeOf (pinned (diagramCells Z)) L 0 2 = l.edge)
          (hl' : edgeOf (pinned (diagramCells Z)) L' 0 2 = l'.edge)
          {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
          (_ : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
          {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
          {h : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
            Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
          {u : levelPoint (pinned (diagramCells Z)) 0}
          (_ : IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h)
          (_ : imageAt (pinnedι _) u = headValue h 0)
          {P : e ⟶ a}
          (_ : IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p
            P.edge)
          {Vl : P ≫ l ⟶ P} {Vl' : P ≫ l' ⟶ P}
          (_ : IsRowValue W₀ u ((q.app _).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) κ)) Vl)
          (_ : IsRowValue W₀ u ((q.app _).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) κ')) Vl'),
          P ◁ (eqToHom (congrArg HoPoint.mk hl.symm) ≫
            paste (isMarked_label hZ oneLabel).isPinned (i := 0) (j := 1) (k := 2) (i' := 0)
              (j' := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide) w₀ w₁ ≫
            eqToHom (congrArg HoPoint.mk hl') :
              (isMarked_label hZ oneLabel).isPinned.Cell l.edge l'.edge) ≫ Vl' = Vl := by
  have : SSet.KanComplex (curves.obj (lineIndex 1 ⦋2⦌)) :=
    DimensionOne.kanComplex_fieldBord_obj (frameType 1 1) _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hκ
  let P₂ := pinned (diagramCells Z)
  -- the outer cuts stay empty
  have hmem : ∀ i, (Rotation.emptyPart (frameType 1 1)).Mem (cutsAt (const ⦋0⦌ ⦋2⦌ i) κ) →
      (Rotation.emptyPart (frameType 1 1)).Mem (cutsAt (const ⦋0⦌ ⦋2⦌ i) γ.edge) := fun i hi ↦
    mem_emptyPart_of_map rfl (δ (1 : Fin 2)).op _ (by
      change (Rotation.emptyPart (frameType 1 1)).Mem ((curves.obj (lineIndex 1 ⦋0⦌)).δ 1 _)
      rw [← SSet.δ_naturality_apply, γ.src_eq]
      exact hi)
  have hstillImage : ∀ i, (Rotation.emptyPart (frameType 1 1)).Mem
      (cutsAt (const ⦋0⦌ ⦋2⦌ i) γ.edge) → imageAt (pinnedι _) (stillPin p) =
        (curveCells φ 1 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ i) γ.edge) := fun i hi ↦ by
    refine Eq.trans ?_ (congrArg (fun k ↦ k.app (op ⦋1⦌)
      (⟨_, hi⟩ : ((Rotation.emptyPart (frameType 1 1)).toDiagram.obj (lineIndex 1 ⦋0⦌)) _⦋1⦌))
        hφ.symm)
    exact (SSet.σ_naturality_apply _ 0 p).trans (const_app_one_apply _ _).symm
  -- the pins
  let c := fun i : Fin 3 ↦ levelMap (const ⦋0⦌ ⦋2⦌ i) L
  have hc : imageAt (pinnedι _) (c 1) =
      (curveCells φ 1 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ 1) κ) :=
    (faceAt_imageAt _ _ L).symm.trans ((congrArg (faceAt _) hL).trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) κ)
        (curveCells_map φ (const ⦋0⦌ ⦋2⦌ 1) (𝟙 ⦋0⦌))))
  let π₀₀ := ((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration π₀₀ :=
    fibration_pinnedι_app (isSegalSpace_cells_row hZ oneLabel) (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨x, hx₁, hx⟩ := Canon.exists_lift_edge π₀₀ (c 1) 1
    ((curveCells φ 1 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ 1) γ.edge))
    (((SSet.δ_naturality_apply (curveCells φ 1 0 0) 1 _).symm.trans (congrArg _
      ((SSet.δ_naturality_apply _ 1 _).symm.trans (congrArg _ γ.src_eq)))).trans hc.symm)
  let g : Fin 3 → ((P₂ _⦋0⦌) _⦋0⦌) _⦋1⦌ := ![stillPin p, x, stillPin p]
  have hg : ∀ i, imageAt (pinnedι _) (g i) =
      (curveCells φ 1 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ i) γ.edge) :=
    Fin.forall_fin_succ.2 ⟨hstillImage 0 (hmem 0 h₀),
      Fin.forall_fin_two.2 ⟨hx, hstillImage 2 (hmem 2 h₂)⟩⟩
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_columns (Y := diagramCells Z) (a := op ⦋2⦌) (b := op ⦋0⦌)
    ((curveCells φ 1 2 0).app (op ⦋1⦌) γ.edge) g (fun i ↦ (hg i).trans
      (congrArg (fun t ↦ t.app (op ⦋1⦌) γ.edge) (curveCells_map φ (const ⦋0⦌ ⦋2⦌ i) (𝟙 ⦋0⦌))).symm)
  have hcut : ∀ (d : Fin 2) (i : Fin 3), levelMap (const ⦋0⦌ ⦋2⦌ i)
      (((P₂ _⦋2⦌) _⦋0⦌).δ d Γ) = ((P₂ _⦋0⦌) _⦋0⦌).δ d (g i) := fun d i ↦
    (SSet.δ_naturality_apply _ d Γ).trans (congrArg _ (hΓv i))
  have hend : ∀ d, imageAt (pinnedι _) (((P₂ _⦋2⦌) _⦋0⦌).δ d Γ) =
      (curveCells φ 1 2 0).app (op ⦋0⦌) ((curves.obj (lineIndex 1 ⦋2⦌)).δ d γ.edge) := fun d ↦
    (SSet.δ_naturality_apply _ d Γ).trans ((congrArg _ hΓ).trans
      (SSet.δ_naturality_apply _ d γ.edge).symm)
  have hΓ₁ : ((P₂ _⦋2⦌) _⦋0⦌).δ 1 Γ = L := by
    refine pinned_grid_ext ((hend 1).trans ((congrArg _ γ.src_eq).trans hL.symm)) fun i ↦ ?_
    refine (hcut 1 i).trans ?_
    fin_cases i
    exacts [(δ_stillPin p 1).trans hL₀.symm, hx₁, (δ_stillPin p 1).trans hL₂.symm]
  let L' := ((P₂ _⦋2⦌) _⦋0⦌).δ 0 Γ
  refine ⟨L', (hend 0).trans (congrArg _ γ.tgt_eq), (hcut 0 0).trans (δ_stillPin p 0),
    (hcut 0 2).trans (δ_stillPin p 0), ?_⟩
  -- the cells of the sides
  have hv : intervalVertex 0 ≫ SSet.yonedaEquiv.symm Γ = SSet.const L ∧
      intervalVertex 1 ≫ SSet.yonedaEquiv.symm Γ = SSet.const L' := by
    refine ⟨?_, ?_⟩
    · rw [← hΓ₁, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  obtain ⟨T, hT⟩ := exists_cell_of_trianglePath (isMarked_label hZ oneLabel).isPinned hv.1 hv.2
  have hiso : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {e₁ e₂ : levelPoint P₂ 1}
      (he₁ : levelMap θ (triangleOf P₂ L 0 1 2) = e₁)
      (he₂ : levelMap θ (triangleOf P₂ L' 0 1 2) = e₂),
      IsIso ((isMarked_label hZ oneLabel).isPinned.face _ he₁ he₂ T) := fun θ _ _ he₁ he₂ ↦
    isIso_of_arrow_pathArrow _ _ (hT θ he₁ he₂)
  refine ⟨(isMarked_label hZ oneLabel).isPinned.face _ (IsPinned.levelMap_δ_two L 0 1 2)
      (IsPinned.levelMap_δ_two L' 0 1 2) T,
    (isMarked_label hZ oneLabel).isPinned.face _
      (IsPinned.levelMap_δ_zero L (by decide : (0 : Fin 3) ≤ 1) (by decide))
      (IsPinned.levelMap_δ_zero L' (by decide : (0 : Fin 3) ≤ 1) (by decide)) T,
    hiso _ _ _, hiso _ _ _, ?_⟩
  intro e a l l' hl hl' F q r hr W₀ h u hW hu P hP Vl Vl' hVl hVl'
  let Γl := faceAt (δ (1 : Fin 3)) Γ
  have hedge : ∀ d, ((P₂ _⦋1⦌) _⦋0⦌).δ d Γl =
      levelMap (δ (1 : Fin 3)) (((P₂ _⦋2⦌) _⦋0⦌).δ d Γ) := fun d ↦
    (SSet.δ_naturality_apply _ d Γ).symm
  have h02 : ∀ M : levelPoint P₂ 2, edgeOf P₂ M 0 2 = levelMap (δ (1 : Fin 3)) M := fun M ↦
    congrArg (levelMap · M) (by decide)
  have hsrc : ((P₂ _⦋1⦌) _⦋0⦌).δ 1 Γl = l.edge :=
    (hedge 1).trans ((congrArg _ hΓ₁).trans ((h02 L).symm.trans hl))
  have htgt : ((P₂ _⦋1⦌) _⦋0⦌).δ 0 Γl = l'.edge := (hedge 0).trans ((h02 L').symm.trans hl')
  have himg : imageAt (pinnedι _) Γl =
      (curveCells φ 1 1 0).app (op ⦋1⦌) (cutsAt (δ (1 : Fin 3)) γ.edge) :=
    (faceAt_imageAt _ _ Γ).symm.trans ((congrArg (faceAt _) hΓ).trans
      (congrArg (fun t ↦ t.app (op ⦋1⦌) γ.edge) (curveCells_map φ (δ (1 : Fin 3)) (𝟙 ⦋0⦌))))
  -- the ends stand still
  have hq : ∀ (v : Fin 2) (i : Fin 3), const ⦋0⦌ ⦋1⦌ v ≫ δ (1 : Fin 3) = const ⦋0⦌ ⦋2⦌ i →
      (Rotation.emptyPart (frameType 1 1)).Mem (cutsAt (const ⦋0⦌ ⦋2⦌ i) γ.edge) →
      g i = stillPin p →
      imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt (δ (1 : Fin 3)) γ.edge)) =
          (F.obj (lineIndex 1 ⦋0⦌)).σ 0
            ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) ∧
        columnAt v Γl = stillPin p := fun v i hi hm hgi ↦ by
    refine ⟨?_, (faceAt_faceAt _ _ Γ).trans
      ((congrArg (faceAt · Γ) hi).trans ((hΓv i).trans hgi))⟩
    rw [cutsAt_cutsAt, hi]
    refine Eq.trans (congrArg (fun k ↦ (k.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
      (⟨_, hm⟩ : (emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋1⦌)) hr) ?_
    refine Eq.trans ?_ (SSet.σ_naturality_apply _ 0 _)
    exact congrArg ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  have hstill : ∀ v : Fin 2,
      imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt (δ (1 : Fin 3)) γ.edge)) =
          (F.obj (lineIndex 1 ⦋0⦌)).σ 0
            ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) ∧
        columnAt v Γl = stillPin p := Fin.forall_fin_two.2
    ⟨hq 0 0 (by decide) (hmem 0 h₀) rfl, hq 1 2 (by decide) (hmem 2 h₂) rfl⟩
  -- the cell of the path of long sides
  have hη : ∀ {η : l ⟶ l'}, HoPoint.arrow (p := l.point) (q := l'.point) η =
      (pathArrow (SSet.yonedaEquiv.symm Γl)).map (constMap (P₂ _⦋1⦌)) → P ◁ η ≫ Vl' = Vl :=
    fun {η} hη ↦ by
      have : IsIso (C := HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1)) η :=
        isIso_of_arrow_pathArrow (p := l.point) (q := l'.point) η _ hη
      refine IsRowValue.eq_of_stillPath hW hu hP (κ₁ := cutsAt (δ (1 : Fin 3)) γ.edge)
        (fun v ↦ (hstill v).1) himg (fun v ↦ (hstill v).2) hsrc htgt
        (η := isoOfCell (asIso η)) hη ?_ ?_
      · rw [← SSet.δ_naturality_apply, γ.src_eq]
        exact hVl
      · rw [← SSet.δ_naturality_apply, γ.tgt_eq]
        exact hVl'
  refine hη ?_
  have hpaste := paste_eq_face (isMarked_label hZ oneLabel).isPinned
    (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := (by decide : (1 : Fin 3) ≤ 2))
    (hij' := (by decide : (0 : Fin 3) ≤ 1)) (hjk' := (by decide : (1 : Fin 3) ≤ 2)) T rfl rfl
  rw [hpaste]
  have hconj : ∀ {x y x' y' : HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1)} (hp : x' = x)
      (hq : y = y') (w : x ⟶ y), HoPoint.arrow (eqToHom hp ≫ w ≫ eqToHom hq) = HoPoint.arrow w := by
    rintro x y x' y' rfl rfl w
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (hconj _ _ _).trans ((hT _ _ _).trans ?_)
  rw [SSet.yonedaEquiv_symm_comp]

end FusionFieldTheory.Extension
