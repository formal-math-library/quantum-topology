/-
Rows of pinned squares with idle columns over oriented members in one component.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EmptyComponents
import Canon.FusionFieldTheory.Proofs.Extension.StillFrames

/-!
# Frames of squares over oriented members in one component

Let an oriented theory be a point on the bordisms without points and read curves in a diagram
where those without points go to one point. Two pinned squares with idle columns over members in
one component, one of which has columns without points, are joined by a path along which the
columns stay without points. So their rows are joined by cells which carry the one square to the
other and keep all values at boundaries of the point. Over the maximum there is such a square.

## Main results

* `FusionFieldTheory.Extension.exists_frame_of_π₀_eq`: **frames along components.**
* `FusionFieldTheory.Extension.exists_idlePins_maximumMember`: pins over the maximum.
* `FusionFieldTheory.Extension.exists_frame_upperMember`: from the upper side to the maximum.
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines)
open FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (const)

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z} {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {π : pointDiagram ⟶ Z} (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {p : levelPoint (pinned (diagramCells Z)) 0}
  (hp : imageAt (pinnedι _) p =
    (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex)
  {a : LabelBicat hZ oneLabel}

include hr in
/-- Paths of rows over one cut without points stand still at the point. -/
theorem imageCurve_rowCurves_of_mem
    (x : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex 0 0))) _⦋1⦌) (hx : orientedEmpty.Mem x) :
    imageCurve q ((rowCurves 1 0).app (op ⦋1⦌) x) = (F.obj (lineIndex 1 ⦋0⦌)).σ 0
      ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := by
  refine Eq.trans (congrArg (fun k ↦ (k.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
    (⟨_, rowCurves_mem_emptyPart x hx⟩ : ((emptyLines.obj (lineIndex 1 ⦋0⦌))) _⦋1⦌)) hr) ?_
  refine Eq.trans (congrArg ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)) ?_)
    (SSet.σ_naturality_apply _ 0 _)
  exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

include hG hr hp in
/-- **Frames along components.** Two pinned squares with idle columns over members in one
component, the columns of one without points, have rows joined by cells which carry the one square
to the other and keep every value at a boundary of the point, also after maps of targets. -/
theorem exists_frame_of_π₀_eq {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hzz : SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z'))
    (hmem : ∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z)))
    (hzv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        idleColumn p)
    (hzv' : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') =
        idleColumn p)
    {f g f' g' : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g.edge)
    (hf' : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = f'.edge)
    (hg' : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = g'.edge) :
    ∃ (i : f ≅ f') (i' : g ≅ g'),
      (HoPoint.edgeHom (p := f.point) (q := g.point) _ hf hg : f ⟶ g) ≫ i'.hom =
          i.hom ≫ (HoPoint.edgeHom (p := f'.point) (q := g'.point) _ hf' hg' : f' ⟶ g') ∧
      (∀ {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {u : levelPoint (pinned (diagramCells Z)) 0},
        IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hZ oneLabel} {P : e ⟶ a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p P.edge →
          (∀ (V : P ≫ f ⟶ P) (V' : P ≫ f' ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ i.hom ≫ V' = V) ∧
          ∀ (V : P ≫ g ⟶ P) (V' : P ≫ g' ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ i'.hom ≫ V' = V) ∧
      ∀ {Z' : Local.Diagram 2} (ψ : Z ⟶ Z')
        {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z'.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z'}
        {u : levelPoint (pinned (diagramCells Z')) 0},
        IsStrictBoundary (φ ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hZ' oneLabel}
          {P : e ⟶ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).obj a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (targetPin ψ p) P.edge →
          (∀ (V : P ≫ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f ⟶ P)
              (V' : P ≫ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f' ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map₂ i.hom ≫ V' = V) ∧
          (∀ (V : P ≫ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g ⟶ P)
              (V' : P ≫ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g' ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map₂ i'.hom ≫ V' = V) := by
  let D := orientedMembers h 1
  have := D.kanComplex 1 1
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq hzz
  let col := fun v : Fin 2 ↦ ((fieldBord (structureClassType 2 (Signs 2))).map
    (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋1⦌) γ.edge
  have hcol : ∀ v, orientedEmpty.Mem (col v) := fun v ↦
    mem_emptyPart_of_map (D := structureClassType 2 (Signs 2)) rfl (SimplexCategory.δ 1).op _ (by
      change (Rotation.emptyPart (structureClassType 2 (Signs 2))).Mem
        (((fieldBord (structureClassType 2 (Signs 2))).obj _).δ 1 (col v))
      refine Eq.mpr (congrArg _ ?_) (hmem v)
      exact (SSet.δ_naturality_apply _ 1 γ.edge).symm.trans (congrArg _ γ.src_eq))
  refine D.exists_frame_of_stillEdge (γ := γ.edge) (fun j v ↦ ?_) (fun v ↦ ?_) γ.src_eq γ.tgt_eq
    hzv hzv' hf hg hf' hg'
  · refine Eq.trans (congrArg (imageCurve q) ?_) (imageCurve_rowCurves_of_mem hr _
      (orientedEmpty.mem_app (cellMap 1 (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ j)) (hcol v)))
    refine congrArg (fun k ↦ k.app (op ⦋1⦌) γ.edge) (?_ :
      (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j)) ≫
          rowCurves 1 1 ≫ curves.map (lineMap 1 (const ⦋0⦌ ⦋1⦌ v)) =
        (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)) ≫
          (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ j)) ≫ rowCurves 1 0)
    rw [show rowCurves 1 1 ≫ curves.map (lineMap 1 (const ⦋0⦌ ⦋1⦌ v)) =
      (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)) ≫
        rowCurves 1 0 from (rowCurves_map 1 _).symm, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, cellMap_comp, cellMap_comp]
    simp only [Category.comp_id, Category.id_comp]
  · exact (congrArg (fun k ↦ k.app (op ⦋1⦌) (⟨_, hcol v⟩ :
      (orientedEmpty.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 1))) _⦋1⦌))
        (orientedEmpty_column_value hG hp)).trans (const_app_one_apply _ _)

include hG hp in
/-- **Pins over the maximum.** Some pinned square with idle columns is over the maximum. -/
theorem exists_idlePins_maximumMember :
    ∃ z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌,
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = maximumMember ∧
      ∀ v : Fin 2,
        columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
          idleColumn p := by
  obtain ⟨K, hK, hKv⟩ := exists_pinned_gridFamily (Y := diagramCells Z) (a := 1) (b := 1) (n := 0)
    ((G.app _).app (op ⦋0⦌) maximumMember) (fun _ ↦ idleColumn p) fun v ↦ by
      refine Eq.trans ?_ (congrArg (fun k ↦ k.app (op ⦋0⦌) maximumMember)
        (G.naturality (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))))
      exact ((congrArg (fun k ↦ k.app (op ⦋0⦌) (⟨_, column_maximumMember_mem v⟩ :
        (orientedEmpty.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 1))) _⦋0⦌))
          (orientedEmpty_column_value hG hp)).trans (SSet.const_app_vertex _ _)).symm
  obtain ⟨z, hz, hz'⟩ := (orientedMembers h 1).exists_pins hK
  exact ⟨z, hz', fun v ↦ hz ▸ hKv v⟩

include hG hr hp in
/-- **From the upper side to the maximum.** Pinned squares with idle columns over the upper side
and over the maximum have rows joined by cells which carry the one to the other and keep every
value at a boundary of the point. -/
theorem exists_frame_upperMember {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = upperMember)
    (hz' : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' = maximumMember)
    (hzv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        idleColumn p)
    (hzv' : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') =
        idleColumn p)
    {f g f' g' : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g.edge)
    (hf' : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = f'.edge)
    (hg' : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = g'.edge) :
    ∃ (i : f ≅ f') (i' : g ≅ g'),
      (HoPoint.edgeHom (p := f.point) (q := g.point) _ hf hg : f ⟶ g) ≫ i'.hom =
          i.hom ≫ (HoPoint.edgeHom (p := f'.point) (q := g'.point) _ hf' hg' : f' ⟶ g') ∧
      ∀ {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {u : levelPoint (pinned (diagramCells Z)) 0},
        IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hZ oneLabel} {P : e ⟶ a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p P.edge →
          (∀ (V : P ≫ f ⟶ P) (V' : P ≫ f' ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ i.hom ≫ V' = V) ∧
          ∀ (V : P ≫ g ⟶ P) (V' : P ≫ g' ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ i'.hom ≫ V' = V :=
  exists_frame_of_π₀_eq h hG hr hp
    ((congrArg SSet.π₀.mk hz).trans (π₀_mk_upperMember.trans (congrArg SSet.π₀.mk hz').symm))
    (fun v ↦ hz.symm ▸ column_upperMember_mem v) hzv hzv' hf hg hf' hg' |>.elim
      fun i ⟨i', hnat, hval, _⟩ ↦ ⟨i, i', hnat, hval⟩

end FusionFieldTheory.Extension
