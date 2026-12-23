/-
The two sides of an oriented boundary in the frame of the selected boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.LowerFrame
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.UpperCounit
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedHx

/-!
# The sides in the frame of a selected boundary

Let an oriented theory be a point on the bordisms without points and cut to the curves of a plane
theory. Squares with idle columns over the two sides of the boundary share their middle row. Read
on the long edge of the selected boundary and at the idle rows, the one over the lower side is
that over the minimum
and the one over the upper side is a counit of the short edges moved by an invertible cell, which
fixes every cell of which a value on the arc is made. The cell to the long edge keeps all values
after maps of targets.

## Main results

* `FusionFieldTheory.Extension.imageCurve_cutsAt_row_of_mem`: cuts of rows without points.
* `FusionFieldTheory.Extension.exists_selectedFrames`: **the sides in the frame.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines arcCurve)
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (const δ σ)

section Rows

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z} {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {p : levelPoint (pinned (diagramCells Z)) 0}

/-- An invertible cell between edges is an invertible cell of their 1-morphisms. -/
theorem isIso_of_edge_eq {a b : LabelBicat hZ oneLabel} {f g : a ⟶ b}
    {X : levelPoint (pinned (diagramCells Z)) 1} (e : f.edge = X)
    (w : (isMarked_label hZ oneLabel).isPinned.Cell X g.edge) [IsIso w] {β : f ⟶ g}
    (hβ : β = (eqToHom (congrArg HoPoint.mk e) ≫ w :)) : IsIso β := by
  subst e hβ
  exact ((isoOfCell (f := f) (g := g) (eqToIso rfl ≪≫ asIso w)).isIso_hom :)

include hr in
/-- Rows over members whose columns are without points have cuts at the point. -/
theorem imageCurve_cutsAt_row_of_mem {c : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hmem : ∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c)))
    (j v : Fin 2) :
    imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) (((orientedMembers h 1).squareRow j ≫
      (orientedMembers h 1).curve 1).app (op ⦋0⦌) c)) =
      (r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex := by
  let D := orientedMembers h 1
  refine Eq.trans (congrArg (imageCurve q) ?_) (rowCurves_of_mem hr _
    (orientedEmpty.mem_app (cellMap 1 (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ j)) (hmem v)))
  refine Eq.trans ?_ (congrArg ((rowCurves 1 0).app (op ⦋0⦌)) (?_ :
    ((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))).app (op ⦋0⦌)
        (((fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
            ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) = _))
  · refine Eq.trans ?_ (congrArg (fun k ↦ (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)) ≫ rowCurves 1 0)).app (op ⦋0⦌) k)
        (D.snd_pinMap_app (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j) c))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (rowCurves_map 1 (const ⦋0⦌ ⦋1⦌ v)) (op ⦋0⦌)) _).symm
  · refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
      (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j)) ≫
          (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)) =
        (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)) ≫
          (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋0⦌) (const ⦋0⦌ ⦋1⦌ j))) (op ⦋0⦌)) _
    rw [← Functor.map_comp, ← Functor.map_comp, cellMap_comp, cellMap_comp]
    simp only [Category.comp_id, Category.id_comp]

include hr in
/-- Rows with idle columns over members with columns without points have values at boundaries of
the point. -/
theorem exists_idleRowValue {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
    {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
    {u : levelPoint (pinned (diagramCells Z)) 0}
    (hW : IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {e a : LabelBicat hZ oneLabel} {P : e ⟶ a}
    (hP : IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p P.edge)
    {c : ((orientedMembers h 1).Pins 1 1) _⦋0⦌} (j : Fin 2)
    (hcv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c) =
        idleColumn p)
    (hmem : ∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c)))
    {R : a ⟶ a} (hR : rowAt (const ⦋0⦌ ⦋1⦌ j)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = R.edge) :
    ∃ V : P ≫ R ⟶ P, IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow j ≫
      (orientedMembers h 1).curve 1).app (op ⦋0⦌) c)) V := by
  let D := orientedMembers h 1
  let κ := (D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c
  have hend : ∀ v : Fin 2, levelMap (const ⦋0⦌ ⦋1⦌ v) R.edge = p := fun v ↦
    hR ▸ (columnAt_rowAt _ _ _).trans ((congrArg (rowAt _) (hcv v)).trans (map_idleColumn p j))
  have hcut : ∀ v : Fin 2, imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) κ) =
      (r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex :=
    imageCurve_cutsAt_row_of_mem h hr hmem j
  have himg : mapPoint (pinnedι _) R.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) κ :=
    (congrArg (imageAt _) hR.symm).trans
      (congrArg (fun t : D.Pins 1 1 ⟶ _ ↦ t.app (op ⦋0⦌) c) (D.fst_squareRow_curve j))
  obtain ⟨V, hV⟩ := exists_isRowValue (R := R) (Fa := P) (Fb := P) hW hu himg
    ((isBoundary_whiskerLeft_iff q W₀).2 (by
      rw [hcut 0, show startOf R.edge = p from
        (congrArg (levelMap · R.edge) (by decide)).trans (hend 0)]
      exact hP))
    ((isBoundary_whiskerLeft_iff q W₀).2 (by
      rw [hcut 1, show endOf R.edge = p from
        (congrArg (levelMap · R.edge) (by decide)).trans (hend 1)]
      exact hP))
  exact ⟨V, (isRowValue_whiskerLeft_iff q W₀).1 hV⟩

/-- The upper row of the minimum reads the arc of the cap. -/
theorem imageCurve_upperRow_minimumMember {c : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hc : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c =
      minimumMember) :
    imageCurve q (((orientedMembers h 1).squareRow 1 ≫
      (orientedMembers h 1).curve 1).app (op ⦋0⦌) c) =
      (arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)) := by
  have hm := hc.trans minimumMember_eq_idleMember
  change imageCurve q ((rowCurves 1 1).app (op ⦋0⦌)
    ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 0 ⟶ _).app (op ⦋0⦌)
      (((orientedMembers h 1).pinMap _ _).app (op ⦋0⦌) c))) = _
  rw [(orientedMembers h 1).snd_pinMap_app, hm]
  exact congrArg (fun k ↦ k.app (op ⦋0⦌) (cornerSquare planeVertex)) (idleMember_top q)

end Rows

/-- The long cut of the top arcs is the arc of the cap. -/
theorem arcCurve_topCut_eq_cutsAt {F : Local.Diagram 1} (q : curves ⟶ F)
    (s : directionSimplices _⦋0⦌) :
    (arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) =
      (q.app _).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3))
        (((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌) (topArcs s))) := by
  refine (arcCurve_topCut q s).trans ?_
  have e : CircleValue.rowBack 1 2 = inv (lineCell 1 2 0) :=
    IsIso.eq_inv_of_inv_hom_id (CircleValue.rowBack_rowLine 1 2)
  rw [topCurve, e]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (q.naturality _) (op ⦋0⦌)) _).symm


variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {v : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model C} {π : pointDiagram ⟶ model C}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v)
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  (hv : emptyCurves.ι ≫ strictHom v = toPoint emptyCurves.toDiagram ≫ π)
  {g' : planeRegular.toDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g' =
    Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom v)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)

include h hG hv hcut hr in
/-- **The sides in the frame.** -/
theorem exists_selectedFrames (hd : HasDuals C)
    {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g')))
    (hLp : ∀ i : Fin 2, levelMap (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L = pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} {r' : a ⟶ b} (adj : f₂ ⊣ r')
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    {zl zu zk : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hzl : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl = lowerMember)
    (hzu : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = upperMember)
    (hzk : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk =
      minimumMember)
    (hlv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) =
        idleColumn (pinPoint (pointCell π 0 0)))
    (huv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) =
        idleColumn (pinPoint (pointCell π 0 0)))
    (hkv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) =
        idleColumn (pinPoint (pointCell π 0 0)))
    {fl g fu f₀ g₀ : a ⟶ a}
    (hfl : edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = fl.edge)
    (hgl : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = g.edge)
    (hgu : edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = g.edge)
    (hfu : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = fu.edge)
    (hf₀ : edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = f₀.edge)
    (hg₀ : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) = g₀.edge)
    (hfx : fu.edge = levelMap (σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    (hflx : fl.edge = levelMap (σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    (hf₀x : f₀.edge = levelMap (σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    {W₁ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model C}
    {h₁' : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
      (model C).obj (Local.Index.mk 1 (cellIndex 0 0))}
    {u₁ : levelPoint (pinned (diagramCells (model C))) 0}
    (hW₁ : IsStrictBoundary (strictHom v) (Functor.whiskerLeft joinIndex q ≫ W₁) 1 h₁')
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁' 0)
    {e₁ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {P₁ : e₁ ⟶ a}
    (hP₁ : IsInvertible P₁)
    (hP₁b : IsBoundary W₁ u₁ ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
      (pinPoint (pointCell π 0 0)) P₁.edge)
    (hg₀L : edgeOf (pinned (diagramCells (model C))) L 0 2 = g₀.edge)
    {β : g₀ ⟶ f₁ ≫ f₂}
    (hβ : β = (eqToHom (congrArg HoPoint.mk hg₀L.symm) ≫
      bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) :)) :
    ∃ (i₀ : fl ≅ f₀) (γ : g ≅ g₀) (θ : f₁ ≫ f₂ ⟶ f₁ ≫ f₂) (adj₂ : f₂ ⊣ f₁), IsIso θ ∧
      i₀.hom ≫ (idleIso f₀ hf₀x).hom = (idleIso fl hflx).hom ∧
      (HoPoint.edgeHom (p := fl.point) (q := g.point) _ hfl hgl : fl ⟶ g) ≫ γ.hom =
        i₀.hom ≫ (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) _ hf₀ hg₀ : f₀ ⟶ g₀) ∧
      γ.inv ≫ (HoPoint.edgeHom (p := g.point) (q := fu.point) _ hgu hfu : g ⟶ fu) ≫
          (idleIso fu hfx).hom =
        β ≫ θ ≫ adj₂.counit ∧
      (∀ {Z' : Local.Diagram 2} (ψ : model C ⟶ Z')
        {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z'.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z'}
        {u : levelPoint (pinned (diagramCells Z')) 0},
        IsStrictBoundary (strictHom v ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hZ' oneLabel} {P : e ⟶ (targetMap
            (Local.isSymmetricMonoidalComplete_curry_model hC) hZ' (Functor.curry.map ψ)
              oneLabel).obj a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (targetPin ψ (pinPoint (pointCell π 0 0))) P.edge →
          ∀ (V : P ≫ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ'
              (Functor.curry.map ψ) oneLabel).map g ⟶ P)
            (V' : P ≫ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ'
              (Functor.curry.map ψ) oneLabel).map g₀ ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) zl)) V →
            IsRowValue W₀ u
              ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V' →
              P ◁ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ'
                (Functor.curry.map ψ) oneLabel).map₂ γ.hom ≫ V' = V) ∧
      ∀ {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model C}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          (model C).obj (Local.Index.mk 1 (cellIndex 0 0))}
        {u : levelPoint (pinned (diagramCells (model C))) 0},
        IsStrictBoundary (strictHom v) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {P : a ⟶ a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (pinPoint (pointCell π 0 0)) P.edge →
          ∀ {V : P ≫ g₀ ⟶ P}, IsRowValue W₀ u
              ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V →
          ∀ (ι : 𝟙 a ⟶ P) {x : a ⟶ a} (ψ : f₁ ≫ f₂ ⟶ x) (o : x ⟶ P) [IsIso o],
            β ≫ ψ ≫ o = (λ_ g₀).inv ≫ ι ▷ g₀ ≫ V → θ ≫ ψ = ψ := by
  obtain ⟨i₀, γ, hi₀, hlow, hlowV, hlowMap⟩ := exists_frame_lowerMember h hG hr
    (mapPoint_pinnedι_pinPoint _) hzl hzk hlv hkv hfl hgl hf₀ hg₀ hflx hf₀x hW₁ hu₁ hP₁ hP₁b
  obtain ⟨adj₁, i, hup, hupV⟩ := exists_framedCounit_upperMember hC h hG hv hcut planeVertex hd
    hL hLp adj
    h₁ h₂ (l := g₀) hg₀L.symm hzu huv hgu hfu hfx hr
  let Ku : g ⟶ fu := HoPoint.edgeHom (p := g.point) (q := fu.point) _ hgu hfu
  have hup' : i.hom ≫ Ku ≫ (idleIso fu hfx).hom = β ≫ adj₁.counit := by
    subst hβ
    exact hup.trans (Category.assoc _ _ _).symm
  have : IsIso β := by
    have := isIso_bracket (h := isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
      oneLabel) (ω := L) (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂)
      (hij := of_decide_eq_true rfl) (hjk := of_decide_eq_true rfl)
      (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm))
    exact isIso_of_edge_eq hg₀L.symm _ hβ
  refine ⟨i₀, γ, inv β ≫ (γ.inv ≫ i.inv) ≫ β, adj₁, inferInstance, hi₀, hlow, ?_, ?_, ?_⟩
  · simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    exact congrArg (γ.inv ≫ ·) ((Iso.eq_inv_comp i).2 hup')
  · intro Z' ψ hZ' h₀ W₀ u hW hu e P hP V V' hV hV'
    exact hlowMap ψ hW hu hP V V' hV
      ((imageCurve_upperRow_minimumMember h hzk).symm ▸ hV')
  · intro W₀ h₀ u hW hu P hP V hV ι x χ o _ hχ
    obtain ⟨Vg, hVg⟩ := exists_idleRowValue h hr hW hu hP (c := zl) 1 hlv
      (fun v ↦ hzl.symm ▸ column_lowerMember_mem v) (R := g)
      ((congrArg (fun θ ↦ rowAt θ _) (by decide)).trans hgl)
    have hlo : P ◁ γ.hom ≫ V = Vg :=
      hlowV hW hu hP Vg V hVg ((imageCurve_upperRow_minimumMember h hzk).symm ▸ hV)
    have hhi : P ◁ i.hom ≫ Vg = V :=
      hupV hW hu hP (arcCurve_topCut_eq_cutsAt q planeVertex ▸ hV)
        (sideCurves_middle h hzl hzu ▸ hVg)
    have hT : P ◁ (γ.inv ≫ i.inv) ≫ V = V := by
      conv_lhs => rw [← hhi]
      rw [Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whiskerLeft_inv_hom_assoc, ← hlo,
        Bicategory.whiskerLeft_inv_hom_assoc]
    have hTχ : (γ.inv ≫ i.inv) ≫ β ≫ χ = β ≫ χ := by
      rw [← cancel_mono o, Category.assoc _ _ o, Category.assoc β χ o, hχ,
        Bicategory.leftUnitor_inv_naturality_assoc, Bicategory.whisker_exchange_assoc, hT]
    rw [Category.assoc, Category.assoc, hTχ, IsIso.inv_hom_id_assoc]

end FusionFieldTheory.Extension
