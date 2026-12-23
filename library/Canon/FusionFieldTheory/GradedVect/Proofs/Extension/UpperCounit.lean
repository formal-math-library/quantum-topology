/-
The square over the upper side framed by the selected boundary.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumCounit
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumFrame
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumRows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideFrames
import Canon.FusionFieldTheory.Proofs.Extension.FramedCounit
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle

/-!
# The upper side as a counit of the selected short edges

The upper side of an oriented theory is joined to the maximum of the second births, which carries
a counit over the arcs above it, and these are joined to the top of a selected boundary. So an
invertible cell from the long edge of the selected boundary to the lower row of a pinned square
with idle columns over the upper side keeps all values at boundaries of the point and makes the
square a counit of the two short edges.

## Main results

* `FusionFieldTheory.Extension.exists_framedCounit_upperMember`: **the upper side framed.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary IsCounitSquare)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines)
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

open SimplexCategory (δ const)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model C} {π : pointDiagram ⟶ model C}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom u)
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
  {g : planeRegular.toDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌)

/-- An arrow of pinned rows with both ends at a pin of a mark. -/
private def loopArr {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (R : levelPoint (pinned (diagramCells (model C))) 1) {p : levelPoint _ 0}
    (hR : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) R = p) (hp : markOf (pinnedMark _) p = a.mark) :
    a ⟶ a where
  edge := R
  start_eq := (congrArg (fun t ↦ markOf (pinnedMark _) t)
    ((congrArg (levelMap · R) (by decide)).trans (hR 0))).trans hp
  end_eq := (congrArg (fun t ↦ markOf (pinnedMark _) t)
    ((congrArg (levelMap · R) (by decide)).trans (hR 1))).trans hp

/-- Rows of pins with equal images and vertices are equal. -/
private theorem row_ext {R R' : levelPoint (pinned (diagramCells (model C))) 1}
    {p : levelPoint (pinned (diagramCells (model C))) 0}
    (h : mapPoint (pinnedι _) R = mapPoint (pinnedι _) R')
    (hR : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) R = p)
    (hR' : ∀ v, levelMap (const ⦋0⦌ ⦋1⦌ v) R' = p) : R = R' :=
  pinned_grid_ext (a := 1) (b := 0) h fun v ↦ (hR v).trans (hR' v).symm

include h hG hu hcut in
/-- **The upper side framed.** A pinned square with idle columns over the upper side is, read from
the long edge of the selected boundary by a cell which keeps the values at the point, a counit of
the short edges. -/
theorem exists_framedCounit_upperMember (hd : HasDuals C)
    {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L = pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} {l : a ⟶ a} {r' : a ⟶ b} (adj : f₂ ⊣ r')
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    (hl : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2)
    {z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = upperMember)
    (hzv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        idleColumn (pinPoint (pointCell π 0 0)))
    {Gr Fr : a ⟶ a}
    (hg : edgeSource (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = Gr.edge)
    (hf : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = Fr.edge)
    (hfx : Fr.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
    (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r) :
    ∃ (adj' : f₂ ⊣ f₁) (i : l ≅ Gr),
      (show l.point ⟶ (idArr a).point from i.hom ≫
        (HoPoint.edgeHom (p := Gr.point) (q := Fr.point) _ hg hf : Gr ⟶ Fr) ≫
          (idleIso Fr hfx).hom) =
        eqToHom (congrArg HoPoint.mk hl) ≫
          bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
          adj'.counit ∧
      ∀ {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model C}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          (model C).obj (Local.Index.mk 1 (cellIndex 0 0))}
        {v : levelPoint (pinned (diagramCells (model C))) 0}
        (_ : IsStrictBoundary (strictHom u) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀)
        (_ : imageAt (pinnedι _) v = headValue h₀ 0)
        {e : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {P : e ⟶ a}
        (_ : IsBoundary W₀ v ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
          (pinPoint (pointCell π 0 0)) P.edge)
        {Vl : P ≫ l ⟶ P} {Vg : P ≫ Gr ⟶ P}
        (_ : IsRowValue W₀ v ((q.app _).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3))
          (((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌) (topArcs s)))) Vl)
        (_ : IsRowValue W₀ v (imageCurve q (((orientedMembers h 1).squareRow 0 ≫
          (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) Vg),
        P ◁ i.hom ≫ Vg = Vl := by
  let D := orientedMembers h 1
  let p := pinPoint (pointCell π 0 0)
  have hp : imageAt (pinnedι _) p =
      (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex :=
    mapPoint_pinnedι_pinPoint _
  -- the pins over the maximum
  obtain ⟨z', hz', hzv'⟩ := exists_idlePins_maximumMember h hG hp
  obtain ⟨k, hk⟩ : ∃ k, (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z' = k := ⟨_, rfl⟩
  rw [hk] at hzv'
  have hrowv : ∀ (j v : Fin 2),
      levelMap (const ⦋0⦌ ⦋1⦌ v) (rowAt (const ⦋0⦌ ⦋1⦌ j) k) = p := fun j v ↦ by
    change faceAt (const ⦋0⦌ ⦋1⦌ v) (rowAt _ _) = p
    rw [← rowAt_faceAt]
    exact (congrArg (rowAt _) (hzv' v)).trans (map_idleColumn p j)
  have hmark : markOf (pinnedMark _) p = a.mark :=
    (congrArg (markOf (pinnedMark _)) (levelMap_const_self p)).symm.trans
      (markAt_of_degenerate hfx)
  let R' := loopArr hC (rowAt (const ⦋0⦌ ⦋1⦌ 0) k) (hrowv 0) hmark
  let Q := loopArr hC (rowAt (const ⦋0⦌ ⦋1⦌ 1) k) (hrowv 1) hmark
  obtain ⟨iu, iu', hnat, hvals⟩ := exists_frame_upperMember h hG hr hp hz hz' hzv
    (fun v ↦ (congrArg (columnAt v) hk).trans (hzv' v)) (a := a) (f := Gr) (g := Fr) (f' := R')
    (g' := Q) hg hf (congrArg (rowAt _) hk) (congrArg (rowAt _) hk)
  -- the frame over the arcs
  obtain ⟨L', hL', hL₀, hL₂, w₀, w₁, hw₀, hw₁, hframe⟩ :=
    exists_maximumFrame hC hu hcut s hL hLp
  have hR' : mapPoint (pinnedι _) R'.edge =
      (curveCells (strictHom u) 1 1 0).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) maximumTop) := by
    rw [← curve_squareRow_maximumMember h hz']
    refine Eq.trans (congrArg (mapPoint (pinnedι _)) ?_)
      (congrArg (fun t ↦ t.app (op ⦋0⦌) ((D.squareRow 0).app (op ⦋0⦌) z')) (D.fst_pinnedι 1))
    exact (congrArg (rowAt _) hk.symm).trans
      (((D.fst_pinMap_app _ _ z').trans (congrArg (rowAt _) (faceAt_id _))).symm)
  have he : edgeOf (pinned (diagramCells (model C))) L' 0 2 = R'.edge := by
    refine Eq.trans (congrArg (levelMap · L') (show _ = δ (1 : Fin 3) by decide))
      (row_ext ?_ ?_ (hrowv 0))
    · refine Eq.trans ?_ hR'.symm
      exact (faceAt_imageAt _ _ L').symm.trans ((congrArg (faceAt _) hL').trans
        (congrArg (fun t ↦ t.app (op ⦋0⦌) maximumTop)
          (curveCells_map (strictHom u) (δ (1 : Fin 3)) (𝟙 ⦋0⦌))))
    · exact Fin.forall_fin_two.2
        ⟨(IsPinned.levelMap_levelMap (by decide) L').trans hL₀,
          (IsPinned.levelMap_levelMap (by decide) L').trans hL₂⟩
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have hU := (isCounitUpperLeft_secondBirth_iff h hZ).1 (isCounitUpperLeft_secondBirth hC hd G)
  have hkU : imageAt (pinnedι _) k =
      (G.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) maximumMember := by
    rw [← hk, ← hz']
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) z')
      (pullback.condition : (pullback.fst _ _ : D.Pins 1 1 ⟶ _) ≫ _ = _)
  let K := HoPoint.edgeHom (p := Gr.point) (q := Fr.point) _ hg hf
  let K' : R'.point ⟶ Q.point := HoPoint.edgeHom (p := R'.point) (q := Q.point) _
    (congrArg (rowAt (const ⦋0⦌ ⦋1⦌ 0)) hk) (congrArg (rowAt (const ⦋0⦌ ⦋1⦌ 1)) hk)
  let w : (isMarked_label hZ oneLabel).isPinned.Cell
      (edgeOf (pinned (diagramCells (model C))) L' 0 2)
      (edgeOf (pinned (diagramCells (model C))) Q.edge 0 1) :=
    eqToHom (congrArg HoPoint.mk he) ≫ K' ≫
      eqToHom (congrArg HoPoint.mk (DimensionTwo.DualPart.edgeOf_self Q.edge).symm)
  have hconj : ∀ {x y x' y' : HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1)}
      (hx : x' = x) (hy : y = y') (v : x ⟶ y),
      HoPoint.arrow (eqToHom hx ≫ v ≫ eqToHom hy) = HoPoint.arrow v := by
    rintro x y x' y' rfl rfl v
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hw : HoPoint.arrow w = HoArrow.ofEdge k :=
    (hconj _ _ _).trans ((HoPoint.arrow_edgeHom _ _ _).trans (congrArg HoArrow.ofEdge hk))
  let ψ₀ : Q.point ⟶ (idArr a).point := iu'.inv ≫ (idleIso Fr hfx).hom
  let ψ : (isMarked_label hZ oneLabel).isPinned.Cell
      (edgeOf (pinned (diagramCells (model C))) Q.edge 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (DimensionTwo.DualPart.edgeOf_self Q.edge)) ≫ ψ₀
  have : IsIso (C := HoPoint ((isMarked_label hZ oneLabel).isPinned.segal 1))
      (X := Q.point) (Y := (idArr a).point) (iu'.inv ≫ (idleIso Fr hfx).hom) :=
    ⟨(idleIso Fr hfx).inv ≫ iu'.hom, (iu'.symm ≪≫ idleIso Fr hfx).hom_inv_id,
      (iu'.symm ≪≫ idleIso Fr hfx).inv_hom_id⟩
  have : IsIso ψ := IsIso.comp_isIso
  obtain ⟨adj', hadj⟩ := exists_adjunction_of_framedCounit
    (fun j ↦ rlp_map_column (Local.isInjectivelyFibrant_model
      (Local.isTarget_of_isSymmetricMonoidalComplete hC)) hZ (m := 1) _
        fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y)
    hU hL' hkU w₀ w₁ hw adj (eqToHom (congrArg HoPoint.mk h₁.symm))
    (eqToHom (congrArg HoPoint.mk h₂.symm)) ψ
  let T := paste (isMarked_label hZ oneLabel).isPinned (i := 0) (j := 1) (k := 2) (i' := 0)
    (j' := 1) (k' := 2) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) w₀ w₁
  have : IsIso T := isIso_paste _
  let ζ : l.point ⟶ R'.point :=
    eqToHom (congrArg HoPoint.mk hl) ≫ T ≫ eqToHom (congrArg HoPoint.mk he)
  let ζi : l ≅ R' := isoOfCell (asIso ζ)
  refine ⟨adj', ζi ≪≫ iu.symm, ?_, ?_⟩
  · rw [hadj]
    have hK : iu.inv ≫ (K : Gr ⟶ Fr) = (K' : R' ⟶ Q) ≫ iu'.inv :=
      (Iso.inv_comp_eq iu).2 (((Iso.eq_comp_inv iu').2 hnat).trans (Category.assoc _ _ _))
    change (ζi.hom ≫ iu.inv) ≫ (K : Gr ⟶ Fr) ≫ (idleIso Fr hfx).hom = _
    rw [Category.assoc, ← Category.assoc iu.inv, hK]
    refine (congrArg (ζi.hom ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine Eq.trans (b := ζ ≫ K' ≫ ψ₀) rfl ?_
    simp only [ζ, w, ψ, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · intro W₀ h₀ v hW hv e P hP Vl Vg hVl hVg
    have hb : ∀ i : Fin 2, IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) v
        (cutsAt (const ⦋0⦌ ⦋1⦌ i) (cutsAt (δ (1 : Fin 3)) maximumTop)) p P.edge := fun i ↦ by
      refine (isBoundary_whiskerLeft_iff q W₀).2 ?_
      rw [cutsAt_cutsAt]
      have hm := cutsAt_maximumTop_mem i
      have hi : const ⦋0⦌ ⦋1⦌ i ≫ δ (1 : Fin 3) = const ⦋0⦌ ⦋2⦌ (![0, 2] i) := by
        fin_cases i <;> decide
      rw [hi]
      refine Eq.mpr (congrArg (fun t ↦ IsBoundary W₀ v t p P.edge) ?_) hP
      exact congrArg (fun k ↦ (k.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
        (⟨_, hm⟩ : (emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌)) hr
    have hs₀ : startOf R'.edge = p :=
      (congrArg (levelMap · R'.edge) (by decide)).trans (hrowv 0 0)
    have hs₁ : endOf R'.edge = p := (congrArg (levelMap · R'.edge) (by decide)).trans (hrowv 0 1)
    obtain ⟨V', hV'⟩ := exists_isRowValue (Fa := P) (R := R') (Fb := P) hW hv hR'
      (hs₀.symm ▸ hb 0) (hs₁.symm ▸ hb 1)
    have hV := (isRowValue_whiskerLeft_iff q W₀).1 hV'
    have e₁ : P ◁ ζi.hom ≫ V' = Vl := hframe hl.symm he hr hW hv hP hVl hV
    have e₂ : P ◁ iu.hom ≫ V' = Vg := (hvals hW hv hP).1 Vg V' hVg (by
      rw [curve_squareRow_maximumMember h hz']
      exact hV)
    rw [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp, Category.assoc, ← e₂,
      ← Category.assoc (P ◁ iu.inv), ← Bicategory.whiskerLeft_comp, iu.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.id_comp, e₁]

end FusionFieldTheory.Extension
