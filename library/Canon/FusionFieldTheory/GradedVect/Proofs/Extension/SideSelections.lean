/-
Selections from two adjacent sides of an oriented boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideCurves
import Canon.FusionFieldTheory.Proofs.Extension.StillSides

/-!
# The selections at the sides of an oriented boundary

Let an oriented theory be a point on the bordisms without points and read curves in a diagram
where those without points go to one point. Where two different arrows pass across pinned squares
over the lower and over the upper side with constant pins on their columns, whose outer rows have
no point and which share the middle one, they are selections of the cells of the two squares by
one cell, the value on the middle row read at an invertible boundary of the point.

## Main results

* `FusionFieldTheory.Extension.exists_selection_of_sides`: **the selections at the sides.**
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

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  (hF : Canon.IsInjectivelyFibrant Z)
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z} {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {π : pointDiagram ⟶ Z} (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀)
  (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {p : levelPoint (pinned (diagramCells Z)) 0}
  (hp : imageAt (pinnedι _) p =
    (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex)
  {e a : LabelBicat hZ oneLabel}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

include hG hr hp in
/-- **The selections at the sides.** Two different arrows passing across two adjacent pinned
squares with constant columns and outer rows without points are, at an invertible boundary of the
point, selections of their cells by the cell that gives the value on the shared row. -/
theorem exists_selection_of_sides (hue : markOf (pinnedMark _) u = e.mark)
    {z z' : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e)
    (hz' : (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z' e)
    (hcols : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        idleColumn p)
    (hcols' : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') =
        idleColumn p)
    (hzl : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = lowerMember)
    (hzu : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z' = upperMember)
    {f g : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g.edge)
    (hg' : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = g.edge)
    (hf' : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = f.edge)
    (hfx : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) p)
    {P : e ⟶ a} (hP : IsInvertible P)
    (hPb : IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p
      P.edge) :
    ∃ (V : P ≫ g ⟶ P) (v : g ⟶ f),
      IsRowValue W₀ u ((q.app _).app (op ⦋0⦌) ((((orientedMembers h 1).squareRow 1 ≫
        (orientedMembers h 1).curve 1)).app (op ⦋0⦌) z)) V ∧
      P ◁ (v ≫ (idleIso f hfx).hom) ≫ (ρ_ P).hom = V ∧
      HasTwoCells hA hs ht (𝟙 f) ((HoPoint.edgeHom (p := f.point) (q := g.point)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) hf hg :
          f ⟶ g) ≫ v) ∧
      HasTwoCells hA hs ht v (HoPoint.edgeHom (p := g.point) (q := f.point)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z') hg' hf' :
          g ⟶ f) := by
  let D := orientedMembers h 1
  let κ₀ := (r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex
  have hmemc : ∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
      ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) :=
    fun v ↦ hzl ▸ column_lowerMember_mem v
  have hmemc' : ∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
      (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
      ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z')) :=
    fun v ↦ hzu ▸ column_upperMember_mem v
  have hstill : ∀ (c : (D.Pins 1 1) _⦋0⦌),
      (∀ v : Fin 2, columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) =
        idleColumn p) →
      (∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c))) →
      ∀ (v : Fin 2) (P : e ⟶ a) (ω : P ≅ P),
        D.IsTransport hW hu hZ hF ((D.squareColumn v).app (op ⦋0⦌) c) ω → ω = Iso.refl P :=
    fun c hc hm v P ω hω ↦ IsTransport.eq_refl_of_empty hF h hG hr rfl hW hu hp
      ((D.snd_pinMap_app _ _ c).symm ▸ hm v)
      ((D.fst_pinMap_app _ _ c).trans ((rowAt_id _).trans (hc v))) hω
  have hends : ∀ x : levelPoint (pinned (diagramCells Z)) 1, x = f.edge ∨ x = g.edge →
      startOf x = p ∧ endOf x = p := by
    have key : ∀ (c : (D.Pins 1 1) _⦋0⦌),
        (∀ v : Fin 2, columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) =
          idleColumn p) → ∀ j v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
          (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
            ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) = p := fun c hc j v ↦ by
      change faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (rowAt _ _) = p
      rw [← rowAt_faceAt]
      exact (congrArg (rowAt _) (hc v)).trans (map_idleColumn p j)
    have both : ∀ x, (∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x = p) →
        startOf x = p ∧ endOf x = p := fun x hx ↦
      ⟨(congrArg (levelMap · x) (by decide)).trans (hx 0),
        (congrArg (levelMap · x) (by decide)).trans (hx 1)⟩
    rintro x (rfl | rfl)
    · exact hf ▸ both _ (key z hcols 0)
    · exact hg ▸ both _ (key z hcols 1)
  -- the values on the rows
  have hval : ∀ (j : Fin 2) (c : (D.Pins 1 1) _⦋0⦌) {R : a ⟶ a},
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = R.edge →
      startOf R.edge = p → endOf R.edge = p →
      (∀ v : Fin 2, cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        ((q.app _).app (op ⦋0⦌) ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c)) = κ₀) →
      ∃ V : P ≫ R ⟶ P, IsRowValue W₀ u
        ((q.app _).app (op ⦋0⦌) ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c)) V :=
    fun j c R hR hR₀ hR₁ hcut ↦ by
      let cj := (D.squareRow j).app (op ⦋0⦌) c
      have hRj : mapPoint (pinnedι _) R.edge =
          (curveCells φ 1 1 0).app (op ⦋0⦌) ((D.curve 1).app (op ⦋0⦌) cj) := by
        rw [← hR]
        refine Eq.trans (congrArg (mapPoint (pinnedι _)) ?_)
          (congrArg (fun k ↦ k.app (op ⦋0⦌) cj) (D.fst_pinnedι 1))
        exact ((D.fst_pinMap_app _ _ c).trans (congrArg (rowAt _) (faceAt_id _))).symm
      have hb : ∀ v : Fin 2, IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) u
          (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) ((D.curve 1).app (op ⦋0⦌) cj)) p P.edge :=
        fun v ↦ (isBoundary_whiskerLeft_iff q W₀).2 (by
          rw [← cutsAt_imageCurve]
          exact (hcut v).symm ▸ hPb)
      obtain ⟨V, hV⟩ := exists_isRowValue (Fa := P) (R := R) (Fb := P) hW hu hRj
        (hR₀.symm ▸ hb 0) (hR₁.symm ▸ hb 1)
      exact ⟨V, (isRowValue_whiskerLeft_iff q W₀).1 hV⟩
  have hcut₀ : ∀ (c : (D.Pins 1 1) _⦋0⦌) (j v : Fin 2),
      (∀ v : Fin 2, orientedEmpty.Mem (((fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
        ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c))) →
      cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        ((q.app _).app (op ⦋0⦌) ((D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c)) = κ₀ := by
    intro c j v hm
    refine (cutsAt_imageCurve q _ _).trans ?_
    refine Eq.trans (congrArg ((q.app _).app (op ⦋0⦌)) ?_)
      (rowCurves_of_mem hr _ (orientedEmpty.mem_app
        (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) (hm v)))
    refine Eq.trans ?_ (congrArg (fun k ↦ k.app (op ⦋0⦌)
      ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) c)) (?_ :
      (fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ rowCurves 1 1 ≫
          curves.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) =
        (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)) ≫
          (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ rowCurves 1 0))
    · change (curves.map _).app (op ⦋0⦌) ((rowCurves 1 1).app (op ⦋0⦌)
        ((pullback.snd _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌) ((D.pinMap _ _).app (op ⦋0⦌) c))) = _
      rw [D.snd_pinMap_app]
      rfl
    · have e : rowCurves 1 1 ≫ curves.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) =
          (fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)) ≫ rowCurves 1 0 :=
        (rowCurves_map 1 _).symm
      rw [e, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, cellMap_comp, cellMap_comp]
      simp only [Category.comp_id, Category.id_comp]
  obtain ⟨lo, hlo⟩ := hval 0 z hf (hends _ (Or.inl rfl)).1 (hends _ (Or.inl rfl)).2
    (fun v ↦ hcut₀ z 0 v hmemc)
  obtain ⟨V, hV⟩ := hval 1 z hg (hends _ (Or.inr rfl)).1 (hends _ (Or.inr rfl)).2
    (fun v ↦ hcut₀ z 1 v hmemc)
  rw [sideCurves_lower h hzl hr] at hlo
  obtain ⟨_, hlo'⟩ := IsRowValue.idle (hR := hfx) hlo
  simp only [eqToHom_refl, Category.comp_id] at hlo'
  have : IsIso lo := hlo.isIso_of_idle
  obtain ⟨v, hv⟩ := exists_whiskerLeft_comp_eq hP lo V
  refine ⟨V, v, hV, ?_, D.hasTwoCells_of_sides hW hu hF hs ht rfl hue hz hz'
    (hstill z hcols hmemc) (hstill z' hcols' hmemc') (sideCurves_lower h hzl hr) rfl
    (congrArg ((q.app _).app (op ⦋0⦌)) (sideCurves_middle h hzl hzu)).symm
    (sideCurves_upper h hzu hr) hf hg hg' hf' hP hlo hV hv⟩
  rw [← hv, hlo', Bicategory.whiskerLeft_comp, Category.assoc]

end FusionFieldTheory.Extension
