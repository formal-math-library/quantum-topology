/-
Two different arrows across the pinned squares of the minimum, read at the arc of the cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.IdleMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedMembers
import Canon.FusionFieldTheory.Proofs.Caps.IdleCorner
import Canon.FusionFieldTheory.Proofs.Extension.MemberPins
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.StillBoundary

/-!
# The minimum with the pins of a selected cap

Let an oriented theory be a point on the bordisms without points, and let the shifted cells of its
curves come from ones on curves where those without points go to one point. Then pinned columns
without points carry boundaries identically. So at every pinned square in the component of the
minimum, two different arrows pass exactly when they pass from the idle value to the value at the
arc of the cap across a pinned square over the minimum with constant pins.

## Main results

* `FusionFieldTheory.Extension.IsTransport.eq_refl_of_empty`: **columns without points.**
* `FusionFieldTheory.Extension.hasSquareTwoCells_iff_of_minimum`: **the minimum.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines arcCurve)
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
  {W : joinIndex ⋙ curves ⟶ onLevels shiftLevels ⋙ Z}
  {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  (hW₀ : Functor.whiskerLeft joinIndex q ≫ W₀ = W)
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {p : levelPoint (pinned (diagramCells Z)) 0}
  (hp : imageAt (pinnedι _) p =
    (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex)
  {e a : LabelBicat hZ oneLabel}

/-- The curves of oriented bordisms without points have no point. -/
theorem rowCurves_mem_emptyPart {n : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (structureClassType 2 (Signs 2))).obj
      (Local.Index.mk 1 (cellIndex n 0))).obj L) (hz : orientedEmpty.Mem z) :
    (Rotation.emptyPart (frameType 1 1)).Mem ((rowCurves 1 n).app L z) :=
  (Rotation.emptyPart (frameType 1 1)).mem_app (inv (lineCell 1 n 0))
    (orientedSlice_mem_emptyCurves (d := Local.Index.mk 1 (cellIndex n 0)) _
      (orientedEmpty.mem_app
        (inv (CobordismLow.Slices.appendLastAdjunction.counit.app
          (Local.Index.mk 1 (cellIndex n 0)))) hz))

include hG hp in
/-- The value at a column without points is that of the idle column at the point. -/
theorem orientedEmpty_column_value :
    orientedEmpty.ι.app (Local.Index.mk 1 (cellIndex 0 1)) ≫ G.app _ =
      SSet.const (imageAt (pinnedι _) (idleColumn p)) := by
  rw [← NatTrans.comp_app, hG, NatTrans.comp_app, SSet.stdSimplex.isTerminalObj₀.hom_ext
    ((toPoint orientedEmpty.toDiagram).app _)
      (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌)), SSet.const_comp]
  refine congrArg SSet.const ?_
  refine Eq.trans ?_ (rowAt_imageAt (pinnedι _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) p)
  rw [hp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality
    (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))) (op ⦋0⦌)) HigherCat.pointVertex

include hG hr hW₀ hp in
/-- **Columns without points** carry boundaries identically when their pins stand still. -/
theorem IsTransport.eq_refl_of_empty {c : ((orientedMembers h 1).Pins 0 1) _⦋0⦌}
    (hc : orientedEmpty.Mem
      ((pullback.snd _ _ : (orientedMembers h 1).Pins 0 1 ⟶ _).app (op ⦋0⦌) c))
    (hcp : (pullback.fst _ _ : (orientedMembers h 1).Pins 0 1 ⟶ _).app (op ⦋0⦌) c = idleColumn p)
    {P : e ⟶ a} {ω : P ≅ P}
    (hω : (orientedMembers h 1).IsTransport hW hu hZ hF c ω) : ω = Iso.refl P := by
  let D := orientedMembers h 1
  let T := orientedEmpty.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 1))
  let col : T ⟶ D.Pins 0 1 := pullback.lift (SSet.const (idleColumn p)) (orientedEmpty.ι.app _) (by
    rw [SSet.const_comp]
    exact (orientedEmpty_column_value hG hp).symm)
  have hfst : col ≫ pullback.fst _ _ = SSet.const (idleColumn p) := pullback.lift_fst _ _ _
  have hsnd : col ≫ pullback.snd _ _ = orientedEmpty.ι.app _ := pullback.lift_snd _ _ _
  let t : T _⦋0⦌ := ⟨_, hc⟩
  have ht : col.app (op ⦋0⦌) t = c := D.pins_ext
    (((congrArg (fun k ↦ k.app (op ⦋0⦌) t) hfst).trans (SSet.const_app_vertex _ _)).trans hcp.symm)
    (congrArg (fun k ↦ k.app (op ⦋0⦌) t) hsnd)
  let x₀ : (D.Pins 0 0) _⦋0⦌ := (D.colEnd 0).app (op ⦋0⦌) c
  let t₀ : T _⦋0⦌ := ⟨_, orientedEmpty.mem_app
    (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    (orientedEmpty.mem_app (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) hc)⟩
  have hend : ∀ j : Fin 2, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (faceAt (𝟙 ⦋0⦌)
      (idleColumn p)) = p := fun j ↦ by
    rw [faceAt_id]
    exact map_idleColumn p j
  have ht₀ : col.app (op ⦋0⦌) t₀ =
      (D.pinMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) x₀ := by
    refine D.pins_ext
      (((congrArg (fun k ↦ k.app (op ⦋0⦌) t₀) hfst).trans (SSet.const_app_vertex _ _)).trans ?_) ?_
    · rw [D.fst_pinMap_app, D.fst_pinMap_app, hcp, hend, faceAt_id]
    · rw [D.snd_pinMap_app, D.snd_pinMap_app]
      exact congrArg (fun k ↦ k.app (op ⦋0⦌) t₀) hsnd
  have hκ : ∀ j, (col ≫ D.colEnd j ≫ D.curve 0) ≫ q.app _ =
      SSet.const ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := fun j ↦ by
    let l : T ⟶ emptyLines.obj (lineIndex 1 ⦋0⦌) :=
      SSet.Subcomplex.lift (col ≫ D.colEnd j ≫ D.curve 0) fun L ↦ by
        rintro _ ⟨z, rfl⟩
        rw [show col ≫ D.colEnd j ≫ D.curve 0 = orientedEmpty.ι.app _ ≫
            (fieldBord (structureClassType 2 (Signs 2))).map
              (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ rowCurves 1 0 by
          rw [RowMembers.curve, ← Category.assoc (D.colEnd j), RowMembers.colEnd,
            D.pinMap_snd, Category.assoc, ← Category.assoc col, hsnd]
          rfl]
        exact rowCurves_mem_emptyPart _ (orientedEmpty.mem_app _ z.2)
    have hl : l ≫ (Rotation.emptyPart (frameType 1 1)).ι.app _ = col ≫ D.colEnd j ≫ D.curve 0 :=
      SSet.Subcomplex.lift_ι _ _
    rw [← hl, Category.assoc, ← NatTrans.comp_app, hr, NatTrans.comp_app, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (l ≫ (toPointLines emptyLines).app _)
        (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌)), SSet.const_comp]
  have hx : ∀ j, col ≫ D.colEnd j ≫ pullback.fst _ _ = SSet.const p := fun j ↦ by
    rw [RowMembers.colEnd, D.pinMap_fst, ← Category.assoc, hfst, SSet.const_comp]
    exact congrArg SSet.const (hend j)
  have hπ : SSet.π₀.mk t₀ = SSet.π₀.mk t :=
    ((Bridge.isWeakEquivalence_iff _).1
      (Rotation.isContractible_emptyPart _ _)).bijective_mapπ₀.1
        (Subsingleton.elim (h := subsingleton_π₀_stdSimplex_zero.{0}) _ _)
  exact RowMembers.IsTransport.eq_refl_of_still hW₀ D hW hu hZ col hκ hx hπ ht₀ (ht.symm ▸ hω)

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

include hG hr hW₀ hp in
/-- **The minimum**: in its component two different arrows pass across a pinned square exactly
when they pass from the idle value to the value at the arc of the cap across a pinned square over
the minimum with constant pins. -/
theorem hasSquareTwoCells_iff_of_minimum (hue : markOf (pinnedMark _) u = e.mark)
    {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι _) k = (G.app _).app (op ⦋0⦌) minimumMember)
    (hcol : (squareColumns (pinned (diagramCells Z)) (op ⦋1⦌)).app (op ⦋0⦌) k =
      (idleColumn p, idleColumn p))
    {f g : a ⟶ a} (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = g.edge)
    (hfx : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) p)
    {P : e ⟶ a} {V : P ≫ g ⟶ P}
    (hV : IsRowValue W₀ u
      ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V)
    {z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : SSet.π₀.mk ((pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      SSet.π₀.mk minimumMember) :
    (orientedMembers h 1).HasSquareTwoCells (hA := hA) hW hu hF hs ht z e ↔
      HasTwoCells hA hs ht (P ◁ (idleIso f hfx).hom ≫ (ρ_ P).hom)
        (P ◁ (HoPoint.edgeHom (p := f.point) (q := g.point) k hf hg : f ⟶ g) ≫ V) := by
  let D := orientedMembers h 1
  obtain ⟨c, hck, hcm⟩ := D.exists_pinsAt hk
  refine (D.hasSquareTwoCells_iff_of_member (hA := hA) hW hu hF hs ht hue
    (z' := c) (hz.trans (congrArg SSet.π₀.mk hcm.symm))).trans ?_
  have hm := hcm.trans minimumMember_eq_idleMember
  have hcols : ∀ v : Fin 2, faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) k = idleColumn p := fun v ↦ by
    fin_cases v
    · exact congrArg Prod.fst hcol
    · exact congrArg Prod.snd hcol
  have hrow : ∀ (j : Fin 2), (D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) c =
      (idleMember ≫ (fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫ rowCurves 1 1).app (op ⦋0⦌)
          (cornerSquare planeVertex) := fun j ↦ by
    change (rowCurves 1 1).app (op ⦋0⦌) ((pullback.snd _ _ : D.Pins 1 0 ⟶ _).app (op ⦋0⦌)
      ((D.pinMap _ _).app (op ⦋0⦌) c)) = _
    rw [D.snd_pinMap_app, hm]
    rfl
  let κ₀ := (r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex
  have htop : (q.app _).app (op ⦋0⦌) ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c) =
      (arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)) := by
    rw [hrow]
    exact congrArg (fun k ↦ k.app (op ⦋0⦌) (cornerSquare planeVertex)) (idleMember_top q)
  have hlow : (q.app _).app (op ⦋0⦌) ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) c) =
      cutsAt (SimplexCategory.σ (0 : Fin 1)) κ₀ := by
    rw [hrow]
    refine (congrArg (fun k ↦ k.app (op ⦋0⦌) (cornerSquare planeVertex))
      (idleMember_outer q r hr (𝟙 ⦋1⦌) _ (squareFace_mem_boundary (.inr (not_surjective_const 0)))
        (.inl fun _ ↦ rfl))).trans ((SSet.const_app_vertex _ _).trans ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (r.naturality (lineMap 1 (SimplexCategory.σ (0 : Fin 1)))) (op ⦋0⦌)) HigherCat.pointVertex
  have hend : ∀ v, (q.app _).app (op ⦋0⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
      ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) c)) = κ₀ := fun v ↦ by
    rw [hrow]
    refine (cutsAt_imageCurve q _ _).symm.trans ?_
    refine Eq.trans ?_ ((congrArg (fun k ↦ k.app (op ⦋0⦌) (cornerSquare planeVertex))
      (idleMember_outer q r hr (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (squareFace_mem_boundary (.inl (not_surjective_const v)))
          (.inr ⟨v, fun _ ↦ rfl⟩))).trans (SSet.const_app_vertex _ _))
    refine congrArg (fun k ↦ k.app (op ⦋0⦌) (cornerSquare planeVertex)) (?_ : (_ ≫ q.app _) ≫
      F.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) = _)
    have e : rowCurves 1 1 ≫ curves.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) =
        (fieldBord (structureClassType 2 (Signs 2))).map
          (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)) ≫ rowCurves 1 0 :=
      (rowCurves_map 1 _).symm
    simp only [Category.assoc]
    rw [← q.naturality, reassoc_of% e, ← Functor.map_comp_assoc, cellMap_comp,
      Category.comp_id, Category.id_comp]
  have hstill : ∀ (v : Fin 2) (P : e ⟶ a) (ω : P ≅ P),
      D.IsTransport hW hu hZ hF ((D.squareColumn v).app (op ⦋0⦌) c) ω → ω = Iso.refl P := by
    intro v P ω hω
    refine IsTransport.eq_refl_of_empty hF h hG hr hW₀ hW hu hp ?_ ?_ hω
    · rw [D.snd_pinMap_app, hm]
      exact idleMember_column_mem v (cornerSquare planeVertex)
    · rw [D.fst_pinMap_app, hck, hcols, rowAt_id]
  have hgx : startOf g.edge = p ∧ endOf g.edge = p := by
    have e : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g.edge = p := fun v ↦ by
      rw [← hg]
      change faceAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) k) = p
      rw [← rowAt_faceAt, hcols]
      exact map_idleColumn p 1
    exact ⟨(congrArg (levelMap · g.edge) (by decide)).trans (e 0),
      (congrArg (levelMap · g.edge) (by decide)).trans (e 1)⟩
  have key := D.hasSquareTwoCells_iff_idle (hA := hA) hW hu hF hs ht hW₀ (κ₀ := κ₀) hlow hend hue
    hstill (f := f) (g := g) (hck.symm ▸ hf) (hck.symm ▸ hg) hfx hgx
    (hW₀ ▸ (isRowValue_whiskerLeft_iff q W₀).2 (htop.symm ▸ hV))
  subst hck
  exact key

end FusionFieldTheory.Extension
