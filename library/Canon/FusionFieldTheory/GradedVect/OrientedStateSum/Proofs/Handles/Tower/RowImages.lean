/-
The cells of plain edges under moved rows of surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ColouredRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovedVectors

/-!
# The plain cells of moved edges

A cell of pinned edges lies over an arrow of plain edges.  Over plain edges the cell which moves
an edge of a row of surfaces to the row of a step is a composite of three morphisms: the image of
the edge of the rectangle between the vertex where the side is read and the last one, the path of
the row, and the comparison in the row of the step.  So two moved edges lie over one arrow as
soon as these composites agree.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.pinnedImage_movedLong`: **three morphisms.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.pinnedImage_movedLong_eq`: two moved edges.
* `FusionFieldTheory.CosliceTwo.SquareValues.pinnedImage_imageIso_rowEdgeIso_inv`: **the side.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherCat

namespace Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {n : ℕ}
  {hZ : IsSegalSpace ((pinned Y) _⦋n⦌)} {p q : HoPoint hZ} {hY : IsSegalSpace (Y _⦋n⦌)}

/-- Three cells lie over a composite of three morphisms. -/
theorem pinnedImage_comp₃ {r s : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} {k : r ⟶ s}
    {p' q' r' s' : HoPoint hY} {a : p' ⟶ q'} {b : q' ⟶ r'} {c : r' ⟶ s'}
    (ha : pinnedImage f = HoPoint.arrow a) (hb : pinnedImage g = HoPoint.arrow b)
    (hc : pinnedImage k = HoPoint.arrow c) :
    pinnedImage (f ≫ g ≫ k) = HoPoint.arrow (a ≫ b ≫ c) :=
  pinnedImage_comp_eq hY f (g ≫ k) ha
    (pinnedImage_comp_eq hY g k hb hc (HoPoint.isComposite_arrow b c))
    (HoPoint.isComposite_arrow a (b ≫ c))

/-- The cell of an edge lies over the edge. -/
theorem pinnedImage_edgeHom (e : ((pinned Y _⦋n⦌) _⦋1⦌) _⦋0⦌)
    (hp : edgeSource (pinned Y _⦋n⦌) e = p.point) (hq : edgeTarget (pinned Y _⦋n⦌) e = q.point) :
    pinnedImage (HoPoint.edgeHom e hp hq) =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋n⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) e) :=
  (congrArg (HoArrow.map _) (HoPoint.arrow_edgeHom _ _ _)).trans (HoArrow.map_ofEdge _ _)

/-- The inverse of a cell lies over the inverse. -/
theorem pinnedImage_inv_eq (f : p ⟶ q) [IsIso f] {p' q' : HoPoint hY} {a : p' ⟶ q'}
    (ha : pinnedImage f = HoPoint.arrow a) :
    ∃ _ : IsIso a, pinnedImage (inv f) = HoPoint.arrow (inv a) := by
  have hp : mapPoint (pinnedι Y) p.point = p'.point := congrArg HoArrow.src ha
  have hq : mapPoint (pinnedι Y) q.point = q'.point := congrArg HoArrow.tgt ha
  obtain ⟨g, hg⟩ := HoPoint.exists_arrow_eq (hZ := hY) (pinnedImage (inv f)) (p := q') (q := p')
    hq hp
  obtain ⟨h₁, h₂⟩ := isComposite_pinnedImage_inv f
  rw [ha, ← hg, hp] at h₁
  rw [ha, ← hg, hq] at h₂
  have e₁ : a ≫ g = 𝟙 p' := (HoPoint.isComposite_arrow_iff a g _).1 h₁
  have e₂ : g ≫ a = 𝟙 q' := (HoPoint.isComposite_arrow_iff g a _).1 h₂
  have : IsIso a := ⟨g, e₁, e₂⟩
  exact ⟨this, hg.symm.trans (congrArg HoPoint.arrow (IsIso.inv_eq_of_hom_inv_id e₁).symm)⟩

end Bridge

end HigherCat

namespace FusionFieldTheory.CosliceTwo

open FusionFieldTheory.Codiagonal (IsBelow)

namespace SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
  {Y : SimplicialObject (SimplicialObject SSet.{0})} {h' : IsMarked (pinnedMark Y)}
  (F : MarkMap h h') {P : Type} [Preorder P] (G : SimplexFamily W P) {p q : P}
  {a d : MarkedBicat h} {a' d' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
  (hd : F.pseudofunctor.obj d = d') {hY : IsSegalSpace (Y _⦋1⦌)}

/-- The inverse of the image of an identification is the image of the inverse. -/
theorem imageIso_inv {f : a ⟶ d} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point) :
    (G.imageIso F hpq α).inv = h.isPinned.mapCell h'.isPinned F.space rfl rfl α.inv := by
  refine (cancel_epi (G.imageIso F hpq α).hom).1 ((G.imageIso F hpq α).hom_inv_id.trans ?_)
  refine Eq.trans ?_ (h.isPinned.mapCell_comp h'.isPinned F.space (hx := rfl) (hy := rfl)
    (hz := rfl) α.hom α.inv)
  rw [α.hom_inv_id]
  exact (h.isPinned.mapCell_id h'.isPinned F.space).symm

/-- **A moved edge lies over three morphisms.** -/
theorem pinnedImage_movedLong {G' : SimplexFamily (pinned Y) P}
    (m : CellFamily h' (G.image F.space) G') {f : a ⟶ d} {f' : a' ⟶ d'} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    {x y z w : HoPoint hY} {u : x ⟶ y} {g : y ⟶ z} {v : z ⟶ w}
    (hu : pinnedImage (G.imageIso F hpq α).inv = HoPoint.arrow u)
    (hg : pinnedImage (m.at_ hpq) = HoPoint.arrow g)
    (hv : pinnedImage α'.hom = HoPoint.arrow v) :
    pinnedImage (Y := Y) (hZ := h'.isPinned.segal 1) (movedLong F ha hd G m hpq α α') =
      HoPoint.arrow (u ≫ g ≫ v) := by
  subst ha hd
  exact pinnedImage_comp₃ hu hg hv

/-- **Moved edges over equal composites lie over one arrow.** -/
theorem pinnedImage_movedLong_eq {G₂ : SimplexFamily W P} {G' G₂' : SimplexFamily (pinned Y) P}
    (m : CellFamily h' (G.image F.space) G') (m₂ : CellFamily h' (G₂.image F.space) G₂')
    {f f₂ : a ⟶ d} {f' : a' ⟶ d'} {p₂ q₂ : P} (hpq : p ≤ q)
    (hpq₂ : p₂ ≤ q₂)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    (α₂ : (⟨G₂.edge hpq₂⟩ : HoPoint (h.isPinned.segal 1)) ≅ f₂.point)
    (α₂' : (⟨G₂'.edge hpq₂⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    {x y z w y₂ z₂ : HoPoint hY} {u : x ⟶ y} {g : y ⟶ z} {v : z ⟶ w} {u₂ : x ⟶ y₂}
    {g₂ : y₂ ⟶ z₂} {v₂ : z₂ ⟶ w}
    (hu : pinnedImage (G.imageIso F hpq α).inv = HoPoint.arrow u)
    (hg : pinnedImage (m.at_ hpq) = HoPoint.arrow g)
    (hv : pinnedImage α'.hom = HoPoint.arrow v)
    (hu₂ : pinnedImage (G₂.imageIso F hpq₂ α₂).inv = HoPoint.arrow u₂)
    (hg₂ : pinnedImage (m₂.at_ hpq₂) = HoPoint.arrow g₂)
    (hv₂ : pinnedImage α₂'.hom = HoPoint.arrow v₂) (heq : u ≫ g ≫ v = u₂ ≫ g₂ ≫ v₂) :
    pinnedImage (Y := Y) (hZ := h'.isPinned.segal 1) (movedLong F ha hd G m hpq α α') =
      pinnedImage (Y := Y) (hZ := h'.isPinned.segal 1)
        (movedLong F ha hd G₂ m₂ hpq₂ α₂ α₂') :=
  (G.pinnedImage_movedLong F ha hd m hpq α α' hu hg hv).trans
    ((congrArg HoPoint.arrow heq).trans
      (G₂.pinnedImage_movedLong F ha hd m₂ hpq₂ α₂ α₂' hu₂ hg₂ hv₂).symm)

/-- Along a map of plain spaces, the inverse of the image of an identification lies over the
image of the inverse. -/
theorem pinnedImage_imageIso_inv {Y₀ : SimplicialObject (SimplicialObject SSet.{0})}
    {h₀ : IsMarked (pinnedMark Y₀)} (M : MarkMap h₀ h') {ψ : Y₀ ⟶ Y}
    (hM : M.space = HigherCat.Bridge.pinnedMap ψ) (G₀ : SimplexFamily (pinned Y₀) P)
    {b c : MarkedBicat h₀} {f : b ⟶ c} (hpq : p ≤ q)
    (α : (⟨G₀.edge hpq⟩ : HoPoint (h₀.isPinned.segal 1)) ≅ f.point) :
    pinnedImage (Y := Y) (hZ := h'.isPinned.segal 1) (G₀.imageIso M hpq α).inv =
      (pinnedImage (Y := Y₀) (hZ := h₀.isPinned.segal 1) α.inv).map (ψ.app (op ⦋1⦌)) := by
  refine (congrArg (fun t => HoArrow.map _ (HoPoint.arrow t))
    (G₀.imageIso_inv M hpq α)).trans ((congrArg (HoArrow.map _)
      (IsPinned.arrow_mapCell _ _ _ _)).trans ?_)
  rw [HoArrow.map_map, HoArrow.map_map, hM]
  exact congrArg (fun t => HoArrow.map t _)
    (congrArg (fun t => t.app (op ⦋1⦌)) (pinnedMap_comp_pinnedι ψ))

end SimplexFamily

namespace SquareValues

variable {C Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues C Y) {N : ℕ}
  {hW : IsMarked (pinnedMark (stepSpace Y))} (D : RectangleData C ⦋N⦌)
  {Y' : SimplicialObject (SimplicialObject SSet.{0})} {h' : IsMarked (pinnedMark Y')}
  (F : MarkMap hW h') {ψ : stepSpace Y ⟶ Y'} (hF : F.space = HigherCat.Bridge.pinnedMap ψ)

include hF in
/-- **The identification of an edge of the row with its side lies over the image of the edge of
the rectangle between the later vertex and the last one.** -/
theorem pinnedImage_imageIso_rowEdgeIso_inv (i j : Fin (N + 1)) (hij : i ≤ j)
    [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)]
    {a b : MarkedBicat hW} (ha : V.circleObj D i = a) (hb : V.circleObj D j = b)
    (hb' : IsBelow (SimplexCategory.mkOfLe j (Fin.last N) (Fin.le_last j))
      (SimplexCategory.mkOfLe i j hij)) :
    pinnedImage (Y := Y') (hZ := h'.isPinned.segal 1)
        ((SimplexFamily.ofPoint (V.lastRow D)).imageIso F hij
          (V.rowEdgeIso (hW := hW) D i j hij ha hb)).inv =
      HoArrow.ofEdge (((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (V.rectValue D (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
          (SimplexCategory.mkOfLe j (Fin.last N) (Fin.le_last j))
          (SimplexCategory.mkOfLe i j hij) hb')) := by
  refine (SimplexFamily.pinnedImage_imageIso_inv F hF _ hij _).trans ?_
  have e : HoPoint.arrow (V.rowEdgeIso (hW := hW) D i j hij ha hb).inv =
      HoArrow.ofEdge (V.rowEdge D (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
        (SimplexCategory.mkOfLe j (Fin.last N) (Fin.le_last j))
        (SimplexCategory.mkOfLe i j hij) hb') := by
    let v := V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl
    let w := V.lastStartIso (hW := hW) D i j hij
    have e₂ := (congrArg (HoPoint.mk (hZ := hW.isPinned.segal 1))
      (SimplexFamily.edge_reindex (V.lastFamily D) (V.simplex_lastRow D) hij)).symm
    have he : w.inv = eqToHom _ := eqToIso.inv _
    change HoPoint.arrow ((v ≫ w.inv) ≫ eqToHom e₂) = _
    rw [he]
    exact (HoPoint.arrow_comp_eqToHom _ e₂).trans
      ((HoPoint.arrow_comp_eqToHom v _).trans (HoPoint.arrow_edgeHom _ _ _))
  refine (congrArg (fun t => HoArrow.map (ψ.app (op ⦋1⦌))
    (t.map ((pinnedι (stepSpace Y)).app (op ⦋1⦌)))) e).trans ?_
  rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge]
  exact congrArg (fun t => HoArrow.ofEdge (((ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) t))
    (pinnedι_pinPoint _)

include hF in
/-- The identification of an edge to the last vertex lies over an identity. -/
theorem pinnedImage_imageIso_rowLastIso_inv (i : Fin (N + 1)) {a b : MarkedBicat hW}
    (ha : V.circleObj D i = a) (hb : V.circleObj D (Fin.last N) = b)
    (hb' : IsBelow (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N))
      (SimplexCategory.mkOfLe i (Fin.last N) (Fin.le_last i))) :
    pinnedImage (Y := Y') (hZ := h'.isPinned.segal 1)
        ((SimplexFamily.ofPoint (V.lastRow D)).imageIso F (Fin.le_last i)
          (V.rowLastIso (hW := hW) D i ha hb)).inv =
      HoArrow.id (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (V.rectValue D (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
          (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N))
          (SimplexCategory.mkOfLe i (Fin.last N) (Fin.le_last i)) hb')) := by
  refine (SimplexFamily.pinnedImage_imageIso_inv F hF _ (Fin.le_last i) _).trans ?_
  have e : HoPoint.arrow (V.rowLastIso (hW := hW) D i ha hb).inv =
      HoArrow.id (V.sideArr (hW := hW) D (Fin.last N) i (Fin.last N) (Fin.le_last i)
        le_rfl).edge := by
    let w := V.lastStartIso (hW := hW) D i (Fin.last N) (Fin.le_last i)
    have e₂ := (congrArg (HoPoint.mk (hZ := hW.isPinned.segal 1))
      (SimplexFamily.edge_reindex (V.lastFamily D) (V.simplex_lastRow D) (Fin.le_last i))).symm
    have he : w.inv = eqToHom _ := eqToIso.inv _
    change HoPoint.arrow (w.inv ≫ eqToHom e₂) = _
    rw [he]
    exact (HoPoint.arrow_comp_eqToHom _ e₂).trans (HoPoint.arrow_eqToHom _)
  refine (congrArg (fun t => HoArrow.map (ψ.app (op ⦋1⦌))
    (t.map ((pinnedι (stepSpace Y)).app (op ⦋1⦌)))) e).trans ?_
  rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow]
  exact congrArg (fun t => HoArrow.id (((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t))
    (pinnedι_pinPoint _)

end SquareValues

end FusionFieldTheory.CosliceTwo
