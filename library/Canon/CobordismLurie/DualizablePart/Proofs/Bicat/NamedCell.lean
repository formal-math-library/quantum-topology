import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.Adjointify
import Canon.FusionFieldTheory.Framed.Proofs.Converse.EdgeClasses

/-!
# Adjunctions of marked spaces with named unit and counit

In a complete target the component under a 2-morphism of a marked space does not change on
composition with invertible ones. So an adjunction in the bicategory of a marked space gives a
4-simplex of the target which presents an adjunction whose unit and counit have the components of
those of the adjunction, and two invertible zigzags suffice for this.

* `CobordismLurie.DualizablePart.cellClass`, with `cellClass_comp_left`, `cellClass_comp_right`
* `CobordismLurie.DualizablePart.exists_unitCounitCellOf`
* `CobordismLurie.DualizablePart.exists_unitCounitCellOf_of_isIso_zigzag`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory (edgeClass_comp_left edgeClass_comp_right)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (φ : W ⟶ W') {a b : MarkedBicat h}

/-- The component under the image of a cell between edges. -/
def edgeCellClass {x y : levelPoint W 1} (c : h.isPinned.Cell x y) :
    SSet.π₀ ((W' _⦋1⦌) _⦋1⦌) :=
  ((HoPoint.arrow c).map (φ.app (op ⦋1⦌))).edgeClass

/-- The component under the image of a 2-morphism. -/
abbrev cellClass {f g : MarkedArr h a b} (η : f ⟶ g) : SSet.π₀ ((W' _⦋1⦌) _⦋1⦌) :=
  edgeCellClass (h := h) φ η

variable (hc : IsCompleteSegalSpace (W' _⦋1⦌))
include hc

/-- An invertible cell before keeps the component. -/
theorem edgeCellClass_comp_left {x y z : levelPoint W 1} (c : h.isPinned.Cell x y) [IsIso c]
    (d : h.isPinned.Cell y z) :
    edgeCellClass (h := h) φ (c ≫ d) = edgeCellClass (h := h) φ d := by
  let F := HoPoint.map (hZ := h.isPinned.segal 1) (hZ' := hc.1) (φ.app (op ⦋1⦌))
  refine (congrArg HoArrow.edgeClass ((HoPoint.arrow_map _ (c ≫ d)).symm.trans
    (congrArg HoPoint.arrow (F.map_comp c d)))).trans ?_
  exact (edgeClass_comp_left hc (F.map c) (F.map d)).trans
    (congrArg HoArrow.edgeClass (HoPoint.arrow_map _ d))

/-- An invertible cell after keeps the component. -/
theorem edgeCellClass_comp_right {x y z : levelPoint W 1} (c : h.isPinned.Cell x y)
    (d : h.isPinned.Cell y z) [IsIso d] :
    edgeCellClass (h := h) φ (c ≫ d) = edgeCellClass (h := h) φ c := by
  let F := HoPoint.map (hZ := h.isPinned.segal 1) (hZ' := hc.1) (φ.app (op ⦋1⦌))
  refine (congrArg HoArrow.edgeClass ((HoPoint.arrow_map _ (c ≫ d)).symm.trans
    (congrArg HoPoint.arrow (F.map_comp c d)))).trans ?_
  exact (edgeClass_comp_right hc (F.map c) (F.map d)).trans
    (congrArg HoArrow.edgeClass (HoPoint.arrow_map _ c))

/-- An invertible 2-morphism before keeps the component. -/
theorem cellClass_comp_left {f g k : MarkedArr h a b} (e : f ≅ g) (η : g ⟶ k) :
    cellClass φ (e.hom ≫ η) = cellClass φ η :=
  have : IsIso (show f.point ⟶ g.point from e.hom) :=
    ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  edgeCellClass_comp_left φ hc (show f.point ⟶ g.point from e.hom) η

/-- An invertible 2-morphism after keeps the component. -/
theorem cellClass_comp_right {f g k : MarkedArr h a b} (η : f ⟶ g) (e : g ≅ k) :
    cellClass φ (η ≫ e.hom) = cellClass φ η :=
  have : IsIso (show g.point ⟶ k.point from e.hom) :=
    ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  edgeCellClass_comp_right φ hc η (show g.point ⟶ k.point from e.hom)

/-- **An adjunction gives an adjunction cell with the components of its unit and counit.** -/
theorem exists_unitCounitCellOf {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    ∃ (ω : levelPoint W' 4) (η ε : HoArrow (W' _⦋1⦌)), UnitCounitCellOf W' ω η ε ∧
      SSet.π₀.mk (edgeOf W' ω 1 2) = SSet.π₀.mk (mapPoint φ f.edge) ∧
      SSet.π₀.mk (edgeOf W' ω 2 3) = SSet.π₀.mk (mapPoint φ g.edge) ∧
      η.edgeClass = cellClass φ adj.unit ∧ ε.edgeClass = cellClass φ adj.counit := by
  obtain ⟨ω, h₀, h₁, h₂, h₃⟩ := h.exists_four g.edge f.edge g.edge f.edge
    (g.end_eq.trans f.start_eq.symm) (f.end_eq.trans g.start_eq.symm)
    (g.end_eq.trans f.start_eq.symm)
  obtain ⟨B₀⟩ : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₀
  obtain ⟨A₁⟩ : Nonempty ((⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₁
  obtain ⟨B₂⟩ : Nonempty ((⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point g) := HoPoint.nonempty_iso_of_π₀_eq h₂
  obtain ⟨A₃⟩ : Nonempty ((⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅
    MarkedArr.point f) := HoPoint.nonempty_iso_of_π₀_eq h₃
  have hd := h.isPinned.unitCounitCellOf_of_isTriangleData _ _ _ _
    ((isTriangleData_on_iff B₀ A₁ B₂ A₃ adj.unit adj.counit).2
      ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩))
  refine ⟨mapPoint φ ω, _, _, hd.map φ,
    (congrArg SSet.π₀.mk (edgeOf_map φ ω 1 2)).trans
      (π₀_mk_app_eq ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) h₁),
    (congrArg SSet.π₀.mk (edgeOf_map φ ω 2 3)).trans
      (π₀_mk_app_eq ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) h₂), ?_, ?_⟩
  · exact (edgeCellClass_comp_left (h := h) φ hc _ _).trans
      (edgeCellClass_comp_right (h := h) φ hc _ _)
  · exact (edgeCellClass_comp_left (h := h) φ hc _ _).trans
      (edgeCellClass_comp_right (h := h) φ hc _ _)

/-- **Invertible zigzags give an adjunction cell with the components of the unit and counit.** -/
theorem exists_unitCounitCellOf_of_isIso_zigzag {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 b) [IsIso (Bicategory.leftZigzag η ε)] [IsIso (Bicategory.rightZigzag η ε)] :
    ∃ (ω : levelPoint W' 4) (u v : HoArrow (W' _⦋1⦌)), UnitCounitCellOf W' ω u v ∧
      SSet.π₀.mk (edgeOf W' ω 1 2) = SSet.π₀.mk (mapPoint φ f.edge) ∧
      SSet.π₀.mk (edgeOf W' ω 2 3) = SSet.π₀.mk (mapPoint φ g.edge) ∧
      u.edgeClass = cellClass φ η ∧ v.edgeClass = cellClass φ ε := by
  obtain ⟨adj, e, hu, hv⟩ := exists_adjunction_of_isIso_zigzag η ε
  obtain ⟨ω, u, v, hω, h₁, h₂, h₃, h₄⟩ := exists_unitCounitCellOf φ hc adj
  exact ⟨ω, u, v, hω, h₁, h₂, h₃.trans ((congrArg (cellClass φ) hu).trans
    (cellClass_comp_right φ hc η e)), h₄.trans (congrArg (cellClass φ) hv)⟩

end CobordismLurie.DualizablePart
