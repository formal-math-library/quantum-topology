import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Corners
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Exchange
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths

/-!
# A pinned square on the long edge of a pinned triangle carries a unit

A pinned square between loops together with a pinned triangle on its target row is a corner of the
fibre.  When the short edges of the triangle are `v'` and `a'`, the composite of the square with
the bracket of the triangle is a candidate unit, and if it is one the corner carries a unit.

## Main results

* `CobordismGeneral.Exchange.exists_iso_isUnitSquare`: a pinned square and a pinned triangle.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Square

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y} {c : K} {a m : ShapeBicat hY c}

/-- **A pinned square on the long edge of a pinned triangle carries a unit** when the cell from
the identity to the composite of the short edges is the unit of an adjunction between them. -/
theorem exists_iso_isUnitSquare (T : ShapeSquare Y 1 c) (L : levelPoint (pinned (Y.obj c)) 2)
    {k k' : a ⟶ a} (hk : edgeSource _ T = k.edge) (hk' : edgeTarget _ T = k'.edge)
    (hL : edgeTarget _ T = edgeOf _ L 0 2) {f : a ⟶ m} {g : m ⟶ a}
    (hf : edgeOf _ L 0 1 = f.edge) (hg : edgeOf _ L 1 2 = g.edge) (e₀ : k ≅ 𝟙 a) :
    ∃ e₁ : k' ≅ f ≫ g, ∀ adj : Bicategory.Adjunction f g,
      adj.unit = e₀.inv ≫ squareCell _ hk hk' ≫ e₁.hom →
        IsUnitSquare (hY.row c) (hY.column c) (imageAt (pinnedι _) T)
          (mapPoint (pinnedι _) L) := by
  let h := isMarked_shape hY c
  let cf : h.isPinned.Cell (edgeOf _ L 0 1) f.edge := eqToHom (congrArg HoPoint.mk hf)
  let cg : h.isPinned.Cell (edgeOf _ L 1 2) g.edge := eqToHom (congrArg HoPoint.mk hg)
  let b : h.isPinned.Cell (edgeOf _ L 0 2) (compArr f g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) cf cg
  have : IsIso b := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) cf cg
  let j : k'.point ≅ (compArr f g).point :=
    eqToIso (congrArg HoPoint.mk (hk'.symm.trans hL)) ≪≫ asIso b
  refine ⟨isoOfCell j, fun adj hadj => ?_⟩
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) (HoArrow.ofEdge T)
    (p := ⟨edgeOf _ (edgeSource _ T) 0 1⟩) (q := ⟨edgeOf _ L 0 2⟩)
    (DimensionTwo.DualPart.edgeOf_self _).symm hL
  let e₀' : k.point ≅ (idArr a).point := ⟨e₀.hom, e₀.inv, e₀.hom_inv_id, e₀.inv_hom_id⟩
  let φ : h.isPinned.Cell (edgeOf _ (edgeSource _ T) 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk ((DimensionTwo.DualPart.edgeOf_self _).trans hk)) ≫ e₀'.hom
  have : IsIso φ := inferInstance
  refine ⟨L, edgeSource _ T, T, w, a, m, f, g, cf, cg, φ, adj, rfl, rfl, hw, inferInstance,
    inferInstance, inferInstance, ?_⟩
  have hwT : w = eqToHom (congrArg HoPoint.mk ((DimensionTwo.DualPart.edgeOf_self _).trans hk)) ≫
      HoPoint.edgeHom (p := k.point) (q := k'.point) T hk hk' ≫
        eqToHom (congrArg HoPoint.mk (hk'.symm.trans hL)) :=
    HoPoint.arrow_injective (by
      rw [hw, HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom])
  rw [hadj, hwT]
  change (_ ≫ _ ≫ _) ≫ b = (_ ≫ e₀'.hom) ≫ e₀'.inv ≫
    HoPoint.edgeHom (p := k.point) (q := k'.point) T hk hk' ≫ j.hom
  simp only [Category.assoc, j, Iso.trans_hom, eqToIso.hom, asIso_hom, Iso.hom_inv_id_assoc]

end Square

end CobordismGeneral.Exchange
