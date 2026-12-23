import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Sides
import Canon.CobordismGeneral.Values.Proofs.Hom.ReflectCounit

/-!
# Pinned counit squares of the fibres over an edge

A pinned square of the fibre over an edge out of the long edge of a pinned triangle, which carries a
counit once the paths are forgotten, is up to isomorphism the counit of an adjunction between the
short edges of the triangle, when the last edge is an identity.

## Main results

* `CobordismGeneral.Exchange.exists_adjunction_of_pinnedTriangle`: a square and a triangle.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (IsCounitSquare)
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

/-- A cell out of the long edge of a triangle is the cell of one 2-morphism out of the composite
of the short edges. -/
theorem exists_eq_bracket_comp {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
    {L : levelPoint W 2} {e : levelPoint W 1} {f : MarkedArr h a c} {g : MarkedArr h b a}
    (α : h.isPinned.Cell (edgeOf W L 0 1) g.edge) [IsIso α]
    (β : h.isPinned.Cell (edgeOf W L 1 2) f.edge) [IsIso β]
    (x : h.isPinned.Cell (edgeOf W L 0 2) e) :
    ∃ ε : h.isPinned.Cell (compArr g f).edge e,
      bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) α β ≫ ε = x :=
  have : IsIso (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) α β) := isIso_bracket α β
  ⟨inv (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) α β) ≫ x, IsIso.hom_inv_id_assoc _ x⟩

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) (hcc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a))
  (hrlp : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((W.obj (op ⦋1⦌) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  {x y : Objects W}

include hcc hrlp in
/-- **A pinned square out of the long edge of a pinned triangle is a counit**, with the edges as
they are named, when its last edge is an identity and it carries a counit once the paths are
forgotten. -/
theorem exists_adjunction_of_pinnedTriangle
    (hA : ∀ e, IsAdjointable (W.obj (op ⦋1⦌)) e)
    {a b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape x y)}
    (T : ((pinned ((chainFibre W).obj (edgeShape x y)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (L : levelPoint (pinned ((chainFibre W).obj (edgeShape x y))) 2)
    {g g' : b ⟶ b}
    (hg : edgeSource (pinned ((chainFibre W).obj (edgeShape x y)) _⦋1⦌) T = g.edge)
    (hg' : edgeTarget (pinned ((chainFibre W).obj (edgeShape x y)) _⦋1⦌) T =
      g'.edge)
    (hL : edgeSource (pinned ((chainFibre W).obj (edgeShape x y)) _⦋1⦌) T =
      edgeOf _ L 0 2)
    {f : a ⟶ b} {v : b ⟶ a} (hv : edgeOf _ L 0 1 = v.edge) (hf : edgeOf _ L 1 2 = f.edge)
    (i : g' ≅ 𝟙 b)
    (hcounit : IsCounitSquare (hW.row (op ⦋1⦌))
      (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape x y)) (imageAt (pinnedι _) T))
      (mapPoint (chainForget (edgeShape x y)) (mapPoint (pinnedι _) L))) :
    ∃ adj : Bicategory.Adjunction f v,
      Nonempty (Arrow.mk (squareCell T hg hg') ≅ Arrow.mk adj.counit) := by
  let h := isMarked_shape (isSegalFamily_chainFibre hW)
    (edgeShape x y)
  let Q := edgeTarget (pinned ((chainFibre W).obj (edgeShape x y)) _⦋1⦌) T
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1) (HoArrow.ofEdge T)
    (p := ⟨edgeOf _ L 0 2⟩) (q := ⟨edgeOf _ Q 0 1⟩) hL (DimensionTwo.DualPart.edgeOf_self Q).symm
  let i₁ : g'.point ≅ (idArr b).point := ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  let φ : h.isPinned.Cell (edgeOf _ Q 0 1) (idArr b).edge :=
    eqToHom (congrArg HoPoint.mk ((DimensionTwo.DualPart.edgeOf_self Q).trans hg')) ≫ i₁.hom
  have : IsIso φ := inferInstance
  let cv : h.isPinned.Cell (edgeOf _ L 0 1) v.edge := eqToHom (congrArg HoPoint.mk hv)
  let cf : h.isPinned.Cell (edgeOf _ L 1 2) f.edge := eqToHom (congrArg HoPoint.mk hf)
  obtain ⟨r, ⟨adj₀⟩⟩ := CobordismGeneral.Values.exists_rightAdjoint_shape
    hW hcc (edgeShape x y) hA f
  obtain ⟨ε₀, hε⟩ := exists_eq_bracket_comp (f := f) (g := v) cv cf (w ≫ φ)
  let ε : v ≫ f ⟶ 𝟙 b := ε₀
  obtain ⟨adj, hadj'⟩ := CobordismGeneral.Values.exists_adjunction_of_isCounitSquare hW hcc hrlp
    hcounit hw adj₀ cv cf φ (g := v) (ε := ε) hε
  have hadj : bracket (i := 0) (j := 1) (k := 2) (f := v) (g := f) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) cv cf ≫ adj.counit = w ≫ φ := by
    rw [hadj']
    exact hε
  refine ⟨adj, ⟨?_⟩⟩
  let c : h.isPinned.Cell (edgeOf _ L 0 2) (compArr v f).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := v) (g := f) (by decide) (by decide) cv cf
  have : IsIso c := isIso_bracket _ _
  let l : g.point ≅ (compArr v f).point :=
    eqToIso (congrArg HoPoint.mk (hg.symm.trans hL)) ≪≫ asIso c
  refine Arrow.isoMk (isoOfCell l) (isoOfCell i₁) ?_
  change l.hom ≫ adj.counit = HoPoint.edgeHom (p := g.point) (q := g'.point) T hg hg' ≫ i₁.hom
  have hwT : w = eqToHom (congrArg HoPoint.mk (hL.symm.trans hg)) ≫
      HoPoint.edgeHom (p := g.point) (q := g'.point) T hg hg' ≫
        eqToHom (congrArg HoPoint.mk ((DimensionTwo.DualPart.edgeOf_self Q).trans hg').symm) :=
    HoPoint.arrow_injective (by
      rw [hw, HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom])
  refine (Category.assoc _ _ _).trans ?_
  rw [asIso_hom]
  refine (congrArg (_ ≫ ·) hadj).trans ?_
  simp only [φ, hwT, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end CobordismGeneral.Exchange
