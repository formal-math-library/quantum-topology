/-
Cut surfaces carried to another marked space and moved to the row of a step there.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.MappedCut

/-!
# A cut surface moved to another row

A map of marked spaces carries a cell which is a pasting of three parts along a row to such a
pasting along the image row, and cells from the image row to another row, invertible on its long
side and its three parts, carry it on to a pasting along that row.  The parts of the new pasting
only depend on the parts of the old one, and the long side moves by one cell.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.paste_movedSide`: **the pasting in the other row.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.paste_movedPart`: the same between given objects.
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {P : Type} [Preorder P] (G : SimplexFamily W P)
  {a b c d o : MarkedBicat h} {p q r s : P} {t : a ⟶ d} {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d}

/-- The cell of an edge of the image row followed by one of another row, between arrows. -/
def movedSide {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {x y : MarkedBicat h} {e : x ⟶ y} {e' : F.pseudofunctor.obj x ⟶ F.pseudofunctor.obj y}
    (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ e.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ e'.point) :
    F.pseudofunctor.map e ⟶ e' :=
  ((G.imageIso F hpq α).inv ≫ m.at_ hpq ≫ α'.hom : (F.arr e).point ⟶ e'.point)

/-- The moved cell of an edge carries the image edge to the other. -/
theorem imageIso_hom_comp_movedSide {G' : SimplexFamily W' P}
    (m : CellFamily h' (G.image F.space) G') {x y : MarkedBicat h} {e : x ⟶ y}
    {e' : F.pseudofunctor.obj x ⟶ F.pseudofunctor.obj y} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ e.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ e'.point) :
    (G.imageIso F hpq α).hom ≫ G.movedSide F m hpq α α' = m.at_ hpq ≫ α'.hom :=
  (G.imageIso F hpq α).hom_inv_id_assoc _

/-- **A cut surface carried along a map and moved to another row.** The parts of the new pasting
only depend on those of the old one, and the long side moves by the cell of the long edge. -/
theorem paste_movedSide {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)
    {t' : F.pseudofunctor.obj a ⟶ F.pseudofunctor.obj d}
    {f' : F.pseudofunctor.obj a ⟶ F.pseudofunctor.obj b}
    {g' : F.pseudofunctor.obj b ⟶ F.pseudofunctor.obj c}
    {k' : F.pseudofunctor.obj c ⟶ F.pseudofunctor.obj d}
    (θ' : (⟨G'.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h'.isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f'.point) (β' : (⟨G'.edge hqr⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge hrs⟩ : HoPoint _) ≅ k'.point)
    (c₃ : d ⟶ o) {x : a ⟶ o} {b₁ : b ⟶ o} {b₂ : c ⟶ o}
    (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ b₁) (γc : b₁ ⟶ g ≫ b₂) (g₃ : b₂ ⟶ k ≫ c₃)
    (hv : v ≫ (G.cutEndIso c₃ hpq hqr hrs θ α β γ).hom = gp ≫ f ◁ (γc ≫ g ◁ g₃)) :
    ((F.pseudofunctor.map₂ v ≫ (F.pseudofunctor.mapComp t c₃).hom) ≫
          G.movedSide F m (hpq.trans (hqr.trans hrs)) θ θ' ▷ F.pseudofunctor.map c₃) ≫
        (G'.cutEndIso (F.pseudofunctor.map c₃) hpq hqr hrs θ' α' β' γ').hom =
      ((F.pseudofunctor.map₂ gp ≫ (F.pseudofunctor.mapComp f b₁).hom) ≫
          G.movedSide F m hpq α α' ▷ F.pseudofunctor.map b₁) ≫
        f' ◁ (((F.pseudofunctor.map₂ γc ≫ (F.pseudofunctor.mapComp g b₂).hom) ≫
            G.movedSide F m hqr β β' ▷ F.pseudofunctor.map b₂) ≫
          g' ◁ ((F.pseudofunctor.map₂ g₃ ≫ (F.pseudofunctor.mapComp k c₃).hom) ≫
            G.movedSide F m hrs γ γ' ▷ F.pseudofunctor.map c₃)) :=
  (G.image F.space).paste_cutEndIso (F.pseudofunctor.map c₃) m hpq hqr hrs
    (G.imageIso F (hpq.trans (hqr.trans hrs)) θ) (G.imageIso F hpq α) (G.imageIso F hqr β)
    (G.imageIso F hrs γ) θ' α' β' γ' _ _ _ _
    (G.imageIso_hom_comp_movedSide F m (hpq.trans (hqr.trans hrs)) θ θ')
    (G.imageIso_hom_comp_movedSide F m hpq α α') (G.imageIso_hom_comp_movedSide F m hqr β β')
    (G.imageIso_hom_comp_movedSide F m hrs γ γ') _ _ _ _
    (G.map₂_paste_cutEndIso F hpq hqr hrs θ α β γ c₃ v gp γc g₃ hv)

/-- A part of a cut surface carried along a map and moved to another row, between given objects
and edges with the images. -/
def movedPart {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {a' b' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hb : F.pseudofunctor.obj b = b') (ho : F.pseudofunctor.obj o = o') {x : a ⟶ o} {y : b ⟶ o}
    {x' : a' ⟶ o'} {y' : b' ⟶ o'} (hx : x'.edge = (F.arr x).edge)
    (hy : y'.edge = (F.arr y).edge) {f' : a' ⟶ b'} (hpq : p ≤ q)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point) (z : x ⟶ f ≫ y) :
    x' ⟶ f' ≫ y' := by
  subst ha hb ho
  obtain rfl : x' = F.pseudofunctor.map x := MarkedArr.ext' hx
  obtain rfl : y' = F.pseudofunctor.map y := MarkedArr.ext' hy
  exact (F.pseudofunctor.map₂ z ≫ (F.pseudofunctor.mapComp f y).hom) ≫
    G.movedSide F m hpq α α' ▷ F.pseudofunctor.map y

/-- **A cut surface moved to a row between given objects**: its moved parts paste to the moved
whole. -/
theorem paste_movedPart {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G')
    {a' b' c' d' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hb : F.pseudofunctor.obj b = b') (hc : F.pseudofunctor.obj c = c')
    (hd : F.pseudofunctor.obj d = d') (ho : F.pseudofunctor.obj o = o') (hpq : p ≤ q)
    (hqr : q ≤ r) (hrs : r ≤ s)
    (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
    (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
    (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)
    {t' : a' ⟶ d'} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {k' : c' ⟶ d'}
    (θ' : (⟨G'.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h'.isPinned.segal 1)) ≅ t'.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint _) ≅ f'.point) (β' : (⟨G'.edge hqr⟩ : HoPoint _) ≅ g'.point)
    (γ' : (⟨G'.edge hrs⟩ : HoPoint _) ≅ k'.point)
    {c₃ : d ⟶ o} {x : a ⟶ o} {b₁ : b ⟶ o} {b₂ : c ⟶ o} {c₃' : d' ⟶ o'} {x' : a' ⟶ o'}
    {b₁' : b' ⟶ o'} {b₂' : c' ⟶ o'} (hc₃ : c₃'.edge = (F.arr c₃).edge)
    (hx : x'.edge = (F.arr x).edge) (hb₁ : b₁'.edge = (F.arr b₁).edge)
    (hb₂ : b₂'.edge = (F.arr b₂).edge)
    (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ b₁) (γc : b₁ ⟶ g ≫ b₂) (g₃ : b₂ ⟶ k ≫ c₃)
    (hv : v ≫ (G.cutEndIso c₃ hpq hqr hrs θ α β γ).hom = gp ≫ f ◁ (γc ≫ g ◁ g₃)) :
    G.movedPart F m ha hd ho hx hc₃ (hpq.trans (hqr.trans hrs)) θ θ' v ≫
        (G'.cutEndIso c₃' hpq hqr hrs θ' α' β' γ').hom =
      G.movedPart F m ha hb ho hx hb₁ hpq α α' gp ≫
        f' ◁ (G.movedPart F m hb hc ho hb₁ hb₂ hqr β β' γc ≫
          g' ◁ G.movedPart F m hc hd ho hb₂ hc₃ hrs γ γ' g₃) := by
  subst ha hb hc hd ho
  obtain rfl : c₃' = F.pseudofunctor.map c₃ := MarkedArr.ext' hc₃
  obtain rfl : x' = F.pseudofunctor.map x := MarkedArr.ext' hx
  obtain rfl : b₁' = F.pseudofunctor.map b₁ := MarkedArr.ext' hb₁
  obtain rfl : b₂' = F.pseudofunctor.map b₂ := MarkedArr.ext' hb₂
  exact G.paste_movedSide F m hpq hqr hrs θ α β γ θ' α' β' γ' c₃ v gp γc g₃ hv

end FusionFieldTheory.CosliceTwo.SimplexFamily
