/-
Moved parts over one class differ by central cells at the vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CentralFibre
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LoopedVectors

/-!
# Central cells at moved parts

A part of a cut surface moved to pinned rows is the image of the part followed by the cell which
moves its edge.  When two invertible such cells, to one edge of a row, have one class in the space
which is pinned, the two moved parts differ by endomorphisms of the identities at the two vertices
of the edge, and these depend on the two cells alone.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.isIso_movedLong`: cells to rows are invertible.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.exists_movedPart_eq_slide`: **the moved parts.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

open Handles

section Long

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {P : Type} [Preorder P] {G : SimplexFamily W P}
  {G' : SimplexFamily W' P} (m : CellFamily h' (G.image F.space) G') {a b : MarkedBicat h}
  {a' b' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a') (hb : F.pseudofunctor.obj b = b')
  {f : a ⟶ b} {f' : a' ⟶ b'} {p q : P} (hpq : p ≤ q)
  (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
  (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)

/-- The cell which moves an edge by an invertible cell is invertible. -/
theorem isIso_movedLong (hm : IsIso (m.at_ hpq)) : IsIso (movedLong F ha hb G m hpq α α') := by
  subst ha hb
  obtain ⟨e, he₁, he₂⟩ := (inferInstance : IsIso (C := HoPoint (h'.isPinned.segal 1))
    ((G.imageIso F hpq α).inv ≫ m.at_ hpq ≫ α'.hom)).out
  exact ⟨e, he₁, he₂⟩

end Long

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {h' : IsMarked (pinnedMark Y)} (F : MarkMap h h') {P : Type} [Preorder P]
  {G G₂ : SimplexFamily W P} {G' G₂' : SimplexFamily (pinned Y) P}

/-- **Moved parts over one class differ by central cells at the vertices**, the same for all
parts. -/
theorem exists_movedPart_eq_slide (hrows : ∀ k, IsCompleteSegalSpace (Y.obj k))
    (m : CellFamily h' (G.image F.space) G') (m₂ : CellFamily h' (G₂.image F.space) G₂')
    {a b o : MarkedBicat h} {a' b' o' : MarkedBicat h'} (ha : F.pseudofunctor.obj a = a')
    (hb : F.pseudofunctor.obj b = b') (ho : F.pseudofunctor.obj o = o') {y : b ⟶ o}
    {y' : b' ⟶ o'} (hy : y'.edge = (F.arr y).edge) {f f₂ : a ⟶ b} {f' : a' ⟶ b'} {p q p₂ q₂ : P}
    (hpq : p ≤ q) (hpq₂ : p₂ ≤ q₂)
    (α : (⟨G.edge hpq⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (α' : (⟨G'.edge hpq⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    (α₂ : (⟨G₂.edge hpq₂⟩ : HoPoint (h.isPinned.segal 1)) ≅ f₂.point)
    (α₂' : (⟨G₂'.edge hpq₂⟩ : HoPoint (h'.isPinned.segal 1)) ≅ f'.point)
    (hiso : IsIso (m.at_ hpq)) (hiso₂ : IsIso (m₂.at_ hpq₂)) (e : f = f₂)
    (hm : pinnedImage (Y := Y) (hZ := h'.isPinned.segal 1) (movedLong F ha hb G₂ m₂ hpq₂ α₂ α₂') =
      pinnedImage (Y := Y) (hZ := h'.isPinned.segal 1) (movedLong F ha hb G m hpq α α')) :
    ∃ la om, ∀ {x : a ⟶ o} {x' : a' ⟶ o'} (hx : x'.edge = (F.arr x).edge) (z : x ⟶ f ≫ y)
      (z₂ : x ⟶ f₂ ≫ y), z ≫ eqToHom (congrArg (· ≫ y) e) = z₂ →
      G₂.movedPart F m₂ ha hb ho hx hy hpq₂ α₂ α₂' z₂ =
        G.movedPart F m ha hb ho hx hy hpq α α' z ≫
          (slideLeft la f' ≫ slideRight f' om) ▷ y' := by
  subst e
  have := isIso_movedLong F m ha hb hpq α α' hiso
  have := isIso_movedLong F m₂ ha hb hpq₂ α₂ α₂' hiso₂
  obtain ⟨la, om, hs⟩ := exists_slide_of_pinnedImage_eq hrows
    (movedLong F ha hb G m hpq α α') (movedLong F ha hb G₂ m₂ hpq₂ α₂ α₂') hm
  refine ⟨la, om, fun {x x'} hx z z₂ hz => ?_⟩
  rw [eqToHom_refl, Category.comp_id] at hz
  rw [← hz, movedPart_eq, movedPart_eq, hs, Bicategory.comp_whiskerRight]
  simp only [Category.assoc]

end FusionFieldTheory.CosliceTwo.SimplexFamily
