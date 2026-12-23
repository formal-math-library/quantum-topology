/-
Rows of cut surfaces under maps of marked spaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FamilyImages
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabComparison

/-!
# The image of a cut surface

A map of marked spaces carries a row of four vertices to a row, and the long side of the row, as
the composite of its three parts, to that of the image row, up to the comparisons of composites.
Hence, when the cell of a cut surface is the pasting of those of its parts in a row, the image of
that cell is the pasting of the images of those parts in the image row.

## Main results

* `FusionFieldTheory.map₂_paste_three`: pastings of three parts under a pseudofunctor.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.map₂_cutIso`: **the image of a long side.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.map₂_paste_cutEndIso`: **the image of a pasting in a
  row.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

/-- A pseudofunctor carries a pasting of three parts along a composite to one along the image of
that composite. -/
theorem map₂_paste_three {B B' : Type*} [Bicategory B] [Bicategory B'] (F : Pseudofunctor B B')
    {a₀ a₁ a₂ a₃ o : B} {x : a₀ ⟶ o} {t : a₀ ⟶ a₃} {p : a₀ ⟶ a₁} {d : a₁ ⟶ a₂} {q : a₂ ⟶ a₃}
    {c : a₃ ⟶ o} {b₁ : a₁ ⟶ o} {b₂ : a₂ ⟶ o} (Y : t ⟶ p ≫ d ≫ q)
    (Y' : F.map t ⟶ F.map p ≫ F.map d ≫ F.map q)
    (hY : F.map₂ Y ≫ (F.mapComp p (d ≫ q)).hom ≫ F.map p ◁ (F.mapComp d q).hom = Y')
    (v : x ⟶ t ≫ c) (gp : x ⟶ p ≫ b₁) (γ : b₁ ⟶ d ≫ b₂) (g₃ : b₂ ⟶ q ≫ c)
    (h : v ≫ Y ▷ c ≫ (α_ p (d ≫ q) c).hom ≫ p ◁ (α_ d q c).hom = gp ≫ p ◁ (γ ≫ d ◁ g₃)) :
    (F.map₂ v ≫ (F.mapComp t c).hom) ≫ Y' ▷ F.map c ≫
        (α_ (F.map p) (F.map d ≫ F.map q) (F.map c)).hom ≫
          F.map p ◁ (α_ (F.map d) (F.map q) (F.map c)).hom =
      (F.map₂ gp ≫ (F.mapComp p b₁).hom) ≫ F.map p ◁ ((F.map₂ γ ≫ (F.mapComp d b₂).hom) ≫
        F.map d ◁ (F.map₂ g₃ ≫ (F.mapComp q c).hom)) := by
  subst hY
  have k := congrArg (fun z ↦ F.map₂ z ≫ (F.mapComp p (d ≫ q ≫ c)).hom ≫
    F.map p ◁ ((F.mapComp d (q ≫ c)).hom ≫ F.map d ◁ (F.mapComp q c).hom)) h
  simpa [F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator] using k

namespace CosliceTwo.SimplexFamily

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {P : Type} [Preorder P] (G : SimplexFamily W P)
  {a b c d o : MarkedBicat h} {p q r s : P} {t : a ⟶ d} {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d}
  (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
  (θ : (⟨G.edge (hpq.trans (hqr.trans hrs))⟩ : HoPoint (h.isPinned.segal 1)) ≅ t.point)
  (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f.point) (β : (⟨G.edge hqr⟩ : HoPoint _) ≅ g.point)
  (γ : (⟨G.edge hrs⟩ : HoPoint _) ≅ k.point)

/-- **The image of a long side** as the composite of three parts is that of the image row. -/
theorem map₂_cutIso :
    F.pseudofunctor.map₂ (G.cutIso hpq hqr hrs θ α β γ).hom ≫
        (F.pseudofunctor.mapComp f (g ≫ k)).hom ≫
          F.pseudofunctor.map f ◁ (F.pseudofunctor.mapComp g k).hom =
      ((G.image F.space).cutIso hpq hqr hrs (t := F.pseudofunctor.map t)
        (f := F.pseudofunctor.map f) (g := F.pseudofunctor.map g) (k := F.pseudofunctor.map k)
        (G.imageIso F (hpq.trans (hqr.trans hrs)) θ) (G.imageIso F hpq α) (G.imageIso F hqr β)
        (G.imageIso F hrs γ)).hom := by
  change F.cell (θ.inv ≫ G.chainBracket hpq (hqr.trans hrs) α.hom
      (G.chainBracket hqr hrs β.hom γ.hom)) ≫ F.compCell f (compArr g k) ≫
        horCell (𝟙 (F.arr f).point) (F.compCell g k) =
    (G.imageIso F (hpq.trans (hqr.trans hrs)) θ).inv ≫
      (G.image F.space).chainBracket hpq (hqr.trans hrs) (G.imageAt F hpq α.hom)
        ((G.image F.space).chainBracket hqr hrs (G.imageAt F hqr β.hom) (G.imageAt F hrs γ.hom))
  refine (cancel_epi (G.imageIso F (hpq.trans (hqr.trans hrs)) θ).hom).1 ?_
  rw [Iso.hom_inv_id_assoc, ← G.imageAt_chainBracket F hqr hrs β.hom γ.hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (h.isPinned.mapCell_comp h'.isPinned F.space (hx := rfl) (hy := rfl) θ.hom _).symm).trans ?_)
  rw [Iso.hom_inv_id_assoc]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (G.imageAt_chainBracket F hpq (hqr.trans hrs) α.hom
      (G.chainBracket hqr hrs β.hom γ.hom))).trans ?_)
  exact ((G.image F.space).chainBracket_horCell _ _ _ _ _ _).trans
    (congrArg (fun z ↦ (G.image F.space).chainBracket _ _ z _) (Category.comp_id _))

/-- **The image of a pasting in a row**: when a cell is the pasting of three cells along the long
side of four vertices and an edge after it, its image is that of their images along the long side
of the image vertices and the image of the edge. -/
theorem map₂_paste_cutEndIso (c₃ : d ⟶ o) {x : a ⟶ o} {b₁ : b ⟶ o} {b₂ : c ⟶ o}
    (v : x ⟶ t ≫ c₃) (gp : x ⟶ f ≫ b₁) (γc : b₁ ⟶ g ≫ b₂) (g₃ : b₂ ⟶ k ≫ c₃)
    (hv : v ≫ (G.cutEndIso c₃ hpq hqr hrs θ α β γ).hom = gp ≫ f ◁ (γc ≫ g ◁ g₃)) :
    (F.pseudofunctor.map₂ v ≫ (F.pseudofunctor.mapComp t c₃).hom) ≫
        ((G.image F.space).cutEndIso (F.pseudofunctor.map c₃) hpq hqr hrs
          (t := F.pseudofunctor.map t) (f := F.pseudofunctor.map f) (g := F.pseudofunctor.map g)
          (k := F.pseudofunctor.map k) (G.imageIso F (hpq.trans (hqr.trans hrs)) θ)
          (G.imageIso F hpq α) (G.imageIso F hqr β) (G.imageIso F hrs γ)).hom =
      (F.pseudofunctor.map₂ gp ≫ (F.pseudofunctor.mapComp f b₁).hom) ≫
        F.pseudofunctor.map f ◁ ((F.pseudofunctor.map₂ γc ≫ (F.pseudofunctor.mapComp g b₂).hom) ≫
          F.pseudofunctor.map g ◁
            (F.pseudofunctor.map₂ g₃ ≫ (F.pseudofunctor.mapComp k c₃).hom)) :=
  map₂_paste_three F.pseudofunctor _ _ (G.map₂_cutIso F hpq hqr hrs θ α β γ) v gp γc g₃ hv

end CosliceTwo.SimplexFamily

end FusionFieldTheory
