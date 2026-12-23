import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelMaps
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# A presentation of `Cat_ℂ` from labels before completion

Labels on the cells of a functor from Segal's category `Γ` to 2-uple simplicial spaces, which need
be neither complete nor symmetric monoidal, present as `Cat_ℂ` every symmetric monoidal complete
2-fold Segal space to which this functor maps by a Dwyer–Kan equivalence on cells.

## Main results

* `FurtherProofs.CatC.IsLabelling.map`: labels go along Dwyer–Kan equivalences.
* `FurtherProofs.CatC.IsLabelling.isDeligneKellyMonoidal`: on a symmetric monoidal complete space
  they make it `Cat_ℂ`; labels of equivalent cells are compared here.
* `FurtherProofs.CatC.IsLabelling.presentation`: the presentation.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion

noncomputable section

namespace FurtherProofs.CatC

variable {K K' : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} {obj : CatCObj → (catCCells K).Obj}
  {one : ∀ {A B : CatCObj}, (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj}
  {two : ∀ {A B : CatCObj} {F G : A ⟶ B},
    (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj}

/-- Labels go along a map that is a Dwyer–Kan equivalence on cells. -/
theorem IsLabelling.map (h : IsLabelling K obj one two) (i : K ⟶ K')
    (hK : IsNFoldSegal (catCCells K)) (hK' : IsNFoldSegal (catCCells K'))
    (hi : IsDwyerKanEquivalence (i.app (1 : ℕ))) :
    IsLabelling K' (fun A => objMap (catCCellsMap i) (obj A))
      (fun F => objMap (homSpaceMap (catCCellsMap i) _ _) (one F))
      (fun η => objMap (homSpaceMap (homSpaceMap (catCCellsMap i) _ _) _ _) (two η)) where
  one_id A := homMk_objMap_eq_id (catCCellsMap i) (h.one_id A)
  two_id {A B} F := homMk_objMap_eq_id (n := 0) (homSpaceMap (catCCellsMap i) (obj A) (obj B))
    (h.two_id F)
  composition A B C := exists_composition_objMap (catCCellsMap i) (F := fun F => one F)
    (G := fun G => one G) (H := fun p => one (p.1 ≫ p.2)) (Fm := fun η => two η)
    (Gm := fun θ => two θ) (Hm := fun {p q} η θ => two ((η ▷ p.2) ≫ (q.1 ◁ θ)))
    (h.composition A B C)
  two_comp {A B _ _ _} η θ := homMk_objMap_comp (n := 0)
    (homSpaceMap (catCCellsMap i) (obj A) (obj B)) (h.two_comp η θ)
  obj_essSurj := exists_isEquivalentObj_objMap hK' hi h.obj_essSurj
  one_essSurj {A B} := exists_isEquivalentObj_objMap (n := 0)
    (f := homSpaceMap (catCCellsMap i) (obj A) (obj B)) (l := fun F => one F)
    (hK'.homSpace _ _) (hi.2 _ _) h.one_essSurj
  two_bijective {A B} F G := bijective_homMk_objMap (n := 0)
    (f := homSpaceMap (n := 1) (catCCellsMap i) (obj A) (obj B)) (x := one F) (y := one G)
    (l := fun η => two η) (IsNFoldSegal.homSpace (n := 1) hK _ _)
    (IsNFoldSegal.homSpace (n := 1) hK' _ _) (hi.2 (obj A) (obj B)) (h.two_bijective F G)
  two_discrete {A B} F G := isHomotopyDiscrete_objMap (hi.2 (obj A) (obj B)) (h.two_discrete F G)
  unit := by
    obtain ⟨e, he⟩ := h.unit
    refine ⟨objMap (i.app (0 : ℕ)) e, ?_⟩
    have e' := congrArg (fun χ => NUpleSimplicialSpace.objMap χ e)
      (i.naturality (SegalGamma.unitHom (1 : ℕ)))
    exact Eq.mp (congrArg (fun y => IsEquivalentObj (catCCells K') y _) e')
      (IsEquivalentObj.map (catCCellsMap i) he)
  product := h.product.map i (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  product_two := h.product_two.map i

/-- Labels of the cells of a symmetric monoidal complete space make it `Cat_ℂ`. -/
theorem IsLabelling.isDeligneKellyMonoidal (h : IsLabelling K obj one two)
    (hK : IsSymmetricMonoidalComplete K) : IsDeligneKellyMonoidal K obj one two := by
  have hX : IsCompleteNFoldSegal (catCCells K) := hK.2 _
  have hH (A B : CatCObj) : IsCompleteNFoldSegal ((catCCells K).homSpace (obj A) (obj B)) :=
    isCompleteNFoldSegal_homSpace hX _ _
  have two_iso {A B : CatCObj} {F G : A ⟶ B} :
      Nonempty (hoCat.mk (one F) ≅ hoCat.mk (one G)) ↔ Nonempty (F ≅ G) := by
    refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨⟨hoCat.homMk (two e.hom), hoCat.homMk (two e.inv), ?_, ?_⟩⟩⟩
    · obtain ⟨η, hη⟩ := (h.two_bijective F G).2 e.hom
      obtain ⟨θ, hθ⟩ := (h.two_bijective G F).2 e.inv
      dsimp only at hη hθ
      refine ⟨⟨η, θ, (h.two_bijective F F).1 ?_, (h.two_bijective G G).1 ?_⟩⟩
      · dsimp only
        rw [← h.two_comp, hη, hθ, e.hom_inv_id, h.two_id]
      · dsimp only
        rw [← h.two_comp, hη, hθ, e.inv_hom_id, h.two_id]
    · rw [h.two_comp, e.hom_inv_id, h.two_id]
    · rw [h.two_comp, e.inv_hom_id, h.two_id]
  have one_equiv_iff {A B : CatCObj} {F G : A ⟶ B} :
      IsEquivalentObj ((catCCells K).homSpace (obj A) (obj B)) (one F) (one G) ↔
        Nonempty (F ≅ G) :=
    ⟨fun e => two_iso.1 (hoCat.nonempty_iso_of_isEquivalentObj e),
      fun e => (two_iso.2 e).elim fun e => isEquivalentObj_of_hoCat_iso (hH A B) e⟩
  have one_comp {A B C : CatCObj} (F : A ⟶ B) (G : B ⟶ C) :
      hoCat.homMk (one F) ≫ hoCat.homMk (one G) = hoCat.homMk (one (F ≫ G)) := by
    obtain ⟨t, a, b, c, -⟩ := h.composition A B C
    rw [← hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso (hH A B) (a (F, G))),
      ← hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso (hH B C) (b (F, G))),
      ← hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso (hH A C) (c (F, G)))]
    exact hoCat.homMk_comp (t (F, G))
  have one_eq {A B : CatCObj} {F G : A ⟶ B} :
      hoCat.homMk (one F) = hoCat.homMk (one G) ↔ Nonempty (F ≅ G) :=
    ⟨fun e => one_equiv_iff.1 (FusionFieldTheory.isEquivalentObj_of_homMk_eq hX e),
      fun e => hoCat.homMk_eq_of_isEquivalentObj (one_equiv_iff.2 e)⟩
  have exists_one {A B : CatCObj} (x : hoCat.mk (obj A) ⟶ hoCat.mk (obj B)) :
      ∃ F : A ⟶ B, hoCat.homMk (one F) = x := by
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice x
    obtain ⟨F, hF⟩ := h.one_essSurj a
    exact ⟨F, hoCat.homMk_eq_of_isEquivalentObj hF⟩
  refine ⟨h.one_id, h.two_id, h.composition, h.two_comp, h.obj_essSurj, h.one_essSurj,
    h.two_bijective, fun {A B} => ⟨fun e => ?_, fun ⟨e⟩ => ?_⟩, one_equiv_iff, h.two_discrete,
    hK, ⟨hK.1, h.unit⟩, ⟨hK.1, h.product⟩,
    fun τ τ' => ⟨hK.1.comp_arrowsFunctor, h.product_two τ τ'⟩⟩
  · obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj e
    obtain ⟨F, hF⟩ := exists_one i.hom
    obtain ⟨G, hG⟩ := exists_one i.inv
    obtain ⟨η⟩ := one_eq.1 (((one_comp F G).symm.trans (hF ▸ hG ▸ i.hom_inv_id)).trans
      (h.one_id A).symm)
    obtain ⟨ε⟩ := one_eq.1 (((one_comp G F).symm.trans (hF ▸ hG ▸ i.inv_hom_id)).trans
      (h.one_id B).symm)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩
  · exact isEquivalentObj_of_hoCat_iso hX ⟨hoCat.homMk (one e.hom), hoCat.homMk (one e.inv),
      ((one_comp _ _).trans (one_eq.2 ⟨e.unit.symm⟩)).trans (h.one_id A),
      ((one_comp _ _).trans (one_eq.2 ⟨e.counit⟩)).trans (h.one_id B)⟩

/-- **A presentation of `Cat_ℂ`** from labels before completion: the images of the labels. -/
def IsLabelling.presentation (h : IsLabelling K obj one two) (i : K ⟶ K')
    (hK : IsNFoldSegal (catCCells K)) (hK' : IsSymmetricMonoidalComplete K')
    (hi : IsDwyerKanEquivalence (i.app (1 : ℕ))) : CatCPresentation K' where
  obj A := objMap (catCCellsMap i) (obj A)
  one F := objMap (homSpaceMap (catCCellsMap i) _ _) (one F)
  two η := objMap (homSpaceMap (homSpaceMap (catCCellsMap i) _ _) _ _) (two η)
  isCatC := (h.map i hK (hK'.2 _).1 hi).isDeligneKellyMonoidal hK'

end FurtherProofs.CatC
