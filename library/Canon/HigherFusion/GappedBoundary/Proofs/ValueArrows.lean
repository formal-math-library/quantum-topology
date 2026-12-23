import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusCells
import Canon.HigherFusion.GappedBoundary.Proofs.FusCells
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# The images of a bimodule category

Two 1-morphisms of a complete fold Segal space are equivalent among all 1-morphisms exactly when
they are isomorphic arrows of the homotopy category: isomorphisms of their ends carry one to the
other. So a semisimple bimodule category between fusion categories has an image between any two
images of these, and its other images are the 1-morphisms isomorphic to that one.

## Main results

* `HigherFusion.isEquivalentObj_homSpaceArrow_iff`: equivalent 1-morphisms.
* `HigherFusion.FusEmbedding.IsArrowValue.isObjValue`: the ends of an image.
* `HigherFusion.FusEmbedding.exists_forall_isArrowValue_iff`: the images of a bimodule category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

open CobordismLow FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- **Two 1-morphisms are equivalent among all 1-morphisms** of a complete fold Segal space exactly
when they are isomorphic arrows of the homotopy category. -/
theorem isEquivalentObj_homSpaceArrow_iff {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x y x' y' : X.Obj} (f : (X.homSpace x y).Obj)
    (g : (X.homSpace x' y').Obj) :
    IsEquivalentObj (X.curry _⦋1⦌) (objMap (homSpaceArrow X x y) f)
        (objMap (homSpaceArrow X x' y') g) ↔
      Nonempty (Arrow.mk (hoCat.homMk f) ≅ Arrow.mk (hoCat.homMk g)) := by
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_firstArrows hX)]
  refine ⟨nonempty_arrowIso_of_π₀_mk_eq f g, fun ⟨i⟩ => ?_⟩
  have h : hoCat.homMk f ≫ i.hom.right = i.hom.left ≫ hoCat.homMk g := i.hom.w.symm
  have hf := arrowClass_comp_right hX (hoCat.homMk f) i.hom.right
  have hg := arrowClass_comp_left hX i.hom.left (hoCat.homMk g)
  exact (arrowClass_homMk hX f).symm.trans (hf.symm.trans
    ((congrArg (arrowClass hX) h).trans (hg.trans (arrowClass_homMk hX g))))

/-- Along a map that is injective on components all images of a label lie in one component. -/
theorem IsImageAlong.π₀_mk_eq {n : ℕ} {D T X : NUpleSimplicialSpace.{0} n} {p : D ⟶ T} {ι : D ⟶ X}
    (hT : IsCompleteNFoldSegal T) (hX : IsCompleteNFoldSegal X)
    (hp : Function.Injective (SSet.mapπ₀ (p.app (op (zeroIndex n))))) {l : T.Obj} {x x' : X.Obj}
    (h : IsImageAlong p ι l x) (h' : IsImageAlong p ι l x') : SSet.π₀.mk x = SSet.π₀.mk x' := by
  obtain ⟨a, ha, hx⟩ := h
  obtain ⟨a', ha', hx'⟩ := h'
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal hT] at ha ha'
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal hX] at hx hx'
  have e : SSet.π₀.mk a = SSet.π₀.mk a' := hp (ha.trans ha'.symm)
  exact hx.symm.trans ((congrArg (SSet.mapπ₀ (ι.app (op (zeroIndex n)))) e).trans hx')

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ} {x y : (C.obj (1 : ℕ)).Obj}

/-- The map from the model of `Fus` to the finite tensor categories is injective on components. -/
theorem injective_mapπ₀_toTC (K : (Fin 3 → SimplexCategory)ᵒᵖ) : Function.Injective
    (SSet.mapπ₀ (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app K)) := fun a b h => by
  have : SSet.KanComplex ((E.tc.obj (1 : ℕ)).obj K) := E.pres.complete.2.1 K.unop
  induction a with | _ a
  induction b with | _ b
  exact (E.toFus_weakEquivalence (1 : ℕ) K).bijective_mapπ₀.1
    (FusCells.injective_mapπ₀ (isComponentInclusion_fusGamma E.pres (1 : ℕ) K) h)

/-- The ends of an image of a bimodule category are images of its two categories. -/
theorem IsArrowValue.isObjValue {f : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (h : E.IsArrowValue M (objMap (homSpaceArrow _ x y) f)) :
    E.IsObjValue Φ x ∧ E.IsObjValue Ψ y := by
  obtain ⟨a, ha, hf⟩ := h
  obtain ⟨u, v, g, rfl⟩ := exists_homSpaceArrow_eq (E.model.obj (1 : ℕ)) a
  have hm {Y : NUpleSimplicialSpace.{0} 3} (F : E.model.obj (1 : ℕ) ⟶ Y) :
      objMap ((curryMap F).app (op ⦋1⦌)) (objMap (homSpaceArrow _ u v) g) =
        objMap (homSpaceArrow Y _ _) (objMap (homSpaceMap F u v) g) :=
    (congrArg (fun t => t.app (op ⦋0⦌) g) (homSpaceMap_app_comp_fst F u v (op (zeroIndex 2)))).symm
  rw [hm] at ha hf
  have hT := E.pres.complete
  have hC := E.isPart.1.2 (1 : ℕ)
  obtain ⟨i⟩ := (isEquivalentObj_homSpaceArrow_iff hT _ _).1 ha
  obtain ⟨j⟩ := (isEquivalentObj_homSpaceArrow_iff hC _ _).1 hf
  exact ⟨⟨u, isEquivalentObj_of_hoCat_iso hT (Arrow.leftFunc.mapIso i),
      isEquivalentObj_of_hoCat_iso hC (Arrow.leftFunc.mapIso j)⟩,
    ⟨v, isEquivalentObj_of_hoCat_iso hT (Arrow.rightFunc.mapIso i),
      isEquivalentObj_of_hoCat_iso hC (Arrow.rightFunc.mapIso j)⟩⟩

/-- **The images of a semisimple bimodule category** between fusion categories: it has an image
between any two images of these, and its images are the 1-morphisms that are isomorphic to this one
as arrows of the homotopy category. -/
theorem exists_forall_isArrowValue_iff (hΦ : IsFusionCat Φ) (hΨ : IsFusionCat Ψ)
    (hM : IsSemisimple M.carrier) (hx : E.IsObjValue Φ x) (hy : E.IsObjValue Ψ y) :
    ∃ g : ((C.obj (1 : ℕ)).homSpace x y).Obj, ∀ {x' y' : (C.obj (1 : ℕ)).Obj}
      (f : ((C.obj (1 : ℕ)).homSpace x' y').Obj),
        E.IsArrowValue M (objMap (homSpaceArrow _ x' y') f) ↔
          Nonempty (Arrow.mk (hoCat.homMk f) ≅ Arrow.mk (hoCat.homMk g)) := by
  have hT := E.pres.complete
  have hC := E.isPart.1.2 (1 : ℕ)
  obtain ⟨e, he⟩ := (E.exists_isArrowValue_iff hΦ hΨ M).2 hM
  obtain ⟨x₀, y₀, g₀, rfl⟩ := exists_homSpaceArrow_eq (C.obj (1 : ℕ)) e
  obtain ⟨hx₀, hy₀⟩ := IsArrowValue.isObjValue E he
  obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq
    (hx.π₀_mk_eq hT hC (E.injective_mapπ₀_toTC _) hx₀)
  obtain ⟨j⟩ := nonempty_hoCat_iso_of_π₀_mk_eq
    (hy₀.π₀_mk_eq hT hC (E.injective_mapπ₀_toTC _) hy)
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hC).1
    (i.hom ≫ hoCat.homMk g₀ ≫ j.hom)
  let k : Arrow.mk (hoCat.homMk g) ≅ Arrow.mk (hoCat.homMk g₀) :=
    Arrow.isoMk i j.symm (by simp [hg])
  have hA := isCompleteNFoldSegal_firstArrows hC
  refine ⟨g, fun f => ⟨fun h => ?_, fun ⟨l⟩ => ?_⟩⟩
  · obtain ⟨l⟩ := nonempty_arrowIso_of_π₀_mk_eq f g₀
      (h.π₀_mk_eq (isCompleteNFoldSegal_firstArrows hT) hA (E.injective_mapπ₀_toTC _) he)
    exact ⟨l ≪≫ k.symm⟩
  · obtain ⟨a, ha, hf⟩ := he
    exact ⟨a, ha, isEquivalentObj_trans_of_isCompleteNFoldSegal hA hf
      ((isEquivalentObj_homSpaceArrow_iff hC _ _).2 ⟨k.symm ≪≫ l.symm⟩)⟩

end FusEmbedding

end HigherFusion
