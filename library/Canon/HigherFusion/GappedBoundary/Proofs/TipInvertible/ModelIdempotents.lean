/-
Idempotent 3-morphisms between images of fusion categories split.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.IdempotentSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Idempotents between images of fusion categories

The 2-morphisms between two 1-morphisms from the image of a fusion category to the image of
another form, by full faithfulness, a category of bimodule functors out of a semisimple bimodule
category. So its idempotents split.

* `HigherFusion.exists_equivalence_twoHom_moved`: 2-morphisms along paths of the two ends.
* `HigherFusion.isIdempotentComplete_twoHom_one`: idempotent bimodule transformations split.
* `HigherFusion.FusEmbedding.isIdempotentComplete_hoCat_image`: the images in the part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- Equivalent objects of a complete fold Segal space of dimension two have equivalent homotopy
categories of arrows. -/
theorem nonempty_equivalence_hoCat_homSpace {X : NUpleSimplicialSpace.{0} 2}
    (hX : IsCompleteNFoldSegal X) {a a' b b' : X.Obj} (ha : IsEquivalentObj X a a')
    (hb : IsEquivalentObj X b b') :
    Nonempty (hoCat (X.homSpace a b) ≌ hoCat (X.homSpace a' b')) := by
  obtain ⟨e, -⟩ := Core.exists_equivalence_hoCat_homSpace hX (ι := Bool)
    (a := fun i => cond i b a) (b := fun i => cond i b' a') (Bool.forall_bool.2 ⟨ha, hb⟩)
  exact ⟨e false true⟩

/-- Along paths of the two ends two arrows have images in the same components of all arrows with
an equivalent category of 2-morphisms between them. -/
theorem exists_equivalence_twoHom_moved {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {p u p' u' : X.Obj} (hp : IsEquivalentObj X p p')
    (hu : IsEquivalentObj X u u') (f g : (X.homSpace p u).Obj) :
    ∃ f' g' : (X.homSpace p' u').Obj,
      SSet.π₀.mk (objMap (homSpaceArrow X p' u') f') =
          SSet.π₀.mk (objMap (homSpaceArrow X p u) f) ∧
        SSet.π₀.mk (objMap (homSpaceArrow X p' u') g') =
          SSet.π₀.mk (objMap (homSpaceArrow X p u) g) ∧
        Nonempty (hoCat ((X.homSpace p u).homSpace f g) ≌
          hoCat ((X.homSpace p' u').homSpace f' g')) := by
  obtain ⟨γ, hγ₀, hγ₁⟩ := Core.exists_pathUple_obj hX hp
  obtain ⟨δ, hδ₀, hδ₁⟩ := Core.exists_pathUple_obj hX hu
  have hP := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) γ δ
  have h₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 hγ₀ hδ₀
  have hH := isCompleteNFoldSegal_homSpace hX p u
  have hb := Core.objMap_bijective_of_isWeakEquivalence hP hH _ (h₀ _)
  have move : ∀ (h : (X.homSpace p u).Obj) (k : ((pathUple X).homSpace γ δ).Obj),
      IsEquivalentObj (X.homSpace p u)
        (objMap (homSpaceMapOfEq (pathUple.ev X 0) hγ₀ hδ₀) k) h →
      SSet.π₀.mk (objMap (homSpaceArrow X p' u')
          (objMap (homSpaceMapOfEq (pathUple.ev X 1) hγ₁ hδ₁) k)) =
        SSet.π₀.mk (objMap (homSpaceArrow X p u) h) := fun h k e =>
    ((congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ hγ₁ hδ₁ (op (zeroIndex 2)) k)).trans
      ((π₀_mk_pathSpace_ev _ _).symm.trans (congrArg SSet.π₀.mk
        (homSpaceArrow_app_homSpaceMapOfEq _ hγ₀ hδ₀ (op (zeroIndex 2)) k)).symm)).trans
      (HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow X p u).app (op (zeroIndex 2)))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH _ _).1 e))
  obtain ⟨k, hk⟩ := hb.2 f
  obtain ⟨l, hl⟩ := hb.2 g
  obtain ⟨e₀⟩ := nonempty_equivalence_hoCat_homSpace hH (isEquivalentObj_symm hk)
    (isEquivalentObj_symm hl)
  have := Core.isEquivalence_map_homSpaceMapOfEq (n := 0) hP hH h₀ (x := k) (x' := l) rfl rfl
  have := Core.isEquivalence_map_homSpaceMapOfEq (n := 0) hP
    (isCompleteNFoldSegal_homSpace hX p' u')
    (Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 hγ₁ hδ₁) (x := k) (x' := l) rfl rfl
  exact ⟨_, _, move f k hk, move g l hl, ⟨e₀.trans
    ((hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) hγ₀ hδ₀)
      (x := k) (y := l) rfl rfl)).asEquivalence.symm.trans
        (hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 1) hγ₁ hδ₁)
          (x := k) (y := l) rfl rfl)).asEquivalence)⟩⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- A bimodule category between fusion categories whose 1-morphism lies in `Fus` is semisimple. -/
theorem isSemisimple_of_labelPoint_mem {C D : FinTensorCat.{0, 0, 1} ℂ} (hC : IsFusionCat C)
    (hD : IsFusionCat D) (M : FinBimodCat ℂ C D) (h : labelPoint P M ∈ fusArrows P) :
    IsSemisimple M.carrier := by
  obtain ⟨C', D', M', hC', hD', hM', e⟩ :=
    fusEdges_subset P ((π₀_mk_labelPoint P M) ▸ (mem_fusArrows_iff P _).1 h)
  have := hM'
  exact isSemisimple_of_labelEdge_eq P hC'.separable hD'.separable hC.isSplitSeparable.separable
    hD.isSplitSeparable.separable e.symm

/-- Idempotent transformations between bimodule functors out of a semisimple bimodule category
split, read in a presentation. -/
theorem isIdempotentComplete_twoHom_one {C D : FinTensorCat.{0, 0, 1} ℂ}
    (M N : FinBimodCat ℂ C D) [IsSemisimple M.carrier] :
    IsIdempotentComplete (hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N))) := by
  have := isEquivalence_threeFunctor P M N
  have : IsIdempotentComplete (M ⟶ N) :=
    ⟨fun F e he => Boundary.exists_splitting_of_idempotent F e he⟩
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence
    (threeFunctor P M N).asEquivalence).1 this

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An object of the model is a fusion category among finite tensor categories. -/
theorem exists_isFusionCat_toTC (x : (E.model.obj (1 : ℕ)).Obj) :
    ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (E.tc.obj (1 : ℕ)) (E.pres.obj Φ)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x) := by
  have h := ((((E.toFus.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x).2 (𝟙 _) (𝟙 _)).1 (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, types_id_apply] at h
  exact h

/-- **Idempotents between images split.** The 3-morphisms between 2-morphisms between two
1-morphisms from one image of a fusion category to another form an idempotent complete category. -/
theorem isIdempotentComplete_hoCat_image {x y : (E.model.obj (1 : ℕ)).Obj}
    (f g : ((E.part.obj (1 : ℕ)).homSpace (objMap (E.incl.app (1 : ℕ)) x)
      (objMap (E.incl.app (1 : ℕ)) y)).Obj) :
    IsIdempotentComplete (hoCat (((E.part.obj (1 : ℕ)).homSpace
      (objMap (E.incl.app (1 : ℕ)) x) (objMap (E.incl.app (1 : ℕ)) y)).homSpace f g)) := by
  let P := E.pres
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  have hpart := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ))
    (objMap (E.incl.app (1 : ℕ)) x) (objMap (E.incl.app (1 : ℕ)) y)
  obtain ⟨k, hk⟩ := (E.fullyFaithful x y).1 f
  obtain ⟨l, hl⟩ := (E.fullyFaithful x y).1 g
  obtain ⟨e₀⟩ := nonempty_equivalence_hoCat_homSpace hpart (isEquivalentObj_symm hk)
    (isEquivalentObj_symm hl)
  let I := hoCat.map (twoHomMap (E.incl.app (1 : ℕ)) rfl rfl (f := k) (f' := l)
    (h := objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) k)
    (h' := objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) l) rfl rfl)
  let J := hoCat.map (twoHomMap τ rfl rfl (f := k) (f' := l)
    (h := objMap (homSpaceMap τ x y) k) (h' := objMap (homSpaceMap τ x y) l) rfl rfl)
  have : I.IsEquivalence := isEquivalence_map_twoHomMap _ (E.model_complete.2 (1 : ℕ)).1
    (E.part_complete.2 (1 : ℕ)).1 (E.fullyFaithful x y) _ _ _ _
  have : J.IsEquivalence := E.isEquivalence_twoHomMap_tc _ _ _ _
  obtain ⟨Φ, hΦ, hx⟩ := E.exists_isFusionCat_toTC x
  obtain ⟨Ψ, hΨ, hy⟩ := E.exists_isFusionCat_toTC y
  obtain ⟨f', g', hf', -, ⟨e₁⟩⟩ := exists_equivalence_twoHom_moved P.complete
    (isEquivalentObj_symm hx) (isEquivalentObj_symm hy)
    (objMap (homSpaceMap τ x y) k) (objMap (homSpaceMap τ x y) l)
  obtain ⟨M, hM⟩ := P.one_essSurj f'
  obtain ⟨N, hN⟩ := P.one_essSurj g'
  have : IsSemisimple M.carrier := isSemisimple_of_labelPoint_mem P hΦ hΨ M
    (mem_fusArrows_of_π₀_mk_eq P (E.homSpaceArrow_toTC_mem k) (hf'.symm.trans
      (HigherCat.Bridge.π₀_mk_app_eq ((homSpaceArrow _ _ _).app (op (zeroIndex 2)))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal
          (isCompleteNFoldSegal_oneHom P _ _) _ _).1 hM).symm)))
  obtain ⟨e₂⟩ := nonempty_equivalence_hoCat_homSpace (isCompleteNFoldSegal_oneHom P _ _)
    (isEquivalentObj_symm hM) (isEquivalentObj_symm hN)
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence (e₀.trans (I.asEquivalence.symm.trans
    (J.asEquivalence.trans (e₁.trans e₂))))).2 (isIdempotentComplete_twoHom_one P M N)

end FusEmbedding

end HigherFusion

end
