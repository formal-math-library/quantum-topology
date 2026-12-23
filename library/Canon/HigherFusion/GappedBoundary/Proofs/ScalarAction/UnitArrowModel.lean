/-
The linear category underlying a 1-morphism of the fully dualizable part from a unit to itself.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.FusArrow
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.MultiplesTransport

/-!
# 1-morphisms from a unit to itself

By fullness a 1-morphism `w` of the fully dualizable part from a unit to itself is, up to
equivalence, a semisimple bimodule category `M` over vector spaces, and the 2-morphisms from the
identity to `w` are then, linearly, the objects of `M`.

* `HigherFusion.FusEmbedding.exists_linearComparison_unitArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- A bimodule category over vector spaces in the component of a 1-morphism of `Fus` is
semisimple. -/
theorem isSemisimple_of_mem_fusArrows
    (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))
    (h : labelPoint P M ∈ fusArrows P) : IsSemisimple M.carrier := by
  obtain ⟨C, D, M', hC, hD, hM', e⟩ :=
    fusEdges_subset P ((π₀_mk_labelPoint P M) ▸ (mem_fusArrows_iff P _).1 h)
  have := hM'
  exact isSemisimple_of_labelEdge_eq P hC.separable hD.separable isSplitSeparable_vect.separable
    isSplitSeparable_vect.separable e.symm

/-- The images over `⟨1⟩` of the objects over `⟨0⟩` are equivalent units. -/
theorem isEquivalentObj_unit_image {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (e e' : (C.obj (0 : ℕ)).Obj) :
    IsEquivalentObj (C.obj (1 : ℕ)) (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e)
      (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e') :=
  have := subsingleton_π₀_gammaZero hC (op (zeroIndex 3))
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) _ _).2
    (congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
      (Subsingleton.elim (SSet.π₀.mk e) (SSet.π₀.mk e')))

/-- In a presentation the 2-morphisms from the identity of an object equivalent to that of vector
spaces to a 1-morphism are the objects of a bimodule category in the component of the 1-morphism,
products with scalars going to multiples. -/
theorem exists_multiples_equivalence_unit {v : (A.obj (1 : ℕ)).Obj}
    (hv : IsEquivalentObj (A.obj (1 : ℕ)) v (P.obj (FinTensorCat.vect ℂ)))
    (k : ((A.obj (1 : ℕ)).homSpace v v).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ v v) k) = SSet.π₀.mk (labelPoint P M) ∧
      ∃ L : hoCat (((A.obj (1 : ℕ)).homSpace v v).homSpace ((A.obj (1 : ℕ)).idHom v) k) ⥤ M.carrier,
        L.IsEquivalence ∧ IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
          IsUnitMultiple φ (vectScalar P 1) (vectScalar P z)) η θ) L := by
  obtain ⟨w₃, T₃, hw₃, hT₃, hm₃⟩ :=
    exists_multiples_equivalence_of_isEquivalentObj P.monoidal hv k
  obtain ⟨M, hM⟩ := P.one_essSurj w₃
  obtain ⟨T₄, hT₄, hm₄⟩ := exists_multiples_equivalence_target P.monoidal
    (f := (A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect ℂ))) (isEquivalentObj_symm hM)
  obtain ⟨T₅, hT₅, hm₅⟩ := exists_multiples_equivalence_source P.monoidal
    (f'' := P.one M) (P.one_regular (FinTensorCat.vect ℂ))
  obtain ⟨G₀, hG₀, hm₀⟩ := exists_equivalence_multiples P M
  refine ⟨M, hw₃.symm.trans (HigherCat.Bridge.π₀_mk_app_eq
      ((TCPresentation.homSpaceArrow _ _ _).app (op (zeroIndex 2)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_oneHom P _ _) _ _).1 hM).symm), T₃ ⋙ T₄ ⋙ T₅ ⋙ G₀, inferInstance, ?_⟩
  rintro z g h η θ ⟨a, φ, hφ, hm⟩
  have h₅ := hm₅ φ _ _ (hm₄ φ _ _ (hm₃ φ _ _ hm))
  simp only [Functor.comp_map]
  exact @hm₀ _ φ z hφ _ _ _ _ h₅

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The 3-morphisms of finite tensor categories between named images from the model are those of
the model. -/
theorem isEquivalence_twoHomMap_tc {x y : (E.model.obj (1 : ℕ)).Obj}
    {f f' : ((E.model.obj (1 : ℕ)).homSpace x y).Obj} {x' y' : (E.tc.obj (1 : ℕ)).Obj}
    {l l' : ((E.tc.obj (1 : ℕ)).homSpace x' y').Obj}
    (hx : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x = x')
    (hy : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y = y')
    (hl : objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hx hy) f = l)
    (hl' : objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hx hy) f' = l') :
    (hoCat.map
      (twoHomMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hx hy hl hl')).IsEquivalence := by
  subst hx hy hl hl'
  exact E.isEquivalence_twoHomImage_tc

/-- The image among finite tensor categories of a 1-morphism of the model is one of `Fus`. -/
theorem homSpaceArrow_toTC_mem {x y : (E.model.obj (1 : ℕ)).Obj}
    (k : ((E.model.obj (1 : ℕ)).homSpace x y).Obj) :
    objMap (TCPresentation.homSpaceArrow _ _ _)
        (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k) ∈
      fusArrows E.pres := by
  rw [show objMap (TCPresentation.homSpaceArrow _ _ _)
      (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k) = _ from
    (congrArg (objMap (TCPresentation.homSpaceArrow _ _ _))
      (congrArg (fun t => objMap t k) (homSpaceMapOfEq_rfl _ x y).symm)).trans
      (homSpaceArrow_app_homSpaceMapOfEq _ rfl rfl (op (zeroIndex 2)) k)]
  have h := ((((E.toFus.app (1 : ℕ)).app (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).app (op ⦋0⦌)
    (objMap (TCPresentation.homSpaceArrow _ x y) k)).2 (𝟙 _) (𝟙 _)).2 (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, types_id_apply] at h
  exact h

/-- The 2-morphisms from the identity to an image of the model from a unit to itself are linearly
a semisimple bimodule category over vector spaces. -/
theorem exists_linearComparison_modelUnit (e : (E.model.obj (0 : ℕ)).Obj)
    (k : ((E.model.obj (1 : ℕ)).homSpace (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)
      (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace
          (objMap (E.incl.app (1 : ℕ)) (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e))
          (objMap (E.incl.app (1 : ℕ)) (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e))
            ).homSpace
            ((E.part.obj (1 : ℕ)).idHom _) (objMap (homSpaceMap (E.incl.app (1 : ℕ)) _ _) k)) ⥤
          M.carrier, G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  let P := E.pres
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨-, e', he'⟩ := P.obj_vect
  have hv : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap τ v) (P.obj (FinTensorCat.vect ℂ)) :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
      (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
        (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image P.monoidal _ e') he'
  obtain ⟨M, hM, L, hLe, hL⟩ := exists_multiples_equivalence_unit P hv
    (objMap (homSpaceMap τ v v) k)
  refine ⟨M, isSemisimple_of_mem_fusArrows P M
    (mem_fusArrows_of_π₀_mk_eq P (E.homSpaceArrow_toTC_mem k) hM), ?_⟩
  let I := hoCat.map (twoHomMap (E.incl.app (1 : ℕ)) rfl rfl
    (f := (E.model.obj (1 : ℕ)).idHom v) (f' := k)
    (h := (E.part.obj (1 : ℕ)).idHom (objMap (E.incl.app (1 : ℕ)) v))
    (h' := objMap (homSpaceMap (E.incl.app (1 : ℕ)) v v) k)
    (objMap_homSpaceMapOfEq_idHom _ rfl) rfl)
  let J := hoCat.map (twoHomMap τ rfl rfl (f := (E.model.obj (1 : ℕ)).idHom v) (f' := k)
    (h := (E.tc.obj (1 : ℕ)).idHom (objMap τ v)) (h' := objMap (homSpaceMap τ v v) k)
    (objMap_homSpaceMapOfEq_idHom _ rfl) rfl)
  have : I.IsEquivalence := isEquivalence_map_twoHomMap _ (E.model_complete.2 (1 : ℕ)).1
    (E.part_complete.2 (1 : ℕ)).1 (E.fullyFaithful v v) _ _ _ _
  have : J.IsEquivalence := E.isEquivalence_twoHomMap_tc _ _ _ _
  refine ⟨I.inv ⋙ J ⋙ L, inferInstance, E.preservesScalarMultiples_of_model (x := v) (y := v)
    (f := (E.model.obj (1 : ℕ)).idHom v) (f' := k) _ _ (objMap_homSpaceMapOfEq_idHom _ rfl) rfl
    _ _ (objMap_homSpaceMapOfEq_idHom _ rfl) rfl _ L hL ?_⟩
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight I.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- **1-morphisms from a unit to itself are bimodule categories.** The 2-morphisms from the identity
of a unit to a 1-morphism `w` of the fully dualizable part form, linearly, a category equivalent to
a semisimple bimodule category over vector spaces. -/
theorem exists_linearComparison_unitArrow {u : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u) (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤
          M.carrier, G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  have hv : IsEquivalentObj (E.part.obj (1 : ℕ)) u (objMap (E.incl.app (1 : ℕ)) v) := by
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ))
      (isEquivalentObj_symm he') ?_
    exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
      isEquivalentObj_unit_image E.part_complete e' _
  obtain ⟨w', T, -, hT, hm⟩ :=
    exists_multiples_equivalence_of_isEquivalentObj E.part_complete hv w
  obtain ⟨k, hk⟩ := (E.fullyFaithful v v).1 w'
  obtain ⟨T₂, hT₂, hm₂⟩ := exists_multiples_equivalence_target E.part_complete
    (f := (E.part.obj (1 : ℕ)).idHom (objMap (E.incl.app (1 : ℕ)) v)) (isEquivalentObj_symm hk)
  obtain ⟨M, hM, G, hG, hl⟩ := E.exists_linearComparison_modelUnit e k
  refine ⟨M, hM, T ⋙ T₂ ⋙ G, inferInstance, ?_⟩
  rintro z g h η θ ⟨a, φ, hφ, H⟩
  have h₁ := hm φ _ _ H
  have h₂ := hm₂ φ _ _ h₁
  simp only [Functor.comp_map]
  exact hl z _ _ ⟨a, φ, hφ, h₂⟩

end FusEmbedding

end HigherFusion

end
