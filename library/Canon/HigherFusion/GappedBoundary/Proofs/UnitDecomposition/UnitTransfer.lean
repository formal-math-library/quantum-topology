/-
1-morphisms of the fully dualizable part from a unit to itself split into copies of the identity.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.TransferForward
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitSplitting

/-!
# The splitting of a 1-morphism from a unit to itself

By fullness the arrows among the identity and a 1-morphism `w` of the fully dualizable part from a
unit to itself are, with their composites, bimodule functors among vector spaces and a semisimple
bimodule category over them. So `w` is a finite sum of copies of the identity.

* `HigherFusion.nonempty_transfer_along`: transfers carried along a span.
* `HigherFusion.FusEmbedding.exists_transfer_unit`: the transfer.
* `HigherFusion.FusEmbedding.nonempty_unitSplitting`: **the splitting.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable FusionFieldTheory.Boundary
open BraidedDualizability.Reading (markedObj)

noncomputable section

namespace HigherFusion

universe w₁ v₁ u₁

section Span

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {κ : Type} {q : κ → T}
  {W Y Z : NUpleSimplicialSpace.{0} 2} (hW : IsCompleteNFoldSegal W)
  (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z) (p₀ : W ⟶ Y) (p₁ : W ⟶ Z)
  {y : κ → Y.Obj} {z : κ → Z.Obj} (w : κ → W.Obj)
  [∀ i i', (hoCat.map (homSpaceMapOfEq p₀ (x := w i) (y := w i') rfl rfl)).IsEquivalence]
  [∀ i i', (hoCat.map (homSpaceMapOfEq p₁ (x := w i) (y := w i') rfl rfl)).IsEquivalence]

include hW

/-- A transfer to arrows at one end of a span that is an equivalence on arrows gives one to the
arrows at the other end. -/
theorem nonempty_transfer_along (e₀ : ∀ i, IsEquivalentObj Y (objMap p₀ (w i)) (y i))
    (e₁ : ∀ i, IsEquivalentObj Z (objMap p₁ (w i)) (z i))
    (h : Nonempty (HomTransfer q fun i => pt hY (y i))) :
    Nonempty (HomTransfer q fun i => pt hZ (z i)) := by
  obtain ⟨Φ₀⟩ := h
  obtain ⟨Φ, -⟩ := exists_transfer_arrows hW hY p₀
    (fun i => (hoCat.nonempty_iso_of_isEquivalentObj (e₀ i)).some) Φ₀
  have : ∀ i i', (Extension.homImage (cellsMarkMap hW hZ p₁).pseudofunctor
      (obj_cellsMarkMap hW hZ p₁ (rfl : objMap p₁ (w i) = _))
      (obj_cellsMarkMap hW hZ p₁ (rfl : objMap p₁ (w i') = _))).IsEquivalence := fun i i' =>
    isEquivalence_homImage_cells hW hZ p₁ rfl rfl
  exact ⟨(Φ.mapPseudofunctor _ fun i => obj_cellsMarkMap hW hZ p₁ rfl).conj fun i =>
    (nonempty_equivalence_pt hZ (hoCat.nonempty_iso_of_isEquivalentObj (e₁ i)).some).some⟩

end Span

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The arrows among the identity of the image of a unit of the model and the image of a
1-morphism are bimodule functors among vector spaces and a semisimple bimodule category. -/
theorem exists_transfer_modelUnit {v : (E.model.obj (1 : ℕ)).Obj}
    (hv : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
      (E.pres.obj (FinTensorCat.vect ℂ)))
    (k : ((E.model.obj (1 : ℕ)).homSpace v v).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      Nonempty (HomTransfer
        (fun i : Bool => cond i M (FinBimodCat.regular (FinTensorCat.vect ℂ)))
        (fun i : Bool => pt (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ))
            (objMap (E.incl.app (1 : ℕ)) v) (objMap (E.incl.app (1 : ℕ)) v))
          (cond i (objMap (homSpaceMap (E.incl.app (1 : ℕ)) v v) k)
            ((E.part.obj (1 : ℕ)).idHom (objMap (E.incl.app (1 : ℕ)) v))))) := by
  let P := E.pres
  have hX : IsCompleteNFoldSegal (E.part.obj (1 : ℕ)) := E.part_complete.2 (1 : ℕ)
  have hA : IsCompleteNFoldSegal (E.tc.obj (1 : ℕ)) := P.complete
  have hM₀ : IsCompleteNFoldSegal (E.model.obj (1 : ℕ)) := E.model_complete.2 (1 : ℕ)
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  let κ := E.incl.app (1 : ℕ)
  obtain ⟨γ, γ₀, γ₁⟩ := Core.exists_pathUple_obj hA hv
  let q₀ := homSpaceMapOfEq (pathUple.ev (E.tc.obj (1 : ℕ)) 0) γ₀ γ₀
  let q₁ := homSpaceMapOfEq (pathUple.ev (E.tc.obj (1 : ℕ)) 1) γ₁ γ₁
  let jT := homSpaceMapOfEq τ (rfl : objMap τ v = _) (rfl : objMap τ v = _)
  let jP := homSpaceMapOfEq κ (rfl : objMap κ v = _) (rfl : objMap κ v = _)
  have hq₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 0 γ₀ γ₀
  have hq₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 1 γ₁ γ₁
  have hV := isCompleteNFoldSegal_homSpace hA (P.obj (FinTensorCat.vect ℂ))
    (P.obj (FinTensorCat.vect ℂ))
  have hT := isCompleteNFoldSegal_homSpace hA (objMap τ v) (objMap τ v)
  have hγ := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hA) γ γ
  have hK := isCompleteNFoldSegal_homSpace hM₀ v v
  have hI := isCompleteNFoldSegal_homSpace hX (objMap κ v) (objMap κ v)
  obtain ⟨g, hg⟩ := (Core.objMap_bijective_of_isWeakEquivalence hγ hT q₀ (hq₀ _)).2 (objMap jT k)
  obtain ⟨M, hM⟩ := P.one_essSurj (objMap q₁ g)
  have hss : IsSemisimple M.carrier := by
    refine isSemisimple_of_mem_fusArrows P M
      (mem_fusArrows_of_π₀_mk_eq P (E.homSpaceArrow_toTC_mem k) ?_)
    have h₀ := HigherCat.Bridge.π₀_mk_app_eq
      ((TCPresentation.homSpaceArrow _ (objMap τ v) (objMap τ v)).app (op (zeroIndex 2)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 hg)
    have h₁ := HigherCat.Bridge.π₀_mk_app_eq
      ((TCPresentation.homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ))
        (P.obj (FinTensorCat.vect ℂ))).app (op (zeroIndex 2)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hV _ _).1 hM)
    refine h₀.symm.trans (Eq.trans ?_ h₁.symm)
    refine (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ γ₀ γ₀ (op (zeroIndex 2))
      g)).trans (Eq.trans ?_ (congrArg SSet.π₀.mk
        (homSpaceArrow_app_homSpaceMapOfEq _ γ₁ γ₁ (op (zeroIndex 2)) g)).symm)
    exact π₀_mk_pathSpace_ev _ _
  refine ⟨M, hss, ?_⟩
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq q₁ (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hγ hV hq₁ rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq q₀ (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hγ hT hq₀ rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq jT (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => E.isEquivalence_twoHomMap_tc (f := a) (f' := a') rfl rfl rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq jP (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => isEquivalence_map_twoHomMap κ hM₀.1 hX.1 (E.fullyFaithful v v)
      (l := a) (l' := a') rfl rfl rfl rfl
  let kf : Bool → ((E.model.obj (1 : ℕ)).homSpace v v).Obj :=
    fun i => cond i k ((E.model.obj (1 : ℕ)).idHom v)
  let gf : Bool → ((pathUple (E.tc.obj (1 : ℕ))).homSpace γ γ).Obj :=
    fun i => cond i g ((pathUple (E.tc.obj (1 : ℕ))).idHom γ)
  have t₁ := nonempty_transfer_along hγ hV hT q₁ q₀ gf (z := fun i => objMap jT (kf i))
    (y := fun i => P.one (cond i M (FinBimodCat.regular (FinTensorCat.vect ℂ))))
    (fun i => by
      cases i
      · rw [show objMap q₁ (gf false) = _ from objMap_homSpaceMapOfEq_idHom _ γ₁]
        exact isEquivalentObj_symm (P.one_regular _)
      · exact isEquivalentObj_symm hM)
    (fun i => by
      cases i
      · rw [show objMap q₀ (gf false) = _ from objMap_homSpaceMapOfEq_idHom _ γ₀,
          show objMap jT (kf false) = _ from objMap_homSpaceMapOfEq_idHom τ rfl]
        exact IsEquivalentObj.refl _ _
      · exact hg)
    ⟨twoTransfer P _⟩
  exact nonempty_transfer_along hK hT hI jT jP kf (fun i => IsEquivalentObj.refl _ _)
    (fun i => by
      cases i
      · rw [show objMap jP (kf false) = _ from objMap_homSpaceMapOfEq_idHom κ rfl]
        exact IsEquivalentObj.refl _ _
      · exact IsEquivalentObj.refl _ _)
    t₁

/-- The arrows among the identity of a unit and a 1-morphism `w` of the part from it to itself are
bimodule functors among vector spaces and a semisimple bimodule category over them. -/
theorem exists_transfer_unit {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      Nonempty (HomTransfer
        (fun i : Bool => cond i M (FinBimodCat.regular (FinTensorCat.vect ℂ)))
        (fun i : Bool => pt (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u)
          (cond i w ((E.part.obj (1 : ℕ)).idHom u)))) := by
  let X := E.part.obj (1 : ℕ)
  have hX : IsCompleteNFoldSegal X := E.part_complete.2 (1 : ℕ)
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  obtain ⟨-, eu, heu⟩ := hu
  obtain ⟨-, ev, hev⟩ := E.pres.obj_vect
  have hv : IsEquivalentObj X (objMap (E.incl.app (1 : ℕ)) v) u := by
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal hX ?_ heu
    exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
      isEquivalentObj_unit_image E.part_complete _ eu
  have hv' : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v)
      (E.pres.obj (FinTensorCat.vect ℂ)) :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
      (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
        (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image E.pres.monoidal _ ev) hev
  obtain ⟨δ, δ₀, δ₁⟩ := Core.exists_pathUple_obj hX hv
  let p₀ := homSpaceMapOfEq (pathUple.ev X 0) δ₀ δ₀
  let p₁ := homSpaceMapOfEq (pathUple.ev X 1) δ₁ δ₁
  have hp₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 δ₀ δ₀
  have hp₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 δ₁ δ₁
  have hδ := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hX) δ δ
  have hI := isCompleteNFoldSegal_homSpace hX (objMap (E.incl.app (1 : ℕ)) v)
    (objMap (E.incl.app (1 : ℕ)) v)
  have hU := isCompleteNFoldSegal_homSpace hX u u
  obtain ⟨d, hd⟩ := (Core.objMap_bijective_of_isWeakEquivalence hδ hU p₁ (hp₁ _)).2 w
  obtain ⟨k, hk⟩ := (E.fullyFaithful v v).1 (objMap p₀ d)
  obtain ⟨M, hM, t⟩ := E.exists_transfer_modelUnit hv' k
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq p₀ (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hδ hI hp₀ rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq p₁ (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hδ hU hp₁ rfl rfl
  let df : Bool → ((pathUple X).homSpace δ δ).Obj :=
    fun i => cond i d ((pathUple X).idHom δ)
  exact ⟨M, hM, nonempty_transfer_along hδ hI hU p₀ p₁ df
    (fun i => by
      cases i
      · rw [show objMap p₀ (df false) = _ from objMap_homSpaceMapOfEq_idHom _ δ₀]
        exact IsEquivalentObj.refl _ _
      · exact isEquivalentObj_symm hk)
    (fun i => by
      cases i
      · rw [show objMap p₁ (df false) = _ from objMap_homSpaceMapOfEq_idHom _ δ₁]
        exact IsEquivalentObj.refl _ _
      · exact hd)
    t⟩

/-- **The splitting.** A 1-morphism of the part from a unit to itself is a finite sum of copies of
the identity, the inclusions being the simple 2-morphisms out of the identity. -/
theorem nonempty_unitSplitting {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj) :
    Nonempty (UnitSplitting
      (markedObj (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u)
        ((E.part.obj (1 : ℕ)).idHom u))
      (markedObj (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u) w)) := by
  obtain ⟨M, hM, ⟨Φ⟩⟩ := E.exists_transfer_unit hu w
  let hU := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u u
  have e : (fun i : Bool => pt hU (cond i w ((E.part.obj (1 : ℕ)).idHom u))) =
      fun i : Bool => cond i (pt hU w) (pt hU ((E.part.obj (1 : ℕ)).idHom u)) :=
    funext fun i => by cases i <;> rfl
  exact UnitSplitting.nonempty_of_transfer hM (e ▸ Φ)

end FusEmbedding

end HigherFusion
