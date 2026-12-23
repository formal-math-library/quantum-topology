import Canon.HigherFusion.GappedBoundary.CircleTheory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Label
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowConjugate

/-!
# The value at the bounding circle is unique

Two linear categories with an object that are the value of one theory at the bounding circle are
equivalent, by an equivalence that keeps the object.

* `FurtherNotions.exists_equivalence_of_isPointedCircleValue`
-/

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
open FurtherProofs.TVRT

noncomputable section

namespace FurtherNotions

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- In a presented `Cat_ℂ` two functors have one class exactly when they are isomorphic. -/
theorem homMk_one_eq_iff {A A' : CatCObj} {F G : A ⟶ A'} :
    hoCat.homMk (P.one F) = hoCat.homMk (P.one G) ↔ Nonempty (F ≅ G) :=
  (FusionFieldTheory.homMk_eq_iff (P.monoidal.2 (1 : ℕ))).trans P.isCatC.one_equiv_iff

/-- In a presented `Cat_ℂ` an isomorphism between two categories is the class of a functor that is
an equivalence. -/
theorem exists_isEquivalence_homMk_one {A A' : CatCObj}
    (u : hoCat.mk (P.obj A) ≅ hoCat.mk (P.obj A')) :
    ∃ U : A ⟶ A', hoCat.homMk (P.one U) = u.hom ∧ U.functor.IsEquivalence := by
  have surj : ∀ {A A' : CatCObj} (u : hoCat.mk (P.obj A) ⟶ hoCat.mk (P.obj A')),
      ∃ U, hoCat.homMk (P.one U) = u := fun u => by
    obtain ⟨g, rfl⟩ := FusionFieldTheory.exists_homMk_eq (P.monoidal.2 (1 : ℕ)) u
    obtain ⟨U, hU⟩ := P.isCatC.one_essSurj g
    exact ⟨U, hoCat.homMk_eq_of_isEquivalentObj hU⟩
  have iso : ∀ {A A' : CatCObj} {F G : A ⟶ A'}, (F ≅ G) → (F.functor ≅ G.functor) := fun i =>
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  obtain ⟨U, hU⟩ := surj u.hom
  obtain ⟨V, hV⟩ := surj u.inv
  obtain ⟨i⟩ := (homMk_one_eq_iff P (F := 𝟙 A) (G := U ≫ V)).1 (by
    rw [P.isCatC.one_id, homMk_one_comp, hU, hV, u.hom_inv_id])
  obtain ⟨j⟩ := (homMk_one_eq_iff P (F := V ≫ U) (G := 𝟙 A')).1 (by
    rw [P.isCatC.one_id, homMk_one_comp, hU, hV, u.inv_hom_id])
  exact ⟨U, hU, (CategoryTheory.Equivalence.mk U.functor V.functor (iso i)
    (iso j)).isEquivalence_functor⟩

/-- **The value at the bounding circle is unique**, as a category with the object of the disc. -/
theorem exists_equivalence_of_isPointedCircleValue {Z : (symmMonoidalFun framedBordLoop.{1} K).Obj}
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] {b : B} {B' : Type 1}
    [Category.{0} B'] [Preadditive B'] [Linear ℂ B'] {b' : B'}
    (h : P.IsPointedCircleValue Z B b) (h' : P.IsPointedCircleValue Z B' b') :
    ∃ H : B ⥤ B', H.IsEquivalence ∧ Nonempty (H.obj b ≅ b') := by
  obtain ⟨A, pt, e, _, -, ⟨i⟩, hd⟩ := h
  obtain ⟨A', pt', e', _, -, ⟨i'⟩, hd'⟩ := h'
  have hK := P.monoidal.2 (1 : ℕ)
  have hc := isCompleteNFoldSegal_arrows hK ⦋1⦌
  obtain ⟨u, v, huv⟩ := ArrowConjugate.exists_iso_of_π₀_eq hK (P.one pt) (P.one pt')
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hd).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hd').symm)
  obtain ⟨U, hU, _⟩ := exists_isEquivalence_homMk_one P u
  obtain ⟨V, hV, _⟩ := exists_isEquivalence_homMk_one P v
  obtain ⟨c⟩ := (homMk_one_eq_iff P (F := pt') (G := U ≫ pt ≫ V)).1 (by
    rw [homMk_one_comp, homMk_one_comp, hU, hV, huv])
  let W : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ := U.functor
  have : W.IsEquivalence := ‹U.functor.IsEquivalence›
  have : Simple (W.obj (FGModuleCat.of ℂ ℂ)) :=
    (BraidRep.simple_map_iff W _).2 TensorCat.fgModuleCat_simple_field
  obtain ⟨l⟩ := TensorCat.fgModuleCat_simple_iso (W.obj (FGModuleCat.of ℂ ℂ))
  exact ⟨e.inv ⋙ V.functor ⋙ e', inferInstance, ⟨(V.functor ⋙ e').mapIso
    (e.inv.mapIso i.symm ≪≫ (e.asEquivalence.unitIso.app _).symm ≪≫ pt.functor.mapIso l.symm) ≪≫
      e'.mapIso ((evalLine A').mapIso c.symm) ≪≫ i'⟩⟩

end FurtherNotions

end
