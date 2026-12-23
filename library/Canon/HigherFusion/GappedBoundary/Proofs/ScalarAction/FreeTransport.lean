/-
Endomorphisms of equivalent arrows, compared among arrows with free ends.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FreeEnds
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.MonoidalLifts
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.MultiplesTransport

/-!
# Endomorphisms of equivalent arrows

For two equivalent 1-morphisms of a symmetric monoidal complete 3-fold Segal space the
2-endomorphisms of the one are carried to those of the other along a path, products with an
endomorphism of the unit included, and without changing their images among the 2-morphisms with
free ends; on classes it is conjugation by an isomorphism of the two arrows.

* `HigherFusion.exists_freeTransport`: the comparison.
* `HigherFusion.exists_freeTransport_lifts`: it lifts monoidally.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

section Conjugation

variable {W Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) (g₀ g₁ : W ⟶ Y)
  (θ : hoCat.map g₀ ≅ hoCat.map g₁) {k k' : W.Obj}

include hY in
/-- Passing from the arrows between the images under a map to those between the images under
another with the same functor on homotopy categories is conjugation. -/
theorem homMk_inv_comp_obj
    [(hoCat.map
      (homSpaceMapOfEq g₀ (rfl : objMap g₀ k = _) (rfl : objMap g₀ k' = _))).IsEquivalence]
    (e : hoCat (Y.homSpace (objMap g₀ k) (objMap g₀ k'))) :
    hoCat.homMk (((hoCat.map (homSpaceMapOfEq g₀ (rfl : objMap g₀ k = _)
        (rfl : objMap g₀ k' = _))).inv ⋙ hoCat.map (homSpaceMapOfEq g₁ (rfl : objMap g₁ k = _)
          (rfl : objMap g₁ k' = _))).obj e).as =
      θ.inv.app (hoCat.mk k) ≫ hoCat.homMk e.as ≫ θ.hom.app (hoCat.mk k') := by
  let F := hoCat.map (homSpaceMapOfEq g₀ (rfl : objMap g₀ k = _) (rfl : objMap g₀ k' = _))
  let v : hoCat (W.homSpace k k') := F.inv.obj e
  have h : hoCat.homMk (F.obj v).as = hoCat.homMk e.as :=
    hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isCompleteNFoldSegal_homSpace hY _ _) (F.asEquivalence.counitIso.app e))
  refine Eq.trans ?_ (congrArg (fun t => θ.inv.app _ ≫ t ≫ θ.hom.app _) h)
  change hoCat.homMk (objMap (homSpaceMapOfEq g₁ _ _) v.as) = θ.inv.app _ ≫
    hoCat.homMk (objMap (homSpaceMapOfEq g₀ _ _) v.as) ≫ θ.hom.app _
  rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl]
  exact (hoCat.map_map_homMk g₁ v.as).symm.trans ((NatIso.naturality_1 θ _).symm.trans
    (congrArg (fun t => θ.inv.app _ ≫ t ≫ θ.hom.app _) (hoCat.map_map_homMk g₀ v.as)))

include hY θ in
/-- The same between named ends. -/
theorem exists_conj_of_iso {f g f' g' : Y.Obj} (h₀ : objMap g₀ k = f) (h₀' : objMap g₀ k' = g)
    (h₁ : objMap g₁ k = f') (h₁' : objMap g₁ k' = g')
    [(hoCat.map (homSpaceMapOfEq g₀ h₀ h₀')).IsEquivalence] :
    ∃ (u : hoCat.mk f' ⟶ hoCat.mk f) (u' : hoCat.mk g ⟶ hoCat.mk g'), IsIso u ∧ IsIso u' ∧
      ∀ e, hoCat.homMk (((hoCat.map (homSpaceMapOfEq g₀ h₀ h₀')).inv ⋙
          hoCat.map (homSpaceMapOfEq g₁ h₁ h₁')).obj e).as = u ≫ hoCat.homMk e.as ≫ u' := by
  subst h₀ h₀' h₁ h₁'
  exact ⟨θ.inv.app (hoCat.mk k), θ.hom.app (hoCat.mk k'), (θ.app (hoCat.mk k)).isIso_inv,
    (θ.app (hoCat.mk k')).isIso_hom, homMk_inv_comp_obj hY g₀ g₁ θ⟩

include hY θ in
/-- Between endomorphisms it is conjugation by one isomorphism. -/
theorem exists_conjIso_of_iso {f f' : Y.Obj} (h₀ : objMap g₀ k = f) (h₁ : objMap g₁ k = f')
    [(hoCat.map (homSpaceMapOfEq g₀ h₀ h₀)).IsEquivalence] :
    ∃ i : hoCat.mk f ≅ hoCat.mk f',
      ∀ e, hoCat.homMk (((hoCat.map (homSpaceMapOfEq g₀ h₀ h₀)).inv ⋙
          hoCat.map (homSpaceMapOfEq g₁ h₁ h₁)).obj e).as = i.inv ≫ hoCat.homMk e.as ≫ i.hom := by
  subst h₀ h₁
  exact ⟨θ.app (hoCat.mk k), homMk_inv_comp_obj hY g₀ g₁ θ⟩

end Conjugation

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- **Endomorphisms of equivalent arrows.** The comparison lifts monoidally and is conjugation
on classes. -/
theorem exists_freeTransport_lifts (hC : IsSymmetricMonoidalComplete C)
    (hY : IsCompleteNFoldSegal ((C.obj (1 : ℕ)).homSpace x y))
    (h : IsEquivalentObj ((C.obj (1 : ℕ)).homSpace x y) f f') :
    ∃ Θ : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f) ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'),
      Θ.IsEquivalence ∧ LiftsMonoidally hY hY Θ ∧
        Nonempty (Θ ⋙ hoCat.map (homSpaceArrow _ f' f') ≅ hoCat.map (homSpaceArrow _ f f)) ∧
        (∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
          {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ →
            IsUnitMultiple φ (Θ.map η) (Θ.map θ)) ∧
        ∃ i : hoCat.mk f ≅ hoCat.mk f',
          ∀ e, hoCat.homMk (Θ.obj e).as = i.inv ≫ hoCat.homMk e.as ≫ i.hom := by
  let Y := (C.obj (1 : ℕ)).homSpace x y
  have hX : IsCompleteNFoldSegal (C.obj (1 : ℕ)) := hC.2 (1 : ℕ)
  have hB := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX
  obtain ⟨γ, h₀, h₁⟩ := FusionFieldTheory.Core.exists_pathUple_obj hY h
  let px : (pathUple (C.obj (1 : ℕ))).Obj := objMap (pathUple.const (C.obj (1 : ℕ))) x
  let py : (pathUple (C.obj (1 : ℕ))).Obj := objMap (pathUple.const (C.obj (1 : ℕ))) y
  have hc : ∀ (i : Fin 2) (z : (C.obj (1 : ℕ)).Obj),
      objMap (pathUple.ev (C.obj (1 : ℕ)) i)
        (objMap (pathUple.const (C.obj (1 : ℕ))) z) = z := fun i z =>
    congrArg (fun F => objMap F z) (pathUple.const_ev (C.obj (1 : ℕ)) i)
  let Wp := (pathUple (C.obj (1 : ℕ))).homSpace px py
  have hW : IsCompleteNFoldSegal Wp := isCompleteNFoldSegal_homSpace hB px py
  let Ei : Fin 2 → (Wp ⟶ Y) := fun i =>
    homSpaceMapOfEq (pathUple.ev (C.obj (1 : ℕ)) i) (hc i x) (hc i y)
  let v : Fin 2 → (Δ[1] : SSet.{0}) _⦋0⦌ := fun i => SSet.stdSimplex.obj₀Equiv.symm i
  let pow : pathUple Y ⟶ Wp := FusionFieldTheory.powerHomSpace (Δ[1] : SSet.{0}) (C.obj (1 : ℕ)) x y
  have hpow : ∀ i, pow ≫ Ei i = pathUple.ev Y i := fun i => by
    have hev : ∀ {n : ℕ} (Z : NUpleSimplicialSpace.{0} n),
        CobordismLow.DimensionOne.evalPower Z (v i) = pathUple.ev Z i := fun Z =>
      NatTrans.ext (funext fun _ => rfl)
    refine Eq.trans ?_ ((FusionFieldTheory.powerHomSpace_evalPower (Δ[1] : SSet.{0})
      (C.obj (1 : ℕ)) (v i) x y
      (FusionFieldTheory.objMap_evalPower_constObj _ x)
      (FusionFieldTheory.objMap_evalPower_constObj _ y)).trans (hev Y))
    exact congrArg (pow ≫ ·) (homSpaceMapOfEq_congr (hev (C.obj (1 : ℕ))).symm _ _ _ _)
  let k : Wp.Obj := objMap pow γ
  have hk : ∀ (i : Fin 2) {u : Y.Obj}, objMap (pathUple.ev Y i) γ = u →
      objMap (Ei i) k = u := fun i u hu =>
    (congrArg (fun F => objMap F γ) (hpow i)).trans hu
  have hw : ∀ i M, IsWeakEquivalence ((Ei i).app M) := fun i =>
    FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX i (hc i x) (hc i y)
  let F₀ := hoCat.map (homSpaceMapOfEq (Ei 0) (hk 0 h₀) (hk 0 h₀))
  let F₁ := hoCat.map (homSpaceMapOfEq (Ei 1) (hk 1 h₁) (hk 1 h₁))
  have hF₀ : F₀.IsEquivalence := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hW hY
    (hw 0) _ _
  have : F₁.IsEquivalence := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hW hY
    (hw 1) _ _
  have lift₀ : LiftsMonoidally hW hY F₀ := liftsMonoidally_pushArrow hY (Ei 0) (hk 0 h₀)
  have lift : LiftsMonoidally hY hY (F₀.inv ⋙ F₁) :=
    lift₀.inv.comp (liftsMonoidally_pushArrow hY (Ei 1) (hk 1 h₁))
  -- the two ends agree among arrows with free ends
  let p : Fin 2 → (hoCat (Wp.curry _⦋1⦌) ⥤ hoCat (Y.curry _⦋1⦌)) := fun i =>
    hoCat.map ((curryMap (Ei i)).app (op ⦋1⦌))
  have hp : ∀ i, (p i).IsEquivalence := fun i =>
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
      (FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj hW ⦋1⦌).1
      (FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj hY ⦋1⦌).1 _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun K => hW.2.1 _)
        (fun K => hY.2.1 _) fun K => hw i _)
  let σ : Y ⟶ Wp := homSpaceMap (pathUple.const (C.obj (1 : ℕ))) x y
  have hσ : ∀ i, σ ≫ Ei i = 𝟙 Y := fun i =>
    ((congrArg (· ≫ Ei i) (homSpaceMapOfEq_rfl _ x y).symm).trans
      (homSpaceMapOfEq_comp (pathUple.const (C.obj (1 : ℕ))) (pathUple.ev (C.obj (1 : ℕ)) i)
        rfl rfl (hc i x) (hc i y)
        (hc i x) (hc i y)).symm).trans
      ((homSpaceMapOfEq_congr (pathUple.const_ev (C.obj (1 : ℕ)) i) _ _ _ _).trans
        (homSpaceMapOfEq_id x y rfl rfl))
  let S₁ := hoCat.map σ
  have hS₁ : ∀ i, S₁ ⋙ hoCat.map (Ei i) = 𝟭 _ := fun i =>
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map (hσ i)).trans (hoCat.map_id _))
  have : (hoCat.map (Ei 0)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hW.1 hY.1 _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun K => hW.2.1 _)
        (fun K => hY.2.1 _) (hw 0))
  have : S₁.IsEquivalence := by
    have : (S₁ ⋙ hoCat.map (Ei 0)).IsEquivalence := by rw [hS₁ 0]; infer_instance
    exact Functor.isEquivalence_of_comp_right S₁ (hoCat.map (Ei 0))
  let θ₁ : hoCat.map (Ei 0) ≅ hoCat.map (Ei 1) :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight S₁.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso ((hS₁ 0).trans (hS₁ 1).symm)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S₁.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _
  let S := hoCat.map ((curryMap σ).app (op ⦋1⦌))
  have hS : ∀ i, S ⋙ p i = 𝟭 _ := fun i => by
    refine (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map ?_).trans (hoCat.map_id _))
    exact NatTrans.ext (funext fun K => congr_app (hσ i) _)
  have : S.IsEquivalence := by
    have : (S ⋙ p 0).IsEquivalence := by rw [hS 0]; infer_instance
    exact Functor.isEquivalence_of_comp_right S (p 0)
  let θ : p 0 ≅ p 1 :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso ((hS 0).trans (hS 1).symm)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _
  have hV : ∀ (i : Fin 2) {u : Y.Obj} (hu : objMap (pathUple.ev Y i) γ = u),
      hoCat.map (homSpaceMapOfEq (Ei i) (hk i hu) (hk i hu)) ⋙
          hoCat.map (homSpaceArrow Y u u) = hoCat.map (homSpaceArrow Wp k k) ⋙ p i :=
    fun i u hu => by
      rw [← hoCat.map_comp, ← hoCat.map_comp, homSpaceMapOfEq_comp_homSpaceArrow]
  refine ⟨F₀.inv ⋙ F₁, inferInstance, lift, ⟨?_⟩, fun {a} φ {g g'} η θ H => ?_,
    exists_conjIso_of_iso hY (Ei 0) (Ei 1) θ₁ (hk 0 h₀) (hk 1 h₁)⟩
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso (hV 1 h₁) ≪≫
      Functor.isoWhiskerLeft _ θ.symm ≪≫ eqToIso (hV 0 h₀).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F₀.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  · have inst : (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) (hc 0 x)
        (hc 0 y)
        (f := k) (f' := k) (hk 0 h₀) (hk 0 h₀))).IsEquivalence := hF₀
    exact @IsUnitMultiple.pathEnds C hC px py k k x y x y f f f' f'
      (hc 0 x) (hc 0 y) (hk 0 h₀) (hk 0 h₀) (hc 1 x) (hc 1 y) (hk 1 h₁) (hk 1 h₁) inst
      _ _ _ _ _ _ H

/-- **Endomorphisms of equivalent arrows.** -/
theorem exists_freeTransport (hC : IsSymmetricMonoidalComplete C)
    (h : IsEquivalentObj ((C.obj (1 : ℕ)).homSpace x y) f f') :
    ∃ Θ : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f) ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'),
      Θ.IsEquivalence ∧
        Nonempty (Θ ⋙ hoCat.map (homSpaceArrow _ f' f') ≅ hoCat.map (homSpaceArrow _ f f)) ∧
        ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
          {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ →
            IsUnitMultiple φ (Θ.map η) (Θ.map θ) :=
  have hY := isCompleteNFoldSegal_homSpace (show IsCompleteNFoldSegal (C.obj (1 : ℕ)) from
    hC.2 (1 : ℕ)) x y
  have ⟨Θ, hΘ, _, hf, hm, _⟩ := exists_freeTransport_lifts hC hY h
  ⟨Θ, hΘ, hf, hm⟩

end HigherFusion

end
