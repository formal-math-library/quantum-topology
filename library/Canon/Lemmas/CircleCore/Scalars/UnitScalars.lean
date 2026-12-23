/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.ModelLoops
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.MonoidalLifts
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Transfer

/-!
# Numbers at the unit

Every complex number is an endomorphism of the unit of the fully dualizable part, so 3-morphisms of
a symmetric monoidal 3-category with a functor from the part have multiples by every number.

## Main results

* `AdditionalLemmas.CircleCore.exists_isUnitScalar`
* `AdditionalLemmas.CircleCore.exists_isUnitMultiple_map`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion
open FurtherTheory.FusionLoops.HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {C R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Maps of closed 2-morphisms compose. -/
theorem closedTwoMap_comp {U U' U'' X X' X'' : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X}
    {u' : U' ⟶ X'} {u'' : U'' ⟶ X''} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u')
    (a' : U' ⟶ U'') (b' : X' ⟶ X'') (h' : u' ≫ b' = a' ≫ u'')
    (h'' : u ≫ b ≫ b' = (a ≫ a') ≫ u'') :
    closedTwoMap a b h ≫ closedTwoMap a' b' h' = closedTwoMap (a ≫ a') (b ≫ b') h'' := by
  unfold closedTwoMap
  refine (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ ?_ ?_) <;>
    exact (relHomMap_comp _ _ _ _ _ _).symm.trans (relHomMap_congr _ rfl rfl)

/-- A strict functor carries closed 2-morphisms that come from the unit to such ones. -/
theorem exists_closedTwoUnit_eq {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (β : D ⟶ D')
    (o : hoCat (closedTwoZero (D.obj (0 : ℕ)))) :
    ∃ c, (hoCat.map (closedTwoMap (β.app (0 : ℕ)) (β.app (1 : ℕ))
        (β.naturality (SegalGamma.unitHom (1 : ℕ))))).obj
      ((hoCat.map (closedTwoUnit (D.map (SegalGamma.unitHom (1 : ℕ))))).obj o) =
      (hoCat.map (closedTwoUnit (D'.map (SegalGamma.unitHom (1 : ℕ))))).obj c :=
  ⟨_, Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
    (closedTwoUnit_comp_closedTwoMap _ _ (β.naturality _))).trans (hoCat.map_comp _ _))) o⟩

/-- **Every number is an endomorphism of the unit** of the fully dualizable part. -/
theorem exists_isUnitScalar (z : ℂ) :
    ∃ (c : hoCat (closedTwoZero (E.part.obj (0 : ℕ))))
      (φ : (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c ⟶
        (hoCat.map (closedTwoUnit (E.part.map (SegalGamma.unitHom (1 : ℕ))))).obj c),
      E.IsUnitScalar z φ := by
  obtain ⟨c₀, φ, H⟩ := exists_isUnitMultiple_vectScalar E.pres z
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let α := E.toFus ≫ fusGamma.ι E.pres
  have hα := α.naturality (SegalGamma.unitHom (1 : ℕ))
  let g := (E.model.obj (0 : ℕ)).idHom e
  let τ := hoCat.map (toClosedTwo (E.model.map (SegalGamma.unitHom (1 : ℕ))) g g)
  let σ := hoCat.map (twoHomMap (α.app (1 : ℕ)) (congrArg (fun t => objMap t e) hα)
    (congrArg (fun t => objMap t e) hα) (objMap_homSpaceMap_square hα g)
    (objMap_homSpaceMap_square hα g))
  have : σ.IsEquivalence := FusEmbedding.isEquivalence_twoHomMap_tc E _ _ _ _
  let τ' := hoCat.map (toClosedTwo (E.tc.map (SegalGamma.unitHom (1 : ℕ)))
    (objMap (homSpaceMap (α.app (0 : ℕ)) e e) g) (objMap (homSpaceMap (α.app (0 : ℕ)) e e) g))
  have : τ'.Full := (full_and_faithful_toClosedTwo (E.tc.map (SegalGamma.unitHom (1 : ℕ)))
    (E.pres.monoidal.2 (0 : ℕ)).1 E.pres.monoidal.1.isWeakEquivalence_toUnit_obj_zero
    (E.pres.monoidal.2 (1 : ℕ)).1 _ _).1
  have hF : τ ⋙ hoCat.map (closedTwoMap (α.app (0 : ℕ)) (α.app (1 : ℕ)) hα) = σ ⋙ τ' :=
    ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map
      (twoHomMap_comp_toClosedTwo (α.app (0 : ℕ)) (α.app (1 : ℕ)) hα g g).symm)).trans
        (hoCat.map_comp _ _)
  let i₀ := hoCat.mk (((E.model.obj (0 : ℕ)).homSpace e e).idHom g)
  let o := (hoCat.map (twoHomImage (E.model.map (SegalGamma.unitHom (1 : ℕ))) g g)).obj i₀
  obtain ⟨o₀, ho⟩ : ∃ o₀, τ.obj o =
      (hoCat.map (closedTwoUnit (E.model.map (SegalGamma.unitHom (1 : ℕ))))).obj o₀ :=
    ⟨_, Functor.congr_obj ((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (twoHomImage_comp_toClosedTwo _ g g)).trans (hoCat.map_comp _ _))) i₀⟩
  obtain ⟨c', hc'⟩ := exists_closedTwoUnit_eq α o₀
  obtain ⟨j⟩ := nonempty_iso_closedTwoZero (E.pres.monoidal.2 (0 : ℕ)).1
    E.pres.monoidal.1.isWeakEquivalence_toUnit_obj_zero c₀ c'
  let i := (hoCat.map (closedTwoUnit (E.tc.map (SegalGamma.unitHom (1 : ℕ))))).mapIso j ≪≫
    eqToIso ((hc'.symm.trans (congrArg _ ho.symm)).trans (Functor.congr_obj hF o))
  obtain ⟨t', ht'⟩ := τ'.map_surjective (i.inv ≫ φ ≫ i.hom)
  obtain ⟨t, ht⟩ := σ.map_surjective t'
  obtain ⟨c, hc⟩ := exists_closedTwoUnit_eq E.incl o₀
  refine ⟨c, _, τ.obj o, τ.map t, ?_, eqToIso (hc.symm.trans (congrArg _ ho.symm)), rfl⟩
  refine (congrArg (fun v => IsUnitMultiple v (vectScalar E.pres 1) (vectScalar E.pres z))
    (Functor.congr_hom hF t)).mpr ?_
  rw [show (σ ⋙ τ').map t = _ from (congrArg τ'.map ht).trans ht']
  simpa using IsUnitMultiple.conj H (eqToIso (Functor.congr_obj hF o) ≪≫ i.symm)

/-- **Every 3-morphism has a multiple by every number**, in a symmetric monoidal 3-category with a
functor from the fully dualizable part. -/
theorem exists_isUnitMultiple_map (j : E.part ⟶ R) (hR : IsSymmetricMonoidalComplete R) (z : ℂ)
    {x y : (R.obj (1 : ℕ)).Obj} {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f')} (η : g ⟶ h) :
    ∃ (θ : g ⟶ h) (a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))) (φ : a ⟶ a),
      E.IsUnitScalar z φ ∧ IsUnitMultiple ((hoCat.map (closedTwoMap (j.app (0 : ℕ))
        (j.app (1 : ℕ)) (j.naturality _))).map φ) η θ := by
  obtain ⟨c, φ, hφ⟩ := exists_isUnitScalar E z
  obtain ⟨c', hc'⟩ := exists_closedTwoUnit_eq j c
  obtain ⟨i⟩ := nonempty_iso_closedTwoZero (hR.2 (0 : ℕ)).1 hR.1.isWeakEquivalence_toUnit_obj_zero
    ((hoCat.map (zeroFactor (R.map toZeroHom) f f')).obj g) c'
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple hR ((hoCat.map (closedTwoMap (j.app (0 : ℕ))
    (j.app (1 : ℕ)) (j.naturality _))).map φ) η
      ((hoCat.map (closedTwoUnit _)).mapIso i ≪≫ eqToIso hc'.symm)
  exact ⟨θ, _, φ, hφ, hθ⟩

end AdditionalLemmas.CircleCore

end
