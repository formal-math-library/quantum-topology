/-
Pullback of quasi-coherent sheaves is strictly functorial; marked contractibility for it.
-/
import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.LanglandsStatement.MarkedContractible
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# The strict theory of quasi-coherent sheaves on prestacks

Pullback of quasi-coherent sheaves along maps of prestacks is restriction of sections along the
maps of points, so it is functorial on the nose. Read in homotopy categories it is a functor to
categories, to which the marked contractibility lemma of spectral localisation applies.

## Main results

* `DerivedGeometry.Prestack.pullback_id`, `DerivedGeometry.Prestack.pullback_comp`.
* `DerivedGeometry.Prestack.qcohHo`: the homotopy categories of quasi-coherent sheaves.
* `DerivedGeometry.Prestack.full_and_faithful_qcohHo_of_marked`: marked contractibility.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The map of dg points of the identity. -/
theorem dgPointsMap_id (Y : Prestack k) : dgPointsMap (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (dgPoints Y).ι, dgPointsMap, Subcomplex.lift_ι, Category.id_comp]
  change (dgPoints Y).ι ≫ (𝟙 Y.points) ▷ _ = _
  rw [id_whiskerRight, Category.comp_id]

/-- The map of dg points of a composite. -/
theorem dgPointsMap_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dgPointsMap (f ≫ g) = dgPointsMap f ≫ dgPointsMap g := by
  rw [← cancel_mono (dgPoints Z).ι, Category.assoc, dgPointsMap, dgPointsMap, dgPointsMap,
    Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
    ← comp_whiskerRight]
  rfl

variable [Algebra ℚ k]

/-- Pullback, followed by the inclusion into families of modules, is restriction. -/
theorem pullback_ι {X Y : Prestack k} (f : X ⟶ Y) :
    pullback f ≫ (QCohTensor X).ι =
      (QCohTensor Y).ι ≫ (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) ▷ _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

/-- Pullback along the identity is the identity. -/
theorem pullback_id (Y : Prestack k) : pullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (QCohTensor Y).ι, pullback_ι, dgPointsMap_id, MonoidalClosed.pre_id,
    NatTrans.id_app, id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem pullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) = pullback g ≫ pullback f := by
  rw [← cancel_mono (QCohTensor X).ι, Category.assoc, pullback_ι, pullback_ι,
    reassoc_of% (pullback_ι g), dgPointsMap_comp, MonoidalClosed.pre_map, NatTrans.comp_app,
    comp_whiskerRight]

/-- Pullback carries the underlying infinity-category into the underlying one. -/
theorem range_pullback_le {X Y : Prestack k} (f : X ⟶ Y) :
    Subcomplex.range ((QCoh Y).ι ≫ pullback f) ≤ QCoh X := by
  rintro d _ ⟨⟨x, hx⟩, rfl⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback_proj f) d) x
  rw [NatTrans.comp_app_apply] at h
  change (qcohProj X).app d ((pullback f).app d x) ∈ (Subcomplex.ofSimplex (InfinityCat.NFin.pt 1)).obj d
  rw [h]
  exact hx

/-- The homotopy categories of quasi-coherent sheaves, with pullback, as a functor on prestacks. -/
noncomputable def qcohHo : (Prestack k)ᵒᵖ ⥤ Cat where
  obj Y := hoFunctor.obj (QCoh Y.unop : SSet.{u + 1})
  map f := hoFunctor.map (Subcomplex.lift _ (range_pullback_le f.unop))
  map_id Y := by
    rw [← CategoryTheory.Functor.map_id hoFunctor]
    refine congrArg _ ((cancel_mono (QCoh Y.unop).ι).1 ?_)
    rw [Subcomplex.lift_ι, unop_id, pullback_id, Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    rw [← CategoryTheory.Functor.map_comp hoFunctor]
    refine congrArg _ ((cancel_mono (QCoh Z.unop).ι).1 ?_)
    rw [Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, unop_comp,
      pullback_comp, Category.assoc]

/-- Marked contractibility for quasi-coherent sheaves: pullback from the marked points to the
finite subsets with marked points is fully faithful on homotopy categories; see
`CategoryTheory.full_and_faithful_map_of_marked` for the roles of the maps. -/
theorem full_and_faithful_qcohHo_of_marked {Y Γ M N P : Prestack k} (q : Γ ⟶ Y) (src tgt : M ⟶ Γ)
    (s₀ s₁ : Γ ⟶ M) (u : N ⟶ M) (v : M ⟶ N) (i : Γ ⟶ P) (r : P ⟶ Γ)
    (hv : v ≫ u = 𝟙 M) (hs₀ : s₀ ≫ src = 𝟙 Γ) (hs₁ : s₁ ≫ src = 𝟙 Γ) (ht₀ : s₀ ≫ tgt = 𝟙 Γ)
    (ht₁ : s₁ ≫ tgt = i ≫ r) (hq : src ≫ q = tgt ≫ q)
    (hN : (qcohHo.map (u ≫ src).op).toFunctor.Full)
    (hP : (qcohHo.map (r ≫ q).op).toFunctor.Full ∧
      (qcohHo.map (r ≫ q).op).toFunctor.Faithful) :
    (qcohHo.map q.op).toFunctor.Full ∧ (qcohHo.map q.op).toFunctor.Faithful :=
  full_and_faithful_map_of_marked qcohHo q src tgt s₀ s₁ u v i r hv hs₀ hs₁ ht₀ ht₁ hq hN hP

end DerivedGeometry.Prestack
