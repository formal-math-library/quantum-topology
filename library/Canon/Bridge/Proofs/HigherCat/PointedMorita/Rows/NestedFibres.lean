/-
Homotopy pullback squares of cores of maps into the fibres of composition with projections.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Maps into simplicial sets of maps over the base

Maps out of `J` into the maps out of `O` are the maps out of `O ⊗ J`. So a homotopy pullback
square of cores of maps out of `O ⊗ J` over the base gives one of the cores of maps out of `J`
into the maps out of `O` over a given map to the base.

## Main definitions and results

* `SSet.ihomTensorIso`
* `SSet.isHomotopyPullback_coreMap_ihom_fibreOverMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra InfinityCat
  SSet.modelCategoryQuillen

namespace SSet

/-- Maps out of `J` into maps out of `O` are maps out of `O ⊗ J`. -/
noncomputable def ihomTensorIso (O J : SSet.{u}) : ihom O ⋙ ihom J ≅ ihom (O ⊗ J) :=
  Adjunction.rightAdjointUniq
    (((ihom.adjunction J).comp (ihom.adjunction O)).ofNatIsoLeft (tensorLeftTensor O J).symm)
    (ihom.adjunction (O ⊗ J))

variable {D : Type u} [Category.{0} D] {W X Y Z : SSet.{u}} {pW : W ⟶ nerve D}
  {pX : X ⟶ nerve D} {pY : Y ⟶ nerve D} {pZ : Z ⟶ nerve D} (hW : IsCoCartesianFibration pW)
  (hX : IsCoCartesianFibration pX) (hY : IsCoCartesianFibration pY)
  (hZ : IsCoCartesianFibration pZ) {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (ha : a ≫ pX = pW) (hb : b ≫ pY = pW) (hf : f ≫ pZ = pX) (hg : g ≫ pZ = pY)

include hW hX hY hZ

/-- A homotopy pullback square over the base of cores of maps out of `O ⊗ J` gives one of cores of
maps out of `J` into the maps out of `O` over a map to the base. -/
theorem isHomotopyPullback_coreMap_ihom_fibreOverMap {O J : SSet.{u}}
    (h : HigherCat.IsHomotopyPullback (InfinityCat.coreMap ((ihom (O ⊗ J)).map a))
      (InfinityCat.coreMap ((ihom (O ⊗ J)).map b)) (InfinityCat.coreMap ((ihom (O ⊗ J)).map f))
      (InfinityCat.coreMap ((ihom (O ⊗ J)).map g))) (t : O ⟶ nerve D) :
    HigherCat.IsHomotopyPullback
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap ((ihom O).map a) (ihom_map_comp_eq O a ha)
        (homVertexEquiv O _ t))))
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap ((ihom O).map b) (ihom_map_comp_eq O b hb)
        (homVertexEquiv O _ t))))
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap ((ihom O).map f) (ihom_map_comp_eq O f hf)
        (homVertexEquiv O _ t))))
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap ((ihom O).map g) (ihom_map_comp_eq O g hg)
        (homVertexEquiv O _ t)))) := by
  have := hW.1
  have := hX.1
  have := hY.1
  have := hZ.1
  have := quasicategory_of_innerFibration pW
  have := quasicategory_of_innerFibration pX
  have := quasicategory_of_innerFibration pY
  have := quasicategory_of_innerFibration pZ
  have := fun Q : SSet.{u} => fun [Quasicategory Q] => InfinityCat.kanComplex_core ((ihom J).obj Q)
  let E := ihomTensorIso O J
  let C : ∀ V : SSet.{u},
      (InfinityCat.core ((ihom J).obj ((ihom O).obj V)) : SSet.{u}) ⟶
        InfinityCat.core ((ihom (O ⊗ J)).obj V) := fun V => InfinityCat.coreMap (E.hom.app V)
  have hC : ∀ V, IsIso (C V) := fun V => ⟨InfinityCat.coreMap (E.inv.app V),
    (InfinityCat.coreMap_comp _ _).symm.trans
      ((congrArg InfinityCat.coreMap (E.hom_inv_id_app V)).trans (InfinityCat.coreMap_id _)),
    (InfinityCat.coreMap_comp _ _).symm.trans
      ((congrArg InfinityCat.coreMap (E.inv_hom_id_app V)).trans (InfinityCat.coreMap_id _))⟩
  have nat : ∀ {V V' : SSet.{u}} (φ : V ⟶ V'),
      InfinityCat.coreMap ((ihom J).map ((ihom O).map φ)) ≫ C V' =
        C V ≫ InfinityCat.coreMap ((ihom (O ⊗ J)).map φ) := fun φ => by
    rw [← InfinityCat.coreMap_comp, ← InfinityCat.coreMap_comp]
    exact congrArg _ (E.hom.naturality φ)
  have hfib : ∀ {V : SSet.{u}} {p : V ⟶ nerve D}, IsCoCartesianFibration p →
      Fibration (InfinityCat.coreMap ((ihom J).map ((ihom O).map p))) := fun {V p} hp => by
    have := hp.1
    have := quasicategory_of_innerFibration p
    have := InfinityCat.fibration_coreMap_ihom_map p hp.exists_lift_equivalence (O ⊗ J)
    have := hC V
    have := hC (nerve D)
    rw [show InfinityCat.coreMap ((ihom J).map ((ihom O).map p)) =
        C V ≫ InfinityCat.coreMap ((ihom (O ⊗ J)).map p) ≫ inv (C (nerve D)) by
      rw [← Category.assoc, IsIso.eq_comp_inv]; exact nat p]
    infer_instance
  have := hfib hW
  have := hfib hX
  have := hfib hY
  have := hfib hZ
  have hA : HigherCat.IsHomotopyPullback (InfinityCat.coreMap ((ihom J).map ((ihom O).map a)))
      (InfinityCat.coreMap ((ihom J).map ((ihom O).map b)))
      (InfinityCat.coreMap ((ihom J).map ((ihom O).map f)))
      (InfinityCat.coreMap ((ihom J).map ((ihom O).map g))) := by
    have hwe : ∀ V, HigherCat.IsWeakEquivalence (C V) := fun V =>
      have := hC V
      HigherCat.isWeakEquivalence_of_isIso _
    have := hC Z
    refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence (hwe W) (hwe X) (hwe Y) (hwe Z)
      (nat a) (nat b) (nat f) (nat g) ?_ h.w).2 h
    rw [← cancel_mono (C Z)]
    simp only [Category.assoc, nat, reassoc_of% (nat a), reassoc_of% (nat b), h.w]
  let v := homVertexEquiv O _ t
  have pb : ∀ {V : SSet.{u}} [Quasicategory V] (p : V ⟶ nerve D) [InnerFibration p]
      [Fibration (InfinityCat.coreMap ((ihom J).map ((ihom O).map p)))],
      IsPullback (InfinityCat.coreMap ((ihom J).map (fibre ((ihom O).map p) v).ι))
        (InfinityCat.coreMap ((ihom J).map (toNervePoint _)))
        (InfinityCat.coreMap ((ihom J).map ((ihom O).map p)))
        (InfinityCat.coreMap ((ihom J).map (SSet.const v))) := fun p =>
    (InfinityCat.isPullback_coreMap
      ((isPullback_fibre_toPoint _ v).flip.map (ihom J))).flip
  refine HigherCat.Bridge.isHomotopyPullback_of_isPullback_over (pb pW) (pb pX) (pb pY) (pb pZ)
    ?_ ?_ hA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [← InfinityCat.coreMap_comp, ← Functor.map_comp, hb, hf]
  all_goals rfl

end SSet
