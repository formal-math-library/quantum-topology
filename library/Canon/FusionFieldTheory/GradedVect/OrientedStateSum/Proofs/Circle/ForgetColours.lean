/-
Rows on coloured curves which see no colours over a weak equivalence of the colours.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.RestrictionFibration
import Canon.CobordismProgram.Realization.Proofs.Unit
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.Proofs.Powers.Circle
import Canon.Lemmas.AlgebraicTopology.KanRealization.Extend

/-!
# Colours which the rows forget

A natural map on coloured curves is, up to a path, determined by the curves with colours in any
simplicial set weakly equivalent to the colours.  So when on these it is in the component of its
values at one colour, it is in the component of the map which forgets the colours and takes those
values.  A loop of colours factors, up to homotopy, through the realisation of the circle, whose
colours are weakly equivalent to the circle.

## Main results

* `CobordismLow.Slices.π₀_mk_eq_recolour_const`: **forgotten colours.**
* `FusionFieldTheory.CircleValue.exists_circleColours`: **the colours of a circle.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Forgotten colours.** A natural map on coloured curves which over a weak equivalence into the
colours is in the component of its values at one colour is in that component everywhere. -/
theorem π₀_mk_eq_recolour_const {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (hC : IsSymmetricMonoidalComplete C) {K : SSet.{0}} {k : K ⟶ extComplex Y}
    (hk : Canon.IsWeakEquivalence k) (b₀ : Y)
    {t : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Local.model C}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (curveTensor.map k ≫ toFields Y ≫ t)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (curveTensor.map
        (k ≫ extSing.map (ContinuousMap.const Y b₀)) ≫ toFields Y ≫ t))) :
    SSet.π₀.mk (Canon.mapSpace.ofHom t) = SSet.π₀.mk (Canon.mapSpace.ofHom
      (Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y b₀)) ≫ t)) := by
  have hF := Local.isInjectivelyFibrant_model
    (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  refine ((Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_precomp_toFields (X := Y) hC)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]
  refine FusionFieldTheory.CircleValue.π₀_mk_ofHom_eq_of_comp (curveTensor.map k)
    (fun d ↦ hk.whiskerLeft _) hF (h.trans ?_)
  refine congrArg (fun z ↦ SSet.π₀.mk (Canon.mapSpace.ofHom z)) ?_
  rw [Functor.map_comp, Category.assoc, reassoc_of% toFields_natural (ContinuousMap.const Y b₀)]

end CobordismLow.Slices

namespace FusionFieldTheory.CircleValue

open CobordismLow (extComplex)

/-- **The colours of a circle.** A loop of colours factors through colours weakly equivalent to
the circle, on standard simplices and up to homotopy. -/
theorem exists_circleColours {B : Type} [TopologicalSpace B] (l : circle ⟶ extComplex B) :
    ∃ (Y : TopCat.{0}) (_ : T2Space Y) (k : circle ⟶ extComplex Y) (c : C(Y, B)),
      Canon.IsWeakEquivalence k ∧
        (k ≫ extSing.map c) ≫ extSing.toSing B = l ≫ extSing.toSing B ∧
        HomotopyClass.mk (k ≫ extSing.map c) = HomotopyClass.mk l := by
  let Y : TopCat.{0} := SSet.toTop.obj circle
  let η : circle ⟶ TopCat.toSSet.obj Y := sSetTopAdj.unit.app circle
  let ct : Y ⟶ TopCat.of B := (sSetTopAdj.homEquiv circle (TopCat.of B)).symm
    (l ≫ extSing.toSing B)
  have : HasLiftingProperty (Limits.initial.to circle) (extSing.toSing Y) :=
    CobordismLurie.TopEq.rlp_monomorphisms_toSing Y _
      (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Limits.initial.to (extComplex Y)) (Limits.initial.to circle)
      (extSing.toSing Y) η := ⟨Limits.initial.hom_ext _ _⟩
  let k : circle ⟶ extComplex Y := sq.lift
  have hk : k ≫ extSing.toSing Y = η := sq.fac_right
  have hw := CobordismLow.isWeakEquivalence_toSing Y
  have hn : extSing.map ct.hom ≫ extSing.toSing B =
      extSing.toSing Y ≫ TopCat.toSSet.map ct := rfl
  have he : (k ≫ extSing.map ct.hom) ≫ extSing.toSing B = l ≫ extSing.toSing B := by
    rw [Category.assoc, hn, reassoc_of% hk]
    exact (sSetTopAdj.homEquiv_unit _ _ ct).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨Y, SSet.t2Space_toTop, k, ct.hom, ?_, he, ?_⟩
  · refine (Canon.IsWeakEquivalence.comp_iff_left ((Bridge.isWeakEquivalence_iff _).2 hw)).1 ?_
    rw [hk]
    exact (Bridge.isWeakEquivalence_iff _).2
      (CobordismProgram.Realization.isWeakEquivalence_unit circle)
  · obtain ⟨g, hg, -⟩ := (CobordismLow.isWeakEquivalence_toSing B).exists_homotopyInverse
    have h₁ := HomotopyClass.mk_comp_congr_right (k ≫ extSing.map ct.hom) hg
    have h₂ := HomotopyClass.mk_comp_congr_right l hg
    rw [← Category.assoc, he, Category.assoc, Category.comp_id] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.symm.trans h₂

end FusionFieldTheory.CircleValue
