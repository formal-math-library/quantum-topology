import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Labels
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitProducts
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Composites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo
import Canon.BraidedDualizability.BrTensDuality

/-!
# Central algebras with one label are equivalent

Two central algebras that label one morphism of the homotopy category on points are equivalent by
centred bimodule categories of the sub-4-category. In particular a label that fixes the labelled
point or copoint gives such an equivalence for the algebra restricted to the vector spaces.

* `BraidedDualizability.Objects.isEquivalentTwo_of_twoClass_eq`
* `BraidedDualizability.Objects.isEquivalentOne_of_arrLabel_eq`
-/

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Objects

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

/-- Centred bimodule categories of one class are equivalent in the sub-4-category. -/
theorem isEquivalentTwo_of_twoClass_eq {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (h : Reading.twoClass P M = Reading.twoClass P N) : IsEquivalentTwo S M N := by
  obtain ⟨i⟩ := (Reading.twoClass_eq_iff P M N).1 h
  obtain ⟨f, hf⟩ := Reading.exists_threeClass_eq P i.hom
  obtain ⟨g, hg⟩ := Reading.exists_threeClass_eq P i.inv
  obtain ⟨η⟩ := (Reading.threeClass_eq_iff P ⟨𝟙 M.1, S.three_id M.2⟩
      ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩).1 (by
    rw [Reading.threeClass_id, ← Reading.threeClass_comp, hf, hg, i.hom_inv_id])
  obtain ⟨ε⟩ := (Reading.threeClass_eq_iff P ⟨g.1 ≫ f.1, S.three_comp g.2 f.2⟩
      ⟨𝟙 N.1, S.three_id N.2⟩).1 (by
    rw [Reading.threeClass_id, ← Reading.threeClass_comp, hf, hg, i.inv_hom_id])
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, f.2, g.2⟩

/-- Central algebras with one label are equivalent in the sub-4-category. -/
theorem isEquivalentOne_of_arrLabel_eq {X Y : S.Obj} {C D : S.One X Y}
    (h : arrLabel P C = arrLabel P D) : IsEquivalentOne S C D := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (Reading.isComplete_oneHom P X Y) _ _).2
      (π₀_mk_eq_of_homMk_eq P.complete ((hoPointsFunctor P.monoidal 1).map_injective h)))
  obtain ⟨M, hM⟩ := Reading.exists_twoClass_eq P i.hom
  obtain ⟨N, hN⟩ := Reading.exists_twoClass_eq P i.inv
  let Q := Reading.twoComposite M N
  let R := Reading.twoComposite N M
  exact ⟨M, N, Q.1.2.2, R.1.2.2, ⟨Q.2⟩, isEquivalentTwo_of_twoClass_eq P (by
      rw [← Reading.twoClass_composite P Q.2, Reading.twoClass_regular]
      exact (congrArg₂ (· ≫ ·) hM hN).trans i.hom_inv_id),
    ⟨R.2⟩, isEquivalentTwo_of_twoClass_eq P (by
      rw [← Reading.twoClass_composite P R.2, Reading.twoClass_regular]
      exact (congrArg₂ (· ≫ ·) hN hM).trans i.inv_hom_id)⟩

section Restricted

open Canon.Bridge.PrTensorCells

attribute [local instance] brBraided

/-- A point followed by an algebra is the algebra restricted to the vector spaces on the first
side. -/
theorem exists_composite_point (hS : S.IsBrFus) {X Y : S.Obj} (C : S.One X Y) :
    ∃ T : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ Y,
      T.1 = algBack (restrictSource (alg C.1) (scalars X.1) (isCocontinuousLinear_scalars X.1)) ∧
        arrLabel P (X := ⟨BrTensCat.vect k, S.obj_vect⟩) ⟨algBack (point X.1), one_point hS X⟩ ≫
          arrLabel P C = arrLabel P T := by
  obtain ⟨c⟩ := exists_composite_source (scalars X.1) (isCocontinuousLinear_scalars X.1) C.1
    (CentralStructureIso.refl _)
  exact ⟨⟨_, S.one_composite c (one_point hS X) C.2⟩, rfl, arrLabel_composite P c⟩

/-- An algebra followed by a copoint is the algebra restricted to the vector spaces on the second
side. -/
theorem exists_composite_copoint (hS : S.IsBrFus) {X Y : S.Obj} (C : S.One X Y) :
    ∃ T : S.One X ⟨BrTensCat.vect k, S.obj_vect⟩,
      T.1 = algBack (restrictTarget (alg C.1) (scalars Y.1) (isCocontinuousLinear_scalars Y.1)) ∧
        arrLabel P C ≫
          arrLabel P (Y := ⟨BrTensCat.vect k, S.obj_vect⟩)
              ⟨algBack (copoint Y.1), one_copoint hS Y⟩ =
            arrLabel P T := by
  obtain ⟨c⟩ := exists_composite_target (scalars Y.1) (isCocontinuousLinear_scalars Y.1) C.1
    (CentralStructureIso.refl _)
  exact ⟨⟨_, S.one_composite c C.2 (one_copoint hS Y)⟩, rfl, arrLabel_composite P c⟩

end Restricted

end BraidedDualizability.Objects
