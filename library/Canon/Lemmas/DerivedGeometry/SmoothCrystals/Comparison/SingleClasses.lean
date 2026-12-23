import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.CategoryTheory.Localization.HomEquiv
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Classes of maps out of a ring in one degree

In the category of complexes of modules localised at quasi-isomorphisms, a map out of the ring,
placed in one degree, is the class of a map of complexes, and two maps of complexes have the same
class as soon as their values at one differ by a boundary.

## Main results

* `ModuleCat.exists_Q_map_eq_of_singleRing`;
* `ModuleCat.exists_singleRing_hom`;
* `ModuleCat.Q_map_eq_of_d_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace ModuleCat

variable (S : Type u) [Ring S] (j : ℤ)

/-- The ring placed in degree `j`. -/
abbrev singleRing : CochainComplex (ModuleCat.{u} S) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj (ModuleCat.of S S)

/-- One, in the ring placed in degree `j`. -/
abbrev singleRingOne : (singleRing S j).X j :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of S S)).inv.hom (1 : S)

variable {S j} {C : CochainComplex (ModuleCat.{u} S) ℤ}

/-- A map out of the ring in degree `j` takes one to a cycle. -/
theorem d_singleRing_hom (φ : singleRing S j ⟶ C) :
    (C.d j (j + 1)).hom ((φ.f j).hom (singleRingOne S j)) = 0 := by
  have h := ConcreteCategory.congr_hom (φ.comm j (j + 1)) (singleRingOne S j)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, HomologicalComplex.single_obj_d] at h
  exact h.trans (map_zero _)

/-- Every cycle is the value at one of a map out of the ring. -/
theorem exists_singleRing_hom (c : C.X j) (hc : (C.d j (j + 1)).hom c = 0) :
    ∃ φ : singleRing S j ⟶ C, (φ.f j).hom (singleRingOne S j) = c := by
  have h : ∀ i, (ComplexShape.up ℤ).Rel j i →
      ModuleCat.ofHom (LinearMap.toSpanSingleton S (C.X j) c) ≫ C.d j i = 0 := by
    rintro i (rfl : j + 1 = i)
    ext
    exact ((congrArg (C.d j (j + 1)).hom (one_smul S c)).trans hc)
  refine ⟨HomologicalComplex.mkHomFromSingle _ h, ?_⟩
  rw [HomologicalComplex.mkHomFromSingle_f, ModuleCat.comp_apply]
  refine (congrArg _ (ConcreteCategory.congr_hom (HomologicalComplex.singleObjXSelf
    (ComplexShape.up ℤ) j (ModuleCat.of S S)).inv_hom_id (1 : S))).trans ?_
  exact one_smul S c

/-- In the localised category, maps out of the ring are classes of maps of complexes. -/
theorem exists_Q_map_eq_of_singleRing
    (ψ : (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)).Q.obj
        (singleRing S j) ⟶
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)).Q.obj C) :
    ∃ φ : singleRing S j ⟶ C,
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)).Q.map φ = ψ := by
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  have : Projective (ModuleCat.of S S) :=
    (IsProjective.iff_projective _).1 inferInstance
  have : ∀ i, Projective ((singleRing S j).X i) := fun i => by
    by_cases hi : i = j
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ i _).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X _ j _ i hi).projective
  have := CochainComplex.isKProjective_of_projective (singleRing S j) j
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} S)
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (singleRing S j) _).2
    (e.hom.app _ ≫ Localization.homEquiv W W.Q DerivedCategory.Q ψ ≫ e.inv.app C)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨φ, (Localization.homEquiv W W.Q DerivedCategory.Q).injective ?_⟩
  rw [Localization.homEquiv_map]
  have h := e.hom.naturality φ
  rw [Functor.comp_map, hg] at h
  refine (cancel_epi (e.hom.app (singleRing S j))).1 (h.symm.trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (e.inv_hom_id_app C)).trans (Category.comp_id _))))

/-- Maps out of the ring whose values at one differ by a boundary have the same class. -/
theorem Q_map_eq_of_d_eq (φ ψ : singleRing S j ⟶ C) (b : C.X (j - 1))
    (h : (C.d (j - 1) j).hom b =
      (φ.f j).hom (singleRingOne S j) - (ψ.f j).hom (singleRingOne S j)) :
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)).Q.map φ =
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)).Q.map ψ := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j (ModuleCat.of S S)
  let t : ∀ a a', (ComplexShape.up ℤ).Rel a' a → ((singleRing S j).X a ⟶ C.X a') := fun a a' h =>
    if ha : a = j then
      (HomologicalComplex.singleObjXIsoOfEq _ j _ a ha).hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton S (C.X (j - 1)) b) ≫
          (C.XIsoOfEq (show j - 1 = a' by
            have : a' + 1 = a := h
            omega)).hom
    else 0
  have hn : φ - ψ = Homotopy.nullHomotopicMap' t := by
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)
      (show (ComplexShape.up ℤ).Rel j (j + 1) by simp),
      HomologicalComplex.single_obj_d, zero_comp, zero_add, HomologicalComplex.sub_f_apply]
    simp only [t, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
    rw [← cancel_epi e.inv]
    ext
    refine h.symm.trans ?_
    simp [e, HomologicalComplex.singleObjXSelf]
  refine ComplexShape.QFactorsThroughHomotopy.areEqualizedByLocalization (Homotopy.equivSubZero.symm
    ((Homotopy.ofEq hn).trans (Homotopy.nullHomotopy' t)))

end ModuleCat

end
