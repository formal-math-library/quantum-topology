import Canon.Lemmas.ComplementaryLemmas.StableLocal
import Canon.Lemmas.FurtherNotions.StableExample.Accessible

/-!
# Local objects that are not closed under suspension

In a stable infinity-category with a t-structure let `x` be a nonzero object of the heart and `s` a
map `0 ⟶ x`.  The desuspension of `x` is local for `s`, because maps from `x` to it vanish in degree
zero and up, but `x` is not local for `s`.  Complexes of modules over a nonzero ring are an example.

## Main results

* `ComplementaryLemmas.exists_isLocalObject_not_isLocalObject`: the example in the presence of a
  t-structure.
* `ComplementaryLemmas.exists_isLocalObject_derived`: complexes of modules.
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat InfinityCat.DerivedHo
  FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace ComplementaryLemmas

/-- A nonzero object `x` of the heart of a t-structure is not local for a map `0 ⟶ x`, for which its
desuspensions are local. -/
theorem exists_isLocalObject_not_isLocalObject {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}
    (h : IsTStructure C P Q) {x : C _⦋0⦌} (hP : x ∈ P) (hQ : x ∈ Q) (hx : ¬ IsZeroVertex C x) :
    ∃ (s : C _⦋1⦌) (y : C _⦋0⦌), IsZeroVertex C (C.δ 1 s) ∧ C.δ 0 s = x ∧ IsShift C (-1) x y ∧
      IsLocalObject {s} y ∧ ¬ IsLocalObject {s} x := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  obtain ⟨z, hz⟩ := hC.exists_zero
  obtain ⟨e⟩ := (isStronglyInitial_of_isHomInitial hz.1).nonempty_edge x
  obtain ⟨y, hy⟩ := exists_isSuspension_to hC x
  refine ⟨e.edge, y, e.src_eq.symm ▸ hz, e.tgt_eq, ⟨x, hy, ⟨Iso.refl _⟩⟩, ?_, fun hloc => hx ?_⟩
  · refine (isLocalObject_iff_isOrth _ _).2 ?_
    rintro _ rfl
    refine isOrth_of_arrowsFill e
      ((FurtherNotions.Generation.trivialFibrations_toUnit_homSpace_iff _ _).1 (hz.1 y)) ?_
    exact arrowsFill_of_orthogonal hC (N := {w | ∃ v ∈ Q, InfinityCat.IsSuspension C w v})
      (fun w ⟨v, hv, hwv⟩ w' hw' => ⟨w, h.coconnective_loop hwv hv, hw'⟩)
      (exists_isSuspension_to hC) (fun w ⟨v, hv, hwv⟩ => h.hom_subsingleton hP hv hwv) ⟨x, hQ, hy⟩
  · have hbij := IsOrth.bijective_homMk_comp e ((isLocalObject_iff_isOrth _ _).1 hloc _ rfl)
    have h₀ : IsZero (hoObj z) := (FurtherTheory.isZeroVertex_iff_isZero hC).1 hz
    have hsub : Subsingleton (hoObj x ⟶ hoObj x) := ⟨fun f g => hbij.1 (h₀.eq_of_src _ _)⟩
    let _ := hoPreadditive hC
    exact (FurtherTheory.isZeroVertex_iff_isZero hC).2
      ((IsZero.iff_id_eq_zero _).2 (hsub.elim _ _))

/-- Over a nonzero ring `R` there is a map `0 ⟶ R` of complexes of modules for which the complex
`R[-1]` is local and `R` is not. -/
theorem exists_isLocalObject_derived (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (s : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋1⦌)
      (x y : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌),
      IsShift (derivedInfinityCategory (ModuleCat.{u} R)) (-1) x y ∧
        IsLocalObject {s} y ∧ ¬ IsLocalObject {s} x := by
  obtain ⟨x, ⟨hP, hQ⟩, ⟨e⟩, -⟩ := FurtherNotions.StableExample.exists_isCompactGenerator R
  have hx : ¬ IsZeroVertex (derivedInfinityCategory (ModuleCat.{u} R)) x := fun hx =>
    not_subsingleton R (ModuleCat.subsingleton_of_isZero
      (((exactAt_of_isZeroVertex hx 0).isZero_homology.of_iso
        (homologyReindexIso _ _ _ (by simp)).symm).of_iso e.symm))
  obtain ⟨s, y, -, -, hy⟩ := exists_isLocalObject_not_isLocalObject
    (FurtherNotions.StableExample.isTStructure_derived R) hP hQ hx
  exact ⟨s, x, y, hy⟩

end ComplementaryLemmas
