import Canon.AlgebraicTopology.KTheory.Noncommutative.StableLocalization
import Canon.Lemmas.ComplementaryLemmas.StableLocalExample
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# Tests for localizations of stable infinity-categories

The localization of a stable infinity-category at a set of morphisms is stable, and its inclusion is
exact; its objects are recognised on homotopy classes of maps.  For a map `0 ⟶ x` they are the
objects that receive only zero maps from the shifts of `x`.  Among the complexes of modules over a
nonzero ring `R` the complex `R[-1]` is local for a map `0 ⟶ R` and does not belong to the
localization, since its suspension `R` is not local.
-/

namespace ComplementaryLemmas.StableLocalizationSanity

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
  FurtherTheory.DerivedInfinityCategory

variable {X : SSet.{u}}

/-- **The localization is stable**, and its inclusion is exact. -/
theorem isStableCategory (hX : IsStableCategory X) (S : Set (X _⦋1⦌)) :
    IsStableCategory (stableLocalSubcategory S : SSet.{u}) ∧
      SSet.IsRightExact (stableLocalSubcategory S).ι :=
  isStableCategory_forall_isShift_isLocalObject hX S

/-- An object belongs to the localization exactly when composition with each member of `S` is
bijective on the homotopy classes of maps to its shifts. -/
theorem mem_iff_bijective (hX : IsStableCategory X) (S : Set (X _⦋1⦌)) (Z : X _⦋0⦌) :
    Z ∈ (stableLocalSubcategory S).obj (op ⦋0⦌) ↔
      ∀ s ∈ S, ∀ (n : ℤ) (Z' : X _⦋0⦌), IsShift X n Z Z' → Function.Bijective
        fun g : hoObj (X.δ 0 s) ⟶ hoObj Z' =>
          Truncated.HomotopyCategory.homMk (Edge.mk' s).toTruncated ≫ g :=
  (vertex_mem_fullSubcomplex_iff Z).trans (forall_isShift_isLocalObject_iff hX S Z)

/-- When all shifts of `S`-local objects are `S`-local, the localization is the full subcategory on
the `S`-local objects. -/
theorem eq_localSubcategory (S : Set (X _⦋1⦌))
    (h : ∀ (n : ℤ) (Z Z' : X _⦋0⦌), IsShift X n Z Z' → IsLocalObject S Z → IsLocalObject S Z') :
    stableLocalSubcategory S = localSubcategory S :=
  congrArg (InfinityCat.fullSubcomplex X) (Set.ext fun Z =>
    ⟨fun hZ => hZ 0 Z ⟨Iso.refl _⟩, fun hZ n Z' hZ' => h n Z Z' hZ' hZ⟩)

/-- All shifts of a member of the localization belong to it. -/
theorem mem_of_isShift (hX : IsStableCategory X) (S : Set (X _⦋1⦌)) {n : ℤ} {Z Z' : X _⦋0⦌}
    (h : IsShift X n Z Z') (hZ : Z ∈ (stableLocalSubcategory S).obj (op ⦋0⦌)) :
    Z' ∈ (stableLocalSubcategory S).obj (op ⦋0⦌) :=
  (vertex_mem_fullSubcomplex_iff Z').2 fun m Z'' h' =>
    (vertex_mem_fullSubcomplex_iff Z).1 hZ (n + m) Z''
      (SatakeTheory.DerivedFoundations.isShift_add hX h h')

/-- For a map `0 ⟶ x` the members of the localization are the objects to whose shifts there is only
the zero map from `x`. -/
theorem mem_iff_subsingleton (hX : IsStableCategory X) (s : X _⦋1⦌)
    (hs : IsZeroVertex X (X.δ 1 s)) (Z : X _⦋0⦌) :
    Z ∈ (stableLocalSubcategory {s}).obj (op ⦋0⦌) ↔ ∀ (n : ℤ) (Z' : X _⦋0⦌), IsShift X n Z Z' →
      Subsingleton (hoObj (X.δ 0 s) ⟶ hoObj Z') := by
  have h₀ : IsZero (hoObj (X.δ 1 s)) := (FurtherTheory.isZeroVertex_iff_isZero hX).1 hs
  let _ := hoPreadditive hX
  refine (mem_iff_bijective hX {s} Z).trans ⟨fun h n Z' hZ' => ?_, ?_⟩
  · exact ⟨fun f g => (h s rfl n Z' hZ').1 (h₀.eq_of_src _ _)⟩
  · rintro h _ rfl n Z' hZ'
    have := h n Z' hZ'
    exact ⟨fun f g _ => Subsingleton.elim f g, fun g => ⟨0, h₀.eq_of_src _ _⟩⟩

/-- **Complexes of modules.**  Over a nonzero ring `R` there is a map `0 ⟶ R` for which the complex
`R[-1]` is local, but the localization does not contain it. -/
theorem exists_local_not_mem (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (s : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋1⦌)
      (y : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌),
      IsLocalObject {s} y ∧ y ∉ (stableLocalSubcategory {s}).obj (op ⦋0⦌) := by
  obtain ⟨s, x, y, hxy, hy, hx⟩ := exists_isLocalObject_derived R
  refine ⟨s, y, hy, fun h => hx ?_⟩
  exact (vertex_mem_fullSubcomplex_iff y).1 h 1 x
    (hxy.neg (isStableCategory_derivedInfinityCategory _))

end ComplementaryLemmas.StableLocalizationSanity
