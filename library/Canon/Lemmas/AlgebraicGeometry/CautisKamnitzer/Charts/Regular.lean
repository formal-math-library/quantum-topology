/-
The rings of intersections of stack charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Overlap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackChart
import Canon.Lemmas.DerivedGeometry.SingularSupport.HilbertSyzygy
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Intersections of stack charts are localised affine spaces

The ring of an intersection of stack charts is a localisation of a polynomial ring in `n` variables
at one non-zero element: it is a Noetherian domain of finite type over `ℂ` and every module over it
has projective dimension at most `n`.

## Main results

* `CautisKamnitzer.frameMinor_stackFrame_ne_zero`
* `CautisKamnitzer.isDomain_of_isUniversalFor_stack`
* `CautisKamnitzer.isNoetherianRing_of_isUniversalFor`
* `CautisKamnitzer.hasProjectiveDimensionLE_of_isUniversalFor_stack`
-/

noncomputable section

open CategoryTheory

/-- A bound on all projective dimensions passes to localisations. -/
theorem ModuleCat.forall_hasProjectiveDimensionLE_localization {R : Type} [CommRing R]
    (S : Submonoid R) {d : ℕ} (h : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M d)
    (M : ModuleCat.{0} (Localization S)) : HasProjectiveDimensionLE M d := by
  let : Module R M := Module.compHom M (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsLocalizedModule S (LinearMap.id : M →ₗ[R] M) :=
    (isLocalizedModule_iff_isBaseChange S (Localization S) _).2
      (IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g =>
        ⟨g.extendScalarsOfIsLocalization S (Localization S), rfl, fun g' hg' =>
          LinearMap.restrictScalars_injective R (by
            ext x
            exact LinearMap.congr_fun hg' x)⟩)
  have := h (ModuleCat.of R M)
  have := ModuleCat.localizedModule_hasProjectiveDimensionLE d S (ModuleCat.of R M)
  let e : (ModuleCat.of R M).localizedModule S ≅ M :=
    ((IsLocalizedModule.linearEquiv S ((ModuleCat.of R M).localizedModuleMkLinearMap S)
      (LinearMap.id : M →ₗ[R] M)).extendScalarsOfIsLocalization S (Localization S)).toModuleIso
  exact hasProjectiveDimensionLT_of_iso e (d + 1)

namespace CautisKamnitzer

open Chain

variable {R : Type} [CommRing R] [Algebra ℂ R] {N n : ℕ} {S : Finset (Frame N n)}
  {U : Chain R N n}

/-- Intersections of charts are of finite type over `ℂ`. -/
theorem finiteType_of_isUniversalFor (hS : S.Nonempty) (hU : U.IsUniversalFor S) :
    Algebra.FiniteType ℂ R := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨e, -⟩ := (isUniversalFor_overlapChain hs).exists_algEquiv hU
  have h1 : Algebra.FiniteType ℂ (ChartRing s) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) Ideal.Quotient.mk_surjective
  have h2 : Algebra.FiniteType (ChartRing s) (OverlapRing s S) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (∏ t ∈ S, frameMinor s t)) _
  exact Algebra.FiniteType.equiv (h1.trans h2) e

/-- Intersections of charts are Noetherian. -/
theorem isNoetherianRing_of_isUniversalFor (hS : S.Nonempty) (hU : U.IsUniversalFor S) :
    IsNoetherianRing R :=
  have := finiteType_of_isUniversalFor hS hU
  Algebra.FiniteType.isNoetherianRing ℂ R

variable (hn : n ≤ N)

/-- The minors cutting one stack chart out of another are not zero. -/
theorem frameMinor_stackFrame_ne_zero (w w' : ℕ → Fin 2) :
    frameMinor (stackFrame w hn) (stackFrame w' hn) ≠ 0 := fun h0 => by
  obtain ⟨L, hw, hw'⟩ := Chain.exists_isFramedBy_pair w w' hn
  obtain ⟨φ, hφ⟩ := exists_map_universalChain_eq hw
  have := (isFramedBy_map_universalChain_iff _ _ φ).1 (hφ ▸ hw')
  rw [h0, map_zero] at this
  exact not_isUnit_zero this

/-- An intersection of stack charts is a domain. -/
theorem isDomain_of_isUniversalFor_stack (hS : S.Nonempty)
    (hstack : ∀ s ∈ S, ∃ w : ℕ → Fin 2, s = stackFrame w hn) (hU : U.IsUniversalFor S) :
    IsDomain R := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨w, rfl⟩ := hstack s hs
  obtain ⟨e₀⟩ := Chain.nonempty_chartRing_equiv (N := N) w hn
  have : IsDomain (ChartRing (stackFrame w hn)) :=
    MulEquiv.isDomain (MvPolynomial (Fin n) ℂ) e₀.toMulEquiv
  have hne : ∏ t ∈ S, frameMinor (stackFrame w hn) t ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t ht => by
      obtain ⟨w', rfl⟩ := hstack t ht
      exact frameMinor_stackFrame_ne_zero hn w w'
  have : IsDomain (OverlapRing (stackFrame w hn) S) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  obtain ⟨e, -⟩ := (isUniversalFor_overlapChain hs).exists_algEquiv hU
  exact MulEquiv.isDomain _ e.symm.toMulEquiv

/-- Every module over an intersection of stack charts has projective dimension at most `n`. -/
theorem hasProjectiveDimensionLE_of_isUniversalFor_stack {s : Frame N n} (hs : s ∈ S)
    {w : ℕ → Fin 2} (hw : s = stackFrame w hn) (hU : U.IsUniversalFor S)
    (M : ModuleCat.{0} R) : HasProjectiveDimensionLE M n := by
  subst hw
  obtain ⟨e₀⟩ := Chain.nonempty_chartRing_equiv (N := N) w hn
  obtain ⟨e, -⟩ := (isUniversalFor_overlapChain hs).exists_algEquiv hU
  refine ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{0, 0} e.toRingEquiv ?_ M
  exact ModuleCat.forall_hasProjectiveDimensionLE_localization _
    (ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{0, 0} e₀.symm.toRingEquiv
      (MvPolynomial.hasProjectiveDimensionLE.{0, 0} ℂ n))

end CautisKamnitzer
