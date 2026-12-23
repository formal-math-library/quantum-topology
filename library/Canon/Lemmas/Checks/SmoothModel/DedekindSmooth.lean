/-
Dedekind domains of finite type over an algebraically closed field are smooth.
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Smoothness of Dedekind domains over an algebraically closed field

A Dedekind domain `A` of finite type over an algebraically closed field, other than a field, is
smooth of relative dimension one: an element that generates a maximal ideal in the local ring makes
`A` étale over the polynomials in one variable near the point.

## Main results

* `Checks.SmoothModel.locally_isStandardSmooth`.
-/

open Polynomial

universe u

namespace Checks.SmoothModel

/-- The polynomials in one variable over a field are standard smooth of relative dimension one. -/
theorem isStandardSmooth_polynomial (k : Type u) [Field k] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 k k[X] :=
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial (Fin 1) k) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).1
      (AlgebraicGeometry.projectiveLine.isStandardSmooth_algebraMap k)
  .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k (Fin 1))

/-- A nonzero element of a prime ideal, in a domain over an algebraically closed field, is
transcendental. -/
theorem transcendental_of_mem {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Algebra k A] (m : Ideal A) [m.IsPrime] {t : A} (htm : t ∈ m) (ht0 : t ≠ 0) :
    Transcendental k t := fun ht => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k t
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ht.isIntegral))
  have hc : c ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  exact Ideal.IsPrime.ne_top' (m.eq_top_of_isUnit_mem htm ((IsUnit.mk0 c hc).map _))

/-- A nonzero maximal ideal of a Dedekind domain is generated in its local ring by an element of
the domain. -/
theorem exists_span_algebraMap_eq_maximalIdeal {A : Type*} [CommRing A] [IsDedekindDomain A]
    (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥) :
    ∃ t ∈ m, t ≠ 0 ∧ Ideal.span {algebraMap A (Localization.AtPrime m) t} =
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hm
    (Localization.AtPrime m)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime m)
  obtain ⟨t, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl ϖ
  have hspan : Ideal.span {algebraMap A (Localization.AtPrime m) t} =
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [hϖ.maximalIdeal_eq, ← IsLocalization.mk'_spec (Localization.AtPrime m) t s]
    exact Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ s) _
  refine ⟨t, ?_, fun h => ?_, hspan⟩
  · rw [← IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime m) m, Ideal.mem_comap,
      ← hspan]
    exact Ideal.mem_span_singleton_self _
  · rw [h, map_zero, Ideal.span_singleton_zero] at hspan
    exact IsDiscreteValuationRing.not_a_field (Localization.AtPrime m) hspan.symm

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- A Dedekind domain of finite type over an algebraically closed field is smooth at its nonzero
maximal ideals. -/
theorem exists_notMem_isStandardSmooth (m : Ideal A) [m.IsMaximal] (hm : m ≠ ⊥) :
    ∃ f ∉ m, Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away f) := by
  obtain ⟨t, htm, ht0, ht⟩ := exists_span_algebraMap_eq_maximalIdeal m hm
  let _ : Algebra k[X] A := (aeval t : k[X] →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun c => ((aeval t).commutes c).symm
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  let p : Ideal k[X] := m.under k[X]
  let _ := Localization.AtPrime.algebraOfLiesOver p m
  have hunr : Algebra.IsUnramifiedAt k[X] m := by
    rw [Algebra.isUnramifiedAt_iff_map_eq k[X] p m]
    constructor
    · have : Module.Finite k (A ⧸ m) := by
        let _ := Ideal.Quotient.field m
        exact finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
      have : Module.Finite k m.ResidueField :=
        .of_surjective (IsScalarTower.toAlgHom k (A ⧸ m) m.ResidueField).toLinearMap
          (Ideal.bijective_algebraMap_quotient_residueField m).2
      exact Algebra.isSeparable_tower_top_of_isSeparable k p.ResidueField m.ResidueField
    · refine le_antisymm ?_ ?_
      · rw [Ideal.map_le_iff_le_comap, IsScalarTower.algebraMap_eq k[X] A, ← Ideal.comap_comap]
        exact Ideal.comap_mono
          (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime m) m).ge
      · rw [← ht, Ideal.span_singleton_le_iff_mem]
        have hX : algebraMap k[X] A X = t := aeval_X t
        rw [← hX, ← IsScalarTower.algebraMap_apply]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (hX ▸ htm))
  obtain ⟨f, hf, hfun⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := k[X]) m
  refine ⟨f, hf, ?_⟩
  have : Module.IsTorsionFree k[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.2
      (transcendental_iff_injective.1 (transcendental_of_mem m htm ht0))
  have : Module.Flat k[X] (Localization.Away f) := inferInstance
  have : Algebra.FinitePresentation k[X] (Localization.Away f) :=
    Algebra.FinitePresentation.of_finiteType.1 hfun.finiteType
  have : Algebra.Etale k[X] (Localization.Away f) := .of_formallyUnramified_of_flat
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 this
  have := isStandardSmooth_polynomial k
  exact .trans 1 0 k k[X] _

/-- **A Dedekind domain of finite type over an algebraically closed field is smooth** of relative
dimension one, unless it is a field. -/
theorem locally_isStandardSmooth (hA : ¬ IsField A) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A) := by
  refine ⟨{f | Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away f)},
    by_contra fun h => ?_, fun f hf => ?_⟩
  · obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hfm, hf⟩ := exists_notMem_isStandardSmooth (k := k) m
      (Ring.ne_bot_of_isMaximal_of_not_isField hm hA)
    exact hfm (hle (Ideal.subset_span hf))
  · rw [← IsScalarTower.algebraMap_eq]
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2 hf

end Checks.SmoothModel
