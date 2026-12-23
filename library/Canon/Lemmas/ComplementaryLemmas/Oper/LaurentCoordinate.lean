/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RepresentationTheory.GeometricLanglands.Oper.QuantumCenter
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LaurentSeries

/-!
# The punctured disc has no coordinate of which every derivation is a multiple

In characteristic zero the elements of a transcendence basis of a field extension may be given
arbitrary derivatives. So a field in which every derivation over `k` is a multiple of `d/dt` is
algebraic over `k(t)`, and the field of Laurent series over a countable field is not.

## Main results

* `ComplementaryLemmas.exists_derivation_of_isTranscendenceBasis`: derivations with given values on a
  transcendence basis.
* `ComplementaryLemmas.isEmpty_curveCoordinate_laurentSeries`: no `CurveCoordinate` of `k⸨t⸩`.
-/

open Cardinal

namespace ComplementaryLemmas

section

variable {k F : Type*} [Field k] [Field F] [CharZero F] [Algebra k F]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Over a field of characteristic zero, the elements of a transcendence basis may be given
arbitrary derivatives: some `k`-derivation of `F` takes prescribed values on the basis. -/
theorem exists_derivation_of_isTranscendenceBasis {ι : Type*} {x : ι → F}
    (hx : IsTranscendenceBasis k x) (f : ι → F) :
    ∃ D : Derivation k F F, ∀ i, D (x i) = f i := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) F := hx.isAlgebraic_field
  have : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range x)) F :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range x))
      (IntermediateField.adjoin k (Set.range x)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (Algebra.adjoin k (Set.range x)) F :=
    .comp _ (IntermediateField.adjoin k (Set.range x)) _
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale k (Algebra.adjoin k (Set.range x)) F
  let : Algebra (MvPolynomial ι k) F := (MvPolynomial.aeval x).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) F := .of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  let D₀ : Derivation k (Algebra.adjoin k (Set.range x)) F :=
    Derivation.mk' ((MvPolynomial.mkDerivation k f).toLinearMap ∘ₗ
      hx.1.aevalEquiv.symm.toLinearMap) fun a b => by
        have he (a : Algebra.adjoin k (Set.range x)) (m : F) :
            hx.1.aevalEquiv.symm a • m = a • m := by
          have := hx.1.algebraMap_aevalEquiv (hx.1.aevalEquiv.symm a)
          rw [AlgEquiv.apply_symm_apply] at this
          rw [Algebra.smul_def, Algebra.smul_def, this]
          rfl
        simp [Derivation.leibniz, he]
  have hD₀ (i : ι) : D₀ ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = f i := by
    have hi : hx.1.aevalEquiv.symm ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = MvPolynomial.X i := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext
        ((hx.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X (R := k) x i)).symm
    change MvPolynomial.mkDerivation k f (hx.1.aevalEquiv.symm _) = _
    rw [hi, MvPolynomial.mkDerivation_X]
  refine ⟨(h.lift D₀.liftKaehlerDifferential).compDer (KaehlerDifferential.D k F), fun i => ?_⟩
  have e := h.lift_eq D₀.liftKaehlerDifferential
    (KaehlerDifferential.D k _ ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, hD₀] at e
  exact e

/-- A field `F` of characteristic zero with a derivation `D` of which every `k`-derivation is a
multiple, `ξ = ξ(t) D` with `D(t) = 1`, is algebraic over `k[t]`. -/
theorem isAlgebraic_adjoin_of_derivation (t : F) (D : Derivation k F F) (hD : D t = 1)
    (h : ∀ ξ : Derivation k F F, ξ = ξ t • D) : Algebra.IsAlgebraic (Algebra.adjoin k {t}) F := by
  have : CharZero k := (algebraMap k F).charZero
  have ht : Transcendental k t := fun hta => by
    have hs : (minpoly k t).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hta.isIntegral)
    have h0 := Derivation.map_aeval (R := k) D (minpoly k t) t
    rw [minpoly.aeval, map_zero, hD, smul_eq_mul, mul_one] at h0
    exact hs.aeval_derivative_ne_zero (minpoly.aeval k t) h0.symm
  obtain ⟨B, htB, hB⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {t})
    (by simpa using ht)
  have hBt : B = {t} := by
    refine Set.Subset.antisymm (fun b hb => ?_) htB
    by_contra hbt
    classical
    obtain ⟨ξ, hξ⟩ := exists_derivation_of_isTranscendenceBasis hB fun y => if y.1 = t then 0 else 1
    have h0 : ξ t = 0 := by simpa using hξ ⟨t, htB rfl⟩
    have h1 : ξ b = 1 := by simpa [show b ≠ t from hbt] using hξ ⟨b, hb⟩
    rw [h ξ, h0, zero_smul] at h1
    exact zero_ne_one h1
  subst hBt
  have := hB.isAlgebraic
  rwa [Subtype.range_coe] at this

end

/-- The punctured disc `Spec k⸨t⸩` over a countable field of characteristic zero has no coordinate
of which every derivation is a multiple: `k⸨t⸩` is uncountable, so it is not algebraic over `k(t)`. -/
theorem isEmpty_curveCoordinate_laurentSeries (k : Type*) [Field k] [CharZero k] [Countable k] :
    IsEmpty (AlgebraicGeometry.CurveCoordinate k (LaurentSeries k)) := by
  refine ⟨fun c => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  have := isAlgebraic_adjoin_of_derivation c.coord c.deriv c.deriv_coord c.eq_smul_deriv
  have h1 : #(Algebra.adjoin k {c.coord}) ≤ ℵ₀ :=
    (Algebra.cardinalMk_adjoin_le k {c.coord}).trans (by simp)
  have h2 : #(LaurentSeries k) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin k {c.coord}) _).trans (by simp [h1])
  have h3 : Countable (LaurentSeries k) := mk_le_aleph0_iff.1 h2
  have h4 : Function.Injective fun s : Set ℕ =>
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk (s.indicator 1)) := fun s s' h => by
    have := HahnSeries.ofPowerSeries_injective h
    refine Set.ext fun n => ?_
    have hn := congrArg (PowerSeries.coeff n) this
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hn
    by_cases h : n ∈ s <;> by_cases h' : n ∈ s' <;> simp_all
  have := h4.countable
  obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective f hf

end ComplementaryLemmas
