import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nullstellensatz

/-!
# An integral element with one value over each general point

Over an algebraically closed field of characteristic zero, an element integral over an integrally
closed domain of finite type lies in that domain as soon as, over every point of a non-empty basic
open set, the adjoined algebra has at most one point. This is the algebra behind descending
symmetric functions along a proper surjective map to a normal variety.
-/

open Polynomial

universe u v w

namespace ClassicalLanglands.Picard

/-- An irreducible monic polynomial over an integrally closed domain of characteristic zero is
separable after inverting one non-zero element: a combination of it and of its derivative is a
non-zero constant. -/
theorem exists_combination_derivative {R : Type v} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] {p : R[X]} (hm : p.Monic) (hp : Irreducible p) :
    ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * p + v * derivative p = C D := by
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hirr : Irreducible (p.map (algebraMap R K)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.1 hp
  obtain ⟨u, v, huv⟩ := (hirr.separable : (p.map (algebraMap R K)).Separable)
  obtain ⟨a, ha, ha'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) u
  obtain ⟨b, hb, hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) v
  refine ⟨b • IsLocalization.integerNormalization (nonZeroDivisors R) u,
    a • IsLocalization.integerNormalization (nonZeroDivisors R) v, a * b,
    mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb), ?_⟩
  refine Polynomial.map_injective _ (IsFractionRing.injective R K) ?_
  rw [Algebra.smul_def] at ha' hb'
  simp only [smul_eq_C_mul, Polynomial.map_add, Polynomial.map_mul, map_C, ha', hb',
    ← derivative_map, map_mul]
  rw [Polynomial.algebraMap_apply]
  linear_combination (C (algebraMap R K a) * C (algebraMap R K b)) * huv

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type v} [CommRing R] [IsDomain R]
  [IsIntegrallyClosed R] [CharZero R] [Algebra k R] [Algebra.FiniteType k R]
  {S : Type w} [CommRing S] [IsDomain S] [Algebra R S]

omit [IsIntegrallyClosed R] [CharZero R] in
/-- A non-zero element of a domain of finite type does not vanish at some point. -/
theorem exists_algHom_ne_zero {c : R} (hc : c ≠ 0) : ∃ φ : R →ₐ[k] k, φ c ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, hm, hcm⟩ : ∃ m : Ideal R, m.IsMaximal ∧ c ∉ m := by
    by_contra! h
    refine hc ?_
    have hj : (⊥ : Ideal R).jacobson = ⊥ :=
      IsJacobsonRing.out inferInstance (Ideal.isPrime_bot (α := R)).isRadical
    rw [← Ideal.mem_bot, ← hj]
    exact Submodule.mem_sInf.2 fun m hm ↦ h m hm.2
  let := Ideal.Quotient.field m
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hbij : Function.Bijective (algebraMap k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨((AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m)) hbij).symm.toAlgHom).comp
    (Ideal.Quotient.mkₐ k m), fun h ↦ hcm ?_⟩
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

variable [Algebra k S] [IsScalarTower k R S] [Module.IsTorsionFree R S]

/-- An integral element with at most one value over each point of a non-empty basic open set
lies in the base. -/
theorem mem_range_of_unique_extension {a : S} (ha : IsIntegral R a) {h : R} (hh : h ≠ 0)
    (huniq : ∀ φ : R →ₐ[k] k, φ h ≠ 0 → ∀ ψ₁ ψ₂ : Algebra.adjoin R ({a} : Set S) →ₐ[k] k,
      (∀ r, ψ₁ (algebraMap R _ r) = φ r) → (∀ r, ψ₂ (algebraMap R _ r) = φ r) →
        ψ₁ ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ =
          ψ₂ ⟨a, Algebra.self_mem_adjoin_singleton R a⟩) :
    a ∈ (algebraMap R S).range := by
  set p := minpoly R a with hp
  have hm : p.Monic := minpoly.monic ha
  obtain ⟨u, v, D, hD, huv⟩ := exists_combination_derivative hm (minpoly.irreducible ha)
  obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero (k := k) (mul_ne_zero hh hD)
  rw [map_mul, ne_eq, mul_eq_zero, not_or] at hφ
  set q := p.map φ.toRingHom with hq
  have hsep : q.Separable := by
    refine ⟨C (φ D)⁻¹ * u.map φ.toRingHom, C (φ D)⁻¹ * v.map φ.toRingHom, ?_⟩
    have := congrArg (Polynomial.map φ.toRingHom) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at this
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← map_mul]
    simp [hφ.2]
  have hroots : ∀ x y : k, q.IsRoot x → q.IsRoot y → x = y := by
    have key : ∀ x : k, q.IsRoot x → ∃ ψ : Algebra.adjoin R ({a} : Set S) →ₐ[k] k,
        (∀ r, ψ (algebraMap R _ r) = φ r) ∧
          ψ ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ = x := by
      intro x hx
      let ψ₀ : AdjoinRoot p →ₐ[k] k := AdjoinRoot.liftAlgHom p φ x <| by
        rw [hq, IsRoot.def, eval_map] at hx
        exact hx
      let e := (minpoly.equivAdjoin ha).restrictScalars k
      refine ⟨ψ₀.comp e.symm.toAlgHom, fun r ↦ ?_, ?_⟩
      · have : e.symm (algebraMap R _ r) = AdjoinRoot.of p r := by
          apply e.injective
          rw [AlgEquiv.apply_symm_apply]
          exact ((minpoly.equivAdjoin ha).commutes r).symm
        rw [AlgHom.comp_apply]
        exact (congrArg ψ₀ this).trans (AdjoinRoot.liftAlgHom_of p φ x _ r)
      · have : e.symm ⟨a, Algebra.self_mem_adjoin_singleton R a⟩ = AdjoinRoot.root p := by
          apply e.injective
          rw [AlgEquiv.apply_symm_apply]
          exact Subtype.ext (by simp [e, p, AdjoinRoot.Minpoly.toAdjoin])
        rw [AlgHom.comp_apply]
        exact (congrArg ψ₀ this).trans (AdjoinRoot.liftAlgHom_root p φ x _)
    intro x y hx hy
    obtain ⟨ψ₁, h₁, rfl⟩ := key x hx
    obtain ⟨ψ₂, h₂, rfl⟩ := key y hy
    exact huniq φ hφ.1 ψ₁ ψ₂ h₁ h₂
  have hcard : q.natDegree ≤ 1 := by
    classical
    rw [(IsAlgClosed.splits q).natDegree_eq_card_roots,
      ← Multiset.toFinset_card_of_nodup (nodup_roots hsep)]
    refine Finset.card_le_one.2 fun x hx y hy ↦ hroots x y ?_ ?_
    · exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 hx)
    · exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 hy)
  rw [hq, hm.natDegree_map] at hcard
  have hdeg : p.natDegree = 1 := le_antisymm hcard (minpoly.natDegree_pos ha)
  have h0 := minpoly.aeval R a
  rw [← hp, hm.eq_X_add_C hdeg, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h0
  exact ⟨-p.coeff 0, by rw [map_neg, h0]⟩

end ClassicalLanglands.Picard
