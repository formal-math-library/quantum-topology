/-
The functions on a curve that are regular wherever a given function is.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.ClassicalLanglands.CurveField.ValuationRing

/-!
# The functions regular wherever a given function is

Let `K` be a function field of one variable over an algebraically closed field `k` and `t` an
element of `K`. The elements of `K` that are regular at every place where `t` is regular form the
integral closure of `k[t]`. If `K` is separable over `k(t)`, they form a Dedekind domain with field
of fractions `K`, finite over `k[t]`.

## Main results

* `Checks.SmoothModel.isIntegral_iff_mem_finiteRing`.
* `Checks.SmoothModel.isDedekindDomain_finiteRing`.
-/

open Polynomial IntermediateField AlgebraicSet CurveField

namespace Checks.SmoothModel

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The functions regular wherever `t` is. -/
abbrev finiteRing (t : K) : Subalgebra k K :=
  regularOn {x : Place k K | t ∈ x.ring}

variable (k) in
/-- The function `t` itself. -/
abbrev finiteRing.coord (t : K) : finiteRing k t :=
  ⟨t, fun _ hx => hx⟩

variable [IsAlgClosed k] [IsCurveField k K] {t : K}

/-- The functions regular wherever `t` is form the integral closure of the polynomials in `t`. -/
theorem isIntegral_iff_mem_finiteRing (g : K) :
    letI := (aeval t : k[X] →ₐ[k] K).toRingHom.toAlgebra
    IsIntegral k[X] g ↔ g ∈ finiteRing k t := by
  let _ : Algebra k[X] K := (aeval t : k[X] →ₐ[k] K).toRingHom.toAlgebra
  refine Iff.trans ?_ (mem_integralClosure_iff (k := k) (t := t) (g := g))
  let φ : k[X] →ₐ[k] Algebra.adjoin k {t} :=
    (aeval t).codRestrict _ fun p => aeval_mem_adjoin_singleton k t
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval k t).le y.2
    exact ⟨p, Subtype.ext hp⟩
  let _ : Algebra k[X] (Algebra.adjoin k {t}) := φ.toRingHom.toAlgebra
  have : IsScalarTower k[X] (Algebra.adjoin k {t}) K := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral k[X] (Algebra.adjoin k {t}) := Algebra.isIntegral_of_surjective hφ
  exact ⟨fun h => h.tower_top, fun h => isIntegral_trans (R := k[X]) g h⟩

/-- The functions regular wherever a separating element `t` is form a Dedekind domain with field of
fractions `K`, finite over the polynomials in `t`. -/
theorem isDedekindDomain_finiteRing (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ K] :
    IsDedekindDomain (finiteRing k t) ∧ IsFractionRing (finiteRing k t) K ∧
      (aeval (finiteRing.coord k t) : k[X] →ₐ[k] finiteRing k t).toRingHom.Finite := by
  let _ : Algebra k[X] K := (aeval t : k[X] →ₐ[k] K).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ :=
    (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ K := .of_algebraMap_eq fun p =>
    aeval_algHom_apply k⟮t⟯.val (AdjoinSimple.gen k t) p
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t ht).toRingEquiv)
        (RatFunc.algEquivOfTranscendental_algebraMap t ht))
  have := finiteDimensional_adjoin (k := k) ht
  let _ : Algebra k[X] (finiteRing k t) :=
    (aeval (finiteRing.coord k t) : k[X] →ₐ[k] finiteRing k t).toRingHom.toAlgebra
  have : IsScalarTower k[X] (finiteRing k t) K := .of_algebraMap_eq fun p =>
    aeval_algHom_apply (finiteRing k t).val (finiteRing.coord k t) p
  have : IsIntegralClosure (finiteRing k t) k[X] K :=
    { algebraMap_injective := Subtype.val_injective
      isIntegral_iff := fun {x} => (isIntegral_iff_mem_finiteRing x).trans
        ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩ }
  exact ⟨IsIntegralClosure.isDedekindDomain k[X] k⟮t⟯ K _,
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] k⟮t⟯ K _,
    IsIntegralClosure.finite k[X] k⟮t⟯ K (finiteRing k t)⟩

/-- A function regular wherever both `t` and its inverse are is, up to a power of `t`, regular
wherever `t` is. -/
theorem exists_pow_mul_mem_finiteRing {z : K} (ht : t ≠ 0)
    (hz : ∀ x : Place k K, t ∈ x.ring → t⁻¹ ∈ x.ring → z ∈ x.ring) :
    ∃ n : ℕ, t ^ n * z ∈ finiteRing k t := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, by simp⟩
  have hfin := finite_setOf_notMem (k := k) z
  refine ⟨∑ x ∈ hfin.toFinset, (ord x z).natAbs, fun x hx => ?_⟩
  by_cases hzx : z ∈ x.ring
  · exact mul_mem (pow_mem hx _) hzx
  · have h1 : t⁻¹ ∉ x.ring := fun h => hzx (hz x hx h)
    have h2 := ord_neg_of_notMem x h1
    rw [ord_inv] at h2
    refine mem_ring_of_ord_nonneg x ?_
    rw [ord_mul x (pow_ne_zero _ ht) hz0, ord_pow]
    have h3 : (ord x z).natAbs ≤ ∑ x ∈ hfin.toFinset, (ord x z).natAbs :=
      Finset.single_le_sum (f := fun x => (ord x z).natAbs) (fun _ _ => Nat.zero_le _)
        (hfin.mem_toFinset.2 hzx)
    nlinarith [abs_le.1 (Int.natCast_natAbs (ord x z) ▸ Int.ofNat_le.2 h3 : |ord x z| ≤ _)]

end Checks.SmoothModel
