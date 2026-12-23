/-
A reduced affine algebraic group over an algebraically closed field is smooth.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Smoothness of affine algebraic groups in characteristic zero

The smooth locus of a reduced algebra of finite type over a perfect field is open and contains
the minimal primes, so it has a closed point; translations carry it to every closed point.

## Main results

* `HopfAlgebra.smooth_of_isReduced`: a reduced Hopf algebra of finite type over an algebraically
  closed field is smooth.
* `HopfAlgebra.smooth_of_charZero`: in characteristic zero every one is.
-/

noncomputable section

open WithConv

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H]

/-- A minimal prime of a reduced algebra of finite type over a perfect field is a smooth point. -/
theorem isSmoothAt_of_mem_minimalPrimes [Algebra k H] [PerfectField k] [Algebra.FiniteType k H]
    [IsReduced H] (p : Ideal H) [p.IsPrime] (hp : p ∈ minimalPrimes H) :
    Algebra.IsSmoothAt k p := by
  have : IsReduced (Localization.AtPrime p) :=
    isReduced_localizationPreserves p.primeCompl _ inferInstance
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime p) = ⊥ := by
    have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p
      ⊥ hp
    rw [Ideal.map_bot, IsLocalization.AtPrime.map_eq_maximalIdeal p] at h
    rw [← h]
    exact nilradical_eq_zero _
  let _ : Field (Localization.AtPrime p) := (IsLocalRing.isField_iff_maximalIdeal_eq.2 hmax).toField
  have : Algebra.EssFiniteType k (Localization.AtPrime p) := .comp k H _
  exact Algebra.FormallySmooth.of_perfectField

/-- An automorphism carries smooth points to smooth points. -/
theorem isSmoothAt_comap_of_algEquiv [Algebra k H] (e : H ≃ₐ[k] H) (p q : Ideal H) [p.IsPrime]
    [q.IsPrime] (h : q.comap e = p) [Algebra.IsSmoothAt k q] : Algebra.IsSmoothAt k p := by
  refine Algebra.FormallySmooth.of_equiv (A := Localization.AtPrime q) ?_
  refine (IsLocalization.algEquivOfAlgEquiv (M := p.primeCompl) (T := q.primeCompl)
    (Localization.AtPrime p) (Localization.AtPrime q) e ?_).symm
  ext x
  simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, ← h]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨e.symm x, by simpa using hx, by simp⟩⟩

variable [HopfAlgebra k H] [Algebra.FiniteType k H] [IsAlgClosed k]

/-- Left translation as an automorphism of the functions. -/
def leftShiftEquiv (g : H →ₐ[k] k) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (leftShift g) (leftShift (pointInv g))
    (by rw [leftShift_comp_leftShift, toConv_pointInv, inv_mul_cancel, leftShift_one])
    (by rw [leftShift_comp_leftShift, toConv_pointInv, mul_inv_cancel, leftShift_one])

/-- A reduced affine algebraic group over an algebraically closed field is smooth. -/
theorem smooth_of_isReduced [CharZero k] [IsReduced H] : Algebra.Smooth k H := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Algebra.FinitePresentation k H :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k) (B := H)
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 ?_, inferInstance⟩
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal H)) bot_ne_top
  have : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have hne : (Algebra.smoothLocus k H).Nonempty :=
    ⟨⟨p, ‹_›⟩, isSmoothAt_of_mem_minimalPrimes p hp⟩
  by_contra hU
  have hclosed : IsClosed (Algebra.smoothLocus k H)ᶜ := Algebra.isOpen_smoothLocus.isClosed_compl
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.2 hU)
    hclosed.isLocallyClosed
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hne
    Algebra.isOpen_smoothLocus.isLocallyClosed
  rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hxc hyc
  obtain ⟨g, hg⟩ := exists_point_ker_eq (k := k) x.asIdeal
  obtain ⟨h, hh⟩ := exists_point_ker_eq (k := k) y.asIdeal
  let e := leftShiftEquiv (toConv g * (toConv h)⁻¹).ofConv
  refine hx ?_
  have : Algebra.IsSmoothAt k y.asIdeal := hy
  refine isSmoothAt_comap_of_algEquiv e _ y.asIdeal ?_
  ext f
  rw [Ideal.mem_comap, ← hg, ← hh, RingHom.mem_ker, RingHom.mem_ker]
  change h (leftShift _ f) = 0 ↔ g f = 0
  rw [apply_leftShift, toConv_ofConv, inv_mul_cancel_right, ofConv_toConv]

/-- In characteristic zero every Hopf algebra of finite type over `k = k̄` is smooth. -/
theorem smooth_of_charZero [CharZero k] : Algebra.Smooth k H :=
  have : IsReduced H := isReduced_of_charZero (k := k)
  smooth_of_isReduced

end HopfAlgebra
