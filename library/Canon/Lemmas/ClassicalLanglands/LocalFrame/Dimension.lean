import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ComponentInequality
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ComponentDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.KaehlerTrdeg
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The symbol algebra of coordinates

A smooth algebra with `n` coordinates has dimension `n` on each component, so its symbol algebra
is regular and every prime `P` has height plus dimension `2 n`. This makes the componentwise
inequality for characteristic varieties unconditional.
-/

noncomputable section

universe u w

open MvPolynomial

namespace Ideal

/-- If a prime lies in every prime below `P`, the quotient by it keeps the height of `P`. -/
theorem height_map_quotientMk_of_forall_le {R : Type*} [CommRing R] {q P : Ideal R} [P.IsPrime]
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≤ P → q ≤ Q) :
    (P.map (Ideal.Quotient.mk q)).height = P.height := by
  have hqP : q ≤ P := h P ‹_› le_rfl
  let P' : PrimeSpectrum (R ⧸ q) := ⟨P.map (Ideal.Quotient.mk q),
    Ideal.isPrime_map_quotientMk_of_isPrime hqP⟩
  have hP' : P'.asIdeal.comap (Ideal.Quotient.mk q) = P := by
    simp [P', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, hqP]
  let e : Set.Iic P' ≃o Set.Iic (⟨P, ‹_›⟩ : PrimeSpectrum R) :=
    { toFun := fun Q => ⟨PrimeSpectrum.comap (Ideal.Quotient.mk q) Q.1,
        show Q.1.asIdeal.comap _ ≤ P from (Ideal.comap_mono Q.2).trans hP'.le⟩
      invFun := fun Q => ⟨⟨Q.1.asIdeal.map (Ideal.Quotient.mk q),
        Ideal.isPrime_map_quotientMk_of_isPrime (h _ Q.1.2 Q.2)⟩, Ideal.map_mono Q.2⟩
      left_inv := fun Q => Subtype.ext (PrimeSpectrum.ext
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _))
      right_inv := fun Q => Subtype.ext (PrimeSpectrum.ext (by
        simp [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, h _ Q.1.2 Q.2]))
      map_rel_iff' := fun {Q₁ Q₂} => ⟨fun hQ => by
        have := Ideal.map_mono (f := Ideal.Quotient.mk q) hQ
        simpa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] using this,
        fun hQ => Ideal.comap_mono hQ⟩ }
  have hd := Order.krullDim_eq_of_orderIso e
  rw [← Order.height_eq_krullDim_Iic, ← Order.height_eq_krullDim_Iic] at hd
  exact (PrimeSpectrum.height_eq_orderHeight P').trans
    ((WithBot.coe_eq_coe.1 hd).trans (PrimeSpectrum.height_eq_orderHeight ⟨P, ‹_›⟩).symm)

end Ideal

namespace DerivedGeometry.CoordinateSystem

theorem isPrime_map_C {R σ : Type*} [CommRing R] {q : Ideal R} (hq : q.IsPrime) :
    (q.map (C : R →+* MvPolynomial σ R)).IsPrime := by
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (MvPolynomial.quotientEquivQuotientMvPolynomial q).symm.toRingEquiv.toMulEquiv.isDomain _

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  {n : ℕ} (c : CoordinateSystem k A (Fin n))

include c in
/-- In a polynomial ring in `m` variables over a smooth algebra with `n` coordinates the height
and the dimension of the quotient of a prime add up to `n + m`. -/
theorem height_add_ringKrullDim_quotient_mvPolynomial {m : ℕ}
    (P : Ideal (MvPolynomial (Fin m) A)) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin m) A ⧸ P) = (n + m : ℕ) := by
  let S := MvPolynomial (Fin m) A
  have : IsRegularRing A := (Algebra.smooth_iff_isRegularRing k A).1 inferInstance
  let L := Localization.AtPrime P
  have : IsDomain L := IsRegularLocalRing.isDomain L
  let q₀ : Ideal S := RingHom.ker (algebraMap S L)
  have : q₀.IsPrime := RingHom.ker_isPrime _
  have hmin : ∀ Q : Ideal S, Q.IsPrime → Q ≤ P → q₀ ≤ Q := fun Q hQ hQP x hx => by
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L x).1 hx
    exact (hQ.mem_or_mem (show s * x ∈ Q by rw [hsx]; exact zero_mem _)).resolve_left
      fun h => hs (hQP h)
  have hq₀P : q₀ ≤ P := hmin P ‹_› le_rfl
  let q : Ideal A := q₀.comap C
  have hmap : q.map C = q₀ :=
    le_antisymm Ideal.map_comap_le
      (hmin _ (isPrime_map_C inferInstance)
        (Ideal.map_comap_le.trans hq₀P))
  have hq : q ∈ minimalPrimes A := by
    refine ⟨⟨inferInstance, bot_le⟩, fun q' hq' hle => ?_⟩
    have := hq'.1
    have h1 : q'.map C ≤ q₀ := (Ideal.map_mono hle).trans hmap.le
    have h2 := hmin (q'.map C) (isPrime_map_C this) (h1.trans hq₀P)
    refine (Ideal.comap_mono (f := C) h2).trans fun x hx => ?_
    have := MvPolynomial.mem_map_C_iff.1 (Ideal.mem_comap.1 hx) 0
    simpa using this
  have hdim : ringKrullDim (S ⧸ q₀) = (n + m : ℕ) := by
    rw [← hmap, ← ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.quotientEquivQuotientMvPolynomial q).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      c.ringKrullDim_quotient_minimalPrime hq]
    simp
  have : (P.map (Ideal.Quotient.mk q₀)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hq₀P
  rw [← hdim, ← Ideal.height_map_quotientMk_of_forall_le hmin,
    ← Algebra.FiniteType.height_add_ringKrullDim_quotient k (A := S ⧸ q₀)
      (P.map (Ideal.Quotient.mk q₀)),
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hq₀P)]

/-- **Bernstein's inequality.** For a good filtration of a module over the differential
operators, every component of the characteristic variety has dimension at least `n`. -/
theorem le_ringKrullDim_quotient_of_mem_minimalPrimes {M : Type w} [AddCommGroup M]
    [Module (differentialOperators k A) M] {G : c.differentialFrame.Filtration M} (hG : G.IsGood)
    {P : Ideal (MvPolynomial (Fin n) A)}
    (hP : P ∈ (Module.annihilator (MvPolynomial (Fin n) A) G.Gr).minimalPrimes) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) A ⧸ P) := by
  have : IsRegularRing A := (Algebra.smooth_iff_isRegularRing k A).1 inferInstance
  have := Ideal.IsMinimalPrime.isPrime hP
  exact c.differentialFrame.le_ringKrullDim_quotient_of_mem_minimalPrimes
    ⟨fun i r => (c.deriv i).map_algebraMap r, c.span_range_deriv⟩ (fun Q _ => inferInstance)
    (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q) hG hP

end DerivedGeometry.CoordinateSystem
