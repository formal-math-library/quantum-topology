import Canon.AlgebraicSet.PurePart
import Canon.Lemmas.AlgebraicSet.PlaneCurve
import Canon.Lemmas.RingTheory.Jacobian.PointDimension
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Irreducible hypersurfaces

A non-zero polynomial with a zero in affine space of dimension `d + 1` has a coordinate ring of
dimension `d`. Over an algebraically closed field a set that lies in an irreducible hypersurface and
contains a non-empty open part of it has that hypersurface as its part of dimension `d`, and a
square-free polynomial with that zero set is a multiple of the equation by a constant.
-/

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] {f : MvPolynomial σ K} {d : ℕ}

/-- A non-zero polynomial with a zero in affine space of dimension `d + 1` has a coordinate ring of
dimension `d`. -/
theorem ringKrullDim_quotient_span_singleton (hd : Fintype.card σ = d + 1) (hf : f ≠ 0)
    {x : σ → K} (hx : aeval x f = 0) :
    ringKrullDim (MvPolynomial σ K ⧸ Ideal.span {f}) = (d : ℕ) := by
  have hdim : ringKrullDim (MvPolynomial σ K) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, hd, zero_add]
  have hle := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [hdim] at hle
  have hge := Ideal.height_le_ringKrullDim_quotient_add_one
    ((mem_vanishingIdeal_singleton_iff x f).2 hx)
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height (vanishingIdeal K {x})
    (Localization.AtPrime (vanishingIdeal K {x})),
    ringKrullDim_localization_vanishingIdeal_singleton, hd] at hge
  generalize ringKrullDim (MvPolynomial σ K ⧸ Ideal.span {f}) = e at hle hge
  induction e using WithBot.recBotCoe with
  | bot => simp at hge
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd (top_le_iff.1 (WithBot.coe_le_coe.1 hle)) (ENat.natCast_ne_top _)
    | coe n =>
      have h1 : n + 1 ≤ d + 1 := by exact_mod_cast hle
      have h2 : d + 1 ≤ n + 1 := by exact_mod_cast hge
      rw [show n = d by omega]
      rfl

variable [IsAlgClosed K]

/-- A set in an irreducible hypersurface that contains the points of it outside another
hypersurface has the same vanishing ideal. -/
theorem vanishingIdeal_eq_span_singleton {g : MvPolynomial σ K} (hf : Prime f) (hg : ¬ f ∣ g)
    {V : Set (σ → K)} (hV : ∀ x ∈ V, aeval x f = 0)
    (hV' : ∀ x, aeval x f = 0 → aeval x g ≠ 0 → x ∈ V) :
    vanishingIdeal K V = Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  refine le_antisymm (fun h hh => ?_) (Ideal.span_le.2 (Set.singleton_subset_iff.2 hV))
  have hm : h * g ∈ vanishingIdeal K (zeroLocus K (Ideal.span {f})) := by
    intro x hx
    by_cases h0 : aeval x g = 0
    · rw [map_mul, h0, mul_zero]
    · rw [map_mul, hh x (hV' x (hx f (Ideal.mem_span_singleton_self f)) h0), zero_mul]
  rw [vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hm
  exact (hp.mem_or_mem hm).resolve_right fun h => hg (Ideal.mem_span_singleton.1 h)

/-- A set in an irreducible hypersurface that contains a non-empty open part of it has the
hypersurface as its part of that dimension. -/
theorem purePart_eq_zeroLocus_span_singleton (hd : Fintype.card σ = d + 1)
    {g : MvPolynomial σ K} (hf : Prime f) {x₀ : σ → K} (hx₀ : aeval x₀ f = 0)
    (hg₀ : aeval x₀ g ≠ 0) {V : Set (σ → K)} (hV : ∀ x ∈ V, aeval x f = 0)
    (hV' : ∀ x, aeval x f = 0 → aeval x g ≠ 0 → x ∈ V) :
    purePart K d V = zeroLocus K (Ideal.span {f}) := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hg : ¬ f ∣ g := by
    rintro ⟨k, rfl⟩
    exact hg₀ (by rw [map_mul, hx₀, zero_mul])
  rw [purePart, vanishingIdeal_eq_span_singleton hf hg hV hV',
    Ideal.minimalPrimes_eq_subsingleton_self]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun P hP => ?_) fun x hx => ?_
  · rw [show P = _ from hP.1]
  · exact Set.mem_biUnion (x := Ideal.span {f})
      ⟨rfl, ringKrullDim_quotient_span_singleton hd hf.ne_zero hx₀⟩ hx

/-- A square-free polynomial with the zero set of an irreducible one is a constant times it. -/
theorem exists_eq_C_mul_of_zeroLocus_eq {A : MvPolynomial σ K} (hf : Prime f) (hA : Squarefree A)
    (h : zeroLocus K (Ideal.span {A}) = zeroLocus K (Ideal.span {f})) : ∃ c, A = C c * f := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have h1 := congrArg (vanishingIdeal K) h
  rw [vanishingIdeal_zeroLocus_eq_radical, vanishingIdeal_zeroLocus_eq_radical, hp.radical,
    Ideal.radical_eq_iff.2 ((isRadical_iff_span_singleton).1 hA.isRadical)] at h1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h1.symm
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  exact ⟨c, by rw [← hu, hc, mul_comm]⟩

end MvPolynomial
