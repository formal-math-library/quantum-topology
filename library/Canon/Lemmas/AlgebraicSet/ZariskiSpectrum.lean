/-
The Zariski topology of affine space is that of the spectrum of the polynomial ring.
-/
import Canon.AffineVariety.Zariski
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Affine space in the spectrum of the polynomial ring

A point `x` of the affine space `σ → k` gives the prime ideal of the polynomials that vanish at
`x`, a point of the spectrum of `k[σ]`.

## Main statements

* `AffineVariety.isEmbedding_pointToPoint`: affine space with its Zariski topology is a subspace of
  the spectrum.
* `AffineVariety.range_pointToPoint`: over an algebraically closed field it consists of the maximal
  ideals.
-/

open Topology MvPolynomial

namespace AffineVariety

variable {k : Type*} [Field k] {σ : Type*}

/-- **Affine space with its Zariski topology is a subspace of the spectrum** of the polynomial ring:
`x` goes to the ideal of the polynomials that vanish at `x`. -/
theorem isEmbedding_pointToPoint : @IsEmbedding _ _ (zariskiTopology k σ) _
    (pointToPoint : (σ → k) → PrimeSpectrum (MvPolynomial σ k)) := by
  let _ := zariskiTopology k σ
  have h (S : Set (MvPolynomial σ k)) : pointToPoint ⁻¹' PrimeSpectrum.zeroLocus S =
      {x : σ → k | ∀ p ∈ S, eval x p = 0} := by
    ext x
    exact forall₂_congr fun p _ => by simp [pointToPoint]
  refine ⟨⟨TopologicalSpace.ext_isClosed fun V => ?_⟩, fun x y hxy => funext fun i => ?_⟩
  · rw [isClosed_iff_isAlgebraicSet, isClosed_induced_iff]
    constructor
    · rintro ⟨S, rfl⟩
      exact ⟨_, PrimeSpectrum.isClosed_zeroLocus S, h S⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus T).1 hT
      exact ⟨S, h S⟩
  · have : X i - C (x i) ∈ (pointToPoint y : PrimeSpectrum (MvPolynomial σ k)).asIdeal :=
      hxy ▸ by simp [pointToPoint]
    simpa [pointToPoint, sub_eq_zero, eq_comm] using this

/-- Over an algebraically closed field the points of affine space are the maximal ideals. -/
theorem range_pointToPoint [IsAlgClosed k] [Finite σ] :
    Set.range (pointToPoint : (σ → k) → PrimeSpectrum (MvPolynomial σ k)) =
      {p | p.asIdeal.IsMaximal} := by
  ext p
  simp only [Set.mem_range, Set.mem_ofPred_eq, isMaximal_iff_eq_vanishingIdeal_singleton,
    PrimeSpectrum.ext_iff, pointToPoint, eq_comm]

end AffineVariety
