/-
Coefficients of good paths from the orbit counts of a nearby path without discs of low index.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.StabilisationModels
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LowPersistence

/-!
# Coefficients from a path without discs of low index

The coefficient of the differential at a good path is the parity of the number of orbits of discs
of index one with the multiplicities of the exponent, and these numbers agree for two paths with
as many such discs in every class.

## Main results

* `FloerAnalysis.Link.LinkPointed.coeff_differential_eq_natCard`: the coefficient.
* `FloerAnalysis.Link.LinkPointed.natCard_indexOneOrbits_congr`: the comparison of two paths.

-/

open Set Metric HeegaardFloer MvPolynomial
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- A coefficient at a good path is the number of orbits of its exponent. -/
theorem coeff_differential_eq_natCard {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J)
    (hP : P.IsValid comp) (x y : P.D.Generator) (n : Fin k →₀ ℕ) :
    coeff n (P.differential J (Finsupp.single x 1) y) =
      (Nat.card (P.indexOneOrbits J x y n) : ZMod 2) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  rw [← natCard_discs_eq P J x y n]
  exact MinusDifferential.coeff_single_apply (hJ.finite_indexOneDiscs hP x y) n

/-- The orbits of an exponent are in bijection with those of another path that has as many,
finitely many, in each of its classes. -/
theorem natCard_indexOneOrbits_congr {J K : P.Path} {x y : P.D.Generator} {n : Fin k →₀ ℕ}
    (h : ∀ φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 →
      (∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ (n i)) →
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) K (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ).ncard) :
    Nat.card (P.indexOneOrbits K x y n) = Nat.card (P.indexOneOrbits J x y n) := by
  set Q := fun φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 =>
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 ∧
      ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ (n i)
  have hset : ∀ L : P.Path, P.indexOneOrbits L x y n =
      {O | ∃ φ, Q φ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) L
        (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 φ} := fun L =>
    Set.ext fun O => exists_congr fun φ => (and_assoc ..).symm
  obtain ⟨eJ⟩ := Stab.nonempty_sigma_equiv (J := J) Q
  obtain ⟨eK⟩ := Stab.nonempty_sigma_equiv (J := K) Q
  rw [hset, hset, ← Nat.card_congr eJ, ← Nat.card_congr eK]
  refine Nat.card_congr (Equiv.sigmaCongrRight fun φ => ?_)
  obtain ⟨hJ, hK, hc⟩ := h φ.1 φ.2.1 φ.2.2
  have := hJ.to_subtype
  have := hK.to_subtype
  exact (Finite.card_eq.1 (by simpa only [Nat.card_coe_set_eq] using hc)).some

end FloerAnalysis.Link.LinkPointed

end
