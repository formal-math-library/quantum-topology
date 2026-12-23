/-
The double branched cover of a twist knot with square determinant.
-/
import Canon.Bridge.Proofs.Knot.DoubleTwist
import Canon.Bridge.Proofs.Knot.TwoBridgeCover
import Canon.Bridge.Proofs.QHolonomic.TwoBridgeNames
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.BranchedCover.RootDoubleCover
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# The double branched cover of a twist knot with square determinant

The twist knot with `n = k (k + 1)` is drawn by the rational tangle of the fraction with
denominator `(2 k + 1)²`, so it is the two-bridge knot `b((2 k + 1)², 2)` and the lens space
`L((2 k + 1)², 2)` is a double covering of the sphere branched along it.  A homeomorphism of this
lens space with the double root cover is replaced by a diffeomorphism, so the root cover is the
quotient of the sphere of `ℂ²` by a local diffeomorphism.

## Main results

* `Knot.IsDoubleTwist.exists_isDoubleBranchedCover_lensSpace`.
* `Knot.IsDoubleTwist.exists_lensCovering`.
-/

open scoped Manifold ContDiff
open Metric Set Topology

noncomputable section

attribute [local instance] Manifold3.ComplexSphere.fact_finrank_real

namespace Knot.IsDoubleTwist

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k : ℕ}

/-- **The lens space `L((2k+1)², 2)` doubly covers the sphere along a knot isotopic to the twist
knot.** -/
theorem exists_isDoubleBranchedCover_lensSpace
    (h : IsDoubleTwist (-2) (2 * ((k : ℤ) * (k + 1))) K) (hk : 1 ≤ k) :
    ∃ (K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (π : Manifold3.LensSpace ((2 * k + 1) ^ 2) 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      K.IsotopicB K' ∧ Manifold3.IsDoubleBranchedCover π K'.carrier := by
  obtain ⟨L, hKL, hL⟩ := h.exists_knot_isotopicB_toSphere
  have hN : 1 - (-2) * (2 * ((k : ℤ) * (k + 1))) = (((2 * k + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast
    ring
  have htype : L.toPeriodOneKnot.1.IsTwoBridgeOfType ((2 * k + 1) ^ 2) 2 := by
    refine ⟨[0, -2, -(2 * ((k : ℤ) * (k + 1)))], hL, .inl ⟨?_, .inr ?_⟩⟩
    · rw [Canon.CharacterVariety.DoubleTwist.continuedFractionPair_eq, hN]
    · rw [Canon.CharacterVariety.DoubleTwist.continuedFractionPair_eq]
      exact ⟨-1, by push_cast; ring⟩
  obtain ⟨-, K₀, hLK₀, -, π, hπ⟩ := isTwoBridge_toSphere_of_isTwoBridgeOfType
    (Nat.one_lt_pow two_ne_zero (by omega)) ((odd_two_mul_add_one k).pow) htype
  exact ⟨K₀.toSphere, π, hKL.trans hLK₀, hπ⟩

/-- **The double root cover of the twist knot is the quotient of the sphere of `ℂ²` with the
fibres of the lens space**, by a local diffeomorphism. -/
theorem exists_lensCovering (h : IsDoubleTwist (-2) (2 * ((k : ℤ) * (k + 1))) K) (hk : 1 ≤ k)
    (C : CutOut K) :
    ∃ π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → C.rootCover 2,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π ∧ Function.Surjective π ∧
      ∀ x y, π x = π y ↔ Manifold3.LensSpace.mk ((2 * k + 1) ^ 2) 2 x =
        Manifold3.LensSpace.mk ((2 * k + 1) ^ 2) 2 y := by
  have hN : 0 < (2 * k + 1) ^ 2 := by positivity
  have hq : IsCoprime (((2 * k + 1) ^ 2 : ℕ) : ℤ) 2 := by
    rw [Nat.cast_pow]
    exact (show IsCoprime ((2 * k + 1 : ℕ) : ℤ) 2 from ⟨1, -k, by push_cast; ring⟩).pow_left
  obtain ⟨cs, hMf, hmk⟩ := Manifold3.LensSpace.exists_chartedSpace_isManifold_smooth _ hN 2 hq
  let := cs
  have := hMf
  have hquot : IsQuotientMap (Manifold3.LensSpace.mk ((2 * k + 1) ^ 2) 2) :=
    isQuotientMap_quotient_mk'
  have hfib := Manifold3.LensSpace.mk_eq_mk_iff ((2 * k + 1) ^ 2) 2
  have : T2Space (Manifold3.LensSpace ((2 * k + 1) ^ 2) 2) :=
    Manifold3.ComplexSphere.t2Space_of_cyclic hquot (Circle.exp_two_pi_div_pow_self _) hN hfib
  have : SecondCountableTopology (Manifold3.LensSpace ((2 * k + 1) ^ 2) 2) :=
    hquot.secondCountableTopology (Manifold3.ComplexSphere.isOpenMap_of_cyclic hquot hfib)
  obtain ⟨K', π, hKK', hπ⟩ := h.exists_isDoubleBranchedCover_lensSpace hk
  obtain ⟨e⟩ := Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic hKK'
    C.isDoubleBranchedCover_proj hπ
  obtain ⟨Ψ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e.symm
  exact ⟨Ψ ∘ Manifold3.LensSpace.mk _ 2,
    fun x => (hmk x).comp (K := 𝓡 3) (P := ↥(C.rootCover 2)) (Ψ.isLocalDiffeomorph _),
    Ψ.surjective.comp hquot.surjective, fun x y => Ψ.injective.eq_iff⟩

end Knot.IsDoubleTwist
