/-
Normalised states of two gauge fixings from their sums over graphs.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# The torsion and the bases in a change of gauge fixing

The normalised states of two gauge fixings in one system of coordinates are the torsion factor of
these times the sums over graphs in the same classes, whatever bases the second is computed in.  So
they are equivalent up to sign as soon as these sums are.

## Main results

* `QuantisationTheory.BVBFV.eq_smul_transported`: a normalised state is the factor times the sum.
* `QuantisationTheory.BVBFV.areEquivalentUpToSign_of_sums`: the reduction.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι} {c : ResidualBases gf} {c' : ResidualBases gf'}

/-- **A normalised state is the torsion factor times the sum over graphs in the transported
bases.** -/
theorem eq_smul_transported {Ψ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsNormalisedFeynmanState V c c' Ψ) :
    ∃ (e : ℤ) (z : ℂ), IsTorsionFactor c (Fintype.card ι) (HahnSeries.single e z) ∧
      Ψ = constantCoefficient z e • feynmanState V (transportedBases c gf').gaugeData P.orientation
        P.boundaryOrientation := by
  obtain ⟨e, z, ht, rfl⟩ := h
  exact ⟨e, z, ht, congrArg _ (comap_transition_feynmanState_transported c c' V)⟩

/-- **States equivalent up to sign give equivalent normalised states**: the torsion factor is that
of the coordinates of `c` on both sides. -/
theorem areEquivalentUpToSign_of_sums {S : Set StateRing}
    (h : AreEquivalentUpToSign c gf' V S
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation)
      (feynmanState V (transportedBases c gf').gaugeData P.orientation P.boundaryOrientation))
    {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsNormalisedFeynmanState V c c Ψ) (hΨ' : IsNormalisedFeynmanState V c c' Ψ') :
    AreEquivalentUpToSign c gf' V S Ψ Ψ' := by
  obtain ⟨e, z, ht, rfl⟩ := hΨ
  rw [comap_transition_feynmanState c c rfl rfl rfl
    (feynmanStateConverges (ResidualSpace.ofBases c) V)]
  obtain ⟨e', z', ht', rfl⟩ := eq_smul_transported hΨ'
  obtain ⟨ε, u, ξ, hε, hu, hS, hξ, hξw, hξd, he⟩ := h
  have hκ : constantCoefficient z' e' = constantCoefficient z e := by
    have heq : HahnSeries.single e' z' = HahnSeries.single e z := by
      rw [torsionFactor_change c c ht ht', basisFactor_self, one_pow, Complex.ofReal_one,
        HahnSeries.single_zero_one, one_mul]
    rcases eq_or_ne e' e with rfl | hne
    · rw [HahnSeries.single_injective _ heq]
    · obtain rfl : z' = 0 := by
        simpa [HahnSeries.coeff_single_of_ne hne] using
          congrArg (fun s : LaurentSeries ℂ => s.coeff e') heq
      obtain rfl : z = 0 := by
        simpa using (congrArg (fun s : LaurentSeries ℂ => s.coeff e) heq).symm
      simp [constantCoefficient, hbarMonomial]
  rw [hκ]
  set a := constantCoefficient z e
  have hdeg := (ResidualSpace.ofBases c).deg_le
  refine ⟨ε, u, a • ξ, hε, hu, hS, Submodule.smul_mem _ a hξ, ?_, fun l hl => ?_, ?_⟩
  · intro pre post inA v w x y q α
    exact (congrArg (a * ·) (hξw pre post inA v w x y q α)).trans (mul_left_comm a _ _)
  · exact (congrArg (a * ·) (hξd l hl)).trans (mul_zero a)
  · rw [StateScaling.extendToResidual_smul hu a
        (feynmanState_mem_formalFunctionals hdeg
          (feynmanStateConverges (ResidualSpace.ofBases c) V))
        (isWordSymmetric_feynmanState V c.gaugeData hdeg P.orientation P.boundaryOrientation),
      StateScaling.masterOperator_smul, ← he, smul_sub]
    exact congrArg₂ (· - ·) (funext fun l => mul_left_comm ε a _) rfl

end QuantisationTheory.BVBFV

end
