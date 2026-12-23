/-
Existence and uniqueness of the torsion half-density.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence

/-!
# The torsion half-density exists and is unique

The relative torsion changes with the basis of `H(M, ∂₁M)` by the square root of the Berezinian
of the corresponding change of dual bases, so `BVBFV.IsTorsionHalfDensity` fixes the value at
every basis made of dual classes (`BVBFV.IsTorsionHalfDensity.apply_eq`).  Hence there is at most
one torsion half-density (`BVBFV.IsTorsionHalfDensity.eq`), and there is one when a triangulation
of class `C¹` adapted to `∂₁M` is given (`BVBFV.exists_isTorsionHalfDensity_of_triangulation`).
-/

open scoped Manifold ContDiff
open Module Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ħ : ℝ}

/-- The torsions in two bases differ by the square root of the Berezinian. -/
theorem IsRelativeTorsion.sqrt_berezinian_mul {k : ℕ → ℕ}
    {hA hA' : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)}
    {hB hB' : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)}
    (h : IsDualClasses P hA hB) (h' : IsDualClasses P hA' hB')
    {e e' : GradedBasis (ResidualFields P)} (he : IsMadeOf (fun p => hA p) hB e)
    (he' : IsMadeOf (fun p => hA' p) hB' e') {t t' : ℝ} (ht : IsRelativeTorsion P hA t)
    (ht' : IsRelativeTorsion P hA' t') :
    |berezinian e e'| ^ (1 / 2 : ℝ) * t = t' := by
  obtain ⟨N₀, hN⟩ := ht.sq_eq_mul ht' fun _ hT _ => periodsAgree hT
  have hB2 : t' ^ 2 = |berezinian e e'| * t ^ 2 := by
    rw [hN _ (le_max_left N₀ (n + 2)), mul_comm, abs_berezinian_eq_of_isMadeOf h h' he he']
    congr 1
    rw [← Finset.prod_subset (Finset.range_mono (le_max_right N₀ (n + 2))) fun p _ hp => ?_]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Basis.det_apply, zpow_neg, ← inv_zpow, ← inv_pow]
      congr 2
      exact eq_inv_of_mul_eq_one_right (((hA p).det_mul_det (hA' p) (hA p)).trans (hA p).det_self)
    · rw [Finset.mem_range] at hp
      have := isEmpty_index_of_lt hA (show n + 1 < p by omega)
      simp
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq ht.pos.le, ← Real.sqrt_mul (abs_nonneg _), ← hB2,
    Real.sqrt_sq ht'.pos.le]

/-- **The value of a torsion half-density at every basis made of dual classes.** -/
theorem IsTorsionHalfDensity.apply_eq {T : GradedBasis (ResidualFields P) → ℂ}
    (hT : IsTorsionHalfDensity P ħ T) {k : ℕ → ℕ}
    {hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)}
    {hB : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)} (hdual : IsDualClasses P hA hB)
    {e : GradedBasis (ResidualFields P)} (he : IsMadeOf (fun p => hA p) hB e) {t : ℝ}
    (ht : IsRelativeTorsion P hA t) :
    T e = phase (n + 1) ħ k * t := by
  obtain ⟨hhalf, b, hb, k', hA', hB', e', t', hdual', he', ht', hval⟩ := hT
  obtain rfl := hb.eq_residualPairing P
  obtain rfl : k' = k := funext fun p => by
    rw [← Fintype.card_fin (k' p), ← Fintype.card_fin (k p), ← finrank_eq_card_basis (hA' p),
      ← finrank_eq_card_basis (hA p)]
  rw [hhalf e' e, hval, Complex.real_smul, mul_left_comm, ← Complex.ofReal_mul,
    ht'.sqrt_berezinian_mul hdual' hdual he' he ht]

/-- **The torsion half-density is unique.** -/
theorem IsTorsionHalfDensity.eq {T T' : GradedBasis (ResidualFields P) → ℂ}
    (hT : IsTorsionHalfDensity P ħ T) (hT' : IsTorsionHalfDensity P ħ T') : T = T' := by
  obtain ⟨hhalf', b, hb, k, hA, hB, e, t, hdual, he, ht, hval⟩ := hT'
  obtain rfl := hb.eq_residualPairing P
  exact hT.1.eq_of_apply_eq hhalf' ((hT.apply_eq hdual he ht).trans hval.symm)

/-- **The torsion half-density exists on a triangulation adapted to `∂₁M`.** -/
theorem exists_isTorsionHalfDensity_of_triangulation {T₀ : TriangulationB P.M}
    (hT₀ : T₀.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces T₀, x ∈ T₀.simplex s ∧ T₀.simplex s ⊆ P.incl '' P.aPart) :
    ∃ T, IsTorsionHalfDensity P ħ T := by
  have := fun p => P.finiteDimensional_cohomologyA p
  obtain ⟨t, ht⟩ := exists_isRelativeTorsion hT₀ hcov (periodsAgree hT₀)
    fun p => finBasis ℝ (P.cohomologyA p)
  obtain ⟨hB, hdual⟩ := exists_dual_classes P fun p => finBasis ℝ (P.cohomologyA p)
  obtain ⟨e, he⟩ := exists_isMadeOf hdual
  have hfin := finite_setOf_nontrivial_residualFields P
  refine ⟨fun e' => |berezinian e e'| ^ (1 / 2 : ℝ) • (phase (n + 1) ħ (fun p => finrank ℝ (P.cohomologyA p)) * t),
    isHalfDensity_extend hfin e _, _, isResidualPairing_residualPairing P, _, _, hB, e, t, hdual,
    he, ht, ?_⟩
  change |berezinian e e| ^ (1 / 2 : ℝ) • _ = _
  rw [berezinian_self hfin, abs_one, Real.one_rpow, one_smul]

end BVBFV
