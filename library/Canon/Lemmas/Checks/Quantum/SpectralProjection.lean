import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.SpectralFlowBasics
import Canon.Lemmas.Quantum.Lattice.SpectralProjection

/-!
# Isolated parts of the spectrum along a path of Hamiltonians

The spectral projection of a Hermitian operator on a set of real numbers is its functional calculus
by the indicator of the set. When compact intervals contain a part of the spectrum with a gap to
the rest along a path of Hamiltonians, the unitaries of the spectral flow carry the spectral
projection at the start to that at every later time.

## Main results

* `Checks.Quantum.spectralProjection_eq_cfc`: the projection as functional calculus.
* `Checks.Quantum.spectralProjection_Icc_eq_conj`: the unitaries of the spectral flow conjugate the
  projections of an isolated part of the spectrum.
-/

open LatticeDynamics MeasureTheory Quantum.SpectralFlow Set
open scoped CStarAlgebra

namespace Checks.Quantum

variable {ι : Type*} [Fintype ι]

/-- The spectral projection on `S` is the functional calculus by the indicator of `S`. -/
theorem spectralProjection_eq_cfc {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : IsSelfAdjoint H) (S : Set ℝ) :
    spectralProjection H S = cfc (S.indicator (1 : ℝ → ℝ)) H := by
  have hfin := finite_spectrum_real H
  refine ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection
    ⟨?_, cfc_predicate _ _⟩ ?_
  · show cfc _ H * cfc _ H = cfc _ H
    rw [← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
    exact cfc_congr fun x _ => by by_cases h : x ∈ S <;> simp [h]
  · rw [spectralProjection, Submodule.range_starProjection]
    refine le_antisymm (iSup₂_le fun x hx v hv => ?_) ?_
    · rw [Module.End.mem_eigenspace_iff] at hv
      refine ⟨v, ?_⟩
      rw [ContinuousLinearMap.coe_coe, cfc_apply_eigenvector hH _ hv, indicator_of_mem hx,
        Pi.one_apply, Complex.ofReal_one, one_smul]
    · rintro _ ⟨v, rfl⟩
      rw [ContinuousLinearMap.coe_coe, cfc_eq_sum_pointProjection hfin]
      simp only [sum_apply, smul_apply]
      refine Submodule.sum_mem _ fun y _ => ?_
      by_cases hy : y ∈ S
      · refine Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy ?_)
        rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, indicator_of_mem hy,
          Pi.one_apply, one_smul]
        exact apply_pointProjection_apply hH y v
      · rw [indicator_of_notMem hy, zero_smul]
        exact zero_mem _

/-- **The unitaries of the spectral flow carry an isolated part of the spectrum along.** Let the
Hermitian operators `K t` be differentiable with Hermitian derivative, and let the intervals
`[a t, b t]`, with continuous end points, have distance at least `γ` from the other spectral
points. Then `P t = U t * P 0 * (U t)†` for the spectral projections `P t` on the intervals and the
unitaries `U` with `-i U' = D U`, `U 0 = 1`. -/
theorem spectralProjection_Icc_eq_conj {γ : ℝ} (hγ : 0 < γ) {W : ℝ → ℝ} (hW : Integrable W)
    (hWF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω)
    {K K' : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {a b : ℝ → ℝ}
    (hsa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K t))
    (hsa' : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (K' t))
    (hab : ∀ t ∈ Icc (0 : ℝ) 1, a t ≤ b t)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ spectrum ℝ (K t), x ∉ Icc (a t) (b t) →
      x ≤ a t - γ ∨ b t + γ ≤ x)
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K (K' t) (Icc 0 1) t)
    {U : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : IsPropagator (fun r => -generator W (K r) (K' r)) 0 U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    spectralProjection (K t) (Icc (a t) (b t)) =
      U t * spectralProjection (K 0) (Icc (a 0) (b 0)) * star (U t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key {μ : ℝ → ℝ} (hμ : ContinuousOn μ (Icc 0 1))
      (hg : ∀ t ∈ Icc (0 : ℝ) 1, spectrum ℝ (K t) ∩ Ioo (μ t) (μ t + γ) = ∅) :
      gapProjection (K t) (μ t) = U t * gapProjection (K 0) (μ 0) * star (U t) := by
    have h := spectralFlow_conj_gapProjection (W := -W) hW.neg hγ
      (fun ω hω => by
        rw [neg_div, ← hWF ω hω, ← integral_neg]
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only [Pi.neg_apply]
        push_cast
        ring_nf)
      hsa hsa' (fun r _ => finite_spectrum_real _) hg hμ hK hU.mem_unitary
      (fun r hr => (hU.hasDerivWithinAt r hr).congr_deriv (by
        simp only [generatorField, ← generator_eq_smearedEvolution, generator_neg_weight,
          neg_smul]))
      h0 ht
    rw [hU.apply_self, star_one, mul_one] at h
    rw [← h, mul_assoc, Unitary.mul_star_self_of_mem (hU.mem_unitary t ht), mul_one]
  have hP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : spectralProjection (K r) (Icc (a r) (b r)) =
      gapProjection (K r) (b r) - gapProjection (K r) (a r - γ) := by
    have hfin := finite_spectrum_real (K r)
    rw [spectralProjection_eq_cfc (hsa r hr), gapProjection, gapProjection,
      ← cfc_sub _ _ _ (hfin.continuousOn _) (hfin.continuousOn _)]
    refine cfc_congr fun x hx => ?_
    have hle := hab r hr
    by_cases hxI : x ∈ Icc (a r) (b r)
    · rw [indicator_of_mem hxI, indicator_of_mem (mem_Iic.2 hxI.2),
        indicator_of_notMem fun h => by linarith [mem_Iic.1 h, hxI.1], sub_zero]
    · rw [indicator_of_notMem hxI]
      rcases hgap r hr x hx hxI with h | h
      · rw [indicator_of_mem (mem_Iic.2 (by linarith)), indicator_of_mem (mem_Iic.2 h), sub_self]
      · rw [indicator_of_notMem fun h' => by linarith [mem_Iic.1 h'],
          indicator_of_notMem fun h' => by linarith [mem_Iic.1 h'], sub_zero]
  rw [hP t ht, hP 0 h0, mul_sub, sub_mul, ← key hb fun r hr => ?_,
    ← key (μ := fun r => a r - γ) (ha.sub continuousOn_const) fun r hr => ?_]
  · refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, h1, h2⟩ => ?_
    rcases hgap r hr x hx fun h => by linarith [h.1] with h | h <;> linarith [hab r hr]
  · refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, h1, h2⟩ => ?_
    rcases hgap r hr x hx fun h => by linarith [h.2] with h | h <;> linarith [hab r hr]

end Checks.Quantum
