/-
A quantisation from an interaction at one scale.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compose
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.ComposeInteraction
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.ClassicalLimit
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.FirstDerivative
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.Locality
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.MasterEquation

/-!
# A quantisation from an interaction at one scale

An interaction at one scale flows to every other scale.  The flows compose, and they keep smooth
first derivatives and the master equation.  So the interaction belongs to a quantisation as soon as,
along one sequence of parametrices that tends to zero with its propagators, the interactions shrink
to the diagonal over compact sets and their parts of order zero in `ħ` tend to the classical
interaction.

## Main results

* `BVTheory.QuantisationOf.exists_interaction_eq`: the quantisation.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **The interactions to which one flows** at all scales follow the flow. -/
theorem exists_isRGFlow_family (Φ₀ : Parametrix G) {A : Series T.bundle} (hA : IsInteraction A) :
    ∃ I : Parametrix G → Series T.bundle,
      (∀ Ψ P, IsPropagatorDifference Φ₀ Ψ P → IsRGFlow P A (I Ψ)) ∧
        ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P → IsRGFlow P (I Φ) (I Ψ) := by
  choose Q hQ using fun Ψ => exists_isPropagatorDifference Φ₀ Ψ
  choose I hI using fun Ψ =>
    (existsUnique_isRGFlow_of_isInteraction (hQ Ψ).isContractionKernel hA).exists
  have hint : ∀ Ψ, IsInteraction (I Ψ) := fun Ψ =>
    have ⟨γ, _, h1, hγ, _⟩ := hI Ψ
    h1 ▸ hγ 1
  refine ⟨I, fun Ψ P hP => hP.eq (hQ Ψ) ▸ hI Ψ, fun Φ Ψ P hP => ?_⟩
  obtain ⟨B, hB, -⟩ := existsUnique_isRGFlow_of_isInteraction hP.isContractionKernel (hint Φ)
  have h := (hI Φ).trans (hQ Φ).isContractionKernel hP.isContractionKernel hB
  rw [((hQ Φ).trans hP).eq (hQ Ψ)] at h
  exact h.unique (hI Ψ) ▸ hB

/-- **A quantisation from an interaction at one scale.** -/
theorem QuantisationOf.exists_interaction_eq {S : Jet T.bundle} {Φ : ℕ → Parametrix G}
    (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ) {J : ℕ → Series T.bundle}
    (hJ : IsInteraction (J 0))
    (hδ : ∀ i, HasSmoothFirstDerivative T.density (J 0 i))
    (hflow : ∀ j P, IsPropagatorDifference (Φ 0) (Φ j) P → IsRGFlow P (J 0) (J j))
    (hME : ∀ K, IsRegularisedKernel (Φ 0) K → ∀ i m, 0 < m → ∀ w : Kernel T.bundle m,
      IsTestKernel w → masterDefect T.differential K (J 0) i m w = 0)
    (hs : ∀ i k W K, IsDiagonalNhd W → IsCompact K →
      ∀ᶠ j in atTop, IsClusteredOver (distSupport (J j i k)) K W)
    (hlim : ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
      Tendsto (fun j => J j 0 k w) atTop (𝓝 (S k w))) :
    ∃ I : QuantisationOf G S, ∀ j, I.interaction (Φ j) = J j := by
  have hQ := T.isEllipticComplex.isFieldOperator
  obtain ⟨I, hI₀, hI⟩ := exists_isRGFlow_family (Φ 0) hJ
  have hIJ : ∀ j, I (Φ j) = J j := fun j =>
    have ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) (Φ j)
    (hI₀ (Φ j) P hP).unique (hflow j P hP)
  have hint : ∀ Ψ, IsInteraction (I Ψ) := fun Ψ =>
    have ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) Ψ
    have ⟨γ, _, h1, hγ, _⟩ := hI₀ Ψ P hP
    h1 ▸ hγ 1
  have hder : ∀ Ψ i, HasSmoothFirstDerivative T.density (I Ψ i) := fun Ψ =>
    have ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) Ψ
    (hI₀ Ψ P hP).hasSmoothFirstDerivative T.isSmoothPositiveDensity hP.isContractionKernel hδ
  refine ⟨⟨I, hint, hder, hI, fun Ψ K hK i m hm w hw => ?_, fun i k W hW =>
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    h.exists_isWithin_distSupport_subset hI (fun i k W K hW hK => by
      simpa only [hIJ] using hs i k W K hW hK) i k hW, fun Ψ hΨ hΨp k w hw =>
    h.tendsto_of_isRGFlow hp hΨ hΨp hI (hder (Φ 0) 0) hw (by
      simpa only [hIJ] using hlim k w hw)⟩, hIJ⟩
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (Φ 0) Ψ
  obtain ⟨K₀, hK₀⟩ := exists_isRegularisedKernel (Φ 0)
  obtain ⟨γ, hγ, h0, h1⟩ := isRGFlow_iff_isInteractionLine.1 (hI₀ Ψ P hP)
  have e := hγ.masterDefect_eq_zero hQ hP.isContractionKernel hK₀.1 hK₀.isProper
    (fun x _ => hK₀.apply_of_wordDegree_ne x) (h0 ▸ hME K₀ hK₀) 1 i hm hw
  rw [one_smul, sub_eq_add_neg, ← hK₀.sub_eq hK hP, add_sub_cancel, h1, masterDefect_apply _ _ _ _ _
    hw.1, flowField_eq_bvLaplacian_add hK.1 hK.isProper (fun x _ => hK.apply_of_wordDegree_ne x)
    (hint Ψ) i hm hw, ← add_assoc] at e
  exact e

end BVTheory
