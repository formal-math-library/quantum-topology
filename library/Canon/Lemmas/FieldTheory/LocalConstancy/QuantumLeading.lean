/-
The leading coefficient of the differential of quantum observables.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Rank
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearTerms

/-!
# The leading coefficient of the quantum differential

On the observables without coefficients below a rank the differential has none there either, and
at that rank it is the derivation of the differential of the fields.

## Main results

* `BVTheory.Quantisation.differential_leading`: the leading coefficient.
* `BVTheory.Quantisation.coeff_mem_observableTerms_of_forall_eq`: a coefficient that is the same at
  every scale is supported in the open of the observable.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  {U V : Set M} {p q : ℤ} {O O' : QuantumSeries G}

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The coefficients of an observable are functionals on the fields on the whole space. -/
theorem coeff_mem_observableTerms (hO : I.IsObservable U p O.family) (a : ℕ × ℕ)
    (Φ : Parametrix G) :
    O a Φ ∈ observableTerms T.bundle a.2 univ p :=
  ⟨hO.isDistribution Φ a.1 a.2, hO.hasCompactSupportIn Φ a.1 a.2, hO.isSymmetric Φ a.1 a.2,
    hO.isOfDegree Φ a.1 a.2⟩

variable [SecondCountableTopology M] [BorelSpace M]

/-- A coefficient that is the same at every scale is supported in the open of the observable. -/
theorem coeff_mem_observableTerms_of_forall_eq (hO : I.IsObservable U p O.family) {a : ℕ × ℕ}
    (h : ∀ Φ Ψ : Parametrix G, O a Φ = O a Ψ) (Φ : Parametrix G) :
    O a Φ ∈ observableTerms T.bundle a.2 U p := by
  obtain ⟨hd, -, hs, hdeg⟩ := I.coeff_mem_observableTerms hO a Φ
  obtain ⟨C, hCU, hC, W, hW, hsupp⟩ := hO.support a.1 a.2
  obtain ⟨Ψ, hΨ⟩ := G.exists_isWithin hW
  refine ⟨hd, ⟨C, hCU, hC, ?_⟩, hs, hdeg⟩
  rw [h Φ Ψ]
  exact hsupp Ψ hΨ

/-- **The leading coefficient of the differential** is the derivation of the differential of the
fields. -/
theorem differential_leading (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable V q O'.family)
    (hd : I.IsObservableDifferential O.family O'.family) {b : ℕ × ℕ}
    (h : ∀ c, seriesRank c < seriesRank b → O c = 0) (Φ : Parametrix G) :
    O' b Φ = opDerivationSmooth T.differential (O b Φ) := by
  obtain ⟨hF, hFc, -, -⟩ := I.coeff_mem_observableTerms hO b Φ
  obtain ⟨hQ, hQs⟩ :=
    T.isEllipticComplex.isFieldOperator.opDerivation_spec hF hFc.isCompact_distSupport
  refine (hO'.isDistribution Φ b.1 b.2).ext_testKernel hQ
    (hO'.hasCompactSupportIn Φ b.1 b.2).isCompact_distSupport
    (hFc.isCompact_distSupport.of_isClosed_subset (isClosed_distSupport _) hQs) fun w hw => ?_
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  obtain ⟨i, m⟩ := b
  have hbr : regularisedBracket K (I.interaction Φ) (O.family Φ) i m w = 0 := by
    have h0 : seriesCross K (I.interaction Φ) (O.family Φ) i m = 0 :=
      seriesCross_eq_zero (I.isInteraction Φ) fun j l hj =>
        congrFun (h (j, l) (seriesRank_lt_of_weight_lt hj)) Φ
    simp [regularisedBracket, h0]
  have hlap : hbarShift (fun _ => bvLaplacian K) (O.family Φ) i m w = 0 := by
    rcases i with _ | i
    · rfl
    · have h0 : O.family Φ i (2 + m) = 0 := congrFun (h (i, 2 + m)
        (seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, by simp only; omega⟩))) Φ
      simp [hbarShift, h0, bvLaplacian, contract]
  have he := hd Φ K hK i m w hw
  rw [hbr, hlap, add_zero, add_zero] at he
  exact he.trans (if_pos hw.1).symm

/-- **The filtration by the rank is kept.** -/
theorem differential_eq_zero (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable V q O'.family)
    (hd : I.IsObservableDifferential O.family O'.family) {N : ℕ}
    (h : ∀ c, seriesRank c < N → O c = 0) {b : ℕ × ℕ} (hb : seriesRank b < N) : O' b = 0 :=
  funext fun Φ => by
    rw [I.differential_leading hO hO' hd (fun c hc => h c (hc.trans hb)), h b hb, Pi.zero_apply,
      map_zero]

end BVTheory.Quantisation
