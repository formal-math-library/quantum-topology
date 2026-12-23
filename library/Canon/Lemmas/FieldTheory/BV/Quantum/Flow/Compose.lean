/-
The linearised flows compose.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compare
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Exists
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.InteractionLine
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Square
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Affine
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint

/-!
# The linearised flows compose

Three parametrices span a square: the lines from the first to the points of the line through the
other two.  On it the flows of observables in the two times commute, so the flow to the second
followed by that to the third is the flow to the third.

## Main results

* `BVTheory.QuantisationOf.isObservableFlow_comp`: composition.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Ψ Θ : Parametrix G}
  {P Q R : Kernel T.bundle 2}

omit [IsManifold (𝓡 n) ∞ M] in
/-- Propagator differences add up along three parametrices. -/
theorem IsPropagatorDifference.trans (hP : IsPropagatorDifference Φ Ψ P)
    (hQ : IsPropagatorDifference Ψ Θ Q) : IsPropagatorDifference Φ Θ (P + Q) :=
  ⟨hP.1.add hQ.1, fun t ht => by
    rw [kernelIntegral_add_left T.isSmoothPositiveDensity hP.1 hQ.1 ht, ← hP.2 t ht, ← hQ.2 t ht]
    ring⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- The reverse difference. -/
theorem IsPropagatorDifference.symm (hP : IsPropagatorDifference Φ Ψ P) :
    IsPropagatorDifference Ψ Φ ((-1 : ℝ) • P) :=
  ⟨hP.1.const_smul _, fun t ht => by
    rw [kernelIntegral_smul_left, ← hP.2 t ht]
    ring⟩

/-- A propagator difference is determined by the parametrices. -/
theorem IsPropagatorDifference.eq (hP : IsPropagatorDifference Φ Ψ P)
    (hQ : IsPropagatorDifference Φ Ψ Q) : P = Q :=
  eq_of_kernelIntegral_eq T.isSmoothPositiveDensity hP.1 hQ.1 fun t ht => by
    rw [← hP.2 t ht, ← hQ.2 t ht]

namespace QuantisationOf

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- **The linearised flows compose.** -/
theorem isObservableFlow_comp {d : ℤ} (hP : IsPropagatorDifference Φ Ψ P)
    (hQ : IsPropagatorDifference Ψ Θ Q) (hR : IsPropagatorDifference Φ Θ R)
    (hPc : IsContractionKernel P) (hQc : IsContractionKernel Q)
    {O O₁ O₂ : Series T.bundle} (hO : ∀ i m, O i m ∈ observableTerms T.bundle m univ d)
    (h₁ : IsObservableFlow P (I.interaction Φ) O O₁)
    (h₂ : IsObservableFlow Q (I.interaction Ψ) O₁ O₂) :
    IsObservableFlow R (I.interaction Φ) O O₂ := by
  obtain rfl := hR.eq (hP.trans hQ)
  let x : ℝ → ℝ → Parametrix G := fun r t => Parametrix.line Φ (Parametrix.line Ψ Θ r) t
  have hline : ∀ r, IsPropagatorDifference Φ (Parametrix.line Ψ Θ r) (P + r • Q) := fun r => by
    simpa using hP.trans (by simpa [Parametrix.line_zero] using
      Parametrix.isPropagatorDifference_line hQ 0 r :
        IsPropagatorDifference Ψ (Parametrix.line Ψ Θ r) (r • Q))
  have hxt : ∀ r a b, IsPropagatorDifference (x r a) (x r b) ((b - a) • (P + r • Q)) :=
    fun r a b => Parametrix.isPropagatorDifference_line (hline r) a b
  have hxr : ∀ t a b, IsPropagatorDifference (x a t) (x b t) ((b - a) • (t • Q)) := fun t a b => by
    have h := ((hxt a 0 t).symm).trans (by
      simpa [x, Parametrix.line_zero] using hxt b 0 t :
        IsPropagatorDifference (x a 0) (x b t) (t • (P + b • Q)))
    convert h using 1
    funext y α
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let γ : ℝ → ℝ → Series T.bundle := fun r t => I.interaction (x r t)
  have hdt : ∀ r i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ r t i m w) (hbarShift (fun _ => contract (P + r • Q)) (γ r t) i m w +
        (1 / 2 : ℝ) * seriesCross (P + r • Q) (γ r t) (γ r t) i m w) t :=
    fun r i m hm w hw t => I.hasDerivAt_interaction (hxt r) i hm hw t
  have hdr : ∀ t i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ r : ℝ,
      HasDerivAt (fun r => γ r t i m w) (hbarShift (fun _ => contract (t • Q)) (γ r t) i m w +
        (1 / 2 : ℝ) * seriesCross (t • Q) (γ r t) (γ r t) i m w) r :=
    fun t i m hm w hw r => I.hasDerivAt_interaction (hxr t) i hm hw r
  choose η hη0 hη hdη using fun r => exists_observablePath (hPc.add (hQc.const_smul r))
    (fun t => I.isInteraction (x r t)) (hdt r) hO
  have hx0 : ∀ r, x r 0 = Φ := fun r => Parametrix.line_zero _ _
  have hxΨ : x 0 1 = Ψ := (Parametrix.line_one _ _).trans (Parametrix.line_zero _ _)
  have hflow : ∀ r, IsObservableFlow (P + r • Q) (I.interaction Φ) O (η r 1) := fun r =>
    ⟨γ r, η r, by simp only [γ, hx0], fun t => I.isInteraction _,
      fun i m w _ => by rw [hη0], rfl,
      fun t i k => ⟨(hη r t i k).1, (hη r t i k).2.2.1, (hη r t i k).2.1⟩, hdt r, hdη r⟩
  have hside : IsObservableFlow Q (I.interaction Ψ) (η 0 1) (η 1 1) := by
    refine ⟨fun r => γ r 1, fun r => η r 1, by simp only [γ, hxΨ], fun r => I.isInteraction _,
      fun i m w _ => rfl, rfl, fun r i k => ⟨(hη r 1 i k).1, (hη r 1 i k).2.2.1, (hη r 1 i k).2.1⟩,
      fun i m hm w hw r => ?_, fun i m w hw r => ?_⟩
    · simpa only [one_smul] using hdr 1 i m hm w hw r
    · simpa only [one_smul] using hasDerivAt_observableSquare hPc hQc
        (fun r t => I.isInteraction (x r t)) hdt hdr hη hη0 hdη 1 i m hw r
  have e₁ : η 0 1 = O₁ := by
    refine (hflow 0).unique ?_
    simpa using h₁
  rw [e₁] at hside
  rw [h₂.unique hside]
  simpa using hflow 1

end QuantisationOf

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Ψ Θ : Parametrix G}
  {P Q R : Kernel T.bundle 2}
variable (I : Quantisation G)

/-- **The linearised flows compose.** -/
theorem isObservableFlow_comp {d : ℤ} (hP : IsPropagatorDifference Φ Ψ P)
    (hQ : IsPropagatorDifference Ψ Θ Q) (hR : IsPropagatorDifference Φ Θ R)
    (hPc : IsContractionKernel P) (hQc : IsContractionKernel Q)
    {O O₁ O₂ : Series T.bundle} (hO : ∀ i m, O i m ∈ observableTerms T.bundle m univ d)
    (h₁ : IsObservableFlow P (I.interaction Φ) O O₁)
    (h₂ : IsObservableFlow Q (I.interaction Ψ) O₁ O₂) :
    IsObservableFlow R (I.interaction Φ) O O₂ :=
  I.toQuantisationOf.isObservableFlow_comp hP hQ hR hPc hQc hO h₁ h₂

end BVTheory.Quantisation
