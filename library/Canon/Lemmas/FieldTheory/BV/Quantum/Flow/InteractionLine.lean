/-
The interactions along a line of parametrices.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique
import Canon.Lemmas.FieldTheory.BV.Quantum.Kernel

/-!
# The interactions along a line of parametrices

Along parametrices whose propagators move with constant velocity `P` the interactions of a
quantisation solve the flow equation of `P`: a flow along a multiple of `P` is the flow of `P` in
a scaled time, and flows are unique.

## Main results

* `BVTheory.QuantisationOf.hasDerivAt_interaction`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T}

/-- **The interactions along a line of parametrices solve the flow equation** of its velocity. -/
theorem QuantisationOf.hasDerivAt_interaction {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
    {x : ℝ → Parametrix G} {P : Kernel T.bundle 2}
    (hx : ∀ a b, IsPropagatorDifference (x a) (x b) ((b - a) • P)) (i : ℕ) {m : ℕ}
    (hm : 0 < m) {w : Kernel T.bundle m} (hw : IsTestKernel w) (a : ℝ) :
    HasDerivAt (fun r => I.interaction (x r) i m w)
      (hbarShift (fun _ => contract P) (I.interaction (x a)) i m w +
        (1 / 2 : ℝ) * seriesCross P (I.interaction (x a)) (I.interaction (x a)) i m w) a := by
  have hP : IsPropagatorDifference (x a) (x (a + 1)) P := by simpa using hx a (a + 1)
  obtain ⟨γ, hγ0, -, hγ, hd⟩ := I.isRGFlow _ _ _ hP
  have key : ∀ r, I.interaction (x (a + r)) = γ r := fun r => by
    have hr : IsPropagatorDifference (x a) (x (a + r)) (r • P) := by simpa using hx a (a + r)
    obtain ⟨δ, hδ0, hδ1, hδ, hd'⟩ := I.isRGFlow _ _ _ hr
    have e := interactionPath_unique (γ := δ) (γ' := fun u => γ (r * u)) hδ (fun u => hγ _) hd'
      (fun j l hl v hv u => ?_) (by rw [hδ0]; simp [hγ0]) 1
    · rw [← hδ1, e, mul_one]
    · refine ((hd j l hl v hv (r * u)).comp u ((hasDerivAt_id u).const_mul r)).congr_deriv ?_
      rw [seriesCross_smul_kernel r P (hγ _).isDistribution (hγ _).isDistribution]
      rcases j with _ | j
      · simp only [hbarShift, mul_one, Pi.zero_apply]
        ring
      · simp only [hbarShift, mul_one, contract_smul_kernel r P ((hγ _).isDistribution _ _)]
        ring
  have h := HasDerivAt.comp_sub_const a a (by rw [sub_self]; exact hd i m hm w hw 0)
  rw [hγ0] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  show I.interaction (x r) i m w = γ (r - a) i m w
  rw [← key, add_sub_cancel]

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T}

/-- **The interactions along a line of parametrices solve the flow equation** of its velocity. -/
theorem hasDerivAt_interaction (I : Quantisation G) {x : ℝ → Parametrix G}
    {P : Kernel T.bundle 2} (hx : ∀ a b, IsPropagatorDifference (x a) (x b) ((b - a) • P)) (i : ℕ)
    {m : ℕ} (hm : 0 < m) {w : Kernel T.bundle m} (hw : IsTestKernel w) (a : ℝ) :
    HasDerivAt (fun r => I.interaction (x r) i m w)
      (hbarShift (fun _ => contract P) (I.interaction (x a)) i m w +
        (1 / 2 : ℝ) * seriesCross P (I.interaction (x a)) (I.interaction (x a)) i m w) a :=
  I.toQuantisationOf.hasDerivAt_interaction hx i hm hw a

end BVTheory.Quantisation
