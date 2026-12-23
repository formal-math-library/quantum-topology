/-
Regular interpolating data exist on every path of frames, given the local models of their
solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.CoefficientPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Residual

/-!
# Regular interpolating data

The coefficient paths of summable sequences of perturbations form a Banach space of interpolating
data on a fixed path of frames.  Countably many pieces of solutions that are compact on classes,
have regularity models and decide the regularity of every solution give a sequence whose data are
regular.

## Main results

* `FarTopology.InstantonClosed.withPath`: the data of a sequence of perturbations.
* `FarTopology.InstantonClosed.exists_isRegular_of_pieces`: regular data on the same frames.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The interpolating data with the path of a sequence of perturbations added. -/
def withPath (H : Homotopy P π P' π') (a : lp (fun _ : ℕ => P.Element) 1) : Homotopy P π P' π' :=
  addPath H (coefficientPath P a)
    (haveI := P.completeSpace_element; (contDiff_coefficientPath P).1 a)
    fun _ ht => coefficientPath_eq_zero P a ht

/-- The solution `A` of the data `H` is transversely cut out. -/
def IsRegularSolution (H : Homotopy P π P' π') (A : ℝ → Form M) : Prop :=
  ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (H.linearizedOperator A u t).2 = (w t).2

/-- **Regular data exist on every path of frames** in every ball of sequences, given countably
many pieces of solutions which are compact on classes, have regularity models and decide the
regularity of every solution which is not regular. -/
theorem exists_isRegular_of_pieces (H : Homotopy P π P' π') {δ : ℝ} (hδ : 0 < δ)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X] [T0Space X]
    (cls : (ℝ → Form M) → X)
    (pieces : ℕ → lp (fun _ : ℕ => P.Element) 1 → Set (ℝ → Form M))
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hcover : ∀ a, ‖a‖ < δ → ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P' π', ∀ A,
      (withPath H a).IsFlowLine α β A →
        IsRegularSolution (withPath H a) A ∨ ∃ k, ∃ B ∈ pieces k a,
          IsRegularSolution (withPath H a) B → IsRegularSolution (withPath H a) A)
    (hcpt : ∀ k (q : ℕ → lp (fun _ : ℕ => P.Element) 1), (∀ n, ‖q n‖ < δ) → ∀ a, ‖a‖ < δ →
      Tendsto q atTop (𝓝 a) → ∀ B : ℕ → ℝ → Form M, (∀ n, B n ∈ pieces k (q n)) →
        ∃ (φ : ℕ → ℕ) (B₀ : ℝ → Form M), StrictMono φ ∧ B₀ ∈ pieces k a ∧
          Tendsto (fun n => cls (B (φ n))) atTop (𝓝 (cls B₀)))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ B ∈ pieces k a, HasRegularityModel (pieces k)
      (fun a A => IsRegularSolution (withPath H a) A) cls dirs a B) :
    ∃ a, ‖a‖ < δ ∧ (withPath H a).IsRegular := by
  have := P.completeSpace_element
  obtain ⟨a, ha, hreg⟩ := exists_mem_regular (cls := cls) (dirs := dirs)
    (Metric.isOpen_ball (x := 0) (ε := δ)) ⟨0, Metric.mem_ball_self hδ⟩ pieces
    (fun k q hq a ha hlim B hB => hcpt k q (fun n => mem_ball_zero_iff.1 (hq n)) a
      (mem_ball_zero_iff.1 ha) hlim B hB)
    (fun k a ha B hB => hmodel k a (mem_ball_zero_iff.1 ha) B hB)
  refine ⟨a, mem_ball_zero_iff.1 ha, fun α hα β hβ A hA => ?_⟩
  obtain hA' | ⟨k, B, hB, hBA⟩ := hcover a (mem_ball_zero_iff.1 ha) α hα β hβ A hA
  · exact hA'
  · exact hBA (hreg k B hB)

end FarTopology.InstantonClosed
