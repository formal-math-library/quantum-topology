/-
Regular contractions of interpolating data, given the local models of their solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionCoefficients
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Residual
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions

/-!
# Regular contractions

The surfaces of coefficients of summable sequences of perturbations form a Banach space of extra
coefficients along a contraction, zero at the parameters where it does not move.  Countably many
pieces of pairs of a parameter and a solution that are compact on classes, have regularity models
and decide the regularity of every irreducible solution inside the interval give, in every ball of
that space, coefficients with a regular contraction.

## Main definitions and results

* `FarTopology.InstantonClosed.surfaceCoeff`: the extra coefficients of a sequence.
* `FarTopology.InstantonClosed.exists_isRegularContraction_of_pieces`: a regular contraction.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The extra coefficients along the contraction of a sequence of perturbations. -/
def surfaceCoeff (P : PerturbationFamily e) (T : ℝ) (a : lp (fun _ : ℕ => P.Element) 1)
    (r t : ℝ) (i : ℕ) : ℝ :=
  (coefficientSurface P T a (2 * r - 1 / 2, t)).1 i

/-- The extra coefficients vanish at the parameters where the contraction does not move. -/
theorem surfaceCoeff_eq_zero (T : ℝ) (a : lp (fun _ : ℕ => P.Element) 1) {r : ℝ}
    (hr : r ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : surfaceCoeff P T a r = 0 := by
  funext t i
  rw [surfaceCoeff, coefficientSurface_eq_zero P T a fun h =>
    hr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩]
  rfl

/-- **Regular contractions exist** in every ball of extra coefficients added to given ones, given
countably many pieces of pairs of a parameter and a solution which are compact on classes, have
regularity models and decide the regularity of every irreducible solution at the parameters where
it moves. -/
theorem exists_isRegularContraction_of_pieces (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (T : ℝ) (c₀ : ℝ → ℝ → ℕ → ℝ) (F : ℝ → ℝ → OrientedFrame o) {δ : ℝ} (hδ : 0 < δ)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X] [T0Space X]
    (cls : ℝ × (ℝ → Form M) → X)
    (pieces : ℕ → lp (fun _ : ℕ => P.Element) 1 → Set (ℝ × (ℝ → Form M)))
    (dirs : Set (lp (fun _ : ℕ => P.Element) 1))
    (hcover : ∀ a, ‖a‖ < δ → ∀ r ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ α ∈ criticalSet P π,
      ∀ β ∈ criticalSet P π, ∀ A,
      IsPathSolution e (F r) (contractionGradient H K T (c₀ + surfaceCoeff P T a) r) α β A →
        (∃ t, IsIrreducible (F r t) (A t)) →
          ∃ k, ∃ p ∈ pieces k a, IsRegularPair H K T (c₀ + surfaceCoeff P T a) F p →
            IsRegularPair H K T (c₀ + surfaceCoeff P T a) F (r, A))
    (hcpt : ∀ k (q : ℕ → lp (fun _ : ℕ => P.Element) 1), (∀ n, ‖q n‖ < δ) → ∀ a, ‖a‖ < δ →
      Tendsto q atTop (𝓝 a) → ∀ p : ℕ → ℝ × (ℝ → Form M), (∀ n, p n ∈ pieces k (q n)) →
        ∃ (φ : ℕ → ℕ) (p₀ : ℝ × (ℝ → Form M)), StrictMono φ ∧ p₀ ∈ pieces k a ∧
          Tendsto (fun n => cls (p (φ n))) atTop (𝓝 (cls p₀)))
    (hmodel : ∀ k a, ‖a‖ < δ → ∀ p ∈ pieces k a, HasRegularityModel (pieces k)
      (fun a p => IsRegularPair H K T (c₀ + surfaceCoeff P T a) F p) cls dirs a p) :
    ∃ a, ‖a‖ < δ ∧ IsRegularContraction H K T (c₀ + surfaceCoeff P T a) F := by
  have := P.completeSpace_element
  obtain ⟨a, ha, hreg⟩ := exists_mem_regular (cls := cls) (dirs := dirs)
    (Metric.isOpen_ball (x := 0) (ε := δ)) ⟨0, Metric.mem_ball_self hδ⟩ pieces
    (fun k q hq a ha hlim p hp => hcpt k q (fun n => mem_ball_zero_iff.1 (hq n)) a
      (mem_ball_zero_iff.1 ha) hlim p hp)
    (fun k a ha p hp => hmodel k a (mem_ball_zero_iff.1 ha) p hp)
  refine ⟨a, mem_ball_zero_iff.1 ha, fun r hr α hα β hβ A hA hirr => ?_⟩
  obtain ⟨k, p, hp, hpA⟩ := hcover a (mem_ball_zero_iff.1 ha) r hr α hα β hβ A hA hirr
  exact hpA (hreg k p hp)

end FarTopology.InstantonClosed
