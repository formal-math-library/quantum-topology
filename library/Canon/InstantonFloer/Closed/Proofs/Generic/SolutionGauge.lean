/-
Transversality of solutions of interpolating data is gauge invariant.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularHomotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs

/-!
# Transversality and gauge transformations constant in time

A gauge transformation constant in time conjugates the linearised operator of interpolating data
and keeps the decaying sections, so it keeps transversality.

* `FarTopology.InstantonClosed.isRegularSolution_gaugeTransform`: the invariance.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [T2Space M] in
/-- **Transversality of a solution is gauge invariant.** -/
theorem isRegularSolution_gaugeTransform (H : Homotopy P π P' π') {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (h : IsRegularSolution H A) :
    IsRegularSolution H fun t => gaugeTransform (H.frame t) g (A t) := by
  intro w hw
  have hsg := star_mem_gaugeGroup hg
  obtain ⟨u, hu, heq⟩ := h _ (gaugeConj_mem_sections hsg hw)
  refine ⟨gaugeConj g u, gaugeConj_mem_sections hg hu, fun t => ?_⟩
  rw [homotopy_linearizedOperator_gaugeTransform H hg hA (isSmoothPair_of_mem_sections hu)]
  funext a x
  have h1 : (H.linearizedOperator A u t).2 a x = (gaugeConj (fun y => star (g y)) w t).2 a x :=
    congrFun (congrFun (heq t) a) x
  have h2 := mul_star_of_mem_gaugeGroup hg x
  have h3 := star_mul_of_mem_gaugeGroup hg x
  simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg, inv_eq_star_of_mem_gaugeGroup hsg,
    star_star] at h1 ⊢
  rw [h1]
  simp only [← mul_assoc, h3, one_mul]
  rw [mul_assoc, h3, mul_one]

end FarTopology.InstantonClosed

end
