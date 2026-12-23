/-
Linear differential equations on the whole line with a compact space of parameters.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Linear differential equations with parameters

A continuous family of linear equations over a compact space of parameters is one linear equation in
the algebra of continuous functions of the parameter.  So the solutions depend continuously on the
parameter.

## Main result

* `LinearEquationLine.exists_continuous_solution`
-/

namespace LinearEquationLine

variable {K 𝔸 : Type*} [TopologicalSpace K] [CompactSpace K] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸]

/-- **The solutions of a continuous family of linear equations** depend continuously on the
parameter. -/
theorem exists_continuous_solution {A : K → ℝ → 𝔸} (hA : Continuous fun q : K × ℝ => A q.1 q.2) :
    ∃ G : K → ℝ → 𝔸, (Continuous fun q : K × ℝ => G q.1 q.2) ∧
      ∀ p, G p 0 = 1 ∧ ∀ t, HasDerivAt (G p) (A p t * G p t) t := by
  let B : C(ℝ, C(K, 𝔸)) := ContinuousMap.curry ⟨fun q => A q.2 q.1, by fun_prop⟩
  obtain ⟨G, hG0, hG⟩ := exists_solution (𝔸 := C(K, 𝔸)) B.continuous
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  refine ⟨fun p t => G t p, (hGc.comp continuous_snd).eval continuous_fst, fun p =>
    ⟨by simp only [hG0]; rfl, fun t => ?_⟩⟩
  exact (ContinuousMap.evalCLM ℝ p : C(K, 𝔸) →L[ℝ] 𝔸).hasFDerivAt.comp_hasDerivAt t (hG t)

end LinearEquationLine
