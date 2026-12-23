/-
Sequences of cocycles modulo two on a compact manifold.
-/
import Canon.Lemmas.RelativeCohomology.FiniteDetection
import Canon.Lemmas.TopManifold.FinProd

/-!
# Finite cohomology modulo two

The cohomology modulo two of a compact manifold is finite: among infinitely many cocycles two are
cohomologous.

## Main results

* `AlgebraicTopology.ModTwo.exists_lt_sub_eq_coboundary`.
-/

noncomputable section

namespace AlgebraicTopology.ModTwo

/-- **Two of infinitely many cocycles modulo two of a compact manifold are cohomologous.** -/
theorem exists_lt_sub_eq_coboundary {n k : ℕ} [NeZero n] {W : Type} [TopologicalSpace W]
    [CompactSpace W] (hW : TopManifold.IsTopologicalManifold n W)
    (ω : ℕ → singularCochain W (ZMod 2) (k + 1))
    (hω : ∀ m, singularCoboundary (ZMod 2) W (ZMod 2) (k + 1) (ω m) = 0) :
    ∃ m m', m < m' ∧ ∃ θ, singularCoboundary (ZMod 2) W (ZMod 2) k θ = ω m' - ω m := by
  obtain ⟨N, hN, -⟩ := hW.exists_isHomologyFinite
  have : Module.Finite ℤ ((singularChainComplexB ℤ W).homology k) := hN k
  have : Module.Finite ℤ ((singularChainComplexB ℤ W).homology (k + 1)) := hN (k + 1)
  obtain ⟨S, hS, h⟩ := exists_finite_detecting (X := W) (ZMod 2) (ZMod 2) k
  have := hS.to_subtype
  obtain ⟨m, m', hmm, he⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => fun c : S =>
    Finsupp.linearCombination ℤ (ω m) (c : singularChain W (k + 1))
  wlog hlt : m < m' generalizing m m'
  · exact this m' m hmm.symm he.symm (hmm.lt_or_gt.resolve_left hlt)
  refine ⟨m, m', hlt, h _ (by rw [map_sub, hω, hω, sub_zero]) fun c hc => ?_⟩
  rw [linearCombination_sub_cochain, sub_eq_zero]
  exact (congrFun he ⟨c, hc⟩).symm

end AlgebraicTopology.ModTwo

end
