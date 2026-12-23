/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MarkedSurface.SnakeGraph.Proofs
import Canon.FurtherTheorems.SnakeGraph.Statements

/-!
# The snake graph expansion of a loop around a puncture

The proof of `FurtherTheorems.SnakeGraph.loop_eq_snakeGraph_sum`.
-/

open Set Function MarkedSurface Cluster ClusterAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SnakeGraph

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The snake graph expansion of a loop around a puncture.**

Route: Musiker, Schiffler and Williams cut the surface open along the loop and bring the formula
down from a polygon, as for plain arcs.  Here every ordinary arc has a normalised length in the
universal cover, given by the sum over a strip of triangles, whether or not it encloses a puncture
(`MarkedSurface.exists_arcElement`).  At the enclosed puncture the length of the loop is
the product of the lengths of the radius from a horocycle and from its conjugate, and these are the
two cluster variables. -/
theorem loop_eq_snakeGraph_sum_proved {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)), S₀.B = R.matrix →
      IsTropicalSemifield S₀.y →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ) ∧
      ∀ φ, IsClusterArcCorrespondence T S₀ φ →
        ∀ (γ r : Arc (𝓡∂ 2) M) (p : S), γ.IsEnclosingLoop r p →
          ∃ x x' : {z : F // z ∈ S₀.clusterVariables},
            ((φ x).arc = r ∧ (φ x).notched = ∅) ∧ ((φ x').arc = r ∧ (φ x').notched = {p}) ∧
            (∀ i, T i = γ → x.1 * x'.1 = arcWeight T S₀.x i) ∧
            (γ ∉ Set.range T →
              (∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ) ∧
              ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ →
                (∃! Pmin, c.IsMinimalMatching Pmin) ∧
                ∀ Pmin, c.IsMinimalMatching Pmin →
                  (∀ Q, c.IsPerfectMatching Q → ∃! J, c.IsHeightSet Pmin Q J) ∧
                  ∀ J : Finset c.SnakeEdge → Finset (Fin d),
                    (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
                    x.1 * x'.1 =
                      (∑ Q ∈ c.perfectMatchings, c.matchingWeight (arcWeight T S₀.x) Q *
                        algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P
                          (∏ j ∈ J Q, arcCoefficient T S₀.y (c.label j)))) /
                      ∏ j, arcWeight T S₀.x (c.label j)) := by
  refine ⟨(clusterVariable_eq_snakeGraph_sum_proved.{u, v} hS T hT hTri).1,
    fun R P _ F _ _ S₀ hB₀ hy => ?_⟩
  obtain ⟨V, hV, hVT, hsum⟩ := exists_arcElement hS R hB₀
  refine ⟨FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩,
    fun φ hφ γ r p hγ => ?_⟩
  obtain ⟨x, x', hx, hx₀, hx', hx'₀, he⟩ := (hV φ hφ).2 γ r p hγ
  refine ⟨x, x', ⟨hx, hx₀⟩, ⟨hx', hx'₀⟩, fun i hi => he ▸ hi ▸ hVT i, fun hnot =>
    ⟨exists_isCrossingSequence hnot, fun d c hc => ?_⟩⟩
  refine ⟨c.existsUnique_isMinimalMatching (hc.one_le hnot), fun Pmin hmin =>
    ⟨fun Q hQ => c.existsUnique_isHeightSet hmin hQ, fun J hJ => ?_⟩⟩
  obtain ⟨s, -, hs, e⟩ := hsum γ hnot d c hc Pmin hmin J hJ
  have hne : ∀ i, arcWeight T S₀.x i ≠ 0 := fun i => mul_ne_zero
    (S₀.algebraicIndependent.ne_zero i)
    (Finset.prod_ne_zero_iff.2 fun k _ => S₀.algebraicIndependent.ne_zero k)
  rw [hs hy, map_one, one_mul] at e
  rw [← he, eq_div_iff (Finset.prod_ne_zero_iff.2 fun j _ => hne _), mul_comm]
  exact e.trans (Finset.sum_congr rfl fun Q _ => mul_comm _ _)

end FurtherTheorems.SnakeGraph

end
