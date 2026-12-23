/-
The infinite rank of the quotients of the solvable filtration: the proof.
-/
import Canon.Knot.Solvable.Proofs.Rank.Assembly
import Canon.Knot.Solvable.Proofs.Rank.Base.IsBase
import Canon.Knot.Solvable.Statements
import Canon.Lemmas.Knot.Solvable.Proofs.FlatSlice

/-!
# Infinite rank of the quotients `F_n / F_{n.5}`: proof

Every level of the filtration has, for each odd prime `p`, a knot obtained from a genus one knot
with parameter `p` by iterated infection; no combination of them is half a level deeper.

## Main results

* `Knot.exists_solvable_quotient_infinite_rank_proved`.
-/

open scoped Manifold
open Metric

noncomputable section

namespace Knot

/-- **The quotients of the solvable filtration have infinite rank.**

Route: Theorem 9.1 of Cochran, Harvey and Leidy, by its four steps.
* The subgroups and their invariance under concordance, from Cochran–Orr–Teichner:
  `Knot.exists_solvable_filtration_proved`.
* The knots of level zero with independent signatures, in place of Proposition 2.6 of
  Cochran–Orr–Teichner: `FarTopology.Rank.exists_hasChainFilling_basePrime`, independent by
  `FarTopology.Rank.sum_baseNumber_ne_zero`.
* The iterated infections with their solutions: `FarTopology.Rank.exists_axis_knot`,
  `FarTopology.Rank.exists_acyclic_solution`, `FarTopology.Rank.exists_hasChainFilling_succ`.
* The four-manifolds of a combination: `FarTopology.Rank.hasTowers_of_chains`, closed up with a
  solution by `FarTopology.Rank.exists_closedModel`.
* The coefficient systems stay nontrivial on the infection curves, by the Blanchfield form:
  `FarTopology.Rank.hasDepthStep` on the modules `FarTopology.Rank.HasCyclicRootModule`, with
  nonsingularity `FarTopology.Rank.Linking.exists_dual_class`, the passage to the larger group
  `FarTopology.Rank.exists_generation_induced`, the kernel of the inclusion in place of its
  self-annihilation `FarTopology.Rank.notMem_rationalDerivedSeries_of_piece`, and the derived
  series in twisted homology `FarTopology.Rank.exists_smul_loopValue_mem`.
* Theorem 4.2 of Cochran–Orr–Teichner, applied inside the closed model: the isotropic half of a
  solution `FarTopology.Rank.exists_isotropic_family` and the bound on the rank
  `FarTopology.Rank.not_rowsIndependent_of_rank_le`.
* The properties of rho invariants: `FarTopology.Rho.hasClosedSignatures` for closed manifolds,
  `FarTopology.Rank.exists_base_classes` and `FarTopology.Rank.isL2Signature_baseForm_one` for
  systems that are abelian or trivial on a base piece, joined by
  `FarTopology.Rank.hasBaseClasses` and `FarTopology.Rank.towerObstruction`.
* The knots that bound flat discs are solvable at every level:
  `Knot.isSolvable_of_isFlatDiscEmbedding`.
Departures: the infection is along one axis of the slice knot `8_20`, whose Alexander module is
cyclic on that axis with annihilator `(t - 1 + t⁻¹)²`, in place of curves of a ribbon knot with
nonzero first order signatures; depth comes from that module instead of bounds on rho invariants;
the base knots are genus one knots with Seifert matrices of diagonal `-2`, `-p` at odd primes `p`,
whose signatures are read on explicit intersection forms; signatures of one closed four-manifold
replace the rho invariants and their additivity. -/
theorem exists_solvable_quotient_infinite_rank_proved (n : ℕ) :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      m = 2 * n ∨ m = 2 * n + 1 → Concordant K J → (IsSolvable m K ↔ IsSolvable m J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F F' : AddSubgroup G,
      (F : Set G) = c '' {K | IsSolvable (2 * n) K} ∧
      (F' : Set G) = c '' {K | IsSolvable (2 * n + 1) K} ∧
      (∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (B : Type) [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
        (b : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → B),
        TopManifold.IsFlatDiscEmbedding e →
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ∃ p, p.2 = 0 ∧ (b (e p) : EuclideanSpace ℝ (Fin 4)) = x} = K.carrier → c K ∈ F') ∧
      F' ≤ F ∧ Cardinal.aleph0 ≤ Module.rank ℤ (F ⧸ F'.addSubgroupOf F) ∧
      ∃ e : (ℕ →₀ ℤ) →+ F ⧸ F'.addSubgroupOf F, Function.Injective e := by
  obtain ⟨hinv, G, _, c, hc, F, F', hF, hF', h⟩ :=
    FarTopology.Rank.solvable_quotient_of_inputs FarTopology.Rank.exists_hasChainFilling_basePrime n
  exact ⟨hinv, G, _, c, hc, F, F', hF, hF', fun K B _ _ b e he hK =>
    hF'.ge ⟨K, isSolvable_of_isFlatDiscEmbedding b he hK _, rfl⟩, h⟩

end Knot

end
