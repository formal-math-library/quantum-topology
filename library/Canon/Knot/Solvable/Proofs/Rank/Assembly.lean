/-
The infinite rank of the quotients from the base knots.
-/
import Canon.Knot.Solvable.Proofs.Rank.Family
import Canon.Knot.Solvable.Proofs.Rank.InfectionChain
import Canon.Knot.Solvable.Proofs.Rank.Obstruction
import Canon.Knot.Solvable.Proofs.Rank.Towers
import Canon.Lemmas.TopologicalTheories.Rank.Closed.Model
import Canon.Lemmas.TopologicalTheories.Rank.Family.BaseClasses
import Canon.Lemmas.TopologicalTheories.Rank.Model.AxisKnot
import Canon.Lemmas.TopologicalTheories.Rank.Model.SliceSolution
import Canon.Lemmas.TopologicalTheories.Rank.Survival.DepthStep
import Canon.Lemmas.TopologicalTheories.Rho.Closed.ClosedSignature

/-!
# The infinite rank, assembled

The slice model knot has a filling without second homology, so infection along its axis raises a
chain by one level.  Solutions and towers have closed models, in which the signature argument
applies.

## Main results

* `FarTopology.Rank.solvable_quotient_of_inputs`: the infinite rank of the quotient.
-/

open scoped Manifold
open Metric Knot CategoryTheory AlgebraicTopology Supplements
open TopologicalFour.LTwo TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

open CappedTube (Sphere₃)

/-- **The infinite rank**, from base knots. -/
theorem solvable_quotient_of_inputs
    (hbase : ∀ j : ℕ, ∃ K, HasChainFilling (basePrime j) 0 K)
    (n : ℕ) :
    (∀ (m : ℕ) (K J : Link (𝓡 3) Sphere₃ 1),
      m = 2 * n ∨ m = 2 * n + 1 → Concordant K J → (IsSolvable m K ↔ IsSolvable m J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G) (c : Link (𝓡 3) Sphere₃ 1 → G),
      IsConcordanceGroup G c ∧ ∃ F F' : AddSubgroup G,
      (F : Set G) = c '' {K | IsSolvable (2 * n) K} ∧
      (F' : Set G) = c '' {K | IsSolvable (2 * n + 1) K} ∧
      F' ≤ F ∧ Cardinal.aleph0 ≤ Module.rank ℤ (F ⧸ F'.addSubgroupOf F) ∧
      ∃ e : (ℕ →₀ ℤ) →+ F ⧸ F'.addSubgroupOf F, Function.Injective e := by
  refine solvable_quotient_of_chains hbase (fun {m k K} hK => ?_) hasTowers_of_chains
    (fun k => ?_) n
  · obtain ⟨R, r, T₁, a, hslice, hr, hz, hn, ha, hα, ha0⟩ := exists_axis_knot
    obtain ⟨W, tW, i, hi, hH⟩ := exists_acyclic_solution hslice hz
    exact exists_hasChainFilling_succ T₁ hr hn hz a ha ha0 hi hH hα hK
  · exact towerObstruction
      (fun hV hW hχ => exists_closedModel hV.isH1Bordism hW.1.isH1Bordism
        (hasDualClasses_of_isSolution hV).rank_lt_aleph0
        (hasDualClasses_of_isSolution hW.1).rank_lt_aleph0 hW.2.1 hχ) (hasBaseClasses k)
      (fun hY _ hz => hasDepthStep hY hz k)
      fun hY z hz Γ _ hΓ a ha =>
        Rho.hasClosedSignatures hΓ _ inferInstance inferInstance inferInstance hY a z ha hz

end FarTopology.Rank

end
