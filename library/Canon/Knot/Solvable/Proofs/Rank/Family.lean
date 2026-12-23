/-
The iterated infections of the base knots.
-/
import Canon.Knot.Solvable.Proofs.Rank.Independence
import Canon.Lemmas.TopologicalTheories.Rank.Interface

/-!
# The family of knots

From base knots with base fillings and a step that infects the model knot by a knot with a chain,
every level has knots with chains over each base parameter, and these are solvable at that level.
Their combinations bound towers, so the quotient has infinite rank.

## Main definitions

* `FarTopology.Rank.HasChainFilling m n K`: a zero surgery on `K` bounds a chain of height `n`.

## Main results

* `FarTopology.Rank.solvable_quotient_of_chains`: the infinite rank from these ingredients.
-/

open scoped Manifold
open Metric Knot AlgebraicTopology

noncomputable section

namespace FarTopology.Rank

/-- The zero surgery along a tube of `K` bounds a chain of height `n` over the parameter `m`. -/
def HasChainFilling (m n : ℕ) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Prop :=
  ∃ (T : Tube K) (W : Type) (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W))
    (z : singularChain W 4), T.IsZeroFramed ∧ IsChain m n i z

/-- A chain is a solution of its height. -/
theorem IsChain.isSolution {m n : ℕ} {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} {z : singularChain W 4} (h : IsChain m n i z) :
    TopManifold.IsSolution (2 * n) i := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

/-- A knot with a chain filling is solvable at its height. -/
theorem HasChainFilling.isSolvable {m n : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : HasChainFilling m n K) :
    IsSolvable (2 * n) K := by
  obtain ⟨T, W, tW, i, z, hT, hi⟩ := h
  exact ⟨T, T.ZeroSurgerySpace, inferInstance, W, tW, i, hT, T.isDehnSurgery_zeroSurgerySpace,
    hi.isSolution⟩

/-- **The infinite rank from chains.** -/
theorem solvable_quotient_of_chains
    (hbase : ∀ j : ℕ, ∃ K, HasChainFilling (basePrime j) 0 K)
    (hinfect : ∀ {m n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      HasChainFilling m n K → ∃ K', HasChainFilling m (n + 1) K')
    (htowers : ∀ {n : ℕ} {Q : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      (∀ j, HasChainFilling (basePrime j) n (Q j)) → HasTowers n Q)
    (hobs : ∀ n, TowerObstruction n) (n : ℕ) :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      m = 2 * n ∨ m = 2 * n + 1 → Concordant K J → (IsSolvable m K ↔ IsSolvable m J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F F' : AddSubgroup G,
      (F : Set G) = c '' {K | IsSolvable (2 * n) K} ∧
      (F' : Set G) = c '' {K | IsSolvable (2 * n + 1) K} ∧
      F' ≤ F ∧ Cardinal.aleph0 ≤ Module.rank ℤ (F ⧸ F'.addSubgroupOf F) ∧
      ∃ e : (ℕ →₀ ℤ) →+ F ⧸ F'.addSubgroupOf F, Function.Injective e := by
  have hfamily : ∀ n j : ℕ, ∃ K, HasChainFilling (basePrime j) n K := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih => exact fun j => (ih j).elim fun K hK => hinfect hK
  choose Q hQ using hfamily n
  exact solvable_quotient_of_towers n (fun j => (hQ j).isSolvable) (htowers hQ) (hobs n)

end FarTopology.Rank

end
