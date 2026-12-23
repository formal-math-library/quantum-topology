/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.Expansion
import Canon.Lemmas.Cluster.Bipartite.GeneratingSubring

/-!
# Values of the variables of a truncated character

In the field of the bipartite quiver with a frozen copy `F k` of its vertices, `x k` being the
cluster and `x' k` the new variables of the neighbours, the two variables at a vertex of a
truncated character go to `F k / x k` and `x k` at the vertices of `I₀` and to `F k / x' k` and
`x' k` at the others.

## Main definitions

* `Cluster.bipartiteSign`, `Cluster.bipartiteAdjacency`, `Cluster.signedReflect`.
* `Cluster.lowerValue`, `Cluster.upperValue`, `Cluster.rootValue`.
* `Cluster.IsReflectionRule`: the change of expansion numbers under a reflection at one part.
-/

noncomputable section

namespace Cluster

open Finset

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))

/-- The sign of an exchangeable label: `-1` on `I₀` and `1` on the other vertices. -/
def bipartiteSign (k : mutableLabels n) : ℤ :=
  if mutableVertex k ∈ I₀ then -1 else 1

/-- The number of edges between two exchangeable labels. -/
def bipartiteAdjacency (k l : mutableLabels n) : ℕ :=
  if A (mutableVertex k) (mutableVertex l) < 0 then 1 else 0

/-- The value of the lower variable at a vertex. -/
def lowerValue (k : Fin n) : DoubledField n :=
  indeterminates (Fin.natAdd n k) /
    if k ∈ I₀ then indeterminates (Fin.castAdd n k) else neighbourVariable A k

/-- The value of the upper variable at a vertex. -/
def upperValue (k : Fin n) : DoubledField n :=
  if k ∈ I₀ then indeterminates (Fin.castAdd n k) else neighbourVariable A k

/-- The value of the inverse root monomial at a vertex. -/
def rootValue (k : Fin n) : DoubledField n :=
  (∏ l ∈ neighbourVertices A k, if k ∈ I₀ then lowerValue A I₀ l else upperValue A I₀ l) /
    indeterminates (Fin.natAdd n k)

variable {ι : Type*} [Fintype ι]

/-- The reflection at the members of sign `1`, the sums taking positive parts. -/
def signedReflect (a : ι → ι → ℕ) (ε : ι → ℤ) (γ : ι → ℤ) : ι → ℤ :=
  fun j => if ε j = 1 then (∑ k, (a k j : ℤ) * max (γ k) 0) - γ j else γ j

/-- The multiplicities with the members of sign `-1` replaced by their complements in `γ`. -/
def complementAt (ε : ι → ℤ) (γ : ι → ℤ) (β : ι → ℕ) : ι → ℕ :=
  fun k => if ε k = 1 then β k else (γ k).toNat - β k

/-- The numbers `g γ β` change by the rule of `IsExpansionRule` under the reflection at the part of
sign `1` for every `γ`, positive parts and the powers of `1 + X j` for negative `γ j` included. -/
def IsReflectionRule {m : ℕ} {ex : Finset (Fin m)} (a : ex → ex → ℕ) (ε : ex → ℤ)
    (g : (ex → ℤ) → (ex → ℕ) → ℕ) : Prop :=
  ∀ γ, ∀ μ ∈ expansionBox (univ.filter fun k => ε k ≠ 1) γ,
    (∏ j with ε j = 1, (1 + MvPolynomial.X j : MvPolynomial ex ℕ) ^
        ((∑ k, a k j * μ k) + (-γ j).toNat)) *
        ∑ ν ∈ expansionBox (univ.filter fun k => ε k = 1) γ,
          (g γ (μ + ν) : MvPolynomial ex ℕ) * ∏ j with ε j = 1, MvPolynomial.X j ^ ν j =
      (∏ j with ε j = 1, (1 + MvPolynomial.X j) ^ (γ j).toNat) *
        ∑ ν ∈ expansionBox (univ.filter fun k => ε k = 1) (signedReflect a ε γ),
          (g (signedReflect a ε γ) (complementAt ε γ (μ + ν)) : MvPolynomial ex ℕ) *
            ∏ j with ε j = 1, MvPolynomial.X j ^ ν j

end Cluster
