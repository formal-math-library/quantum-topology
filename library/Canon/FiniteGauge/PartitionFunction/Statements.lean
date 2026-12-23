/-
The partition function of untwisted finite gauge theory on a closed manifold.
-/
import Canon.FiniteGauge.PartitionFunction
import Canon.TopManifold.Closed
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The partition function as a count of homomorphisms

On a closed connected manifold the partition function of untwisted finite gauge theory with
gauge group `Γ` is the number of homomorphisms from the fundamental group to `Γ`, divided by
the order of `Γ`.
-/

universe u v

namespace FiniteGauge

/-- **Freed–Quinn, formula (5.14).** Let `Γ` be a finite group and `X` a connected closed
manifold of dimension `d + 1`, with a base point `x`. The set of homomorphisms `π₁(X, x) →* Γ`
is finite. If a set `s` of such
homomorphisms contains exactly one member of every orbit of `Γ` acting by conjugation, then the
partition function of `X` is the sum over `r ∈ s` of `1 / #C_r`, where `C_r` is the centraliser
in `Γ` of the image of `r`; this sum is the sum over all homomorphisms `β` of
`1 / (#C_β * #[β])`, where `[β]` is the set of conjugates of `β`; and that sum is
`(1 / #Γ) * #Hom(π₁(X, x), Γ)`. So the partition function times the order of `Γ` is the number
of homomorphisms `π₁(X, x) →* Γ`.

Catalogue: qt-prop-dijkgraaf-witten-partition-function-as-a-homomorphism-count
Convention: the manifold is a closed topological manifold; no smooth structure or orientation is assumed, and the base point is arbitrary.
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology; Freed, Quinn (1993), Chern-Simons theory with finite gauge group. -/
theorem partitionFunction_eq_card_monoidHom_div_card (Γ : Type v) [Group Γ] [Finite Γ] (d : ℕ)
    (X : Type u) [TopologicalSpace X] [ConnectedSpace X]
    (hX : TopManifold.IsClosedManifold (d + 1) X) (x : X) :
    Finite (FundamentalGroup X x →* Γ) ∧
      (∀ s : Set (FundamentalGroup X x →* Γ),
        (∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) →
          partitionFunction Γ X =
              ∑ᶠ r ∈ s, 1 / (Nat.card (Subgroup.centralizer (Set.range r)) : ℚ) ∧
            ∑ᶠ r ∈ s, 1 / (Nat.card (Subgroup.centralizer (Set.range r)) : ℚ) =
              ∑ᶠ β : FundamentalGroup X x →* Γ,
                1 / ((Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) *
                  (Nat.card {β' : FundamentalGroup X x →* Γ //
                    ∃ g : Γ, ∀ γ, β' γ = g * β γ * g⁻¹} : ℚ))) ∧
      ∑ᶠ β : FundamentalGroup X x →* Γ,
          1 / ((Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) *
            (Nat.card {β' : FundamentalGroup X x →* Γ //
              ∃ g : Γ, ∀ γ, β' γ = g * β γ * g⁻¹} : ℚ)) =
        1 / (Nat.card Γ : ℚ) * (Nat.card (FundamentalGroup X x →* Γ) : ℚ) ∧
      partitionFunction Γ X * (Nat.card Γ : ℚ) =
        (Nat.card (FundamentalGroup X x →* Γ) : ℚ) :=
  sorry

end FiniteGauge
