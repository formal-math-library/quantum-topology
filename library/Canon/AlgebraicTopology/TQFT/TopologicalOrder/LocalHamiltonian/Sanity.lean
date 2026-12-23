import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian.Widening.Agreement
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian.Widening.Agreement2

/-!
Tests for the four anyon types `1, e, m, ε` of the toric code and their fusion.
-/

namespace ToricCodeAnyon

open Matrix

/-- There are exactly four anyon types. -/
theorem card_eq_four : Fintype.card ToricCodeAnyon = 4 := by
  decide

/-- Every anyon type is one of `1`, `e`, `m`, `ε`. -/
theorem eq_vacuum_or_e_or_m_or_epsilon (x : ToricCodeAnyon) :
    x = vacuum ∨ x = e ∨ x = m ∨ x = epsilon :=
  Agreement.fusion_rules.2.2 x

/-- The four anyon types are pairwise different. -/
theorem pairwise_ne :
    vacuum ≠ e ∧ vacuum ≠ m ∧ vacuum ≠ epsilon ∧ e ≠ m ∧ e ≠ epsilon ∧ m ≠ epsilon := by
  simp only [vacuum, e, m, epsilon]
  decide

/-- The vacuum is the unit of fusion. -/
theorem vacuum_add (x : ToricCodeAnyon) : vacuum + x = x :=
  (Agreement.add_self_and_vacuum_add x).2

/-- Fusion with the vacuum on the right. -/
theorem add_vacuum (x : ToricCodeAnyon) : x + vacuum = x := by
  rw [add_comm, vacuum_add]

/-- `e × e = 1`. -/
theorem e_add_e : e + e = vacuum := Agreement.fusion_rules.1.1

/-- `m × m = 1`. -/
theorem m_add_m : m + m = vacuum := Agreement.fusion_rules.1.2.1

/-- `ε × ε = 1`. -/
theorem epsilon_add_epsilon : epsilon + epsilon = vacuum := Agreement.fusion_rules.1.2.2

/-- `e × m = ε`. -/
theorem e_add_m : e + m = epsilon := Agreement.fusion_rules.2.1.1

/-- `e × ε = m`. -/
theorem e_add_epsilon : e + epsilon = m := Agreement.fusion_rules.2.1.2.1

/-- `m × ε = e`. -/
theorem m_add_epsilon : m + epsilon = e := Agreement.fusion_rules.2.1.2.2

/-- The composite `ε` is not the vacuum: an electric charge and a magnetic vortex do not
annihilate. -/
theorem epsilon_ne_vacuum : epsilon ≠ vacuum := pairwise_ne.2.2.1.symm

/-- A state on which every vertex and every plaquette operator acts as the identity carries the
vacuum label in every region. -/
theorem ofRegion_eq_vacuum_of_groundState {L M : ℕ} [NeZero L] [NeZero M]
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ)
    (hA : ∀ s, SquareLattice.starOperator s *ᵥ ψ = ψ)
    (hB : ∀ p, SquareLattice.plaquetteOperator p *ᵥ ψ = ψ)
    (Rv Rp : Finset (ZMod L × ZMod M)) : ofRegion ψ Rv Rp = vacuum :=
  Agreement.ofRegion_eq_vacuum_of_groundState ψ hA hB Rv Rp

/-- A region made of one vertex carrying an electric charge has label `e`. -/
theorem ofRegion_singleton_empty {L M : ℕ} [NeZero L] [NeZero M]
    {ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ} {s : ZMod L × ZMod M}
    (hs : s ∈ SquareLattice.electricCharges ψ) : ofRegion ψ {s} ∅ = e :=
  Agreement.ofRegion_singleton_empty_of_mem_electricCharges hs

/-- A region made of one plaquette carrying a magnetic vortex has label `m`. -/
theorem ofRegion_empty_singleton {L M : ℕ} [NeZero L] [NeZero M]
    {ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ} {p : ZMod L × ZMod M}
    (hp : p ∈ SquareLattice.magneticVortices ψ) : ofRegion ψ ∅ {p} = m :=
  Agreement.ofRegion_empty_singleton_of_mem_magneticVortices hp

/-- A region made of one vertex carrying an electric charge and one plaquette carrying a magnetic
vortex has label `ε`. -/
theorem ofRegion_singleton_singleton {L M : ℕ} [NeZero L] [NeZero M]
    {ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ} {s p : ZMod L × ZMod M}
    (hs : s ∈ SquareLattice.electricCharges ψ) (hp : p ∈ SquareLattice.magneticVortices ψ) :
    ofRegion ψ {s} {p} = epsilon := by
  rw [ofRegion, Finset.filter_singleton, if_pos hs, Finset.filter_singleton, if_pos hp,
    Finset.card_singleton, Nat.cast_one]
  rfl

/-- On the closed torus the total label of a nonzero common eigenstate of all vertex and
plaquette operators is the vacuum. -/
theorem ofRegion_univ_univ {L M : ℕ} [NeZero L] [NeZero M]
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) (hψ : ψ ≠ 0)
    (hA : ∀ s, ∃ c : ℂ, SquareLattice.starOperator s *ᵥ ψ = c • ψ)
    (hB : ∀ p, ∃ c : ℂ, SquareLattice.plaquetteOperator p *ᵥ ψ = c • ψ) :
    ofRegion ψ Finset.univ Finset.univ = vacuum :=
  Agreement.ofRegion_univ_univ_eq_vacuum ψ hψ hA hB

end ToricCodeAnyon
