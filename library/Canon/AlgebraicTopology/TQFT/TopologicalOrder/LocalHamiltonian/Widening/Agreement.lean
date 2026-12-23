import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian

open Matrix

namespace ToricCodeAnyon.Agreement

/-- The printed fusion rules (41) and the printed list of four sectors `1, e, m, ε`, compared with
`ToricCodeAnyon` (`ZMod 2 × ZMod 2`, the printed `×` read as `+`, the printed `1` as `vacuum`):
`e × e = m × m = ε × ε = 1`, `e × m = ε`, `e × ε = m`, `m × ε = e`, and every label is one of
`vacuum`, `e`, `m`, `epsilon`. These are labels, not sectors: that the model has exactly four
superselection sectors is not proved here. These are labels, not sectors: the statement counts the
labels of `ToricCodeAnyon` and does not prove the printed claim of four superselection sectors,
which are not defined here.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 22, Eq. (41) and the prose
before it. -/
theorem fusion_rules :
    (e + e = vacuum ∧ m + m = vacuum ∧ epsilon + epsilon = vacuum) ∧
      (e + m = epsilon ∧ e + epsilon = m ∧ m + epsilon = e) ∧
      ∀ x : ToricCodeAnyon, x = vacuum ∨ x = e ∨ x = m ∨ x = epsilon := by
  simp only [vacuum, e, m, epsilon]
  decide

/-- The printed vacuum `1` (Eq. (41): `e × e = m × m = ε × ε = 1`; that `1` is the unit of fusion
is the usual reading, not printed there), compared with `ToricCodeAnyon.vacuum`: every label fused
with itself gives `vacuum`, and `vacuum` fused with any label gives that label.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 22, Eq. (41) and the prose
before it. -/
theorem add_self_and_vacuum_add (x : ToricCodeAnyon) : x + x = vacuum ∧ vacuum + x = x := by
  simp only [vacuum]
  revert x
  decide

/-- The printed ground state, Eq. (40) (`A_s |Ψ⟩ = +|Ψ⟩`, `B_p |Ψ⟩ = +|Ψ⟩` for all vertices and
plaquettes), compared with `ToricCodeAnyon.ofRegion`: a state satisfying (40) carries the label
`vacuum` in every region.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 21, Eq. (40), and p. 22, prose
(⸤1 (the vacuum)⸥). -/
theorem ofRegion_eq_vacuum_of_groundState {L M : ℕ} [NeZero L] [NeZero M]
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ)
    (hA : ∀ s, SquareLattice.starOperator s *ᵥ ψ = ψ)
    (hB : ∀ p, SquareLattice.plaquetteOperator p *ᵥ ψ = ψ)
    (Rv Rp : Finset (ZMod L × ZMod M)) : ofRegion ψ Rv Rp = vacuum := by
  classical
  have hv : Rv.filter (· ∈ SquareLattice.electricCharges ψ) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun s _ hs => hs.1 ?_
    have h := hs.2
    rw [hA s] at h
    exact self_eq_neg.mp h
  have hp : Rp.filter (· ∈ SquareLattice.magneticVortices ψ) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun p _ hp => hp.1 ?_
    have h := hp.2
    rw [hB p] at h
    exact self_eq_neg.mp h
  rw [ofRegion, hv, hp]
  rfl

/-- The printed electric charge `e` (p. 22: ⸤e-particles⸥, the vertices where the `+` of Eq. (40)
is replaced by `−`), compared with `ToricCodeAnyon.e` through `ToricCodeAnyon.ofRegion`: a region
made of one vertex that holds an electric charge, and no plaquette, carries the label `e`; the first
coordinate counts electric charges mod 2.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose. -/
theorem ofRegion_singleton_empty_of_mem_electricCharges {L M : ℕ} [NeZero L] [NeZero M]
    {ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ} {s : ZMod L × ZMod M}
    (hs : s ∈ SquareLattice.electricCharges ψ) : ofRegion ψ {s} ∅ = e := by
  rw [ofRegion, Finset.filter_singleton, if_pos hs, Finset.filter_empty, Finset.card_singleton,
    Finset.card_empty, Nat.cast_one, Nat.cast_zero]
  rfl

/-- The printed magnetic vortex `m` (p. 22: ⸤m-particles⸥, the plaquettes where the `+` of
Eq. (40) is replaced by `−`), compared with `ToricCodeAnyon.m` through `ToricCodeAnyon.ofRegion`:
a region made of one plaquette that holds a magnetic vortex, and no vertex, carries the label `m`;
the second coordinate counts magnetic vortices mod 2.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose. -/
theorem ofRegion_empty_singleton_of_mem_magneticVortices {L M : ℕ} [NeZero L] [NeZero M]
    {ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ} {p : ZMod L × ZMod M}
    (hp : p ∈ SquareLattice.magneticVortices ψ) : ofRegion ψ ∅ {p} = m := by
  rw [ofRegion, Finset.filter_singleton, if_pos hp, Finset.filter_empty, Finset.card_singleton,
    Finset.card_empty, Nat.cast_one, Nat.cast_zero]
  rfl

end ToricCodeAnyon.Agreement
