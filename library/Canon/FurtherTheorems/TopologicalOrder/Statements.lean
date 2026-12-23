import Canon.Quantum.EnergyLevel
import Canon.Quantum.TorusTopologicalOrder
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral bands of perturbed topologically ordered models

For a frustration-free model of commuting projectors on a discrete torus with topological order,
and a weak perturbation by terms that decay exponentially with their radius, the levels that come
from the smallest eigenvalues of the model form bands separated by a constant gap, and the lowest
band is exponentially narrow in the linear size.
-/

open Quantum

namespace FurtherTheorems.TopologicalOrder

/-- **Spectral bands separated by constant gaps** (Bravyi, Hastings, Michalakis). Let `D`, `d`,
`r` and the positive constants `c`, `α`, `J`, `μ` be fixed. There are `ε₀ > 0`, `κ > 0` and `C` such
that the following holds on the torus of every size `L`, for every frustration-free model
`H₀ = ∑ Q u` of commuting projectors in balls of radius `r` with topological order up to a length
`Lstar ≥ c L ^ α`, every perturbation `V = ∑ V u s` with terms of norm at most `J exp (-μ s)` in
the balls of radius `s`, every `m` and every `ε` with `(m + 1) |ε| < ε₀`. The levels of
`H = H₀ + ε V` with the numbers of the levels of `H₀` that are equal to one eigenvalue `e ≤ m` form
a band: up to an energy shift common to all bands they lie within `C (m + 1) |ε|` of `e`, and every
level of `H` that belongs to a larger eigenvalue of `H₀` is higher by at least `1 / 2`. If
`Lstar ≥ c L`, the band of the smallest eigenvalue, which is `0`, has width at most `C exp (-κ L)`.

Catalogue: qt-thm-w-part-tqo-stability-2

See more: bhm-topological-quantum-order p.1
See more: bhm-topological-quantum-order p.4
Convention: the smallest eigenvalues are those up to a bound `m` that does not depend on the size, and the bound `ε₀ / (m + 1)` on `ε` depends on `m` alone; levels are matched by their place in increasing order with multiplicity. -/
theorem torusModel_spectralBands (D d r : ℕ) (c α J μ : ℝ) (hc : 0 < c) (hα : 0 < α) (hJ : 0 < J)
    (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ C : ℝ, ∀ (L : ℕ) [NeZero L],
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * (L : ℝ) ^ α ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ J * Real.exp (-(μ * s))) →
          ∀ (m : ℕ) (ε : ℝ), (m + 1) * |ε| < ε₀ →
            let H₀ := ∑ u, Q u
            let H := H₀ + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            (∃ E : ℝ, ∀ i, energyLevel H₀ i ≤ m →
              |energyLevel H i - (E + energyLevel H₀ i)| ≤ C * (m + 1) * |ε| ∧
                ∀ j, energyLevel H₀ i < energyLevel H₀ j →
                  energyLevel H i + 1 / 2 ≤ energyLevel H j) ∧
            (c * L ≤ Lstar → ∀ i j, energyLevel H₀ i = 0 → energyLevel H₀ j = 0 →
              energyLevel H j - energyLevel H i ≤ C * Real.exp (-(κ * L))) := sorry

/-- **The lowest band is exponentially narrow** (Bravyi, Hastings, Michalakis). Let `D`, `d`, `r`
and the positive constants `c`, `J`, `μ` be fixed. There are `ε₀ > 0`, `κ > 0` and `L₀` such that,
on the torus of every size `L ≥ L₀`, for every frustration-free model of commuting projectors in
balls of radius `r` with topological order up to a length `Lstar ≥ c L` and every perturbation
`ε ∑ V u s` with `|ε| < ε₀` and terms of norm at most `J exp (-μ s)` in the balls of radius `s`, the
`g` lowest levels lie within `exp (-κ L)` of each other, for `g` the dimension of the ground space
of the model.

Catalogue: qt-thm-w-part-tqo-stability-1

See more: bhm-topological-quantum-order p.7 -/
theorem torusModel_groundBand_le_exp (D d r : ℕ) (c J μ : ℝ) (hc : 0 < c) (hJ : 0 < J)
    (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * L ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ J * Real.exp (-(μ * s))) →
          ∀ ε : ℝ, |ε| < ε₀ →
            let g := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
            let H := (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)), (i : ℕ) < g → (j : ℕ) < g →
              energyLevel H j - energyLevel H i ≤ Real.exp (-(κ * L)) := sorry

end FurtherTheorems.TopologicalOrder
