/-
States of BF-like theories whose perturbative order is bounded below.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# States of bounded order

The states that arise in perturbation theory are series in `ħ` and the fields in which, for cubic
vertices, twice the power of `ħ` plus the number of fields grows with the number of vertices.

## Main definitions

* `FieldTheoryResults.BVBFV.boundedOrderStates`: the states whose perturbative order is bounded below.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ} [T2Space N] [CompactSpace N]

/-- The weight of a list of variables: one for a residual variable, the number of letters for a
composite field. -/
def listWeight (l : List (compositeSpace n N ι ρ aPart deg).Point) : ℤ :=
  (l.map fun x => x.1.elim (fun _ => (1 : ℤ)) fun c => (c.2.1.1.length : ℤ)).sum

variable (ι aPart ρ deg) in
/-- **The states of bounded perturbative order**, an auxiliary subspace of the space of states: the
states whose coefficient of `ħ ^ e` on a list vanishes when twice `e` plus the weight of the list is
below a bound, the same for all lists. They are the limits of combinations of regular functionals
all of whose terms are above one such bound
(`FieldTheoryResults.BVBFV.mem_boundedOrderStates_iff_forall_exists_mem_span`). If every vertex of a theory
has at least three half-edges, then its normalised states in the space of states are of this kind
(`FieldTheoryResults.BVBFV.mem_boundedOrderStates_iff_of_isNormalisedState`); so are those of BF and split
Chern–Simons theory, if the hidden faces vanish
(`FieldTheoryResults.BVBFV.mem_boundedOrderStates_of_isNormalisedState`).

See more: cmr-perturbative-quantum-gauge p.54
See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.56
Convention: auxiliary: the states of p.54 that are series of perturbation theory, completing regular functionals, on which changes of data integrate (for cubic vertices twice `e` plus the weight counts vertices up to a constant); the bound may fail for vertices with fewer than three half-edges. -/
def boundedOrderStates (oN : Manifold.Orientation (𝓡 n) N) :
    Submodule (LaurentSeries ℂ)
      (List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) where
  carrier := {F | F ∈ stateSpace ι aPart ρ deg oN ∧
    ∃ c : ℤ, ∀ l e, 2 * e + listWeight l < c → (F l).coeff e = 0}
  add_mem' := by
    rintro F G ⟨hF, c, hc⟩ ⟨hG, c', hc'⟩
    refine ⟨Submodule.add_mem _ hF hG, min c c', fun l e he => ?_⟩
    rw [Pi.add_apply, HahnSeries.coeff_add, hc l e (he.trans_le (min_le_left _ _)),
      hc' l e (he.trans_le (min_le_right _ _)), add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, 0, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro a F ⟨hF, c, hc⟩
    refine ⟨Submodule.smul_mem _ a hF, 2 * a.order + c, fun l e he => ?_⟩
    show (a * F l).coeff e = 0
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < a.order
    · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    · rw [hc l p.2 (by linarith [not_lt.1 h]), mul_zero]

end FieldTheoryResults.BVBFV
