import Canon.CobordismSingularities.Proofs.Structured.Assembly.SlideStratum
import Canon.CobordismSingularities.Structured.Bord

/-!
# Bordisms with structured singularities without singular points

With one interval in the first direction the strata of positive codimension of a bordism with
structured singularities are empty.  Then the walls carry nothing and the radial coordinates of
the stratum of codimension zero are bounded below by a positive function of the times.

## Main results

* `CobordismSingularities.Structured.eq_empty_of_pos`: singular strata of objects are empty.
* `CobordismSingularities.Structured.walls_eq_empty`: so are the identifications of their walls.
* `CobordismSingularities.Structured.exists_radial_bound`: the bound below.
-/

open HigherBord

noncomputable section

namespace CobordismSingularities.Structured

variable {n k m l : ℕ} {X : StructuredShape n k} {K : Fin n → ℕ}

/-- With one interval in the first direction the strata of positive codimension are empty. -/
theorem eq_empty_of_pos (p : X.Tuple m K l) (hn : 0 < n) (hK : K ⟨0, hn⟩ = 0)
    (j : Fin (k + 1)) (hj : 0 < (j : ℕ)) (β : Fin m) : p.strata j β = ∅ :=
  Constancy.eq_empty_of_isBundleStratum (p.2.1 j) hn hK hj β

/-- The identification of the wall along an empty stratum is empty. -/
theorem walls_eq_empty (p : X.Tuple m K l) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    (h : p.strata i.succ β = ∅) : p.walls i j β = ∅ := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β
  refine hW.trans (Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun q hq => ?_))
  obtain ⟨zS, hS, -⟩ := hq
  exact Set.notMem_empty zS (h ▸ hS)

/-- When the strata of positive codimension are empty the radial coordinates of the stratum of
codimension zero are bounded below by a positive continuous function of the times. -/
theorem exists_radial_bound (p : X.Tuple m K l) (β : Fin m)
    (h : ∀ i : Fin k, p.strata i.succ β = ∅) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ q ∈ boxFamily p.intervals, 0 < ε q) ∧
      ∀ z ∈ p.strata 0 β, ∀ a < k, ε z.1.1.2 ≤ z.1.1.1 a := by
  refine Constancy.exists_radial_bound_of_widths fun i => ?_
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i 0 β
  refine ⟨ε, hc, hpos, fun z hz => not_lt.1 fun hlt => ?_⟩
  obtain ⟨zS, hS, -⟩ := (hε z hlt).1 hz
  exact Set.notMem_empty zS (h i ▸ hS)

end CobordismSingularities.Structured
