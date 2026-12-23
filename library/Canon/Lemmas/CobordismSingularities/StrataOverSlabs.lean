import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Tangle.Higher.PointBoundary

/-!
# The strata over the intervals of a direction

A stratum of codimension `j` is cut transversally over the intervals of every direction, and its
dimension is too small for this in the first `j` directions.  So it has no points over their
intervals, and it is empty on the levels with a single interval in one of them.

## Main results

* `CobordismSingularities.SingularityShape.Tuple.eq_empty_of_lt`: the strata on these levels.
-/

open HigherBord

namespace CobordismSingularities

variable {n k m l : ℕ} {K : Fin n → ℕ}

/-- A family of strata of codimension `j` with a single interval in one of the first `j` directions
is empty. -/
theorem IsStratum.eq_empty_of_lt {j c : ℕ} {L : Type} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) (hjn : j ≤ n) {i : Fin n}
    (hi : K i = 0) (hij : (i : ℕ) < j) (β : Fin m) : G β = ∅ := by
  obtain ⟨r, σ, -, hσ⟩ := h
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨x, hx, -⟩ := (hσ β).2.2.exists_mem hz
  rw [(σ β).M_eq_empty i (by omega) hi] at hx
  exact hx

/-- **The strata of codimension `j` are empty on the levels with a single interval in one of the
first `j` directions.** -/
theorem SingularityShape.Tuple.eq_empty_of_lt {X : SingularityShape n k} (p : X.Tuple m K l)
    {i : Fin n} (hi : K i = 0) {j : Fin (k + 1)} (hij : (i : ℕ) < j) (β : Fin m) :
    p.1.2 j β = ∅ :=
  (p.2.strata j).eq_empty_of_lt ((Nat.le_of_lt_succ j.isLt).trans p.2.length_le) hi hij β

end CobordismSingularities
