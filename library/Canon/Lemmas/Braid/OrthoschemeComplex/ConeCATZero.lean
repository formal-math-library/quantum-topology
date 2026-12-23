/-
From the cone of noncrossing partitions to the orthoscheme complex of the braid group.
-/
import Canon.Lemmas.Braid.OrthoschemeComplex.Chart
import Canon.Lemmas.Braid.OrthoschemeComplex.LocalToGlobal

/-!
# The complex is CAT(0) when the cone is

The small balls of the orthoscheme complex come from the cone of the lattice of noncrossing
partitions, so by the theorem of Cartan and Hadamard the complex is CAT(0) when that cone is.

## Main results

* `Braid.OrthoschemeComplex.isCATZero_of_isCATZeroSet_cone`: the criterion.
-/

open Geometry NoncrossingPartition

namespace Braid.OrthoschemeComplex

/-- **The complex is CAT(0) when the cone is.** If, for the lattice of noncrossing partitions of
`n ≥ 2` points, the cones of all intervals are geodesic and CAT(0), the orthoscheme complex on
`n` strands is CAT(0). -/
theorem isCATZero_of_isCATZeroSet_cone {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ [Fintype (NoncrossingPartition n)] (a b : NoncrossingPartition n), a < b →
      Metric.HasGeodesics (OrthoschemeCone (n - 1) rank a b) ∧
        Metric.IsCATZeroSet (Set.univ : Set (OrthoschemeCone (n - 1) rank a b))) :
    EMetric.IsCATZero (OrthoschemeComplex n) := by
  have : Finite (NoncrossingPartition n) :=
    Finite.of_injective (fun p : NoncrossingPartition n => fun x y => p.1 x y) fun p q h =>
      Subtype.ext (Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y))
  have := Fintype.ofFinite (NoncrossingPartition n)
  have hlt : discrete n < indiscrete n := by
    refine lt_of_le_of_ne (discrete_le _) fun e => ?_
    have h : (discrete n).1 ⟨0, by omega⟩ ⟨1, hn⟩ := e ▸ trivial
    exact absurd (show (⟨0, by omega⟩ : Fin n) = ⟨1, hn⟩ from h) (by simp)
  obtain ⟨hG, hC⟩ := h _ _ hlt
  exact isCATZero_of_forall_isCATZeroSet_ball
    (forall_isCATZeroSet_ball_of_noncrossing (by omega) hG hC)

end Braid.OrthoschemeComplex
