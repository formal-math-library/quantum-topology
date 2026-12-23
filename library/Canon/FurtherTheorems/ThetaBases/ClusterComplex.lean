import Canon.Cluster.ExchangeMatrix
import Mathlib.Data.Real.Basic

/-!
# The chambers of the cluster complex

The real tropical points of the dual `A^∨` of a cluster variety `A` form one space `M°_ℝ`, on which
every seed has coordinates.  A mutation changes them by a piecewise linear rule.  The chamber of a
seed consists of the points whose coordinates in this seed are non-negative at the exchangeable
indices, and the chambers of all seeds form the cluster complex of Fock and Goncharov.

## Main definitions

* `FurtherTheorems.ThetaBases.fockGoncharovChamber`: the cluster chamber of a seed.
-/

noncomputable section

open Cluster

namespace FurtherTheorems.ThetaBases

variable {J : Type*} [DecidableEq J]

/-- The coordinates, in the seed reached by the mutations of the list, the first one first, of the
point of `M°_ℝ` that has the coordinates `x` in the seed with the matrix `ε`.  The coordinates in a
seed are the values of its basis vectors `e i`.  The mutation at `k` moves the point by the map
`T_k`, which adds `max (x k) 0` times the vector with the coordinates `-ε i k`, and the new basis
vectors are `-e k` and `e i + max (ε i k) 0 • e k`. -/
def seedCoordinates : Matrix J J ℤ → List J → (J → ℝ) → J → ℝ
  | _, [], x => x
  | ε, k :: ks, x => seedCoordinates (matrixMutation id ε k) ks fun i =>
      if i = k then -x k else x i + max (ε i k) 0 * x k - ε i k * max (x k) 0

/-- The **cluster chamber** of Fock and Goncharov of the seed reached by the mutations `ks` from a
seed with the matrix `ε` and the exchangeable indices `ex`: the real tropical points of `A^∨` whose
coordinates in the reached seed are non-negative at the exchangeable indices.  Equivalently, these
points give non-negative values, in the max-plus semifield `ℝ^T`, to the exchangeable coordinates of
the torus of `A^∨` reached by `ks` (`FurtherTheorems.ThetaBases.mem_fockGoncharovChamber_iff_xPoint`).
The points are given by their coordinates in the first seed, so that this is the preimage `T⁻¹(C⁺)`
of the positive chamber of the reached seed under the piecewise linear map `T` of the mutations.

See more: ghkk-canonical-bases-cluster p.37
See more: ghkk-canonical-bases-cluster p.34
Convention: the coordinate of a point `x` at `i` is `⟨e i, x⟩`, and `(z^{e i})^T(x) = -⟨e i, x⟩`; a common positive factor of all coordinates changes nothing; `ε i j = {e i, e j} * d j`, and any integer matrix is allowed. -/
def fockGoncharovChamber (ε : Matrix J J ℤ) {ex : Finset J} (ks : List ex) : Set (J → ℝ) :=
  {x | ∀ i ∈ ex, 0 ≤ seedCoordinates ε (ks.map Subtype.val) x i}

end FurtherTheorems.ThetaBases

end
