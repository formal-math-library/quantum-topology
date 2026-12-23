/-
Well-definedness of the Witten–Reshetikhin–Turaev `SU(n)` invariants.
-/
import Canon.Export.Invariant.WittenSUValue
import Canon.Bordism.Basic

/-!
# Existence and uniqueness of the `SU(n)` invariant
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **The `SU(n)` invariants exist and are unique.**  Let `M` be a closed connected oriented
3-manifold, `n ≥ 2` and `k ≥ 0` integers.  Exactly one complex number is a value of the
Witten–Reshetikhin–Turaev `SU(n)` invariant of `M` at level `k`, so all surgery presentations
give the same number.

Catalogue: qt-thm-w-export-existsunique-iswittensuinvariant
Convention: closed 3-manifolds are smooth, as in `BordismB.ClosedOrientedManifold`. -/
theorem existsUnique_isWittenSUValue (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∃! z : ℂ, IsWittenSUValue n k M.carrier M.orientation z := sorry

end Export

end
