/-
Well-definedness of the SO(3) invariant of closed oriented 3-manifolds.
-/
import Canon.Export.Invariant.SO3KirbyMelvinValue
import Canon.Bordism.Basic

/-!
# Existence and uniqueness of the SO(3) invariant
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **The SO(3) invariant is well defined.**  Let `M` be a closed oriented 3-manifold, `r ≥ 3` an
odd integer and `a` a primitive `2r`-th root of unity in `ℂ`.  Exactly one complex number is a
value at `a` of the SO(3) invariant of `M` that is normalised to be multiplicative under
connected sum; in particular all surgery presentations give the same number.

Catalogue: qt-thm-w-export-existsunique-ismultiplicativeso3rtinvariant
Convention: closed 3-manifolds are smooth, as in `BordismB.ClosedOrientedManifold`, and need not be connected. -/
theorem existsUnique_isSO3KirbyMelvinValue (M : BordismB.ClosedOrientedManifold 3) (r : ℕ)
    (hr : 3 ≤ r) (hodd : Odd r) (a : ℂˣ) (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) :
    ∃! z : ℂ, IsSO3KirbyMelvinValue r a M.carrier M.orientation z := sorry

end Export

end
