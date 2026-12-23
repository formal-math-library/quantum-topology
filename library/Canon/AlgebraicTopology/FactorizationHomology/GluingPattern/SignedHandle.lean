import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern

/-!
# Signed positions of the handles of a gluing pattern

Two handles `H_i`, `H_j` with `i < j` of a gluing pattern are linked, nested or unlinked, and each
of these positions carries a sign: `+` when the handle of smaller index is also the one whose
first foot comes first on the boundary, and `-` otherwise.
-/

namespace GluingPattern

variable {n : ℕ}

/-- The signed position of the pair of handles `H_i`, `H_j` of the gluing pattern `P`, for
`i < j`: the position linked, nested or unlinked that `handlePosition` reads off the order of
the four feet, with the sign `1` if the first foot of `H_i` comes before the first foot of `H_j`
and the sign `-1` if it comes after.

See more: bzbj-integrating-quantum-groups p.36 -/
def signedHandlePosition (P : GluingPattern n) (i j : Fin n) (_ : i < j) :
    HandlePosition × SignType :=
  (P.handlePosition i j, if P.foot (.inl i) < P.foot (.inl j) then 1 else -1)

end GluingPattern
