import Canon.Lemmas.CobordismLow.ArcsExistence

/-!
# The companion of an isomorphism of framed points

An isomorphism of framed 0-manifolds is promoted to the framed bordism swept by arcs from each
point to its image.

## Main definitions

* `CobordismLow.FramedBordism.arcs e`: the companion of the isomorphism `e`.
-/

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X X' : FramedPoints}

/-- The companion of an isomorphism `e` of framed 0-manifolds from `X` to `X'`: the cylinder on
`X` of length one with its constant framing, whose incoming end is `X` and whose outgoing end is
identified with `X'` by `e`. It is the bordism onto which the cylinder is relabelled by the
positions `arcsPos e.toFun`, and there is only one such bordism (`arcs_unique`).

See more: schommer-pries-thesis-2d-extended-tqft p.214; pstragowski-dualizable-objects-bicategories p.60
Convention: bordisms are surfaces in heights × times × `ℓ²` equal to their points near the ends, so the end identification is realised by embedded arcs from `u` (time ≤ 1/8) through two fresh copies of `ℓ²` to `e u` (time ≥ 7/8), at constant height, carrying the constant framing of the cylinder. -/
def arcs (e : X.Bijection X') : FramedBordism X X' :=
  (exists_arcs e).choose

end FramedBordism

end CobordismLow
