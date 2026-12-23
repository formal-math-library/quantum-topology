/-
Fields with a fixed boundary value.
-/
import Canon.BlobComplex.Fields

/-!
# Boundary values

A boundary value of a manifold `Y` is a field on `∂Y`; in dimension `0` there is just one.

## Main definitions

* `BlobComplex.SystemOfFields.BoundaryValue S Y`: the fields on `∂Y`.
* `BlobComplex.SystemOfFields.HasBoundary S a d`: the field `a` restricts to `d`.
-/

noncomputable section

namespace BlobComplex.SystemOfFields

variable {n : ℕ} (S : SystemOfFields n)

/-- A **boundary value** for `Y`: a field `d` on the boundary of `Y`.

See more: morrison-walker-blob-complex p.14
See more: morrison-walker-blob-complex p.26
Convention: in dimension `0`, where the boundary is empty, there is exactly one. -/
def BoundaryValue : ∀ {k : ℕ}, Manifold k → Type
  | 0, _ => PUnit
  | _ + 1, Y => S.Field Y.boundary

/-- The field `a` on `Y` restricts to `d` on the boundary. -/
def HasBoundary : ∀ {k : ℕ} {Y : Manifold k}, S.Field Y → S.BoundaryValue Y → Prop
  | 0, _, _, _ => True
  | _ + 1, _, a, d => S.bd a = d

end BlobComplex.SystemOfFields

end
