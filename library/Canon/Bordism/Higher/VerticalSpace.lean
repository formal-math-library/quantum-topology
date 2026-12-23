import Canon.Bordism.Higher.PBordSimplex
import Canon.Bordism.Higher.TangentSpace

/-!
# The vertical tangent spaces of a family over the extended simplex

A family of embedded bordisms over the extended simplex `|Δ^l|_e` is a subset `M` of
`ℝ^r × ℝ^d × |Δ^l|_e`.  Its vertical tangent space at a point, also called the tangent space
along the fibres, consists of the tangent vectors of `M` that the derivative of the projection to
the simplex kills: the tangent vectors of the member of the family through the point.  A
tangential structure on a family is given on these spaces, see `Canon.Bordism.Higher.StrSimplex`.

## Main definition

* `HigherBord.verticalSpace M x`: the vertical tangent space of a family `M` at the point `x`,
  a subspace of `ℝ^r × ℝ^d`.
-/

namespace HigherBord

variable {r d l : ℕ}

/-- The vertical tangent space at the point `x` of a family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` over the
extended simplex, as a subspace of `ℝ^r × ℝ^d`: the vectors `(u, w)` such that `(u, w, 0)` is
tangent at `x` to `M`, seen inside the vector space `ℝ^r × ℝ^d × ℝ^(l+1)`.  These are the tangent
vectors of `M` that the derivative of the projection to the simplex kills.

See more: standard textbooks
Convention: the vectors are recorded by their components in ℝ^r × ℝ^d; the notion is meant for points where M is a submanifold submersed onto the simplex; at a point of the closure of M where M has no local equation in ℝ^r × ℝ^d × ℝ^(l+1) the value is all of ℝ^r × ℝ^d, and outside the closure of M it is zero. -/
noncomputable def verticalSpace (M : Set (Total r d l)) (x : Total r d l) :
    Submodule ℝ ((Fin r → ℝ) × (Fin d → ℝ)) :=
  (tangentSpace (Total.toAmbient '' M) x.toAmbient).comap
    (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)))

end HigherBord
