/-
The signs of tetrahedra with ordered vertices in an ideal triangulation of an oriented manifold.
-/
import Canon.FurtherNotions.ShapedTriangulation

/-!
# Signs of ordered tetrahedra

An order of the vertices of a tetrahedron orients it.  In an ideal triangulation of an oriented
3-manifold this orientation is that of the manifold or the opposite one, which gives the tetrahedron
a sign.

## Main definitions

* `FurtherNotions.ShapedTriangulation.orderSign`: the signs of the tetrahedra for orders of their
  vertices.
-/

noncomputable section

open TuraevViro
open scoped Manifold

namespace FurtherNotions

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

open Classical in
/-- The **sign** `ε` of the tetrahedron `t` of an ideal triangulation `K` of the oriented manifold
`(M, o)` for orders of the vertices of its tetrahedra: `1` if the order of the vertices of `t`
orients it as `M` is oriented, and `-1` if it does not.  The vertex `a` has the place `b t a` in the
order.  With the vertices `v₀, v₁, v₂, v₃` in this order the edges from `v₀` to `v₁`, `v₂`, `v₃` are
a positive frame of `t`, and this is one of `M` when the map `g` that reads the barycentric
coordinates at `v₁`, `v₂`, `v₃` as the coordinates of `ℝ³` has the local sign `1` at the barycentre.
By `FurtherNotions.ShapedTriangulation.orderSign_eq` it is the sign of a permutation: `K` numbers the
vertices so that the order `0, 1, 3, 2` orients every tetrahedron as `M` is oriented, and `ε` is the
sign of the permutation from that order to the given one.  By
`FurtherNotions.ShapedTriangulation.orderSign_eq_iff` the sign is `s` exactly if the map `g` has the
local sign `s` at the barycentre, so it is `-1` exactly if the order orients `t` against `M`.

See more: neumann-extended-bloch-group p.13 ; neumann-extended-bloch-group p.10
Convention: a generalisation: the sign is given for any orders, where the source asks that they agree on common faces; the tetrahedra are placed in `M` by a homeomorphism, so the two orientations are compared by the local degree at the barycentre. -/
def ShapedTriangulation.orderSign (K : ShapedTriangulation.{u, v} o ρ)
    (b : K.tri.Tet → Equiv.Perm (Fin 4)) (t : K.tri.Tet) : ℤ :=
  if ∃ g : EuclideanSpace ℝ (Fin 3) → M,
      (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron (K.tri.ideal t))
          (hx : K.tri.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, K.tri.cuspTorus h)ᶜ),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) ((b t).symm i.succ) = y i) → g y = K.homeo ⟨_, hx⟩) ∧
      o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) 1
  then 1 else -1

end FurtherNotions

end
