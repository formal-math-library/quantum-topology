import Canon.Bordism.Higher.DefiningSubmersion
import Canon.Bordism.Higher.Submanifold

/-!
# The tangent space of a subset of a real vector space at a point

A smooth submanifold `M` of a real normed space `E` is handled in `Canon.Bordism.Higher` as a
subset that is, near each of its points, the zero set of a local defining submersion.  Its
tangent space at a point `x` is then a linear subspace of `E`: the kernel of the derivative at
`x` of a local defining submersion of `M` at `x`.  To have a definition with no choice of a
submersion, we take the vectors killed by the derivatives of all of them; for a complete space
`E` and a point `x` of `M` these kernels all coincide (a consequence of the inverse function
theorem, `HigherBord.tangentSpace_eq_ker_of_isLocalDefiningSubmersion`).  For a
finite-dimensional `E` the local equations of `Canon.Bordism.Higher.Submanifold`, with values in
`ℝ^c` and smooth on the whole space, give the same subspace (`HigherBord.mem_tangentSpace_iff`).

## Main definition

* `HigherBord.tangentSpace M x`: the tangent space of `M` at `x`, a subspace of `E`.
-/

universe u_1

namespace HigherBord

variable {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangent space at the point `x` of a subset `M` of a real normed space `E`, as a linear
subspace of `E`: the vectors killed by the derivative at `x` of every local defining submersion
of `M` at `x`, that is, the intersection of the kernels of these derivatives.  The submersions
take their values in the normed spaces of the universe of `E`, which loses nothing: a right
inverse of the derivative embeds the target into `E`.

See more: standard textbooks
Convention: E complete and M a split submanifold near x: then all local defining submersions have one kernel at x. Other values are defaults: for incomplete E the intersection of the kernels; in the closure of M with no submersion the whole space; outside the closure zero. -/
noncomputable def tangentSpace (M : Set E) (x : E) : Submodule ℝ E :=
  sInf {K | ∃ (G : Type u_1) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (F : E → G),
    IsLocalDefiningSubmersion M x F ∧ K = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G)}

end HigherBord
