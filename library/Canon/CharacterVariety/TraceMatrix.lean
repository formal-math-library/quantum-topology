import Canon.CharacterVariety.Character
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.MinMax

/-!
# The trace-coordinate matrix of González-Acuña and Montesinos

For a family `a` of elements of a group `G`, indexed by a linearly ordered type, the trace
functions `t_i` of the `a i` and `t_ij` of the products `a i * a j`, `i < j`, are functions on the
set of `SL₂(ℂ)`-characters of `G`.  The matrix `M` with `M i i = t_i ^ 2 - 4` and
`M i j = M j i = 2 * t_ij - t_i * t_j` is used by González-Acuña and Montesinos to write down
equations for the character variety of a free group.

## Main definition

* `CharacterVariety.traceCoordinateMatrix a`: the matrix `M`.
-/

namespace CharacterVariety

/-- The matrix `M = (M i j)` attached to a family `a` of elements of a group `G` indexed by a
linearly ordered type: the square matrix of complex functions on the set of `SL₂(ℂ)`-characters
of `G` whose diagonal entries are `M i i = t_i ^ 2 - 4` and whose entries for `i < j` are
`M i j = M j i = 2 * t_ij - t_i * t_j`, where `t_i` is the trace function of `a i` and `t_ij` is
the trace function of the product `a i * a j`.

See more: bullock-characters p.13; bullock-characters p.13
Convention: the source takes for `a` a free generating set, indexed by `1, …, n`, of the free fundamental group of a handlebody; here `a` is any family of elements of any group, indexed by any linearly ordered type. -/
def traceCoordinateMatrix {G ι : Type*} [Group G] [LinearOrder ι] (a : ι → G) :
    Matrix ι ι (characterSet G → ℂ) :=
  Matrix.of fun i j =>
    if i = j then traceFunction (a i) ^ 2 - 4
    else 2 * traceFunction (a (min i j) * a (max i j)) -
      traceFunction (a (min i j)) * traceFunction (a (max i j))

end CharacterVariety
