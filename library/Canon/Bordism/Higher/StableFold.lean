import Canon.Bordism.Higher.Stable

/-!
# The `n`-fold simplicial space `PBord_n`

In the `d`-uple simplicial space `HigherBord.PBord n d` of bordisms embedded in `ℝ^∞ × ℝ^d`, the
dimension `n` of the bordisms and the number `d` of box directions are independent.  The space
`PBord_n` of Calaque and Scheimbauer, which presents the `(∞, n)`-category of bordisms, is the
case in which the two agree: `n`-dimensional bordisms cut by intervals in `n` directions.

## Main definitions

* `HigherBord.PBordFold n`: the `n`-fold simplicial space `PBord_n`.
* `HigherBord.PBordFold.intervals p`, `HigherBord.PBordFold.total p`: the intervals and the total
  space of a simplex `p` of `PBord_n`.
-/

open CategoryTheory Opposite

namespace HigherBord

/-- The `n`-fold simplicial space `PBord_n`: the colimit, over the finite-dimensional subspaces
`V` of `ℝ^∞`, of the `n`-fold simplicial spaces `PBord_n^V` of `n`-dimensional bordisms embedded
in `V × ℝ^n`, along the maps induced by the inclusions of subspaces.  It is the space of bordisms
embedded in `ℝ^∞ × ℝ^d` with as many box directions `d` as the bordisms have dimensions.

See more: calaque-scheimbauer-infinity-n-cobordisms p.45; calaque-scheimbauer-infinity-n-cobordisms p.45
Convention: the countably infinite-dimensional space `W` of the source is `ℝ^∞`, the space of finitely supported real sequences, and the homotopy colimit is formed levelwise as the union of the increasing chain of the spaces for `V = ℝ^r`, which is cofinal among the finite-dimensional subspaces. -/
def PBordFold (n : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  PBord n n

namespace PBordFold

variable {n : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The intervals of a simplex of `PBord_n`: in each of the `n` box directions, a family over
the extended simplex of ordered closed intervals. -/
def intervals (p : ((PBordFold n).obj K).obj L) (i : Fin n) :
    IntSimplex (K.unop i).len L.unop.len :=
  PBord.intervals p i

/-- The total space of a simplex of `PBord_n`: the subset of `ℝ^∞ × ℝ^n × |Δ^l|_e` formed by
the bordisms of the family. -/
def total (p : ((PBordFold n).obj K).obj L) : Set (TotalInf n L.unop.len) :=
  PBord.total p

end PBordFold

end HigherBord
