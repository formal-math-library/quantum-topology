import Canon.Bordism.Higher.Interval

/-!
# The boxing map of the spaces of intervals

A tuple of ordered closed intervals `I_0 ≤ ⋯ ≤ I_k`, with `I_j = [a_j, b_j]`, spans the interval
from `a_0` to `b_k`, the smallest one that contains them all. Sending a smooth family of tuples
to the family of these intervals is the boxing map `B : Int_k ⟶ Int_0` of Calaque and
Scheimbauer; on the `n`-fold product `Int^n` it is applied in each factor, and gives the box
`(a^1_0, b^1_{k_1}) × ⋯ × (a^n_0, b^n_{k_n})` in which an embedded bordism lies.

## Main definitions

* `HigherBord.IntSimplex.box I`: the family of the intervals spanned by a family of tuples.
* `HigherBord.Int.boxing K`: the boxing map from the level `K` of `Int` to its level `0`.
* `HigherBord.IntN.boxing K`: the boxing map from the level `K` of `Int^n` to its level
  `(0, …, 0)`.
-/

open CategoryTheory Opposite Simplicial

namespace HigherBord

/-- The box of a smooth family of ordered closed intervals `I_0 ≤ ⋯ ≤ I_k` over an extended
simplex: the family of single intervals that start at the left end point `a_0` of the first
interval and end at the right end point `b_k` of the last one. -/
def IntSimplex.box {k l : ℕ} (I : IntSimplex k l) : IntSimplex 0 l where
  a _ := I.a 0
  b _ := I.b (Fin.last k)
  smooth_a _ := I.smooth_a 0
  smooth_b _ := I.smooth_b (Fin.last k)
  lt _ s := (I.a_mono 0 (Fin.last k) (Fin.zero_le _) s).trans_lt (I.lt (Fin.last k) s)
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The boxing map `B : Int_k ⟶ Int_0` of the simplicial space of intervals, a map of simplicial
sets from the level `K` to the level `0`: it sends an `l`-simplex `I_0 ≤ ⋯ ≤ I_k`, a smooth
family of tuples of intervals with end points `a_j`, `b_j`, to the `l`-simplex of the level `0`
with end points `a_0` and `b_k`. -/
def Int.boxing (K : SimplexCategory) : Int.obj (op K) ⟶ Int.obj (op ⦋0⦌) where
  app _ := TypeCat.ofHom IntSimplex.box
  naturality _ _ _ := rfl

/-- The boxing map `B : Int^n_{k_1, …, k_n} ⟶ Int^n_{0, …, 0}` of the `n`-fold product of the
simplicial space of intervals, a map of simplicial sets from the level `K = (k_1, …, k_n)` to
the level `(0, …, 0)`: the boxing map `B : Int_{k_i} ⟶ Int_0` in each of the `n` factors. It
sends an `l`-simplex, a smooth family over the extended simplex of tuples of intervals
`I^i_0 ≤ ⋯ ≤ I^i_{k_i}` with end points `a^i_j`, `b^i_j`, to the family of the intervals from
`a^i_0` to `b^i_{k_i}`, whose interiors are the sides of the open box
`(a^1_0, b^1_{k_1}) × ⋯ × (a^n_0, b^n_{k_n})`, the smallest open box containing the intervals.

See more: calaque-scheimbauer-infinity-n-cobordisms p.32
See more: calaque-scheimbauer-infinity-n-cobordisms p.32
Convention: the target is the level `(0, …, 0)` of `Int^n`, whose simplices are families of closed intervals from `a^i_0` to `b^i_{k_i}`; the source reads an element of `Int_0` as the open interval between its end points, so the image is the family of open boxes; `n = 0` is allowed; `n = 1` is the map of `Int`. -/
def IntN.boxing {n : ℕ} (K : Fin n → SimplexCategory) :
    (IntN n).obj (op K) ⟶ (IntN n).obj (op fun _ => ⦋0⦌) where
  app L := TypeCat.ofHom fun I i => (Int.boxing (K i)).app L (I i)
  naturality _ _ _ := rfl

end HigherBord
