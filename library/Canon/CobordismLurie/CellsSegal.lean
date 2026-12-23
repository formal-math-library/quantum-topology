import Canon.HigherCat.Adjoints

/-!
# The bisimplicial space of the cells of two consecutive dimensions

For an n-uple simplicial space `X` and a number `j` the levels `X_{1, …, 1, p, q, 0, …, 0}`, with
`j - 1` entries `1` in front, form a bisimplicial space in which the first index composes
`j`-morphisms and the second composes `(j + 1)`-morphisms. It is taken here as a 2-uple simplicial
space, so that one can ask whether it is a 2-fold Segal space and whether it is complete.

## Main definitions

* `CobordismLurie.cellsSpace j X`: this 2-uple simplicial space, for `0 < j < n`; an optional
  multi-index of length `j - 1` replaces the entries `1` in front.
* `CobordismLurie.bisimplicialRow Y q`, `CobordismLurie.bisimplicialColumn Y p`: the rows
  `Y_{•, q}` and the columns `Y_{p, •}` of a 2-uple simplicial space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie

variable {N : ℕ}

/-- The bisimplicial space of two consecutive dimensions `j` and `j + 1` of an n-uple simplicial
space `X` over a multi-index `m` of length `j - 1`, as a 2-uple simplicial space. With the
directions numbered from `1`, its level at `(p, q)` is `X_{m, p, q, 0, …, 0}`: the index is `m` in
the first `j - 1` directions, `p` in direction `j`, `q` in direction `j + 1` and `0` in every later
direction, and it acts on maps through the directions `j` and `j + 1`. For `m = (1, …, 1)`, the
default, a point at `(1, 0)` is a `j`-morphism and a point at `(1, 1)` a `(j + 1)`-morphism.

See more: grady-pavlov-geometric-cobordism-hypothesis p.12
See more: calaque-scheimbauer-infinity-n-cobordisms p.13
See more: calaque-scheimbauer-infinity-n-cobordisms p.16
Convention: `m` is `(1, …, 1)` by default, the index of the `(j - 1)`-morphisms; defined for every `j` and every n-uple simplicial space, such as a value C(V, ⟨ℓ⟩) at fixed V and ⟨ℓ⟩, intended for `0 < j < n`; where a direction is missing (`j = 0` or `j ≥ n`) that index is not used. -/
def cellsSpace (j : ℕ) (X : NUpleSimplicialSpace.{u} N)
    (m : Fin (j - 1) → SimplexCategory := fun _ => ⦋1⦌) : NUpleSimplicialSpace.{u} 2 :=
  (Functor.pi' fun i : Fin N =>
    if h : (i : ℕ) + 1 < j then
      (Functor.const (Fin 2 → SimplexCategory)).obj (m ⟨i, Nat.lt_sub_iff_add_lt.mpr h⟩)
    else if (i : ℕ) + 1 = j then Pi.eval (fun _ : Fin 2 => SimplexCategory) 0
    else if (i : ℕ) = j then Pi.eval (fun _ : Fin 2 => SimplexCategory) 1
    else (Functor.const _).obj ⦋0⦌).op ⋙ X

/-- The row `Y_{•, q}` of a bisimplicial space `Y`: the simplicial space `p ↦ Y_{p, q}` in the
first index, with the second index fixed at `q`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.551.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2, opening paragraphs;
Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474; Stevenson, Covariant
model structures and simplicial localization, arXiv:1512.04815
Convention: stated for bisimplicial spaces, a bisimplicial set being one with discrete levels; in `Y_{p, q}` the first index is written first, so rows fix the second index. -/
def bisimplicialRow (Y : NUpleSimplicialSpace.{u} 2) (q : SimplexCategory) :
    SimplicialObject SSet.{u} :=
  Y.slice 0 fun _ => q

/-- The column `Y_{p, •}` of a bisimplicial space `Y`: the simplicial space `q ↦ Y_{p, q}` in the
second index, with the first index fixed at `p`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.551.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2, opening paragraphs;
Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474; Stevenson, Covariant
model structures and simplicial localization, arXiv:1512.04815
Convention: stated for bisimplicial spaces, a bisimplicial set being one with discrete levels; in `Y_{p, q}` the first index is written first, so columns fix the first index. -/
def bisimplicialColumn (Y : NUpleSimplicialSpace.{u} 2) (p : SimplexCategory) :
    SimplicialObject SSet.{u} :=
  Y.slice 1 fun _ => p

end CobordismLurie
