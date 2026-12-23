import Canon.HigherCat.Cell
import Canon.HigherCat.PointedEvaluation

/-!
# Objects of a category given by a delooping

An `E_k`-monoidal `(∞, n)`-category is given by its `k`-fold delooping, a `(k + n)`-uple
simplicial space.  Its objects are the `k`-morphisms of the delooping: its space of objects is
the level at the multi-index with `k` ones followed by zeros.  A monoidal functor, a pointed map
of deloopings, has a value in this space at every object of its source.

## Main definitions

* `HigherCat.deloopingObjects k X`: the space of objects of the category that `X` deloops.
* `HigherCat.pointedMapSpace.evalObject k j X x a`: evaluation of pointed maps at an object.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ}

/-- The space of objects `obj(𝒞)`, also written `𝒞^∼`, of the `E_k`-monoidal higher category `𝒞`
whose `k`-fold delooping is `X`.  The category `𝒞` is the `k`-fold looping of `X`, so its objects
are the `k`-morphisms of `X`, the level `(1, …, 1, 0, …, 0)` with `k` ones; `X` being connected
below degree `k` when it is a delooping, that level needs no base points.  For `k = 0` it is the
space of objects of `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: ayala-francis-cobordism-hypothesis p.25
See more: calaque-scheimbauer-infinity-n-cobordisms p.25
Convention: an E_k-monoidal (∞,n)-category is its k-fold delooping X, here with N = k + n directions, the delooping ones first; the level is taken for every N-uple simplicial space, and it is the ∞-groupoid of objects when X is a k-monoidal complete n-fold Segal space. -/
def deloopingObjects (k : ℕ) (X : NUpleSimplicialSpace.{u} N) : SSet.{u} :=
  X.obj (op (cellIndex N k))

/-- Evaluation of monoidal functors at an object: for deloopings `A`, with base `j : A₀ ⟶ A`, and
`X`, with base object `x`, the map from the space of pointed maps to the space of objects of the
category delooped by `X` that sends a functor to its value at the object `a` of the category
delooped by `A`.

See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: monoidal functors are pointed maps of deloopings; `a` is a vertex of the space of objects of the source. -/
noncomputable def pointedMapSpace.evalObject (k : ℕ) {A₀ A : NUpleSimplicialSpace.{u} N}
    (j : A₀ ⟶ A) (X : NUpleSimplicialSpace.{u} N) (x : X.Obj)
    (a : (deloopingObjects k A) _⦋0⦌) : pointedMapSpace j X x ⟶ deloopingObjects k X :=
  pointedMapSpace.evalAt j X x (op (cellIndex N k)) a

end HigherCat
