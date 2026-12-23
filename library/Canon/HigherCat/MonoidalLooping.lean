import Canon.HigherCat.DwyerKan
import Canon.HigherCat.EnMonoidal
import Canon.HigherCat.LoopGamma

/-!
# Loopings and deloopings of monoidal higher categories

A higher category with a distinguished object has a looping: the endomorphisms of that object
compose, and so form a monoidal higher category of one dimension less. In the other direction a
monoidal higher category has a delooping: a higher category with essentially one object, whose
endomorphisms are the given monoidal category and compose by its product. Done `k` times, the
two constructions match `E_k`-monoidal `(∞, n)`-categories with those `(∞, n + k)`-categories
with a distinguished object that have, below degree `k`, no morphisms but its iterated
identities.

An `E_k`-monoidal `(∞, n)`-category `D` is a k-uple simplicial object in `(∞, n)`-categories,
and this object, its bar construction, maps to every higher category whose endomorphisms are
compared with `D`. Such a map carries the `k` products of `D` to the first `k` compositions. As a
map of higher categories it may start at any simplicial object equivalent to the bar construction,
so that it does not matter by which model a higher category is given.

## Main definitions

* `HigherCat.EnMonoidalCategory.bar D`: the bar construction of `D`, an (n+k)-uple simplicial
  space.
* `HigherCat.IsDeloopingOf D C x`: the `(∞, n + k)`-category `C` with its object `x` is the
  k-fold delooping `B^k D`, and `D` is the k-fold looping `Ω^k C` at `x`. It is made of
  `HigherCat.IsLoopingOf D C x`, which says that `D` is the k-fold looping of `C` at `x`, and of
  `HigherCat.HasOnlyIdentitiesBelow k C x`, which says that below degree `k` every morphism of
  `C` is equivalent to an iterated identity of `x`.
-/

universe u

open CategoryTheory

namespace HigherCat

open NUpleSimplicialSpace

variable {k n : ℕ}

/-- The bar construction of an `E_k`-monoidal `(∞, n)`-category `D`: the k-uple simplicial
object `a ↦ D_{a, •}` in `(∞, n)`-categories that `D` consists of, read as an (n+k)-uple
simplicial space. Its first `k` directions are those of the `k` monoidal products; only the
number `k + n` of directions is written as `n + k`. -/
def EnMonoidalCategory.bar (D : EnMonoidalCategory.{u} k n) : NUpleSimplicialSpace.{u} (n + k) :=
  (Functor.pi' fun j : Fin (k + n) => Pi.eval (fun _ : Fin (n + k) => SimplexCategory)
    (Fin.cast (Nat.add_comm k n) j)).op ⋙ D.carrier

/-- The `E_k`-monoidal `(∞, n)`-category `D` is the k-fold looping of the (n+k)-uple simplicial
space `C` at its object `x`: some map of higher categories from the bar construction of `D` to `C`
carries an object to `x` and induces a Dwyer–Kan equivalence from the k-fold iterated looping of
the bar construction at that object to that of `C` at `x`. The first of these is the
`(∞, n)`-category that carries the monoidal structure of `D`, so the map identifies it with the
k-fold endomorphisms of `x`, and it turns the `k` monoidal products into the compositions of `C` in
its first `k` directions.

A map of higher categories out of the bar construction is a map `f` of (n+k)-uple simplicial spaces
out of some `W` that is equivalent to it: the levels of `W` are Kan complexes, and a map `p` from
`W` to the bar construction is a weak homotopy equivalence at every level. Maps out of the bar
construction itself would not do, as they depend on the model by which `C` is given.

For `k ≥ 1` the objects of `W` form a contractible space, so the object `w` over `x` is no datum;
for `k = 0` it lies over the unit of `D`, that is, the object by which `D` is pointed. -/
def IsLoopingOf (D : EnMonoidalCategory.{u} k n) (C : NUpleSimplicialSpace.{u} (n + k))
    (x : C.Obj) : Prop :=
  ∃ (W : NUpleSimplicialSpace.{u} (n + k)) (p : W ⟶ D.bar) (f : W ⟶ C) (w : W.Obj)
    (h : objMap f w = x), (∀ K, SSet.KanComplex (W.obj K)) ∧
      (∀ K, IsWeakEquivalence (p.app K)) ∧ (∀ hk : k = 0, D.unit hk = objMap p w) ∧
        IsDwyerKanEquivalence (iteratedLoopingMap k f h)

/-- The (n+k)-uple simplicial space `C` with its object `x` has, below degree `k`, up to
equivalence only the iterated identities of `x`. Every object of `C` is equivalent to `x`; every
object of the space of endomorphisms of `x`, that is, every 1-morphism from `x` to `x`, is
equivalent to the identity of `x`; and so on, `k` times, each time in the space of
endomorphisms of the identity reached before. The condition is defined by recursion on `k`: for
`k = 0` it is empty; for `k + 1` every object of `C` is equivalent to `x`, and the space of
arrows from `x` to `x` satisfies the condition for `k` at the identity arrow of `x`. Here `C`
may be any (n+k)-uple simplicial space. -/
def HasOnlyIdentitiesBelow :
    (k : ℕ) → {n : ℕ} → (C : NUpleSimplicialSpace.{u} (n + k)) → C.Obj → Prop
  | 0, _, _, _ => True
  | k + 1, _, C, x =>
      (∀ y : C.Obj, IsEquivalentObj C y x) ∧ HasOnlyIdentitiesBelow k (C.homSpace x x) (C.idHom x)

/-- The loop–delooping identification of `E_k`-monoidal `(∞, n)`-categories `D` with those
`(∞, n + k)`-categories `C` with a distinguished object `x` that have, below degree `k`, only
the iterated identities of `x`; it is given as a relation between the two kinds of data. The
relation says that `C` with `x` is the k-fold delooping `B^k D` and that `D` is the k-fold
looping `Ω^k C` at `x`:

* `C` is an `(∞, n + k)`-category;
* below degree `k` it has up to equivalence only the iterated identities of `x`, so a single
  object and, for `0 < j < k`, a single j-morphism;
* the k-morphisms of `C` from the iterated identity of `x` to itself form the
  `(∞, n)`-category underlying `D`, and they compose, in each of the first `k` directions, by
  the monoidal products of `D`.

For `k = 0` it says that `C` with `x` is equivalent to the pointed `(∞, n)`-category `D`.

See more: lurie-classification-tft-cobordism-hypothesis p.106
See more: lurie-classification-tft-cobordism-hypothesis p.107
Convention: the graph of the identification that the adjoint constructions `Ω` and `B` determine between (1′) and (2′), with `k` deloopings of an `(∞, n)`-category where the source has `n - k` of an `(∞, k)`-category. -/
def IsDeloopingOf (D : EnMonoidalCategory.{u} k n) (C : NUpleSimplicialSpace.{u} (n + k))
    (x : C.Obj) : Prop :=
  IsInftyNCategory C ∧ HasOnlyIdentitiesBelow k C x ∧ IsLoopingOf D C x

end HigherCat
