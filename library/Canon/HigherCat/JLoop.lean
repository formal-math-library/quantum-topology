import Canon.HigherCat.Cell
import Canon.HigherCat.HomSpace
import Canon.HigherCat.KTuplyMonoidal

/-!
# Loops in monoidal higher categories

In a monoidal higher category the unit object `1_0` has an identity `1_1`, which has an identity
`1_2`, and so on. A `j`-loop is a `j`-morphism from `1_{j-1}` to `1_{j-1}`: an endomorphism of
the unit object for `j = 1`, an endomorphism of its identity for `j = 2`.

Here a monoidal `N`-category is an `N`-uple simplicial space `D` with a 1-tuply monoidal
structure (`HigherCat.KTuplyMonoidalStructure`): a higher category with one more direction and
one object, the delooping, whose 1-morphisms are the objects of `D`, composed by the monoidal
product. The unit object is the identity 1-morphism of the object of the delooping.

The arrows from an object `x` to an object `y` of `D` are the objects of the space of arrows
`D.homSpace x y`, a homotopy fibre: such an arrow is a cell together with paths from its end
points to `x` and to `y`. The `j`-morphisms of `D` are got by taking arrows `j` times. So they are
morphisms in the homotopy-invariant sense, and a cell that closes up at the unit only along paths
gives loops, in general several.

## Main definitions

* `ComplementaryLemmas.IteratedArrow j C`: the `j`-morphisms of an `N`-uple simplicial space `C`, with
  `source`, `target` and `identity`, and the iterated identities `iteratedIdentity C x i` of an
  object `x`.
* `HigherCat.KTuplyMonoidalStructure.unitObj S x`: the unit object of a monoidal structure,
  given by the object `x` of its delooping.
* `HigherCat.identityCell C i x`: the cell under the identity `1_i` of an object `x`.
* `HigherCat.IsJLoop S i a`: the `(i + 1)`-morphism `a` is a loop of the monoidal structure `S`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace ComplementaryLemmas

open HigherCat

/-- The `j`-morphisms of an `N`-uple simplicial space `C`. A 0-morphism is an object. A
`(j + 1)`-morphism consists of two objects `x` and `y` and a `j`-morphism of the `(N - 1)`-uple
simplicial space of arrows from `x` to `y`; so a 1-morphism is an arrow from `x` to `y`, and a
2-morphism an arrow between two arrows from `x` to `y`. Since `C` has `N` directions, it has
`j`-morphisms for `j ≤ N` only. -/
def IteratedArrow : (j : ℕ) → {N : ℕ} → NUpleSimplicialSpace.{u} N → Type u
  | 0, _, C => C.Obj
  | _ + 1, 0, _ => PEmpty
  | j + 1, _ + 1, C => Σ x y : C.Obj, IteratedArrow j (C.homSpace x y)

namespace IteratedArrow

/-- The source of a `(j + 1)`-morphism, a `j`-morphism: for an arrow from `x` to `y` it is `x`,
and in higher dimensions the source is taken in the space of arrows from `x` to `y`. -/
noncomputable def source : (j : ℕ) → {N : ℕ} → (C : NUpleSimplicialSpace.{u} N) →
    IteratedArrow (j + 1) C → IteratedArrow j C
  | _, 0, _, a => PEmpty.elim a
  | 0, _ + 1, _, a => a.1
  | j + 1, _ + 1, C, a => ⟨a.1, a.2.1, source j (C.homSpace a.1 a.2.1) a.2.2⟩

/-- The target of a `(j + 1)`-morphism, a `j`-morphism: for an arrow from `x` to `y` it is `y`,
and in higher dimensions the target is taken in the space of arrows from `x` to `y`. -/
noncomputable def target : (j : ℕ) → {N : ℕ} → (C : NUpleSimplicialSpace.{u} N) →
    IteratedArrow (j + 1) C → IteratedArrow j C
  | _, 0, _, a => PEmpty.elim a
  | 0, _ + 1, _, a => a.2.1
  | j + 1, _ + 1, C, a => ⟨a.1, a.2.1, target j (C.homSpace a.1 a.2.1) a.2.2⟩

/-- The identity of a `j`-morphism, a `(j + 1)`-morphism, for `j < N`: for an object `x` it is the
identity arrow of `x`, and in higher dimensions the identity is taken in the space of arrows. -/
noncomputable def identity : (j : ℕ) → {N : ℕ} → (C : NUpleSimplicialSpace.{u} N) → j < N →
    IteratedArrow j C → IteratedArrow (j + 1) C
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, C, _, x => ⟨x, x, C.idHom x⟩
  | j + 1, _ + 1, C, h, a =>
      ⟨a.1, a.2.1, identity j (C.homSpace a.1 a.2.1) (Nat.lt_of_succ_lt_succ h) a.2.2⟩

/-- The identity `1_i` of dimension `i` of an object `x`, by the recursion `1_0 = x` and
`1_{i+1} = 1_{1_i}`. -/
noncomputable def iteratedIdentity {N : ℕ} (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    (i : ℕ) → i ≤ N → IteratedArrow i C
  | 0, _ => x
  | i + 1, h => identity i C h (iteratedIdentity C x i (Nat.le_of_lt h))

end IteratedArrow

end ComplementaryLemmas

namespace HigherCat

variable {N : ℕ}

/-- The unit object of a 1-tuply monoidal structure `S` on an `N`-uple simplicial space `D`,
given by an object `x` of the delooping of `S`: the identity 1-morphism of `x`, which is the
degenerate cell on `x` at the multi-index `(1, 0, …, 0)` of the delooping, read as an object of
`D` through the re-indexing isomorphism of `S`. -/
def KTuplyMonoidalStructure.unitObj {D : NUpleSimplicialSpace.{u} N}
    (S : KTuplyMonoidalStructure 1 D) (x : S.delooping.Obj) : D.Obj :=
  (S.shiftIso.hom.app (op (zeroIndex N))).app (op ⦋0⦌)
    ((S.delooping.map (toZero ((shiftIndexFunctor 1 N).obj (zeroIndex N))).op).app (op ⦋0⦌) x)

/-- The cell under the identity `1_i` of dimension `i` of an object `x` of an `N`-uple simplicial
space `C`: the degenerate cell on `x` at the multi-index `(1, …, 1, 0, …, 0)` with `i` ones, the
image of `x` under the map of `C` along the morphism from this multi-index to `(0, …, 0)`. It is a
vertex of the level `0` of the simplicial space of `C` in the direction `i` over
`(1, …, 1, •, 0, …, 0)`, the space in which the ends of the cells under `(i + 1)`-morphisms lie. -/
def identityCell (C : NUpleSimplicialSpace.{u} N) (i : Fin N) (x : C.Obj) :
    ((C.slice i (cellIndex N i)) _⦋0⦌) _⦋0⦌ :=
  (C.map (toZero ((sliceFunctor i (cellIndex N i)).obj ⦋0⦌)).op).app (op ⦋0⦌) x

open ComplementaryLemmas.IteratedArrow in
/-- The loops of a monoidal higher category: an `(i + 1)`-morphism `a` of the `N`-uple simplicial
space `D` is an `(i + 1)`-loop of the monoidal structure `S` when its source and its target are
both the `i`-dimensional identity `1_i` of the unit object. So a 1-loop is an endomorphism of
the unit object and a 2-loop an endomorphism of its identity. The unit object is given by the
object of the delooping, of which there is exactly one.

A `j`-morphism of `D` is a point of an iterated space of arrows: a cell with paths from its ends
to the given source and target. So a cell whose ends are only joined to the unit by paths gives one
loop for each way to close it up.

See more: standard textbooks
See more: baez-dolan-higher-dimensional-algebra-tqft p.28
Convention: the source fixes no model; a monoidal N-category is an N-uple simplicial space with a 1-tuply monoidal structure, its j-morphisms are those of the iterated homotopy-invariant spaces of arrows, and j = i + 1 with i < N. -/
def IsJLoop {D : NUpleSimplicialSpace.{u} N} (S : KTuplyMonoidalStructure 1 D) (i : Fin N)
    (a : ComplementaryLemmas.IteratedArrow (i + 1) D) : Prop :=
  ∃ x : S.delooping.Obj,
    source i D a = iteratedIdentity D (S.unitObj x) i i.isLt.le ∧
      target i D a = iteratedIdentity D (S.unitObj x) i i.isLt.le

end HigherCat
