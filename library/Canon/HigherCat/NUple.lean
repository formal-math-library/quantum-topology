import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# n-uple simplicial spaces

An n-uple simplicial space is a functor from the n-th power of the opposite simplex category
to simplicial sets. This file sets up the index bookkeeping that the Segal conditions of
`Canon.HigherCat.NFold` are stated with: slices in one direction, freezing of the first
directions, extension by a constant direction, and splitting off the first direction.

No homotopy theory enters here.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- An n-uple simplicial space: a functor from the n-fold product of the opposite of the simplex
category to simplicial sets. The product is indexed by `Fin n`, so that the level at a multi-index
`k` is `X.obj (op fun i => ⦋k i⦌)`; morphisms of multi-indices are families of monotone maps.
Here a space is any simplicial set: fibrancy of the levels is a separate condition.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12 -/
abbrev NUpleSimplicialSpace (n : ℕ) :=
  (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}

/-- The multi-index all of whose entries are `⦋0⦌`. -/
abbrev zeroIndex (n : ℕ) : Fin n → SimplexCategory := fun _ => ⦋0⦌

/-- The unique morphism from a multi-index to the zero multi-index: in every place the map to
`⦋0⦌`. Applying an n-uple simplicial space to it gives the degeneracy map from the level
`(0, …, 0)` to the level `k`. -/
def toZero {n : ℕ} (k : Fin n → SimplexCategory) : k ⟶ zeroIndex n :=
  fun i => (k i).const ⦋0⦌ 0

/-- The functor inserting a variable simplex at place `i` of the fixed multi-index `k`
(the entry `k i` itself is not used). -/
def sliceFunctor {n : ℕ} (i : Fin n) (k : Fin n → SimplexCategory) :
    SimplexCategory ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j =>
    if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (k j)

/-- The functor on multi-indices that puts the entries of `k` at the places before `i` and
`⦋0⦌` at place `i`, and keeps the entries at the places after `i`. -/
def freezeFunctor {n : ℕ} (i : Fin n) (k : Fin n → SimplexCategory) :
    (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j =>
    if j < i then (Functor.const _).obj (k j)
    else if j = i then (Functor.const _).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j

/-- The multi-index that agrees with `k` at the places up to and including `i` and has `⦋0⦌`
at every place after `i`. -/
def zeroAfter {n : ℕ} (i : Fin n) (k : Fin n → SimplexCategory) : Fin n → SimplexCategory :=
  fun j => if i < j then ⦋0⦌ else k j

/-- The functor forgetting the last entry of a multi-index of length `n + 1`. -/
def initFunctor (n : ℕ) : (Fin (n + 1) → SimplexCategory) ⥤ (Fin n → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc

/-- The functor putting a simplex in front of a multi-index of length `n`. -/
def consFunctor (n : ℕ) :
    SimplexCategory × (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Functor.pi' (Fin.cases (CategoryTheory.Prod.fst _ _)
    fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin n => SimplexCategory) j)

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The objects of an n-uple simplicial space: the vertices of the simplicial set at the
multi-index `(0, …, 0)`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.13 -/
abbrev Obj (X : NUpleSimplicialSpace.{u} n) : Type u :=
  (X.obj (op (zeroIndex _))) _⦋0⦌

/-- The simplicial space `X_{k_1, …, k_{i-1}, •, k_{i+1}, …, k_n}` obtained from an n-uple
simplicial space by letting the `i`-th index vary and fixing the others at `k`. -/
def slice (X : NUpleSimplicialSpace.{u} n) (i : Fin n) (k : Fin n → SimplexCategory) :
    SimplicialObject SSet.{u} :=
  (sliceFunctor i k).op ⋙ X

/-- The extension of an n-uple simplicial space to an (n+1)-uple one that is constant in the
new last index: its level at `(k_1, …, k_n, k)` is the level of `X` at `(k_1, …, k_n)`, and all
maps in the last direction are identities. -/
def extension (X : NUpleSimplicialSpace.{u} n) : NUpleSimplicialSpace.{u} (n + 1) :=
  (initFunctor _).op ⋙ X

/-- An (n+1)-uple simplicial space regarded as a simplicial object in n-uple simplicial spaces
by splitting off the first index: `(X.curry _⦋a⦌)_{k_1, …, k_n} = X_{a, k_1, …, k_n}`. -/
def curry (X : NUpleSimplicialSpace.{u} (n + 1)) :
    SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.curry.obj
    ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor _).op ⋙ X)

/-- The n-uple simplicial space that is constant at a simplicial set `K`. -/
abbrev const (n : ℕ) (K : SSet.{u}) : NUpleSimplicialSpace.{u} n :=
  (Functor.const _).obj K

end NUpleSimplicialSpace

end HigherCat
