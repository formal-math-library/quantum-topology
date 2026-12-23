import Canon.HigherCat.KMonoidal

/-!
# k-tuply monoidal n-categories

Suppose that an (n+k)-category has a single object, a single 1-morphism, and likewise a single
`i`-morphism for every `i < k`. Lowering all degrees by `k` turns its k-morphisms into objects,
its (k+1)-morphisms into 1-morphisms, and so on. The n-category got in this way keeps the `k`
compositions of the collapsed degrees as extra structure, and is called k-tuply monoidal. A
monoid is a 1-tuply monoidal 0-category, a commutative monoid a 2-tuply monoidal one, and a
monoidal category is a 1-tuply monoidal 1-category.

Here higher categories are Segal spaces. The (n+k)-category is a (k+n)-uple simplicial space
whose first `k` directions are the collapsed ones, and lowering the degrees keeps the levels
with a `1` in each of them.

## Main definitions

* `HigherCat.shiftIndexFunctor k n`: the multi-index `(1, …, 1, a_1, …, a_n)` with `k` ones,
  as a functor of `(a_1, …, a_n)`.
* `HigherCat.KTuplyMonoidalStructure k D`: a k-tuply monoidal structure on an n-uple
  simplicial space `D`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- The functor on multi-indices that puts `k` entries `⦋1⦌` in front of a multi-index of
length `n`: it sends `(a_1, …, a_n)` to `(1, …, 1, a_1, …, a_n)`, and a morphism to itself
with identities in front. -/
def shiftIndexFunctor (k n : ℕ) : (Fin n → SimplexCategory) ⥤ (Fin (k + n) → SimplexCategory) :=
  Functor.pi' fun i => Fin.addCases
    (motive := fun _ => (Fin n → SimplexCategory) ⥤ SimplexCategory)
    (fun _ => (Functor.const _).obj ⦋1⦌)
    (fun j => Pi.eval (fun _ : Fin n => SimplexCategory) j) i

/-- A k-tuply monoidal structure on an n-uple simplicial space `D`, which makes `D` a k-tuply
monoidal n-category. It consists of a (k+n)-uple simplicial space `delooping` that is a
k-monoidal complete n-fold Segal space in delooped form, so an `(∞, n + k)`-category whose
spaces of objects, of 1-morphisms, and so on up to (k-1)-morphisms are weakly contractible,
and of an isomorphism of `D` with the n-uple simplicial space of the levels
`(1, …, 1, a_1, …, a_n)` of `delooping`, those with a `1` in each of the first `k` directions.
So the `j`-morphisms of `D` are the (j+k)-morphisms of `delooping`, composed as there, while
the compositions of `delooping` in its first `k` directions are the `k` monoidal products of
`D`. For `k = 0` a structure is an isomorphism of `D` with a complete n-fold Segal space.

See more: baez-dolan-higher-dimensional-algebra-tqft p.15
See more: baez-dolan-higher-dimensional-algebra-tqft p.16
See more: baez-dolan-higher-dimensional-algebra-tqft p.15
Convention: weak higher categories are Segal spaces: the weak (n+k)-category is a k-hybrid (k+n)-fold Segal space, complete in its last `n` directions, and having only one `i`-morphism for `i < k` means that their space is weakly contractible; these are `(∞, n + k)`-categories with no truncation asked, the source's weak ones being those with no morphisms above the degree `n + k`; the `k` collapsed directions come first. -/
structure KTuplyMonoidalStructure (k : ℕ) (D : NUpleSimplicialSpace.{u} n) where
  /-- The `(∞, n + k)`-category of which `D` is the re-indexing. -/
  delooping : NUpleSimplicialSpace.{u} (k + n)
  /-- The delooping is a k-monoidal complete n-fold Segal space in delooped form. -/
  isKMonoidal : IsKMonoidal k 0 delooping
  /-- `D` is made of the levels of the delooping with `k` ones in front. -/
  shiftIso : (shiftIndexFunctor k n).op ⋙ delooping ≅ D

end HigherCat
