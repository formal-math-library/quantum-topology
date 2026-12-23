import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherCat.NCategory

/-!
# k-tuply monoidal n-categories as algebras over the little k-disks

An algebra over the operad of little k-disks in the n-categories, taken with their cartesian
product, is an n-category with `k` compatible monoidal products: a monoidal n-category for
`k = 1`, a braided one for `k = 2`, and for `k = 0` an n-category with a distinguished object.
Such an algebra is the same as its k-fold delooping, a pointed (n+k)-category that has just
one `j`-morphism for each `j < k`, and this is the form in which the structure is given here.

## Main definitions

* `HigherCat.KTuplyMonoidalNCategory k n`: the k-tuply monoidal n-categories.
-/

universe u

open CategoryTheory

namespace HigherCat

/-- A k-tuply monoidal n-category: an n-category together with the structure of an algebra over
the little k-disks, an `E_k`-monoidal structure. The n-category is the n-uple simplicial space
`carrier`, an `(∞, n)`-category whose n-morphisms between two parallel (n-1)-morphisms form a
set up to homotopy. The `E_k`-monoidal structure is given by its k-fold delooping, a pointed
(n+k)-category: `monoidal` consists of an `(∞, n + k)`-category that has just one
`j`-morphism for each `j < k`, in the sense that the space of these is weakly contractible,
and whose (j+k)-morphisms are the `j`-morphisms of `carrier` for every `j`; `base` is the base
object of this delooping. The `k` compositions of the delooping in its collapsed directions
are the `k` monoidal products of the algebra, and their compatibility is that of the
compositions of a higher category. For `k ≥ 1` the objects of the delooping form a weakly
contractible space, so that the base object is no further choice up to homotopy. For `k = 0`
the delooping is the n-category itself and the base object is its distinguished object, the
unit of an algebra over the little 0-disks.

See more: gepner-haugseng-enriched p.76
See more: gepner-haugseng-enriched p.76
Convention: the algebra over the little k-disks is given by its pointed k-fold delooping, with which the source's Section 6.3 identifies it: an (n+k)-category with only one j-morphism for each j < k, whose morphisms from degree k on are those of the n-category; n-categories are those of `IsNCategory`. -/
structure KTuplyMonoidalNCategory (k n : ℕ) where
  /-- The underlying n-category, an n-uple simplicial space. -/
  carrier : NUpleSimplicialSpace.{u} n
  /-- The underlying n-uple simplicial space is an n-category. -/
  isNCategory : IsNCategory carrier
  /-- The `E_k`-monoidal structure of the n-category, as a k-fold delooping. -/
  monoidal : KTuplyMonoidalStructure k carrier
  /-- The base object of the delooping. -/
  base : monoidal.delooping.Obj

end HigherCat
