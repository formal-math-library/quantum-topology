/-
The category `Kob/h(B)`: complexes of formal sums of smoothings up to homotopy.
-/
import Canon.BarNatan.Cob3

/-!
# The category `Kob/h(B)`

For a set `B` of `k` points on the boundary circle, `BarNatan.KobH k` is the category
`Kom/h(Mat(Cob³/l(B)))`: the complexes of finite length of formal direct sums of smoothings with
boundary `B`, whose differentials are matrices of formal combinations of cobordisms modulo the
local relations, with the chain maps up to homotopy as morphisms. For `k = 0` it is `Kob/h(∅)`.

## Main definitions

* `BarNatan.KobH k`, a category.
* `BarNatan.KobH.ofComplex k`: the functor that regards a formal complex of cobordisms within
  `Kob/h(B)`.
-/

open CategoryTheory

namespace BarNatan

noncomputable section

/-- The category `Kob/h(B)` for a set `B` of `k` boundary points. An object is a complex of
finite length whose terms are formal direct sums of smoothings with boundary `B` and whose
differentials are matrices of formal `ℤ`-linear combinations of cobordisms, taken modulo the
local relations `S`, `T` and `4Tu`. A morphism is a chain map up to chain homotopy.

See more: bar-natan-tangles-cobordisms p.14
See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.14
Convention: the finite set `B` of boundary points is recorded by its number `k` of points, so `KobH 0` is `Kob/h(∅)`; the symbol `Kob/h` without an argument stands for this category with `B` left unspecified; `Mat` is Mathlib's `Mat_`, the category of finite formal direct sums and matrices of morphisms. -/
def KobH (k : ℕ) : Cat.{0, 1} :=
  Cat.of (KomH (Mat_ (Cob3l k)))

/-- The functor that regards a formal complex of cobordisms within `Kob/h(B)`: every entry of
its differentials, and of a chain map, is taken modulo the local relations, and a chain map is
sent to its class up to homotopy. -/
def KobH.ofComplex (k : ℕ) : Kom (Mat_ (Free ℤ (Cob3 k))) ⥤ KobH k :=
  toKob k ⋙ CategoryTheory.Quotient.functor _

end

end BarNatan
