/-
The category `Kob(k)`: complexes of formal sums of smoothings with `k` boundary points.
-/
import Canon.BarNatan.Cob3

/-!
# The category `Kob(k)`

For a natural number `k` and a placement `B_k` of `k` points along a based circle,
`BarNatan.Kob k` is the category `Kom(Mat(Cob³/l(B_k)))`: the complexes of finite length of
formal direct sums of smoothings with boundary `B_k`, whose differentials are matrices of formal
combinations of cobordisms modulo the local relations, with the chain maps as morphisms. The
category `Kob/h(k)` of the same complexes with the chain maps taken up to homotopy is
`BarNatan.KobH k`.

## Main definitions

* `BarNatan.Kob k`, a category.
* `BarNatan.Kob.ofComplex k`: the functor that regards a formal complex of cobordisms within
  `Kob(k)`.
-/

open CategoryTheory

namespace BarNatan

noncomputable section

/-- The category `Kob(k)` for a natural number `k`. An object is a complex of finite length
whose terms are formal direct sums of smoothings with `k` boundary points and whose
differentials are matrices of formal `ℤ`-linear combinations of cobordisms, taken modulo the
local relations `S`, `T` and `4Tu`. A morphism is a chain map: a family of such matrices that
commutes with the differentials.

See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.23
Convention: the placement `B_k` of `k` points along a based circle is recorded by the number `k` alone, the boundary points of a smoothing being numbered from the basepoint; `Mat` is Mathlib's `Mat_`, the category of finite formal direct sums and matrices of morphisms; the homotopy category `Kob/h(k)` of the same passage is `BarNatan.KobH k`. -/
def Kob (k : ℕ) : Cat.{0, 1} :=
  Cat.of (Kom (Mat_ (Cob3l k)))

/-- The functor that regards a formal complex of cobordisms within `Kob(k)`: every entry of its
differentials, and of a chain map, is taken modulo the local relations. -/
def Kob.ofComplex (k : ℕ) : Kom (Mat_ (Free ℤ (Cob3 k))) ⥤ Kob k :=
  toKob k

end

end BarNatan
