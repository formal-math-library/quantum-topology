/-
The extension of an additive functor on `Cob³/l` to formal complexes.
-/
import Canon.BarNatan.Cob3
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The extension of a functor `Cob³/l → A` to `Kob → Kom(A)`

An additive functor `F` from `Cob³/l` to an abelian category `A` extends to the formal direct
sums of `Mat(Cob³/l)`, which it sends to direct sums in `A`, and then to the complexes of
`Kob = Kom(Mat(Cob³/l))`: it is applied to every chain object and to every differential of a
complex, and to every component of a morphism of complexes.

## Main definitions

* `BarNatan.kobLift F`: the functor `Kob → Kom(A)` that an additive functor `F : Cob³/l → A`
  extends to.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} {A : Type 1} [Category.{0} A] [Abelian A]

/-- The extension `Kob → Kom(A)` of an additive functor `F` from `Cob³/l` to an abelian category
`A`. The functor `F` extends first to `Mat(Cob³/l)`, where a formal direct sum
`O₁ ⊕ ⋯ ⊕ Oₙ` is sent to the direct sum `F(O₁) ⊕ ⋯ ⊕ F(Oₙ)` in `A` and a matrix `(f_ij)` of
morphisms to the morphism between these direct sums with the components `F(f_ij)`; this is
Mathlib's `Mat_.lift F`. The extension to `Kob = Kom(Mat(Cob³/l))` applies it to every chain
object and every differential of a complex, and to every component of a morphism of complexes.

Convention: the functor `F` is additive, as the extensions to matrices and to complexes require; `Cob³/l` is `Cob3l k`, with its `k` boundary points, and `Kom` is the category `BarNatan.Kom` of the complexes of finite length; the abelian category `A` has its objects in `Type 1` and its morphisms in `Type`, as `Cob3l k` has and as `Mat_.lift` asks.

See more: bar-natan-tangles-cobordisms p.27
See more: bar-natan-tangles-cobordisms p.27 -/
noncomputable def kobLift (F : Cob3l k ⥤ A) [F.Additive] : Kom (Mat_ (Cob3l k)) ⥤ Kom A :=
  haveI : Limits.HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
  (finiteLength A).lift
    ((finiteLength (Mat_ (Cob3l k))).ι ⋙
      (Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => K.property.imp fun _ => Exists.imp fun _ h i hi => (Mat_.lift F).map_isZero (h i hi)

end BarNatan
