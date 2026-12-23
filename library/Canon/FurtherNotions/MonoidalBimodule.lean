/-
Monoidal bimodules over two finite braided monoidal categories: functors on their Deligne product,
and pairs of functors on the two factors.
-/
import Canon.FurtherTheory.MonoidalBimodule
import Canon.TensorCat.Basic
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.ProdBraided

/-!
# Monoidal bimodules as functors on a Deligne product

For finite braided monoidal categories `C` and `D` over a field `k`, write `C^flp` for `C` with the
reversed braiding. A monoidal `C`–`D`-bimodule structure on a finite monoidal category `M` is a
`k`-linear right exact braided monoidal functor from the Deligne product `C^flp ⊠ D` to the Drinfeld
centre of `M`. The library records such a structure by two functors, one on each factor
(`FurtherTheory.MonoidalRightModule` and `FurtherTheory.MonoidalBimodule`). This file contains both
forms. The category `C^flp ⊠ D` is given by its universal functor `K : C × D ⥤ E`, `(a, b) ↦ a ⊠ b`.

* `IsFiniteMonoidal k C`: `C` is a finite monoidal category over `k`.
* `BimoduleStructure hK bK hE M`: the braided functors from `E = C^flp ⊠ D` to the centre of `M`.
* `BimodulePair k C D M`: the pairs `(T, S)` of braided functors on `C^flp` and on `D` whose values
  centralise each other.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FurtherTheory

universe w v u

/-- A finite monoidal category over the field `k`: a `k`-linear category that is abelian and finite,
with a monoidal structure whose tensor product is right exact and `k`-linear in each variable.
Equivalently it is the category of modules over a finite-dimensional algebra, with a tensor product
that is balanced over the vector spaces (`ComparisonTheorems.MonoidalBimodule.isFiniteMonoidal_iff`).
Neither duals nor a simple unit object are asked.

See more: kong-zheng-center-functor-fully p.13 -/
class IsFiniteMonoidal (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop extends IsFiniteAbelian k C where
  /-- The tensor product is right exact and `k`-linear in each variable. -/
  tensor_bilinear : IsRightExactBilinear k (curriedTensor C)

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A monoidal `C`–`D`-bimodule structure on the finite monoidal category `M`, for finite braided
monoidal categories `C` and `D`: a `k`-linear right exact braided monoidal functor from the Deligne
product `C^flp ⊠ D` to the Drinfeld centre of `M`. Here `C^flp` is `C` with the reversed braiding,
and the functor `K`, `(a, b) ↦ a ⊠ b`, exhibits the braided monoidal category `E` as `C^flp ⊠ D`. It
is universal among the functors on `C × D` that are right exact and `k`-linear in each variable, and
it is monoidal and braided for the componentwise tensor product and braiding.

See more: kong-zheng-center-functor-fully p.18
Convention: `M` is a parameter, and the structure on it is what is recorded; `C^flp ⊠ D` is given by its universal property; `k`-linear is read as right exact and linear on morphisms, as the source does. -/
structure BimoduleStructure [IsFiniteMonoidal k C] [IsFiniteMonoidal k D]
    {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] {K : C × D ⥤ E} [K.Monoidal]
    (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
    (bK : letI := reverseBraiding C; IsProdBraided K)
    (hE : IsRightExactBilinear k (curriedTensor E)) (M : LinearMonoidalCat.{w, v, u} k)
    [IsFiniteMonoidal k M] where
  /-- The functor to the centre. -/
  functor : E ⥤ DrinfeldCenter M
  /-- The functor is monoidal and braided. -/
  [braided : functor.Braided]
  /-- The functor is additive. -/
  additive : functor.Additive
  /-- The functor is linear on morphisms. -/
  linear : functor.Linear k
  /-- The functor is right exact. -/
  preservesFiniteColimits : PreservesFiniteColimits functor

variable (k C D) in
/-- A pair `(T, S)` of `k`-linear right exact braided monoidal functors `T : C^flp ⥤ Z(M)` and
`S : D ⥤ Z(M)` to the Drinfeld centre of `M` such that every value of `T` centralises every value of
`S`. Here `C^flp` is `C` with the reversed braiding. Thus `S` makes `M` a monoidal right module over
`D`, and `T` makes it a monoidal `C`–`D`-bimodule with this right module.

See more: kong-zheng-center-functor-fully p.18
See more: dgno-braided-fusion-i p.51
Convention: a braided functor on the Deligne product `C^flp ⊠ D` is recorded by its restrictions to the two factors. `C`, `D` and `M` need not be finite. -/
structure BimodulePair (M : LinearMonoidalCat.{w, v, u} k) where
  /-- The functor `S`. -/
  right : MonoidalRightModule k D M
  /-- The functor `T`. -/
  left : FurtherTheory.MonoidalBimodule C (braiding := ‹BraidedCategory C›) right

end ComparisonTheorems.MonoidalBimodule
