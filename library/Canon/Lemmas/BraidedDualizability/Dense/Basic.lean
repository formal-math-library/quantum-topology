/-
Functors from generators that detect and define transformations of cocontinuous functors.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# Generators for cocontinuous functors

A functor `U : X ⥤ P` is dense for cocontinuous functors (`IsCocontDense k U`) when
transformations between cocontinuous linear functors out of `P` with locally presentable
target are the same as transformations between their composites with `U`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory CategoryTheory.Limits

universe u v₁ u₁

variable (k : Type u) [Field k] {X : Type u₁} [Category.{v₁} X]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A functor `U : X ⥤ P` to a `k`-linear category is dense for cocontinuous functors when,
for cocontinuous linear functors `F` and `G` from `P` to a locally presentable linear
category, restriction along `U` is a bijection from the transformations `F ⟶ G` to the
transformations `U ⋙ F ⟶ U ⋙ G`. -/
def IsCocontDense (U : X ⥤ P) : Prop :=
  ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] (F G : P ⥤ L),
    PrTensor.IsCocontinuousLinear k F → PrTensor.IsCocontinuousLinear k G →
      Function.Bijective (fun γ : F ⟶ G => Functor.whiskerLeft U γ)

end BraidedDualizability.TensDual
