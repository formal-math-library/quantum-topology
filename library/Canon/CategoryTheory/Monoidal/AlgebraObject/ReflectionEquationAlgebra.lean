import Canon.PrTensor.IndCompletion
import Canon.PrTensor.TensorCategory
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The reflection equation algebra of a braided tensor category

A small rigid braided `k`-linear category `A` with finite colimits has an ind-completion `Â`, a
presentable category whose cocontinuous tensor product extends that of `A`. The reflection
equation algebra of `A` is the coend `∫^{V ∈ A} V* ⊗ V`, formed in `Â`, with the product that
the braiding of `A` gives it.

## Main definitions

* `CategoryTheory.BraidedCategory.CoendAlgebraAlong I`: the algebra structures on such a coend
  in any monoidal category that receives `A` by a monoidal functor `I`.
* `CategoryTheory.BraidedCategory.ReflectionEquationAlgebra k I hI hD`: the reflection equation
  algebras of `A`, the case of the ind-completion `I : A ⥤ Â`.
-/

universe u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory.BraidedCategory

section Along

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- An algebra object of `D` which is the coend of the images of the `V* ⊗ V` under the monoidal
functor `I : A ⥤ D`, with maps `ι_V : I (V* ⊗ V) ⟶ X` for the objects `V` with a dual, the
product of `ι_V` and `ι_W` being `ι_{V ⊗ W}` after the braid that carries `V* ⊗ V` across `W*`,
and the unit being `ι_𝟙`. The ambient category is arbitrary. -/
structure CoendAlgebraAlong (I : A ⥤ D) [I.Monoidal] extends Mon D where
  /-- The coend maps `ι_V : I (V* ⊗ V) ⟶ F_A`. -/
  ι : ∀ (V : A) [HasRightDual V], I.obj (Vᘁ ⊗ V) ⟶ X
  /-- Every dinatural family factors through `ι` by a unique map. -/
  universal : ∀ (M : D) (g : ∀ (V : A) [HasRightDual V], I.obj (Vᘁ ⊗ V) ⟶ M),
    (∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      I.map (rightAdjointMate f ▷ V) ≫ g V = I.map (Wᘁ ◁ f) ≫ g W) →
    ∃! h : X ⟶ M, ∀ (V : A) [HasRightDual V], ι V ≫ h = g V
  /-- The family `ι` is dinatural. -/
  dinatural : ∀ (V W : A) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
    I.map (rightAdjointMate f ▷ V) ≫ ι V = I.map (Wᘁ ◁ f) ≫ ι W
  /-- The product on the maps `ι_V`. -/
  mul_ι : ∀ (V W : A) [HasRightDual V] [HasRightDual W], (ι V ⊗ₘ ι W) ≫ μ[X] =
    Functor.LaxMonoidal.μ I (Vᘁ ⊗ V) (Wᘁ ⊗ W) ≫
      I.map ((α_ (Vᘁ ⊗ V) Wᘁ W).inv ≫ (β_ (Vᘁ ⊗ V) Wᘁ).hom ▷ W ≫ (α_ Wᘁ (Vᘁ ⊗ V) W).hom ≫
        Wᘁ ◁ (α_ Vᘁ V W).hom ≫ (α_ Wᘁ Vᘁ (V ⊗ W)).inv) ≫
      @ι (V ⊗ W) hasRightDualTensor
  /-- The unit is `ι_𝟙`. -/
  one_eq : η[X] = Functor.LaxMonoidal.ε I ≫ I.map (λ_ (𝟙_ A)).inv ≫ ι (𝟙_ A)

end Along

/-- A **reflection equation algebra** `F_A` of a braided tensor category `A` over the field `k`:
`A` is essentially small, `k`-linear with finite colimits, rigid and braided, with a linear tensor
product, and `Â` is its ind-completion, a presentable category with a cocontinuous linear tensor
product which extends that of `A` along the linear monoidal functor `I : A ⥤ Â`. `F_A` is an
algebra object of `Â` with maps `ι_V : I (V* ⊗ V) ⟶ F_A` such that

* `F_A` is the coend `∫^{V ∈ A} V* ⊗ V` formed in `Â`: the family `ι` is dinatural,
  `ι_V ∘ I (φ* ⊗ id_V) = ι_W ∘ I (id_{W*} ⊗ φ)` for `φ : V ⟶ W` in `A`, and every dinatural
  family `g_V : I (V* ⊗ V) ⟶ M` to an object `M` of `Â` factors through it by a unique map
  `F_A ⟶ M`;
* the product of `ι_V` and `ι_W` is `ι_{V ⊗ W}` after the image under `I` of the braid
  `(V* ⊗ V) ⊗ (W* ⊗ W) ⟶ (W* ⊗ V*) ⊗ (V ⊗ W)` of `A` that carries `V* ⊗ V` across `W*` by the
  braiding; here `(V ⊗ W)* = W* ⊗ V*`;
* the unit is `ι_𝟙` (the unit object of `A` is its own dual).

See more: bzbj-quantum-character-varieties p.4
See more: ganev-jordan-safronov p.21
Convention: `Â` is any category that `hI` exhibits as the ind-completion `Ind(A)`, with the tensor product of `hD`; `A` is asked to be right rigid, which makes a braided category rigid, and then its tensor product is right exact; `V*` is Mathlib's right dual `Vᘁ`, with evaluation `Vᘁ ⊗ V ⟶ 𝟙`; `F_A` is given by its universal property, so up to a unique isomorphism; the braiding of `Â` is not used. -/
structure ReflectionEquationAlgebra (k : Type u) [Field k]
    {A : Type (u + 1)} [Category.{u} A] [EssentiallySmall.{u} A] [Preadditive A] [Linear k A]
    [Limits.HasFiniteColimits A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [RightRigidCategory A]
    {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (I : A ⥤ D) [I.Monoidal] [I.Additive] [I.Linear k]
    (hI : PrTensor.IsIndCompletion I) (hD : PrTensor.IsTensorCategory k D)
    extends CoendAlgebraAlong I

end CategoryTheory.BraidedCategory
