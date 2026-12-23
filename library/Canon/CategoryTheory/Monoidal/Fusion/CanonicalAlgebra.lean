import Canon.CategoryTheory.Bicategory.FullyDualizable
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.TensorCat.InternalHom

/-!
# The canonical algebra of a tensor category and its Hopf bimodules

Let `T` be a tensor category over a field `k` and `P` its enveloping category `T ⊠ Tᵐᵒᵖ`, the
Deligne tensor product of `T` with its monoidal opposite, with its tensor structure
(`CategoryTheory.EnvelopingCategory k T P`). The category `T` is a module category over `P`: the
object `X ⊠ Y` acts on `V` by `(X ⊗ V) ⊗ Y`, and the action is `k`-linear and right exact in the
acting variable. The internal Hom from the unit object of `T` to itself for this action, with
the algebra structure of an internal Hom from an object to itself, is the canonical algebra of
`T`, an algebra in `P`. The right modules over it in `P` are the Hopf bimodules in `T`.

## Main definitions

* `CategoryTheory.EnvelopingCategory.IsNaturalAction E`: an action of the enveloping category
  `P` of `T` on `T` is the action by tensoring on the two sides.
* `CategoryTheory.EnvelopingCategory.IsCanonicalAlgebra E A`: the algebra `A` of `P` is the
  canonical algebra of `T`, for an action of `P` on `T`.
* `CategoryTheory.EnvelopingCategory.HopfBimod E A hA`: the category of Hopf bimodules in `T`,
  the right modules in `P` over the canonical algebra `A`.
-/

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalOpposite

namespace EnvelopingCategory

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]

/-- An action of the enveloping category `P = T ⊠ Tᵐᵒᵖ` of `T` on `T` is the **action by
tensoring on the two sides**, which makes `T` a module category over `P`, when

* for every object `V` of `T` the functor `p ↦ p ⊙ₗ V` from `P` to `T` is additive, `k`-linear
  and right exact;
* there are isomorphisms `φ : (X ⊠ Y) ⊙ₗ V ≅ (X ⊗ V) ⊗ Y`, natural in the objects `X`, `Y` and
  `V` of `T`, that carry the associativity constraint of the action to the associativity
  constraints of `T`, along the isomorphisms `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y' ⊗ Y)` of the
  tensor structure of `P`, and the unit constraint of the action to the unit constraints of `T`,
  along the isomorphism `𝟙 ≅ 𝟙 ⊠ 𝟙`. -/
def IsNaturalAction (E : EnvelopingCategory k T P) [MonoidalLeftAction P T] : Prop :=
  letI := E.tensorMonoidal
  (∀ V : T, (actionRight P V).IsRightExactLinear k) ∧
    ∃ φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
        curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
          (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip,
      (∀ X Y X' Y' V : T,
        Functor.LaxMonoidal.μ
              (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
              (X, mop Y) (X', mop Y') ⊵ₗ V ≫
            ((φ.hom.app (X ⊗ X')).app (Y' ⊗ Y)).app V ≫ (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫
              ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
          (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
            (E.tensor.obj X).obj Y ⊴ₗ ((φ.hom.app X').app Y').app V ≫
              ((φ.hom.app X).app Y).app ((X' ⊗ V) ⊗ Y')) ∧
        ∀ V : T,
          Functor.LaxMonoidal.ε
                (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor) ⊵ₗ V ≫
              ((φ.hom.app (𝟙_ T)).app (𝟙_ T)).app V ≫ (ρ_ _).hom ≫ (λ_ V).hom =
            (λₗ V).hom

/-- An algebra `A` of the enveloping category `P = T ⊠ Tᵐᵒᵖ` of a tensor category `T` is the
**canonical algebra** of `T`, for an action of `P` on `T`, when the action is the action by
tensoring on the two sides, `(X ⊠ Y) ⊙ₗ V ≅ (X ⊗ V) ⊗ Y`, and `A` is an algebra of internal
endomorphisms of the unit object of `T`: its object represents the functor that sends an object
`p` of `P` to the morphisms `p ⊙ₗ 𝟙 ⟶ 𝟙` of `T`, its multiplication is the composition of the
internal Hom and its unit is the unit morphism of the internal Hom.

See more: egno-tensor-categories p.167
See more: egno-tensor-categories p.167
Convention: a property of an algebra `A`, not a chosen object, since the internal Hom is determined only up to a unique isomorphism; the enveloping category and its action on `T` are given, the action being asked to be the tensoring on the two sides; `T` may be any linear monoidal category that has them. -/
def IsCanonicalAlgebra (E : EnvelopingCategory k T P) [MonoidalLeftAction P T] (A : Mon P) :
    Prop :=
  E.IsNaturalAction ∧ ∃ H : TensorCat.InternalEnd P (𝟙_ T), A = Mon.mk H.obj

/-- The category of **Hopf bimodules** in a tensor category `T`: the right modules, in the
enveloping category `P = T ⊠ Tᵐᵒᵖ`, over the canonical algebra `A` of `T`, with the morphisms of
`P` that commute with the actions of `A` as morphisms.

See more: egno-tensor-categories p.189
See more: egno-tensor-categories p.189
Convention: the canonical algebra is given with the proof that it is one, since it is determined up to isomorphism only; a right module is an object of `P` with an action `M ⊗ A ⟶ M` that is associative and unital. -/
abbrev HopfBimod (E : EnvelopingCategory k T P) [MonoidalLeftAction P T] (A : Mon P)
    (_hA : E.IsCanonicalAlgebra A) : Type _ :=
  RightMod P A.X

open scoped RightMod in
/-- The object of the enveloping category that underlies a Hopf bimodule. -/
abbrev HopfBimod.underlying {E : EnvelopingCategory k T P} [MonoidalLeftAction P T] {A : Mon P}
    {hA : E.IsCanonicalAlgebra A} (M : E.HopfBimod A hA) : P :=
  M.X

end EnvelopingCategory

end CategoryTheory
