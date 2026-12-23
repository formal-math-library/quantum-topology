/-
The Day convolution extension of the structure of a linear braided category to its free
cocompletion, after Gunningham, Jordan and Safronov, The finiteness conjecture for skein
modules, Remark 1.6 and Section 1.4.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The Day convolution extension to the free cocompletion

Let `A` be a small `k`-linear braided monoidal category. Its free cocompletion `Â`, the category
of `k`-linear presheaves on `A`, inherits a braided monoidal structure from `A`, given by Day
convolution: the tensor product of two presheaves is their Day convolution, the unit is the
presheaf represented by the unit of `A`, and the associator, the unitors and the braiding are
induced by those of `A`. This is the extension of the structure of `A` along the Yoneda embedding
that preserves small colimits in each variable.

## Main definitions

* `CategoryTheory.Linear.IsDayConvolutionExtension`: a braided monoidal structure on the linear
  presheaves on `A` is the Day convolution extension of that of `A`.
-/

open CategoryTheory MonoidalCategory Limits Opposite
open scoped ExternalProduct

universe w

namespace CategoryTheory

namespace Linear

/-- The braided monoidal structure on the free cocompletion `Â` of the small `k`-linear braided
monoidal category `A` is the Day convolution extension of the braided monoidal structure of `A`.

Here `Â` is the category of `k`-linear presheaves on `A` with values in `k`-modules, and the
braided monoidal structure on it is the one in force, given as instances. It is the structure
that `Â` inherits from `A`:

* it extends that of `A`: the Yoneda embedding `A ⥤ Â` is a braided monoidal functor;
* the extension is cocontinuous: for every presheaf `F` the functors `F ⊗ -` and `- ⊗ F`
  preserve small colimits;
* it is given by Day convolution: there are maps `η F G : F(X) ⊗ G(Y) ⟶ (F ⊗ G)(X ⊗ Y)`, natural
  in the objects `X` and `Y` of `A`, for all presheaves `F` and `G`, and a map `u` from `k` to
  the value of the unit of `Â` at the unit of `A`, such that
  * `η F G` is the universal map of a Day convolution of `F` and `G`, in the sense of
    `CategoryTheory.Linear.DayConvolution`, through an isomorphism of `F ⊗ G` with it, so
    `(F ⊗ G)(x) = ∫^{y₁, y₂} Hom(x, y₁ ⊗ y₂) ⊗ F(y₁) ⊗ G(y₂)`;
  * the tensor product `f ⊗ g` of two morphisms of presheaves is the morphism that `f` and `g`
    induce on the Day convolutions: `η F G ≫ (f ⊗ g) = (f ⊗ g) ≫ η F' G'`;
  * the associator of `Â` is the one induced by the associator of `A`: on the images of
    `F(X) ⊗ G(Y) ⊗ H(Z)` it is the associator of `k`-modules followed by the action of the
    associator of `A`;
  * the braiding of `Â` is the one induced by the braiding of `A`: on the image of
    `F(X) ⊗ G(Y)` it is the exchange of the two factors followed by the action of the braiding
    `X ⊗ Y ⟶ Y ⊗ X` of `A`;
  * `u` is a universal element, so the unit of `Â` is the presheaf represented by the unit of
    `A`, and the unitors of `Â` are the ones induced by the unitors of `A`.

See more: gjs-finiteness-skein-modules p.9
See more: gjs-finiteness-skein-modules p.6
Convention: `A` is braided, as on the page, and Day convolution carries associator, unitors and braiding; the structure on `Â` is given and this says it is the inherited one. The page's `A` is ribbon; its twist plays no part in the structure it defines on `Â`. -/
structure IsDayConvolutionExtension (k : Type w) [CommRing k] (A : Type w) [SmallCategory A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] [BraidedCategory A]
    [MonoidalCategory (LeftModule k A)] [BraidedCategory (LeftModule k A)] : Prop where
  /-- The structure extends that of `A` along the Yoneda embedding, which is a braided monoidal
  functor; tensoring with a presheaf, on the left and on the right, preserves small colimits; and
  the tensor product, the unit, the associator, the unitors and the braiding are those of Day
  convolution. -/
  isExtension : Nonempty (yonedaModule k A).Braided ∧
    (∀ F : LeftModule k A, PreservesColimitsOfSize.{w, w} (tensorLeft F)) ∧
    (∀ F : LeftModule k A, PreservesColimitsOfSize.{w, w} (tensorRight F)) ∧
    ∃ (η : ∀ F G : LeftModule k A, F.obj ⊠ G.obj ⟶ tensor Aᵒᵖ ⋙ (F ⊗ G).obj)
      (u : 𝟙_ (ModuleCat.{w} k) ⟶ (𝟙_ (LeftModule k A)).obj.obj (op (𝟙_ A))),
    (∀ F G : LeftModule k A, ∃ (d : DayConvolution k F G) (e : F ⊗ G ≅ d.obj),
      η F G ≫ Functor.whiskerLeft (tensor Aᵒᵖ) e.hom.hom = d.unit) ∧
    (∀ {F F' G G' : LeftModule k A} (f : F ⟶ F') (g : G ⟶ G') (X Y : A),
      (η F G).app (op X, op Y) ≫ (f ⊗ₘ g).hom.app (op (X ⊗ Y)) =
        (f.hom.app (op X) ⊗ₘ g.hom.app (op Y)) ≫ (η F' G').app (op X, op Y)) ∧
    (∀ (F G H : LeftModule k A) (X Y Z : A),
      (η F G).app (op X, op Y) ▷ H.obj.obj (op Z) ≫ (η (F ⊗ G) H).app (op (X ⊗ Y), op Z) ≫
          (α_ F G H).hom.hom.app (op ((X ⊗ Y) ⊗ Z)) =
        (α_ (F.obj.obj (op X)) (G.obj.obj (op Y)) (H.obj.obj (op Z))).hom ≫
          F.obj.obj (op X) ◁ (η G H).app (op Y, op Z) ≫ (η F (G ⊗ H)).app (op X, op (Y ⊗ Z)) ≫
          (F ⊗ G ⊗ H).obj.map (α_ X Y Z).hom.op) ∧
    (∀ (F G : LeftModule k A) (X Y : A),
      (η F G).app (op X, op Y) ≫ (β_ F G).hom.hom.app (op (X ⊗ Y)) =
        (β_ (F.obj.obj (op X)) (G.obj.obj (op Y))).hom ≫ (η G F).app (op Y, op X) ≫
          (G ⊗ F).obj.map (β_ X Y).hom.op) ∧
    (∀ (H : LeftModule k A) (v : 𝟙_ (ModuleCat.{w} k) ⟶ H.obj.obj (op (𝟙_ A))),
      ∃! β : 𝟙_ (LeftModule k A) ⟶ H, u ≫ β.hom.app (op (𝟙_ A)) = v) ∧
    (∀ (F : LeftModule k A) (X : A),
      u ▷ F.obj.obj (op X) ≫ (η (𝟙_ (LeftModule k A)) F).app (op (𝟙_ A), op X) ≫
          (λ_ F).hom.hom.app (op (𝟙_ A ⊗ X)) =
        (λ_ (F.obj.obj (op X))).hom ≫ F.obj.map (λ_ X).hom.op) ∧
    ∀ (F : LeftModule k A) (X : A),
      F.obj.obj (op X) ◁ u ≫ (η F (𝟙_ (LeftModule k A))).app (op X, op (𝟙_ A)) ≫
          (ρ_ F).hom.hom.app (op (X ⊗ 𝟙_ A)) =
        (ρ_ (F.obj.obj (op X))).hom ≫ F.obj.map (ρ_ X).hom.op

end Linear

end CategoryTheory
