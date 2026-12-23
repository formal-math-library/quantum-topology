import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monoidal.Functor

universe v₁ u₁ v u

open CategoryTheory Limits MonoidalCategory Opposite

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- A pullback–tensor formalism on a category `C` of spaces: categories `D(X)` for `X : C`,
inverse-image functors `f^* : D(Y) ⥤ D(X)` for `f : X ⟶ Y` forming a pseudofunctor
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` (so `(𝟙 X)^* ≅ 𝟭` and `(g ∘ f)^* ≅ f^* ∘ g^*`, coherently), a
monoidal structure `⊗` on each `D(X)`, and each `f^*` a monoidal functor
(`f^*(K ⊗ L) ≅ f^* K ⊗ f^* L`, `f^* 𝟙 ≅ 𝟙`). For `C` the schemes of finite type over `F_q`
and `D(X) = D^b_m(X, Q̄_ℓ)` this is the structure `⊠` is built from in BBD 5.1.14.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.1.14, unnumbered.
Catalogue: rt-con-external-tensor-product-2. -/
structure PullbackTensorFormalism (C : Type u) [Category.{v} C] where
  /-- `X ↦ D(X)`, `f ↦ f^*`, with the isomorphisms `(𝟙 X)^* ≅ 𝟭` and `(g ∘ f)^* ≅ f^* ∘ g^*`. -/
  sheaves : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁, u₁}
  /-- The tensor product `⊗` on each `D(X)`. -/
  [monoidal (a : LocallyDiscrete Cᵒᵖ) : MonoidalCategory (sheaves.obj a)]
  /-- Each inverse image `f^*` is monoidal. -/
  [inverseImageMonoidal {a b : LocallyDiscrete Cᵒᵖ} (φ : a ⟶ b) :
    (sheaves.map φ).toFunctor.Monoidal]

namespace PullbackTensorFormalism

attribute [instance] monoidal inverseImageMonoidal

variable {C : Type u} [Category.{v} C] (F : PullbackTensorFormalism.{v₁, u₁} C)

/-- The category `D(X)` of a pullback–tensor formalism (for mixed complexes,
`D^b_m(X, Q̄_ℓ)`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.1.14, unnumbered.
Catalogue: rt-con-external-tensor-product-2. -/
abbrev Fiber (X : C) : Cat.{v₁, u₁} := F.sheaves.obj ⟨op X⟩

/-- The inverse-image functor `f^* : D(Y) ⥤ D(X)` along `f : X ⟶ Y`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.1.14, unnumbered.
Catalogue: rt-con-external-tensor-product-2. -/
abbrev inverseImage {X Y : C} (f : X ⟶ Y) : F.Fiber Y ⥤ F.Fiber X :=
  (F.sheaves.map f.op.toLoc).toFunctor

/-- The external tensor product `⊠ = pr₁^* ⊗ pr₂^* : D(X) × D(Y) ⥤ D(X ×_S Y)` for
`p : X ⟶ S` and `q : Y ⟶ S`: `(K, L) ↦ pr₁^* K ⊗ pr₂^* L`, with `pr₁`, `pr₂` the projections
of the fibre product `X ×_S Y = pullback p q`. For mixed complexes on `X_o`, `Y_o` of finite
type over `F_q` and `S = Spec F_q`, this is `D^b_m(X_o) × D^b_m(Y_o) ⥤ D^b_m(X_o × Y_o)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.1.14, unnumbered.
Catalogue: rt-con-external-tensor-product-2. -/
noncomputable def externalTensor {S X Y : C} (p : X ⟶ S) (q : Y ⟶ S) [HasPullback p q] :
    F.Fiber X × F.Fiber Y ⥤ F.Fiber (pullback p q) :=
  (F.inverseImage (pullback.fst p q)).prod (F.inverseImage (pullback.snd p q)) ⋙
    tensor (F.Fiber (pullback p q))

/-- On objects, `K ⊠ L = pr₁^* K ⊗ pr₂^* L`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §5.1.14, unnumbered.
Catalogue: rt-con-external-tensor-product-2. -/
@[simp]
lemma externalTensor_obj {S X Y : C} (p : X ⟶ S) (q : Y ⟶ S) [HasPullback p q]
    (K : F.Fiber X) (L : F.Fiber Y) :
    (F.externalTensor p q).obj (K, L) =
      (F.inverseImage (pullback.fst p q)).obj K ⊗ (F.inverseImage (pullback.snd p q)).obj L :=
  rfl

end PullbackTensorFormalism

end CategoryTheory
