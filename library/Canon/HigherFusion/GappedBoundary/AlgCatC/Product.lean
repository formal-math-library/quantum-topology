/-
The monoidal product of the Morita 3-category of finitely cocomplete categories:
Deligne–Kelly products of tensor categories and of bimodule categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells
import Canon.TensorCat.DeligneKelly
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal product of `Alg₁(Cat_k)`

* `HigherFusion.TensorCatC.Product A B E`: `E` is presented as the Deligne–Kelly product of
  tensor categories `A` and `B`, with its componentwise tensor product.
* `HigherFusion.BimodCatC.ExternalProduct M N TA TB P`: `P` is presented as the product of the
  1-morphisms `M` and `N`.
* `HigherFusion.TensorCatC.Product.IsAssociative`, `HigherFusion.TensorCatC.Product.IsRightUnit`,
  `HigherFusion.TensorCatC.Product.IsLeftUnit`: presentations related by the associativity and
  unit constraints.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- A presentation of the tensor category `E` as the monoidal product of the tensor categories
`A` and `B` in `Alg₁(Cat_k)`: a monoidal functor `(a, b) ↦ a ⊠ b` out of `A × B`, with the
componentwise tensor product, that exhibits the category `E` as the Deligne–Kelly product of the
categories `A` and `B`.

Convention: no product is chosen; it is presented by its universal property, which determines it up to equivalence.

See more: freed-teleman-gapped-boundary-3d p.5 -/
structure TensorCatC.Product (A B E : TensorCatC k) where
  /-- The functor `(a, b) ↦ a ⊠ b`. -/
  functor : A.carrier × B.carrier ⥤ E.carrier
  /-- The functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The functor exhibits the Deligne–Kelly product. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k (Functor.curry.obj functor)

namespace TensorCatC.Product

open Functor.LaxMonoidal Functor.OplaxMonoidal

instance instMonoidal {C D E : TensorCatC k} (T : Product C D E) :
    T.functor.Monoidal :=
  T.monoidal

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : TensorCatC k}

/-- Two presentations of the same tensor category `W`, one as `C₁ ⊠ (C₂ ⊠ C₃)` and
one as `(C₁ ⊠ C₂) ⊠ C₃`, are identified by the associativity constraint of the Deligne–Kelly
product: there are isomorphisms `c₁ ⊠ (c₂ ⊠ c₃) ≅ (c₁ ⊠ c₂) ⊠ c₃` in `W`, natural
in the three variables and compatible with the monoidal structures of the four functors. -/
def IsAssociative (T₁₂ : Product C₁ C₂ E₁₂) (T₂₃ : Product C₂ C₃ E₂₃)
    (T : Product C₁ E₂₃ W) (T' : Product E₁₂ C₃ W) : Prop :=
  ∃ φ : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (c₃ : C₃.carrier),
      T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≅
        T'.functor.obj (T₁₂.functor.obj (c₁, c₂), c₃),
    (∀ {c₁ c₁' : C₁.carrier} {c₂ c₂' : C₂.carrier} {c₃ c₃' : C₃.carrier}
        (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (f₃ : c₃ ⟶ c₃'),
        T.functor.map (Prod.mkHom f₁ (T₂₃.functor.map (Prod.mkHom f₂ f₃))) ≫
            (φ c₁' c₂' c₃').hom =
          (φ c₁ c₂ c₃).hom ≫
            T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom f₁ f₂)) f₃)) ∧
    (∀ (c₁ c₁' : C₁.carrier) (c₂ c₂' : C₂.carrier) (c₃ c₃' : C₃.carrier),
        μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
            T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
              (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
          ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
            μ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃) (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
              T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃')))) ∧
    ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) ≫
        (φ (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom =
      ε T'.functor ≫ T'.functor.map (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier)))

/-- A presentation of a tensor category `C` as the product `C ⊠ Vect` is the one
given by the right unit constraint of the Deligne–Kelly product: there are isomorphisms
`c ⊠ k ≅ c`, natural in `c` and compatible with the monoidal structure of the presenting
functor, `k` being the unit object of `vect k`. -/
def IsRightUnit {C : TensorCatC k} (T : Product C (TensorCatC.vect k) C) :
    Prop :=
  ∃ ψ : ∀ c : C.carrier, T.functor.obj (c, 𝟙_ (TensorCatC.vect k).carrier) ≅ c,
    (∀ {c c' : C.carrier} (f : c ⟶ c'),
        T.functor.map (Prod.mkHom f (𝟙 (𝟙_ (TensorCatC.vect k).carrier))) ≫ (ψ c').hom =
          (ψ c).hom ≫ f) ∧
    (∀ c c' : C.carrier,
        μ T.functor (c, 𝟙_ (TensorCatC.vect k).carrier)
              (c', 𝟙_ (TensorCatC.vect k).carrier) ≫
            T.functor.map (Prod.mkHom (𝟙 (c ⊗ c'))
              (λ_ (𝟙_ (TensorCatC.vect k).carrier)).hom) ≫ (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
    ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)

/-- A presentation of a tensor category `C` as the product `Vect ⊠ C` is the one
given by the left unit constraint of the Deligne–Kelly product: there are isomorphisms
`k ⊠ c ≅ c`, natural in `c` and compatible with the monoidal structure of the presenting
functor, `k` being the unit object of `vect k`. -/
def IsLeftUnit {C : TensorCatC k} (T : Product (TensorCatC.vect k) C C) :
    Prop :=
  ∃ ψ : ∀ c : C.carrier, T.functor.obj (𝟙_ (TensorCatC.vect k).carrier, c) ≅ c,
    (∀ {c c' : C.carrier} (f : c ⟶ c'),
        T.functor.map (Prod.mkHom (𝟙 (𝟙_ (TensorCatC.vect k).carrier)) f) ≫ (ψ c').hom =
          (ψ c).hom ≫ f) ∧
    (∀ c c' : C.carrier,
        μ T.functor (𝟙_ (TensorCatC.vect k).carrier, c)
              (𝟙_ (TensorCatC.vect k).carrier, c') ≫
            T.functor.map (Prod.mkHom (λ_ (𝟙_ (TensorCatC.vect k).carrier)).hom
              (𝟙 (c ⊗ c'))) ≫ (ψ (c ⊗ c')).hom =
          (ψ c).hom ⊗ₘ (ψ c').hom) ∧
    ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)

end TensorCatC.Product

section ExternalProduct

open Functor.OplaxMonoidal

variable {A₁ A₂ A B₁ B₂ B : TensorCatC k}

/-- A presentation of `P : A → B` as the monoidal product of the 1-morphisms `M : A₁ → B₁` and
`N : A₂ → B₂`, where `TA` and `TB` present `A` and `B` as products: a functor of two variables
exhibiting the Deligne–Kelly product of the categories, with natural isomorphisms
`(b₁ ⊙ₗ m) ⊠ (b₂ ⊙ₗ n) ≅ (b₁ ⊠ b₂) ⊙ₗ (m ⊠ n)` and their mirror images, coherent with the
associators, unitors and middle associators.

Convention: as for the product of objects, no product is chosen; it is presented by its universal property, with the induced actions given up to coherent isomorphism.

See more: freed-teleman-gapped-boundary-3d p.5 -/
structure BimodCatC.ExternalProduct (M : BimodCatC k A₁ B₁) (N : BimodCatC k A₂ B₂)
    (TA : TensorCatC.Product A₁ A₂ A) (TB : TensorCatC.Product B₁ B₂ B)
    (P : BimodCatC k A B) where
  /-- The functor `(m, n) ↦ m ⊠ n`. -/
  functor : M.carrier ⥤ N.carrier ⥤ P.carrier
  /-- The functor exhibits the Deligne–Kelly product. -/
  isDeligneKellyProduct : IsDeligneKellyProduct k functor
  /-- The isomorphism `(b₁ ⊙ₗ m) ⊠ (b₂ ⊙ₗ n) ≅ (b₁ ⊠ b₂) ⊙ₗ (m ⊠ n)`. -/
  leftIso (b₁ : B₁.carrier) (b₂ : B₂.carrier) (m : M.carrier) (n : N.carrier) :
    (functor.obj (b₁ ⊙ₗ m)).obj (b₂ ⊙ₗ n) ≅ TB.functor.obj (b₁, b₂) ⊙ₗ (functor.obj m).obj n
  /-- The isomorphism `(m ⊙ᵣ a₁) ⊠ (n ⊙ᵣ a₂) ≅ (m ⊠ n) ⊙ᵣ (a₁ ⊠ a₂)`. -/
  rightIso (m : M.carrier) (n : N.carrier) (a₁ : A₁.carrier) (a₂ : A₂.carrier) :
    (functor.obj (m ⊙ᵣ a₁)).obj (n ⊙ᵣ a₂) ≅ (functor.obj m).obj n ⊙ᵣ TA.functor.obj (a₁, a₂)
  leftIso_naturality {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier} {m m' : M.carrier}
      {n n' : N.carrier} (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') (g : m ⟶ m') (h : n ⟶ n') :
    (functor.map (f₁ ⊙ₗₘ g)).app (b₂ ⊙ₗ n) ≫ (functor.obj (b₁' ⊙ₗ m')).map (f₂ ⊙ₗₘ h) ≫
        (leftIso b₁' b₂' m' n').hom =
      (leftIso b₁ b₂ m n).hom ≫
        (TB.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ ((functor.map g).app n ≫ (functor.obj m').map h))
  rightIso_naturality {m m' : M.carrier} {n n' : N.carrier} {a₁ a₁' : A₁.carrier}
      {a₂ a₂' : A₂.carrier} (g : m ⟶ m') (h : n ⟶ n') (f₁ : a₁ ⟶ a₁') (f₂ : a₂ ⟶ a₂') :
    (functor.map (g ⊙ᵣₘ f₁)).app (n ⊙ᵣ a₂) ≫ (functor.obj (m' ⊙ᵣ a₁')).map (h ⊙ᵣₘ f₂) ≫
        (rightIso m' n' a₁' a₂').hom =
      (rightIso m n a₁ a₂).hom ≫
        (((functor.map g).app n ≫ (functor.obj m').map h) ⊙ᵣₘ TA.functor.map (Prod.mkHom f₁ f₂))
  leftIso_associativity (b₁ b₁' : B₁.carrier) (b₂ b₂' : B₂.carrier) (m : M.carrier)
      (n : N.carrier) :
    (functor.map (αₗ b₁ b₁' m).hom).app ((b₂ ⊗ b₂') ⊙ₗ n) ≫
        (functor.obj (b₁ ⊙ₗ b₁' ⊙ₗ m)).map (αₗ b₂ b₂' n).hom ≫
          (leftIso b₁ b₂ (b₁' ⊙ₗ m) (b₂' ⊙ₗ n)).hom ≫
            (TB.functor.obj (b₁, b₂) ⊴ₗ (leftIso b₁' b₂' m n).hom) =
      (leftIso (b₁ ⊗ b₁') (b₂ ⊗ b₂') m n).hom ≫
        (δ TB.functor (b₁, b₂) (b₁', b₂') ⊵ₗ (functor.obj m).obj n) ≫
          (αₗ (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂')) ((functor.obj m).obj n)).hom
  leftIso_unitality (m : M.carrier) (n : N.carrier) :
    (leftIso (𝟙_ B₁.carrier) (𝟙_ B₂.carrier) m n).hom ≫
        (η TB.functor ⊵ₗ (functor.obj m).obj n) ≫ (λₗ ((functor.obj m).obj n)).hom =
      (functor.map (λₗ m).hom).app (𝟙_ B₂.carrier ⊙ₗ n) ≫ (functor.obj m).map (λₗ n).hom
  rightIso_associativity (m : M.carrier) (n : N.carrier) (a₁ a₁' : A₁.carrier)
      (a₂ a₂' : A₂.carrier) :
    (functor.map (αᵣ m a₁ a₁').hom).app (n ⊙ᵣ (a₂ ⊗ a₂')) ≫
        (functor.obj ((m ⊙ᵣ a₁) ⊙ᵣ a₁')).map (αᵣ n a₂ a₂').hom ≫
          (rightIso (m ⊙ᵣ a₁) (n ⊙ᵣ a₂) a₁' a₂').hom ≫
            ((rightIso m n a₁ a₂).hom ⊵ᵣ TA.functor.obj (a₁', a₂')) =
      (rightIso m n (a₁ ⊗ a₁') (a₂ ⊗ a₂')).hom ≫
        ((functor.obj m).obj n ⊴ᵣ δ TA.functor (a₁, a₂) (a₁', a₂')) ≫
          (αᵣ ((functor.obj m).obj n) (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂'))).hom
  rightIso_unitality (m : M.carrier) (n : N.carrier) :
    (rightIso m n (𝟙_ A₁.carrier) (𝟙_ A₂.carrier)).hom ≫
        ((functor.obj m).obj n ⊴ᵣ η TA.functor) ≫ (ρᵣ ((functor.obj m).obj n)).hom =
      (functor.map (ρᵣ m).hom).app (n ⊙ᵣ 𝟙_ A₂.carrier) ≫ (functor.obj m).map (ρᵣ n).hom
  middle (b₁ : B₁.carrier) (b₂ : B₂.carrier) (m : M.carrier) (n : N.carrier)
      (a₁ : A₁.carrier) (a₂ : A₂.carrier) :
    (functor.map (BimoduleCategory.middleAssocIso b₁ m a₁).hom).app ((b₂ ⊙ₗ n) ⊙ᵣ a₂) ≫
        (functor.obj (b₁ ⊙ₗ m ⊙ᵣ a₁)).map (BimoduleCategory.middleAssocIso b₂ n a₂).hom ≫
          (leftIso b₁ b₂ (m ⊙ᵣ a₁) (n ⊙ᵣ a₂)).hom ≫
            (TB.functor.obj (b₁, b₂) ⊴ₗ (rightIso m n a₁ a₂).hom) =
      (rightIso (b₁ ⊙ₗ m) (b₂ ⊙ₗ n) a₁ a₂).hom ≫
        ((leftIso b₁ b₂ m n).hom ⊵ᵣ TA.functor.obj (a₁, a₂)) ≫
          (BimoduleCategory.middleAssocIso (TB.functor.obj (b₁, b₂)) ((functor.obj m).obj n)
            (TA.functor.obj (a₁, a₂))).hom

end ExternalProduct

end HigherFusion
