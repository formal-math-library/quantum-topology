import Canon.CategoryTheory.Monoidal.Action.Balanced
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Pi.Basic

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ v u

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Limits

/-- A *quasi-tensor category*: a category `C` with a bifunctor `⊗ : C × C → C` (curried) such that
`⊗ ∘ (⊗ × Id_C)` is naturally isomorphic to `⊗ ∘ (Id_C × ⊗)`. Only the existence of such an
isomorphism is required; no associativity constraint satisfying the pentagon and no unit object.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.4, unnumbered.
Catalogue: rt-def-quasi-tensor-category. -/
structure QuasiTensorCategory (C : Type u) [Category.{v} C] where
  /-- The product bifunctor `X ↦ Y ↦ X ⊗ Y`. -/
  tensor : C ⥤ C ⥤ C
  /-- `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` naturally in `X`, `Y`, `Z`, for some unspecified isomorphism. -/
  nonempty_associator : Nonempty (bifunctorComp₁₂ tensor tensor ≅ bifunctorComp₂₃ tensor tensor)

section RelativeTensorProduct

variable {k : Type w} [CommRing k] {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]
  {E : Type u₄} [Category.{v₄} E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]

/-- A balanced functor `B : M × N → E` *exhibits `E` as the relative tensor product* `M ⊠_A N`:
there is a fully faithful additive `k`-linear `L : RelativeTensor k A M N ⥤ E` (Tambara's
construction) with `proj ⋙ L ≅ B` compatibly with the balancings, `E` is idempotent complete,
and every object of `E` is a retract of a finite biproduct of objects `L x`. So `E` is the Cauchy
completion of Tambara's category and `B` its universal balanced functor; for finite semisimple
module categories over a fusion category this is the `⊠_A` of ENO, and a `D`-bimodule equivalence
`M_{g,h} : C_g ⊠_D C_h ≃ C_{gh}` is the same as such a `B` which is moreover a bimodule functor.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.6.
Catalogue: rt-def-system-products. -/
def BalancedFunctor.IsRelativeTensorProduct (B : BalancedFunctor k A M N E) : Prop :=
  ∃ (L : RelativeTensor k A M N ⥤ E)
    (e : (RelativeTensor.proj k A M N).functor ⋙ (Functor.whiskeringRight _ _ _).obj L ≅
      B.functor),
    L.Additive ∧ L.Linear k ∧ L.Full ∧ L.Faithful ∧
    (∀ (m : M) (a : A) (n : N),
      L.map ((RelativeTensor.proj k A M N).balancing m a n).hom ≫ (e.hom.app m).app (a ⊙ₗ n) =
        (e.hom.app (m ⊙ᵣ a)).app n ≫ (B.balancing m a n).hom) ∧
    IsIdempotentComplete E ∧
    ∀ Y : E, ∃ (n : ℕ) (x : Fin n → RelativeTensor k A M N)
      (i : Y ⟶ ⨁ fun j => L.obj (x j)) (r : (⨁ fun j => L.obj (x j)) ⟶ Y), i ≫ r = 𝟙 Y

end RelativeTensorProduct

variable (k : Type w) [Field k] (D : Type u₁) [Category.{v₁} D] [MonoidalCategory D]
  (G : Type u) [Group G] (C : G → Type u₂) [∀ g, Category.{v₂} (C g)] [∀ g, Preadditive (C g)]
  [∀ g, Linear k (C g)] [∀ g, HasFiniteBiproducts (C g)] [∀ g, MonoidalLeftAction D (C g)]
  [∀ g, MonoidalRightAction D (C g)]

/-- A *system of products* on a `G`-family of `D`-bimodule categories `C_g`: `D`-bimodule
equivalences `M_{g,h} : C_g ⊠_D C_h ≃ C_{gh}`, recorded through the universal property of `⊠_D` as
`D`-balanced products `⊗_{g,h} : C_g × C_h → C_{gh}` that exhibit `C_{gh}` as `C_g ⊠_D C_h`,
together with chosen isomorphisms `α_{f,g,h}` of `D`-bimodule functors between the two ways of
composing these products `C_f × C_g × C_h → C_{fgh}` (54).
`⊗_{g,h}` is left `D`-linear in the first and right `D`-linear in the second variable, each
linearity natural in the other variable, the balancing is a morphism of left and of right
`D`-module functors, and the two linearities commute through `middleAssoc`; so `⊗_{g,h}` induces
a `D`-bimodule functor on `C_g ⊠_D C_h`. Each `α_{f,g,h}` commutes with the left `D`-linearity in
the first and the right `D`-linearity in the last variable, and with the balancings of the inner
and outer products in the two middle positions, so it descends to `C_f ⊠_D C_g ⊠_D C_h`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.6.
Catalogue: rt-def-system-products. -/
structure SystemOfProducts [∀ g, BimoduleAction D D (C g)] where
  /-- The product `⊗_{g,h} : C_g × C_h → C_l`, `l = g * h`, corresponding to `M_{g,h}`. -/
  product (g h l : G) (hl : g * h = l) : BalancedFunctor k D (C g) (C h) (C l)
  /-- `M_{g,h}` is left `D`-linear (in the first variable). -/
  leftLinear (g h l : G) (hl : g * h = l) (y : C h) :
    ((product g h l hl).functor.flip.obj y).LeftLinear D
  /-- `M_{g,h}` is right `D`-linear (in the second variable). -/
  rightLinear (g h l : G) (hl : g * h = l) (x : C g) :
    ((product g h l hl).functor.obj x).RightLinear D
  /-- The left linearity `(d ⊙ₗ x) ⊗ y ≅ d ⊙ₗ (x ⊗ y)` is natural in `y`. -/
  leftLinear_naturality (g h l : G) (hl : g * h = l) (d : D) (x : C g) {y y' : C h}
    (φ : y ⟶ y') :
    d ⊴ₗ ((product g h l hl).functor.obj x).map φ ≫ (leftLinear g h l hl y').μₗ d x =
      (leftLinear g h l hl y).μₗ d x ≫ ((product g h l hl).functor.obj (d ⊙ₗ x)).map φ
  /-- The right linearity `x ⊗ (y ⊙ᵣ d) ≅ (x ⊗ y) ⊙ᵣ d` is natural in `x`. -/
  rightLinear_naturality (g h l : G) (hl : g * h = l) {x x' : C g} (φ : x ⟶ x') (y : C h)
    (d : D) :
    ((product g h l hl).functor.map φ).app y ⊵ᵣ d ≫ (rightLinear g h l hl x').μᵣ y d =
      (rightLinear g h l hl x).μᵣ y d ≫ ((product g h l hl).functor.map φ).app (y ⊙ᵣ d)
  /-- The balancing `ι_{x,a,y}` is a morphism of left `D`-module functors in `x`. -/
  balancing_leftLinear (g h l : G) (hl : g * h = l) (d : D) (x : C g) (a : D) (y : C h) :
    d ⊴ₗ ((product g h l hl).balancing x a y).hom ≫ (leftLinear g h l hl (a ⊙ₗ y)).μₗ d x =
      (leftLinear g h l hl y).μₗ d (x ⊙ᵣ a) ≫
        ((product g h l hl).functor.map (BimoduleAction.middleAssoc d x a).inv).app y ≫
          ((product g h l hl).balancing (d ⊙ₗ x) a y).hom
  /-- The balancing `ι_{x,a,y}` is a morphism of right `D`-module functors in `y`. -/
  balancing_rightLinear (g h l : G) (hl : g * h = l) (x : C g) (a : D) (y : C h) (d : D) :
    ((product g h l hl).balancing x a y).hom ⊵ᵣ d ≫ (rightLinear g h l hl x).μᵣ (a ⊙ₗ y) d ≫
        ((product g h l hl).functor.obj x).map (BimoduleAction.middleAssoc a y d).hom =
      (rightLinear g h l hl (x ⊙ᵣ a)).μᵣ y d ≫ ((product g h l hl).balancing x a (y ⊙ᵣ d)).hom
  /-- The left and right linearities commute through the middle associativity of `C_l`. -/
  leftLinear_rightLinear (g h l : G) (hl : g * h = l) (d : D) (x : C g) (y : C h) (d' : D) :
    (leftLinear g h l hl y).μₗ d x ⊵ᵣ d' ≫ (rightLinear g h l hl (d ⊙ₗ x)).μᵣ y d' =
      (BimoduleAction.middleAssoc d (((product g h l hl).functor.obj x).obj y) d').hom ≫
        d ⊴ₗ (rightLinear g h l hl x).μᵣ y d' ≫ (leftLinear g h l hl (y ⊙ᵣ d')).μₗ d x
  /-- `M_{g,h}` is an equivalence: `⊗_{g,h}` exhibits `C_l` as `C_g ⊠_D C_h`. -/
  isRelativeTensorProduct (g h l : G) (hl : g * h = l) :
    (product g h l hl).IsRelativeTensorProduct
  /-- The chosen isomorphism `α_{f,g,h}` of (54), with `u = fg`, `v = gh`, `w = fgh`. -/
  associator (f g h u v w : G) (hu : f * g = u) (hv : g * h = v) (hw : u * h = w)
    (hw' : f * v = w) :
    bifunctorComp₁₂ (product f g u hu).functor (product u h w hw).functor ≅
      bifunctorComp₂₃ (product f v w hw').functor (product g h v hv).functor
  /-- `α_{f,g,h}` is left `D`-linear in the first variable. -/
  associator_leftLinear (f g h u v w : G) (hu : f * g = u) (hv : g * h = v) (hw : u * h = w)
    (hw' : f * v = w) (d : D) (x : C f) (y : C g) (z : C h) :
    d ⊴ₗ (((associator f g h u v w hu hv hw hw').hom.app x).app y).app z ≫
        (leftLinear f v w hw' (((product g h v hv).functor.obj y).obj z)).μₗ d x =
      (leftLinear u h w hw z).μₗ d (((product f g u hu).functor.obj x).obj y) ≫
        ((product u h w hw).functor.map ((leftLinear f g u hu y).μₗ d x)).app z ≫
          (((associator f g h u v w hu hv hw hw').hom.app (d ⊙ₗ x)).app y).app z
  /-- `α_{f,g,h}` is right `D`-linear in the last variable. -/
  associator_rightLinear (f g h u v w : G) (hu : f * g = u) (hv : g * h = v) (hw : u * h = w)
    (hw' : f * v = w) (x : C f) (y : C g) (z : C h) (d : D) :
    (((associator f g h u v w hu hv hw hw').hom.app x).app y).app z ⊵ᵣ d ≫
        (rightLinear f v w hw' x).μᵣ (((product g h v hv).functor.obj y).obj z) d ≫
          ((product f v w hw').functor.obj x).map ((rightLinear g h v hv y).μᵣ z d) =
      (rightLinear u h w hw (((product f g u hu).functor.obj x).obj y)).μᵣ z d ≫
        (((associator f g h u v w hu hv hw hw').hom.app x).app y).app (z ⊙ᵣ d)
  /-- `α_{f,g,h}` is balanced between the first two variables: it intertwines the balancing of
  `⊗_{f,g}` with that of the outer product `⊗_{f,gh}`. -/
  associator_balancing_left (f g h u v w : G) (hu : f * g = u) (hv : g * h = v)
    (hw : u * h = w) (hw' : f * v = w) (x : C f) (a : D) (y : C g) (z : C h) :
    (((associator f g h u v w hu hv hw hw').hom.app (x ⊙ᵣ a)).app y).app z ≫
        ((product f v w hw').balancing x a (((product g h v hv).functor.obj y).obj z)).hom ≫
          ((product f v w hw').functor.obj x).map ((leftLinear g h v hv z).μₗ a y) =
      ((product u h w hw).functor.map ((product f g u hu).balancing x a y).hom).app z ≫
        (((associator f g h u v w hu hv hw hw').hom.app x).app (a ⊙ₗ y)).app z
  /-- `α_{f,g,h}` is balanced between the last two variables: it intertwines the balancing of
  the outer product `⊗_{fg,h}` with that of `⊗_{g,h}`. -/
  associator_balancing_right (f g h u v w : G) (hu : f * g = u) (hv : g * h = v)
    (hw : u * h = w) (hw' : f * v = w) (x : C f) (y : C g) (b : D) (z : C h) :
    ((product u h w hw).functor.map ((rightLinear f g u hu x).μᵣ y b)).app z ≫
        (((associator f g h u v w hu hv hw hw').hom.app x).app (y ⊙ᵣ b)).app z ≫
          ((product f v w hw').functor.obj x).map ((product g h v hv).balancing y b z).hom =
      ((product u h w hw).balancing (((product f g u hu).functor.obj x).obj y) b z).hom ≫
        (((associator f g h u v w hu hv hw hw').hom.app x).app y).app (b ⊙ₗ z)

namespace SystemOfProducts

variable {k D G C} [∀ g, BimoduleAction D D (C g)] [Finite G] (S : SystemOfProducts k D G C)

/-- The degree-`w` component of the product on `⊕_g C_g`:
`(X ⊗ Y)_w = ⊕_{g h = w} X_g ⊗_{g,h} Y_h`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.5, unnumbered.
Catalogue: rt-con-explicit-quasi-tensor-product-g-extension. -/
noncomputable def tensorComponent (w : G) : (∀ g, C g) ⥤ (∀ g, C g) ⥤ C w where
  obj X :=
    { obj := fun Y => ⨁ fun p : {p : G × G // p.1 * p.2 = w} =>
        ((S.product p.1.1 p.1.2 w p.2).functor.obj (X p.1.1)).obj (Y p.1.2)
      map := fun φ => biproduct.map fun p =>
        ((S.product p.1.1 p.1.2 w p.2).functor.obj (X p.1.1)).map (φ p.1.2)
      map_id := fun Y => by
        ext
        simp only [Pi.id_apply, Functor.map_id, biproduct.map_π, Category.comp_id,
          Category.id_comp]
      map_comp := fun φ ψ => by
        ext
        simp only [Pi.comp_apply, Functor.map_comp, biproduct.map_π, Category.assoc,
          biproduct.map_π_assoc] }
  map ψ :=
    { app := fun Y => biproduct.map fun p =>
        ((S.product p.1.1 p.1.2 w p.2).functor.map (ψ p.1.1)).app (Y p.1.2)
      naturality := fun Y Y' φ => by
        ext
        simp only [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, NatTrans.naturality] }
  map_id X := by
    ext
    simp only [Pi.id_apply, Functor.map_id, NatTrans.id_app, biproduct.map_π, Category.comp_id,
      Category.id_comp]
  map_comp φ ψ := by
    ext
    simp only [Pi.comp_apply, Functor.map_comp, NatTrans.comp_app, biproduct.map_π,
      Category.assoc, biproduct.map_π_assoc]

/-- The product on `C = ⊕_{g ∈ G} C_g` (modelled as `∀ g, C g`) induced by a system of products:
`(X ⊗ Y)_w = ⊕_{g h = w} X_g ⊗_{g,h} Y_h`, with `⊗_{g,h}` coming from `M_{g,h}`. The isomorphisms
`α_{f,g,h}` assemble into `⊗ ∘ (⊗ × Id) ≅ ⊗ ∘ (Id × ⊗)`, making `C` a quasi-tensor category.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §8.5, unnumbered.
Catalogue: rt-con-explicit-quasi-tensor-product-g-extension. -/
noncomputable def tensor : (∀ g, C g) ⥤ (∀ g, C g) ⥤ (∀ g, C g) :=
  Functor.curry.obj (Functor.pi' fun w => Functor.uncurry.obj (S.tensorComponent w))

end SystemOfProducts

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A *fusion subcategory* of a rigid monoidal preadditive category `C`: a full subcategory
containing `𝟙`, closed under `⊗`, duals, finite direct sums and direct summands (hence under
isomorphisms and containing `0`).
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories,
Definition 9.10.
Catalogue: rt-def-simple-fusion-category. -/
structure ObjectProperty.IsFusionSubcategory {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] [Preadditive C] [HasBinaryBiproducts C] (P : ObjectProperty C) :
    Prop where
  unit_mem : P (𝟙_ C)
  tensor_mem {X Y : C} : P X → P Y → P (X ⊗ Y)
  rightDual_mem {X : C} : P X → P Xᘁ
  biprod_mem {X Y : C} : P X → P Y → P (X ⊞ Y)
  retract_mem {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) : i ≫ r = 𝟙 Y → P X → P Y

/-- A *simple fusion category*: a fusion category with no non-trivial proper fusion subcategory;
every fusion subcategory is all of `C` or *trivial* (its simple objects are all `≅ 𝟙`). Like a
simple group, `C` itself must be non-trivial: `Vec` is not simple (ENO: a pointed fusion category
is simple iff it is `Vec_{G,ω}` with `G` cyclic of prime order).
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories,
Definition 9.10.
Catalogue: rt-def-simple-fusion-category. -/
class IsSimpleFusionCategory (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] : Prop
    extends IsFusionCategory k C where
  exists_simple_not_iso_unit : ∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C)
  eq_top_or_trivial (P : ObjectProperty C) : P.IsFusionSubcategory →
    (∀ X, P X) ∨ ∀ X, P X → Simple X → Nonempty (X ≅ 𝟙_ C)

end CategoryTheory
