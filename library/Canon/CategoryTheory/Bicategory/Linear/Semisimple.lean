import Canon.CategoryTheory.Bicategory.Linear.Presemisimple
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.Basic
import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Inclusion
import Canon.CategoryTheory.Idempotents.Condensation
import Canon.CategoryTheory.Monoidal.Multifusion
import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Opposite

universe w v₁ u₁ v u w' v' u'

open CategoryTheory Limits

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The condition, for a linear 2-category, of being both *additive* (there are a zero object
and direct sums) and *idempotent complete* (separable monads separably split); see Def. 1.4.1.
Not claimed: that this is *Cauchy complete*, having all absolute 2-colimits (Rem. 1.3.12). The
source only speculates that, for a linear locally Cauchy complete 2-category, this notion agrees
with Cauchy completeness; that equivalence is an open conjecture.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, Def. 1.4.1.
Catalogue: none (the printed notion, Cauchy complete, is not defined here). -/
class IsAdditiveIdempotentComplete : Prop extends HasFiniteDirectSums B, IsIdempotentComplete B

/-- A semisimple 2-category is *finite semisimple* if it is locally finite semisimple and has
finitely many equivalence classes of simple objects.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, Def. 1.4.2.
Catalogue: qt-def-finite-semisimple-2-category. -/
class IsFiniteSemisimple : Prop extends IsSemisimple B, IsLocallyFiniteSemisimple B where
  /-- Finitely many equivalence classes of simple objects. -/
  finite_equivalenceClasses :
    Finite (Quot fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1))

variable {B}
/-- An object is a *finite direct sum of objects satisfying `P`*: a zero object (the empty sum),
an object satisfying `P`, or equivalent to a direct sum of two such finite direct sums.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.4.2.
Catalogue: qt-con-semisimple-completion-of-a-presemisimple-2-category. -/
inductive IsFiniteDirectSumOf (P : B → Prop) : B → Prop
  /-- A zero object is the empty direct sum. -/
  | zero {X : B} : IsZero (𝟙 X) → IsFiniteDirectSumOf P X
  /-- An object satisfying `P` is a direct sum of one such object. -/
  | of {X : B} : P X → IsFiniteDirectSumOf P X
  /-- An object equivalent to a direct sum of two finite direct sums of objects satisfying `P`. -/
  | directSum {X₁ X₂ X : B} (S : BinaryDirectSum X₁ X₂) : IsFiniteDirectSumOf P X₁ →
      IsFiniteDirectSumOf P X₂ → Nonempty (Bicategory.Equivalence S.pt X) → IsFiniteDirectSumOf P X

set_option linter.checkUnivs false in
variable (B) in
/-- The *semisimple completion* `(C^⊕)^O`: an additive completion `C^⊕` (an additive 2-category
with an inclusion of `C` that is an additive equivalence on hom categories, every object a finite
direct sum of objects of `C`) with an idempotent completion of it and the inclusion `C^⊕ → (C^⊕)^O`;
the bimodule categories of `(C^⊕)^O` are preadditive, bimodule maps added as 2-morphisms of `C^⊕`.
In §1.4.2 the given `C` is presemisimple, and Cons. 1.1.6, which is applied to it there,
takes as input a linear 2-category whose hom categories are all additive;
here `C` only has preadditive hom categories (a widening), and that `(C^⊕)^O`
is a semisimple 2-category is not claimed.
`k`-linearity is not recorded.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.4.2.
Catalogue: qt-con-semisimple-completion-of-a-presemisimple-2-category. -/
structure SemisimpleCompletion where
  /-- The additive completion `C^⊕`. -/
  Add : Type u'
  /-- The 2-category structure of `C^⊕`. -/
  [bicategory : Bicategory.{w', v'} Add]
  /-- The linear structure of the hom categories of `C^⊕`. -/
  [homPreadditive : ∀ a b : Add, Preadditive (a ⟶ b)]
  /-- `C^⊕` is additive: a zero object and direct sums of any two objects. -/
  [hasFiniteDirectSums : HasFiniteDirectSums Add]
  /-- The inclusion `C → C^⊕`. -/
  incl : Pseudofunctor B Add
  /-- The inclusion is an equivalence on every hom category. -/
  incl_isEquivalence (a b : B) : (incl.mapFunctor a b).IsEquivalence
  /-- The inclusion is additive on every hom category. -/
  incl_additive (a b : B) : (incl.mapFunctor a b).Additive
  /-- Every object of `C^⊕` is a finite direct sum of objects equivalent to images of `C`. -/
  isFiniteDirectSum (X : Add) :
    IsFiniteDirectSumOf (fun Y => ∃ c : B, Nonempty (Bicategory.Equivalence (incl.obj c) Y)) X
  /-- Idempotent 2-morphisms of `C^⊕` split, so that its idempotent completion
  `(C^⊕)^O` is defined, with the inclusion `SemisimpleCompletion.inclusion`. -/
  [idempotentComplete : ∀ a b : Add, CategoryTheory.IsIdempotentComplete (a ⟶ b)]
  /-- The linear structure of the bimodule categories of `(C^⊕)^O`. -/
  [completionPreadditive : ∀ P Q : SeparableMonad Add, Preadditive (P ⟶ Q)]
  /-- The sum of two bimodule maps is the sum of their underlying 2-morphisms of `C^⊕`. -/
  completion_add_hom {P Q : SeparableMonad Add} {M N : P ⟶ Q} (θ θ' : M ⟶ N) :
    (θ + θ').hom = θ.hom + θ'.hom

attribute [instance] SemisimpleCompletion.bicategory SemisimpleCompletion.homPreadditive
  SemisimpleCompletion.hasFiniteDirectSums SemisimpleCompletion.completionPreadditive

/-- Idempotent 2-morphisms of `C^⊕` split. -/
instance {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    (S : SemisimpleCompletion B) (a b : S.Add) :
    CategoryTheory.IsIdempotentComplete (a ⟶ b) :=
  S.idempotentComplete a b

/-- The inclusion `C^⊕ → (C^⊕)^O` of a semisimple completion, by identity monads. -/
noncomputable abbrev SemisimpleCompletion.inclusion {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] (S : SemisimpleCompletion B) :
    Pseudofunctor S.Add (SeparableMonad S.Add) :=
  IdempotentCompletion.inclusion S.Add

end CategoryTheory.Bicategory

namespace CategoryTheory

open MonoidalCategory.MonoidalRightAction Functor.LaxRightLinear

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

set_option linter.checkUnivs false in
/-- A *finite semisimple right `C`-module category*: an abelian `k`-linear category with
finite-dimensional Homs, finite semisimple, with a `k`-bilinear right `C`-action.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.3.4,
unnumbered, preceding Proposition 1.3.13.
Catalogue: qt-def-2-category-of-module-categories. -/
structure FinSemisimpleRightModCat.{w₀, v₀, u₀, v₂, u₂} (k : Type w₀) [Field k] (C : Type u₀)
    [Category.{v₀} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] where
  /-- The underlying category. -/
  carrier : Type u₂
  /-- The category structure of the carrier. -/
  [str : Category.{v₂} carrier]
  /-- The carrier is abelian. -/
  [abelian : Abelian carrier]
  /-- The carrier is `k`-linear. -/
  [linear : Linear k carrier]
  /-- The right action of `C`. -/
  [action : MonoidalCategory.MonoidalRightAction C carrier]
  /-- The action is `k`-bilinear. -/
  isLinearRightAction : IsLinearRightAction k C carrier
  /-- Hom spaces are finite-dimensional over `k`. -/
  finiteDimensional_hom (m n : carrier) : FiniteDimensional k (m ⟶ n)
  /-- The carrier is finite semisimple. -/
  isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory carrier k

attribute [instance] FinSemisimpleRightModCat.str FinSemisimpleRightModCat.abelian
  FinSemisimpleRightModCat.linear FinSemisimpleRightModCat.action

set_option hygiene false in
local notation "𝓜" => FinSemisimpleRightModCat.{w, v₁, u₁, v, u} k C

/-- `Mod(C)`, `C` multifusion: a linear 2-category structure on finite semisimple right module
categories, each hom category equivalent (`toFunctor`, `toNatTrans`) to `k`-linear module functors
and module transformations, sums of 2-morphisms those of natural transformations; composition
(a module isomorphism to the composite functor), identities (a module isomorphism to the identity
functor), whiskerings, associators and unitors are those of functors.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.3.4,
unnumbered, preceding Proposition 1.3.13.
Catalogue: qt-def-2-category-of-module-categories. -/
structure ModTwoCat [IsMultifusionCategory k C] [Bicategory.{max u v, max u v} 𝓜]
    [∀ M N : 𝓜, Preadditive (M ⟶ N)] where
  /-- The functor of a 1-morphism, with its `C`-module functor structure. -/
  toFunctor {M N : 𝓜} : (M ⟶ N) → M.carrier ⥤ N.carrier
  /-- The `C`-module functor structure of the functor of a 1-morphism. -/
  [rightLinear {M N : 𝓜} (f : M ⟶ N) : (toFunctor f).RightLinear C]
  /-- The functor of a 1-morphism is additive and `k`-linear. -/
  linear {M N : 𝓜} (f : M ⟶ N) : ∃ _ : (toFunctor f).Additive, (toFunctor f).Linear k
  /-- Every `k`-linear module functor is, up to a module isomorphism, a 1-morphism. -/
  exists_iso {M N : 𝓜} (F : M.carrier ⥤ N.carrier) [F.RightLinear C] [F.Additive] [F.Linear k] :
    ∃ (f : M ⟶ N) (e : toFunctor f ≅ F), ∀ (m : M.carrier) (c : C),
      e.hom.app m ⊵ᵣ c ≫ μᵣ F m c = μᵣ (toFunctor f) m c ≫ e.hom.app (m ⊙ᵣ c)
  /-- The natural transformation of a 2-morphism. -/
  toNatTrans {M N : 𝓜} {f g : M ⟶ N} : (f ⟶ g) → (toFunctor f ⟶ toFunctor g)
  /-- A 2-morphism is determined by its natural transformation. -/
  toNatTrans_injective {M N : 𝓜} {f g : M ⟶ N} : Function.Injective (toNatTrans (f := f) (g := g))
  /-- The natural transformations of 2-morphisms are exactly the module transformations. -/
  isRightLinear_iff {M N : 𝓜} {f g : M ⟶ N} (η : toFunctor f ⟶ toFunctor g) :
    (∀ (m : M.carrier) (c : C), η.app m ⊵ᵣ c ≫ μᵣ (toFunctor g) m c =
      μᵣ (toFunctor f) m c ≫ η.app (m ⊙ᵣ c)) ↔ ∃ θ : f ⟶ g, toNatTrans θ = η
  /-- Identity 2-morphisms are identity natural transformations. -/
  toNatTrans_id {M N : 𝓜} (f : M ⟶ N) : toNatTrans (𝟙 f) = 𝟙 _
  /-- Vertical composition is composition of natural transformations. -/
  toNatTrans_comp {M N : 𝓜} {f g h : M ⟶ N} (θ : f ⟶ g) (θ' : g ⟶ h) :
    toNatTrans (θ ≫ θ') = toNatTrans θ ≫ toNatTrans (f := g) (g := h) θ'
  /-- The sum of 2-morphisms is the sum of natural transformations. -/
  toNatTrans_add {M N : 𝓜} {f g : M ⟶ N} (θ θ' : f ⟶ g) :
    toNatTrans (θ + θ') = toNatTrans θ + toNatTrans θ'
  /-- The functor of a composite is isomorphic to the composite of the functors. -/
  compIso {M N P : 𝓜} (f : M ⟶ N) (g : N ⟶ P) : toFunctor (f ≫ g) ≅ toFunctor f ⋙ toFunctor g
  /-- `compIso` is a module isomorphism onto the composite functor with the composite lineator. -/
  isRightLinear_compIso {M N P : 𝓜} (f : M ⟶ N) (g : N ⟶ P) (m : M.carrier) (c : C) :
    (compIso f g).hom.app m ⊵ᵣ c ≫ μᵣ (toFunctor g) ((toFunctor f).obj m) c ≫
      (toFunctor g).map (μᵣ (toFunctor f) m c) =
        μᵣ (toFunctor (f ≫ g)) m c ≫ (compIso f g).hom.app (m ⊙ᵣ c)
  /-- The functor of an identity 1-morphism is isomorphic to the identity functor. -/
  idIso (M : 𝓜) : toFunctor (𝟙 M) ≅ 𝟭 _
  /-- `idIso` is a module isomorphism onto the identity functor with the identity lineator. -/
  isRightLinear_idIso (M : 𝓜) (m : M.carrier) (c : C) :
    μᵣ (toFunctor (𝟙 M)) m c ≫ (idIso M).hom.app (m ⊙ᵣ c) = (idIso M).hom.app m ⊵ᵣ c
  /-- Left whiskering is whiskering of natural transformations, through `compIso`. -/
  toNatTrans_whiskerLeft {M N P : 𝓜} (f : M ⟶ N) {g h : N ⟶ P} (θ : g ⟶ h) :
    toNatTrans (Bicategory.whiskerLeft f θ) =
      (compIso f g).hom ≫ Functor.whiskerLeft (toFunctor f) (toNatTrans θ) ≫ (compIso f h).inv
  /-- Right whiskering is whiskering of natural transformations, through `compIso`. -/
  toNatTrans_whiskerRight {M N P : 𝓜} {f g : M ⟶ N} (θ : f ⟶ g) (h : N ⟶ P) :
    toNatTrans (Bicategory.whiskerRight θ h) =
      (compIso f h).hom ≫ Functor.whiskerRight (toNatTrans θ) (toFunctor h) ≫ (compIso g h).inv
  /-- The associator is the associator of functors, through `compIso`. -/
  toNatTrans_associator {M N P Q : 𝓜} (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) :
    toNatTrans (Bicategory.associator f g h).hom = (compIso (f ≫ g) h).hom ≫
      Functor.whiskerRight (compIso f g).hom _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ (compIso g h).inv ≫ (compIso f (g ≫ h)).inv
  /-- The left unitor is the left unitor of functors, through `compIso` and `idIso`. -/
  toNatTrans_leftUnitor {M N : 𝓜} (f : M ⟶ N) : toNatTrans (Bicategory.leftUnitor f).hom =
    (compIso (𝟙 M) f).hom ≫ Functor.whiskerRight (idIso M).hom _ ≫ (Functor.leftUnitor _).hom
  /-- The right unitor is the right unitor of functors, through `compIso` and `idIso`. -/
  toNatTrans_rightUnitor {M N : 𝓜} (f : M ⟶ N) : toNatTrans (Bicategory.rightUnitor f).hom =
    (compIso f (𝟙 N)).hom ≫ Functor.whiskerLeft _ (idIso N).hom ≫ (Functor.rightUnitor _).hom

attribute [instance] ModTwoCat.rightLinear

end CategoryTheory
