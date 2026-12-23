import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.CategoryTheory.Monoidal.Center

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Center

section Linear

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The zero morphism of the Drinfeld centre: the zero morphism of `C`, which commutes with every
half-braiding.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : Zero (X ⟶ Y) :=
  ⟨⟨0, fun U => by simp only [MonoidalPreadditive.zero_whiskerRight,
    MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]⟩⟩

/-- The sum of morphisms of the Drinfeld centre, computed in `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.f + g.f, fun U => by
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, Hom.comm]⟩⟩

/-- The negative of a morphism of the Drinfeld centre, computed in `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.f, fun U => by
    have h₁ : (-f.f) ▷ U = -(f.f ▷ U) := (tensorRight U).map_neg
    have h₂ : U ◁ (-f.f) = -(U ◁ f.f) := (tensorLeft U).map_neg
    rw [h₁, h₂, Preadditive.neg_comp, Preadditive.comp_neg, Hom.comm]⟩⟩

/-- The difference of morphisms of the Drinfeld centre, computed in `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.f - g.f, fun U => by
    have h₁ : (f.f - g.f) ▷ U = f.f ▷ U - g.f ▷ U := (tensorRight U).map_sub
    have h₂ : U ◁ (f.f - g.f) = U ◁ f.f - U ◁ g.f := (tensorLeft U).map_sub
    rw [h₁, h₂, Preadditive.sub_comp, Preadditive.comp_sub, Hom.comm, Hom.comm]⟩⟩

/-- Natural-number multiples of morphisms of the Drinfeld centre, computed in `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.f, fun U => by
    have h₁ : (n • f.f) ▷ U = n • (f.f ▷ U) := (tensorRight U).map_nsmul
    have h₂ : U ◁ (n • f.f) = n • (U ◁ f.f) := (tensorLeft U).map_nsmul
    rw [h₁, h₂, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Hom.comm]⟩⟩

/-- Integer multiples of morphisms of the Drinfeld centre, computed in `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.f, fun U => by
    have h₁ : (n • f.f) ▷ U = n • (f.f ▷ U) := (tensorRight U).map_zsmul
    have h₂ : U ◁ (n • f.f) = n • (U ◁ f.f) := (tensorLeft U).map_zsmul
    rw [h₁, h₂, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Hom.comm]⟩⟩

/-- The Drinfeld centre of a preadditive monoidal category is preadditive: `Hom_{Z(C)}(X, Y)` is
the subgroup of `Hom_C(X.1, Y.1)` of morphisms commuting with the half-braidings.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance instPreadditive : Preadditive (Center C) where
  homGroup X Y := Function.Injective.addCommGroup Hom.f (fun f g h => Center.ext f g h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp X Y Z f f' g := by
    ext; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add X Y Z f g g' := by
    ext; exact Preadditive.comp_add _ _ _ _ _ _

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- Scalar multiples of morphisms of the Drinfeld centre of a `k`-linear monoidal category,
computed in `C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance (X Y : Center C) : SMul k (X ⟶ Y) :=
  ⟨fun c f => ⟨c • f.f, fun U => by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, Hom.comm]⟩⟩

/-- The Drinfeld centre of a `k`-linear monoidal category is `k`-linear: `Hom_{Z(C)}(X, Y)` is the
subspace of `Hom_C(X.1, Y.1)` of morphisms commuting with the half-braidings.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.2.1, unnumbered.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
instance instLinear : Linear k (Center C) where
  homModule X Y := Function.Injective.module k
    ⟨⟨Hom.f, rfl⟩, fun _ _ => rfl⟩ (fun f g h => Center.ext f g h) (fun _ _ => rfl)
  smul_comp X Y Z c f g := by ext; exact Linear.smul_comp _ _ _ _ _ _
  comp_smul X Y Z f c g := by ext; exact Linear.comp_smul _ _ _ _ _ _

end Linear

end Center

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (D : Type u₃) [Category.{v₃} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]

/-- A *left module category* over `C` in the sense of RW: a semisimple category `M`
(`IsSemisimpleCategory`) with a left action `C × M → M` satisfying the pentagon and unit axioms
(Mathlib's `MonoidalLeftAction`), `k`-bilinear (`IsLinearLeftAction`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-def-module-category-over-a-tensor-category. -/
class IsSemisimpleLeftModuleCategory [MonoidalLeftAction C M] : Prop
    extends IsSemisimpleCategory M, IsLinearLeftAction k C M

/-- A *right module category* over `C` in the sense of RW: a semisimple category with a
`k`-bilinear right action `M × C → M` (Mathlib's `MonoidalRightAction`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-def-module-category-over-a-tensor-category. -/
class IsSemisimpleRightModuleCategory [MonoidalRightAction C M] : Prop
    extends IsSemisimpleCategory M, IsLinearRightAction k C M

/-- A *`C`-`D`-bimodule category*: a semisimple left `C`-module and right `D`-module category whose
two actions are compatible through a bimodule action (`BimoduleAction`: middle associator
`(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` with its pentagons and triangles). RW's case is `D = C`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-def-bimodule-category-4. -/
class IsSemisimpleBimoduleCategory [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleAction C D M] : Prop where
  isSemisimpleLeftModuleCategory : IsSemisimpleLeftModuleCategory k C M
  isSemisimpleRightModuleCategory : IsSemisimpleRightModuleCategory k D M

attribute [instance] IsSemisimpleBimoduleCategory.isSemisimpleLeftModuleCategory
  IsSemisimpleBimoduleCategory.isSemisimpleRightModuleCategory

variable {k D M} (A : Type u₄) [Category.{v₄} A] [MonoidalCategory A]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  (P : Type u₆) [Category.{v₆} P] [Preadditive P] [Linear k P]
  [MonoidalRightAction D M] [MonoidalLeftAction D N] [MonoidalLeftAction C M]
  [MonoidalRightAction A N] [BimoduleAction C D M] [BimoduleAction D A N]
  [MonoidalLeftAction C P] [MonoidalRightAction A P] [BimoduleAction C A P]

/-- A `D`-balanced functor `ι : M × N → P` *exhibits `P` as `M ⊠_D N` as `C`-`A`-bimodule
categories*: `ι` is a left `C`-module functor in `m` and a right `A`-module functor in `n`
(lineators natural in the other variable, compatible with the balancing and with each other), and
it is universal: every `D`-balanced functor into an additive, idempotent-complete `k`-linear `E`
(`HasFiniteBiproducts E`, `IsIdempotentComplete E`) factors as `ι` followed by a `k`-linear
`F : P ⥤ E` (up to balanced isomorphism), and balanced transformations `ι ⋙ F ⟶ ι ⋙ F'` are
exactly the transformations `F ⟶ F'`. The targets `E` range over the universe of `P`. This is the
universal property of the relative Deligne product `M ⊠_D N` of semisimple categories, the
Cauchy completion of Tambara's `RelativeTensor`; over all `k`-linear targets it would be Tambara's
product itself, which forces `ι` to be essentially surjective and excludes invertible bimodules
such as `Vec` between `Vec_G` and `Rep G`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 4.1.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-def-invertible-bimodule-category. -/
structure BalancedFunctor.BimoduleRelativeTensor (ι : BalancedFunctor k D M N P) where
  /-- The left lineator `c ⊙ₗ ι(m, n) ≅ ι(c ⊙ₗ m, n)`, for each `n`. -/
  leftLinear (n : N) : (ι.functor.flip.obj n).LeftLinear C
  /-- The right lineator `ι(m, n) ⊙ᵣ a ≅ ι(m, n ⊙ᵣ a)`, for each `m`. -/
  rightLinear (m : M) : (ι.functor.obj m).RightLinear A
  leftLinear_naturality (c : C) (m : M) {n n' : N} (h : n ⟶ n') :
    letI := leftLinear n; letI := leftLinear n'
    c ⊴ₗ (ι.functor.obj m).map h ≫ μₗ (ι.functor.flip.obj n') c m =
      μₗ (ι.functor.flip.obj n) c m ≫ (ι.functor.obj (c ⊙ₗ m)).map h
  rightLinear_naturality (a : A) {m m' : M} (f : m ⟶ m') (n : N) :
    letI := rightLinear m; letI := rightLinear m'
    (ι.functor.map f).app n ⊵ᵣ a ≫ μᵣ (ι.functor.obj m') n a =
      μᵣ (ι.functor.obj m) n a ≫ (ι.functor.map f).app (n ⊙ᵣ a)
  leftLinear_balancing (c : C) (m : M) (d : D) (n : N) :
    letI := leftLinear n; letI := leftLinear (d ⊙ₗ n)
    c ⊴ₗ (ι.balancing m d n).hom ≫ μₗ (ι.functor.flip.obj (d ⊙ₗ n)) c m =
      μₗ (ι.functor.flip.obj n) c (m ⊙ᵣ d) ≫ (ι.functor.map (middleAssoc c m d).inv).app n ≫
        (ι.balancing (c ⊙ₗ m) d n).hom
  rightLinear_balancing (m : M) (d : D) (n : N) (a : A) :
    letI := rightLinear m; letI := rightLinear (m ⊙ᵣ d)
    (ι.balancing m d n).hom ⊵ᵣ a ≫ μᵣ (ι.functor.obj m) (d ⊙ₗ n) a ≫
        (ι.functor.obj m).map (middleAssoc d n a).hom =
      μᵣ (ι.functor.obj (m ⊙ᵣ d)) n a ≫ (ι.balancing m d (n ⊙ᵣ a)).hom
  middle (c : C) (m : M) (n : N) (a : A) :
    letI := leftLinear n; letI := leftLinear (n ⊙ᵣ a)
    letI := rightLinear m; letI := rightLinear (c ⊙ₗ m)
    μₗ (ι.functor.flip.obj n) c m ⊵ᵣ a ≫ μᵣ (ι.functor.obj (c ⊙ₗ m)) n a =
      (middleAssoc c ((ι.functor.obj m).obj n) a).hom ≫ c ⊴ₗ μᵣ (ι.functor.obj m) n a ≫
        μₗ (ι.functor.flip.obj (n ⊙ᵣ a)) c m
  exists_factor (E : Type u₆) [Category.{v₆} E] [Preadditive E] [Linear k E]
      [Limits.HasFiniteBiproducts E] [IsIdempotentComplete E] (G : BalancedFunctor k D M N E) :
    ∃ (F : P ⥤ E) (_ : F.Additive) (_ : F.Linear k)
      (e : ι.functor ⋙ (Functor.whiskeringRight N P E).obj F ≅ G.functor),
      ∀ m d n, F.map (ι.balancing m d n).hom ≫ (e.hom.app m).app (d ⊙ₗ n) =
        (e.hom.app (m ⊙ᵣ d)).app n ≫ (G.balancing m d n).hom
  existsUnique_hom (E : Type u₆) [Category.{v₆} E] [Preadditive E] [Linear k E]
      [Limits.HasFiniteBiproducts E] [IsIdempotentComplete E] (F F' : P ⥤ E) [F.Additive]
      [F.Linear k] [F'.Additive] [F'.Linear k]
      (η : ι.functor ⋙ (Functor.whiskeringRight N P E).obj F ⟶
        ι.functor ⋙ (Functor.whiskeringRight N P E).obj F')
      (_ : ∀ m d n, F.map (ι.balancing m d n).hom ≫ (η.app m).app (d ⊙ₗ n) =
        (η.app (m ⊙ᵣ d)).app n ≫ F'.map (ι.balancing m d n).hom) :
    ∃! θ : F ⟶ F', ∀ m n, θ.app ((ι.functor.obj m).obj n) = (η.app m).app n

variable (k D M)

/-- A `C`-`D`-bimodule category `M` is *invertible* if there is a semisimple `D`-`C`-bimodule
category `N` with `M ⊠_D N ≃ C` and `N ⊠_C M ≃ D` as bimodule categories (`C`, `D` the regular
bimodules), each equivalence given as a balanced functor exhibiting the target as the relative
tensor product (`BalancedFunctor.BimoduleRelativeTensor`), whose universal property is tested
against additive, idempotent-complete `k`-linear targets, so that `⊠` is the relative Deligne
product of semisimple categories. `N` lives in the universes of `M`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 4.1.
Catalogue: qt-def-invertible-bimodule-category. -/
def IsInvertibleBimodule : Prop :=
  ∃ (N : Type u₂) (_ : Category.{v₂} N) (_ : Preadditive N) (_ : Linear k N)
    (_ : MonoidalLeftAction D N) (_ : MonoidalRightAction C N) (_ : BimoduleAction D C N)
    (ι : BalancedFunctor k D M N C) (κ : BalancedFunctor k C N M D),
    IsSemisimpleBimoduleCategory k D C N ∧ Nonempty (ι.BimoduleRelativeTensor C C C) ∧
      Nonempty (κ.BimoduleRelativeTensor D D D)

/-- A bundled invertible semisimple `C`-`C`-bimodule category: the category, its two actions and
its bimodule action, semisimplicity and invertibility. These are the would-be objects of the Picard
categorical group `Pic(C)`, which is not constructed here: its tensor product `⊠_C` and its
morphisms (bimodule equivalences up to isomorphism) need a chosen relative tensor product of
semisimple bimodule categories with its induced bimodule structure.
See more: Rowell–Wang, Mathematics of topological quantum computing, §7.2.1, unnumbered, prose.
Catalogue: qt-def-invertible-bimodule-category. -/
structure PicardObj where
  /-- The underlying category. -/
  carrier : Type u₂
  [str : Category.{v₂} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [left : MonoidalLeftAction C carrier]
  [right : MonoidalRightAction C carrier]
  [bimodule : BimoduleAction C C carrier]
  [isSemisimpleBimoduleCategory : IsSemisimpleBimoduleCategory k C C carrier]
  isInvertibleBimodule : IsInvertibleBimodule k C C carrier

attribute [instance] PicardObj.str PicardObj.preadditive PicardObj.linear PicardObj.left
  PicardObj.right PicardObj.bimodule PicardObj.isSemisimpleBimoduleCategory

end CategoryTheory
