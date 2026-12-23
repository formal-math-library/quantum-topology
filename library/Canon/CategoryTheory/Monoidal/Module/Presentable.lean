import Canon.CategoryTheory.Linear.LocallyPresentable
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

universe w v u

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction MonoidalRightAction

/-- An *`A`-`B`-bimodule action* on a category `M`, for monoidal categories `A` and `B`, with no
linearity or presentability: a left `A`-action and a right `B`-action (Mathlib's
`MonoidalLeftAction`, `MonoidalRightAction`) with a middle associativity isomorphism
`(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`, natural in `a`, `m`, `b`, satisfying the two pentagons (against
`αₗ` and `αᵣ`) and the two triangles (against `λₗ` and `ρᵣ`).
Regime: `A`, `B`, `M` are any categories, each in its own pair of universes, `A` and `B`
monoidal. The class carries the data `middleAssoc`; it is not a `Prop`. EGNO 7.1.7 lists the two
pentagons only. The two triangles are the "two additional triangle axioms" of DSPS 2.2.6; they
follow from the pentagons and naturality by Kelly's argument for the unit, so the class has the
same structures as EGNO's definition.
Not claimed: linearity, cocontinuity or presentability of the actions (`Pr.BimoduleCategory`), or
the identification with left module categories over `A × Bᴹᵒᵖ`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 7.1.7.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.6.
Catalogue: qt-def-bimodule-category-2. -/
class BimoduleAction (A B M : Type*) [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M] where
  /-- The middle associativity isomorphism `(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`. -/
  middleAssoc (a : A) (m : M) (b : B) : (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)
  middleAssoc_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (middleAssoc a' m b).hom = (middleAssoc a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b)
  middleAssoc_naturality_mid (a : A) {m m' : M} (g : m ⟶ m') (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (middleAssoc a m' b).hom = (middleAssoc a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b)
  middleAssoc_naturality_right (a : A) (m : M) {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (middleAssoc a m b').hom = (middleAssoc a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h)
  pentagon_left (a a' : A) (m : M) (b : B) :
    (middleAssoc (a ⊗ a') m b).hom ≫ (αₗ a a' (m ⊙ᵣ b)).hom =
      (αₗ a a' m).hom ⊵ᵣ b ≫ (middleAssoc a (a' ⊙ₗ m) b).hom ≫ a ⊴ₗ (middleAssoc a' m b).hom
  pentagon_right (a : A) (m : M) (b b' : B) :
    (middleAssoc a m (b ⊗ b')).hom ≫ a ⊴ₗ (αᵣ m b b').hom =
      (αᵣ (a ⊙ₗ m) b b').hom ≫ (middleAssoc a m b).hom ⊵ᵣ b' ≫ (middleAssoc a (m ⊙ᵣ b) b').hom
  triangle_left (m : M) (b : B) :
    (middleAssoc (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b
  triangle_right (a : A) (m : M) :
    (middleAssoc a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom = (ρᵣ (a ⊙ₗ m)).hom

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

variable (k : Type w) [CommRing k]

/-- A *tensor category* (monoidal category in `Pr`): `A : Pr k` with a monoidal structure whose
tensor product `⊗ : A ⊠ A ⟶ A` is a 1-morphism of `Pr k`, i.e. `k`-linear and cocontinuous in
each variable. Unit, associator, unitors, pentagon and triangle are Mathlib's `MonoidalCategory A`.
Regime: `A : Pr.{w, v, u} k`, `k` any commutative ring (the source: a field of characteristic
zero). A `Prop`-valued mixin on a given `MonoidalCategory A`.
Not claimed: rigidity, an abelian structure, exactness of `⊗`, finiteness or a simple unit. This
is not the tensor category of Etingof–Gelaki–Nikshych–Ostrik, Definition 4.1.1 (the library's
`CategoryTheory.IsTensorCategory`).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.18.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.18.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
class IsTensorCategory (A : Pr.{w, v, u} k) [MonoidalCategory A] : Prop where
  isBilinearCocontinuous_tensor :
    IsBilinearCocontinuous k (C := A) (D := A) (E := A) (curriedTensor A)

/-- A *left module category* over a tensor category `A`: `M : Pr k` with a left action
`⊙ₗ : A ⊠ M ⟶ M` (Mathlib's `MonoidalLeftAction`: associativity and unit constraints, pentagon and
triangle) that is `k`-linear and cocontinuous in each variable.
Regime: `A` and `M` in the same `Pr.{w, v, u} k`, `k` any commutative ring. A `Prop`-valued mixin
on a given `MonoidalLeftAction A M`. `[IsTensorCategory k A]` records the source's hypothesis that
`A` is a tensor category; the field does not use it.
Not claimed: exactness of the action, a right adjoint of it, or any finiteness of `M`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
class IsLeftModuleCategory (A : Pr.{w, v, u} k) [MonoidalCategory A] [IsTensorCategory k A]
    (M : Pr.{w, v, u} k) [MonoidalLeftAction A M] : Prop where
  isBilinearCocontinuous_leftAction :
    IsBilinearCocontinuous k (C := A) (D := M) (E := M) (MonoidalLeftAction.curriedAction A M)

/-- A *right module category* over a tensor category `A`: `M : Pr k` with a right action
`⊙ᵣ : M ⊠ A ⟶ M` (Mathlib's `MonoidalRightAction`), `k`-linear and cocontinuous in each variable.
Regime: `A` and `M` in the same `Pr.{w, v, u} k`, `k` any commutative ring. A `Prop`-valued mixin
on a given `MonoidalRightAction A M`, whose associativity constraint is Mathlib's
`αᵣ m a b : m ⊙ᵣ (a ⊗ b) ≅ (m ⊙ᵣ a) ⊙ᵣ b`; the source does not fix its direction.
`[IsTensorCategory k A]` is a hypothesis taken from the source; the field does not use it.
The source's `⊗ : M ⊠ A → M` is rendered, by the universal property of `⊠`, as the functor
`(m, a) ↦ m ⊙ᵣ a`, `k`-linear and cocontinuous in each variable; no `⊠` is chosen.
The unit triangles of `MonoidalRightAction` (`actionHom_leftUnitor`, `actionHom_rightUnitor`) are
included, the convention of Etingof–Gelaki–Nikshych–Ostrik and Douglas–Schommer-Pries–Snyder; the
source prints the pentagon and the unit isomorphism `1 ⊗ m → m`; `m ⊗ 1 → m` is its right case.
Etingof–Gelaki–Nikshych–Ostrik, Definition 7.1.7, print the right constraint in the direction of
`αᵣ` itself.
In the direction of α in Definition 2.18, a natural family `(m ⊙ a) ⊙ b ≅ m ⊙ (a ⊗ b)` with
`m ⊙ 1 ≅ m`, the pentagon and the triangle (`Pr.RightModuleData`) is a `MonoidalRightAction`
with `αᵣ` its inverse, and conversely: `Pr.rightModuleData_equiv_monoidalRightAction`.
`BimoduleAction.pentagon_right` and `BalancedFunctor.balancing_assoc` are stated with Mathlib's
`αᵣ` and inherit its direction.
The inverse `(αᵣ m a b).inv : (m ⊙ᵣ a) ⊙ᵣ b ⟶ m ⊙ᵣ (a ⊗ b)` is the constraint in the
direction of α in Definition 2.18: the pentagon and the unit triangle in that direction
are `rightAction_printed_pentagon` and `rightAction_triangle_printed`, and under Mathlib's
`monoidalOppositeLeftAction` the left constraint `αₗ (mop b) (mop a) m` is `αᵣ m a b`
(`rightAction_monoidalOpposite_assoc`).
Not claimed: exactness of the action, or the identification of right `A`-modules with left
modules over the multiplication opposite of `A` (BJS Definition 2.21).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
class IsRightModuleCategory (A : Pr.{w, v, u} k) [MonoidalCategory A] [IsTensorCategory k A]
    (M : Pr.{w, v, u} k) [MonoidalRightAction A M] : Prop where
  isBilinearCocontinuous_rightAction :
    IsBilinearCocontinuous k (C := M) (D := A) (E := M) (MonoidalRightAction.curriedAction A M).flip

variable {k} (A B : Pr.{w, v, u} k) [MonoidalCategory A] [IsTensorCategory k A] [MonoidalCategory B]
  [IsTensorCategory k B]

/-- An *`A`-`B`-bimodule category*: a left `A`-module and right `B`-module `M` in `Pr k` with an
`A`-`B`-bimodule action (`MonoidalCategory.BimoduleAction`: middle associativity isomorphism
`(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)`, natural in `a`, `m`, `b`, the two pentagons against `αₗ` and `αᵣ`
and the two triangles against `λₗ` and `ρᵣ`).
Regime: `A`, `B` and `M` in the same `Pr.{w, v, u} k`. The class carries the data `middleAssoc`
and lies in `Type (max u v)`; it is not a `Prop`. BJS 2.23 says only ⸢the obvious diagram⸣; the
four axioms are those of DSPS 2.2.6.
Not claimed: the identification with left module categories over `A ⊠ Bᴹᵒᵖ`, or that every
object of `Pr k` is essentially uniquely a `Vect_k`-`Vect_k`-bimodule (DSPS Example 2.2.9).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.23.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.23.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.6.
Catalogue: qt-def-bimodule-category-over-two-tensor-categories. -/
class BimoduleCategory (M : Pr.{w, v, u} k) [MonoidalLeftAction A M] [MonoidalRightAction B M]
    extends IsLeftModuleCategory k A M, IsRightModuleCategory k B M,
      MonoidalCategory.BimoduleAction A B M

/-- A *left module functor* (`A`-linear functor) of left `A`-modules in `Pr k`: a 1-morphism of
`Pr k` with Mathlib's `Functor.LeftLinear`, a coherent natural isomorphism
`μₗ : a ⊙ₗ F m ≅ F (a ⊙ₗ m)`.  Its inverse `δₗ` is the isomorphism printed in the source.

See more: brochier-jordan-snyder-dualizability p.26; brochier-jordan-snyder-dualizability p.24; entries p.10040
Convention: the source always works in `Pr` (p. 24), so a functor between module categories is a morphism of `Pr`: `k`-linear and cocontinuous; the lineator goes from `a ⊙ F m` to `F (a ⊙ m)`, inverse to the printed `f`. -/
structure LeftModuleFunctor (M N : Pr.{w, v, u} k) [MonoidalLeftAction A M]
    [MonoidalLeftAction A N] [IsLeftModuleCategory k A M] [IsLeftModuleCategory k A N]
    extends Hom M N where
  [leftLinear : functor.LeftLinear A]

/-- A *right module functor* of right `B`-modules in `Pr k`: a 1-morphism of `Pr k` with Mathlib's
`Functor.RightLinear`, a coherent natural isomorphism `μᵣ : F m ⊙ᵣ b ≅ F (m ⊙ᵣ b)`.  Its inverse
`δᵣ` is the isomorphism `F (m ⊗ b) → F m ⊗ b` of the mirror-image definition.

See more: brochier-jordan-snyder-dualizability p.26; brochier-jordan-snyder-dualizability p.24; entries p.10040
Convention: the source always works in `Pr` (p. 24), so a functor between module categories is a morphism of `Pr`: `k`-linear and cocontinuous; the lineator goes from `F m ⊙ b` to `F (m ⊙ b)`, inverse to the one of the source. -/
structure RightModuleFunctor (M N : Pr.{w, v, u} k) [MonoidalRightAction B M]
    [MonoidalRightAction B N] [IsRightModuleCategory k B M] [IsRightModuleCategory k B N]
    extends Hom M N where
  [rightLinear : functor.RightLinear B]

/-- An *`A`-`B`-bimodule functor* of bimodule categories `M` and `N` in `Pr k`: a left `A`-module
functor which is also right `B`-linear, the two lineators being compatible with the middle
associativity isomorphisms of `M` and `N` (`μ_middleAssoc`).  The lineators are Mathlib's `μₗ` and
`μᵣ`, inverse to the isomorphisms `f` printed in the source.  `A`, `B`, `M` and `N` lie in one
`Pr.{w, v, u} k`.

See more: brochier-jordan-snyder-dualizability p.26; brochier-jordan-snyder-dualizability p.24; entries p.10040
Convention: the source always works in `Pr` (p. 24), so a functor between module categories is a morphism of `Pr`: `k`-linear and cocontinuous; the lineators go from `a ⊙ F m` to `F (a ⊙ m)`, inverse to the printed `f`. -/
structure BimoduleFunctor (M N : Pr.{w, v, u} k) [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [MonoidalLeftAction A N] [MonoidalRightAction B N]
    [BimoduleCategory A B M] [BimoduleCategory A B N] extends LeftModuleFunctor A M N where
  [rightLinear : functor.RightLinear B]
  μ_middleAssoc (a : A) (m : M) (b : B) :
    μₗ functor a m ⊵ᵣ b ≫ μᵣ functor (a ⊙ₗ m) b ≫
        functor.map (BimoduleAction.middleAssoc a m b).hom =
      (BimoduleAction.middleAssoc (B := B) a (functor.obj m) b).hom ≫ a ⊴ₗ μᵣ functor m b ≫
        μₗ functor a (m ⊙ᵣ b)

attribute [instance] LeftModuleFunctor.leftLinear RightModuleFunctor.rightLinear
  BimoduleFunctor.rightLinear

/-- An *`A`-balanced functor* `M ⊠ N ⟶ E`, for a right `A`-module `M` and a left `A`-module `N`:
a functor `M ⥤ N ⥤ E`, `k`-linear and cocontinuous in each variable, with a balancing isomorphism
`F (m ⊙ᵣ a) n ≅ F m (a ⊙ₗ n)` natural in `m`, `a`, `n` and compatible with the associativity and
unit constraints of the two actions.
Regime: `A`, `M`, `N`, `E` in the same `Pr.{w, v, u} k`; a structure in `Type (max u v)`. The
functor out of `M ⊠ N` is given in curried form, with no chosen `⊠`. The balancing has the
direction of the source; ⸢the obvious diagrams⸣ are taken to be `balancing_assoc` and
`balancing_unit`.
Not claimed: a category of balanced functors (`IsBalancedNatTrans` is the condition on its
morphisms only).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.25.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.25.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 26, prose.
Catalogue: qt-def-balanced-functor. -/
structure BalancedFunctor (M N E : Pr.{w, v, u} k) [MonoidalRightAction A M]
    [MonoidalLeftAction A N] [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N] where
  /-- The underlying functor `M ⥤ N ⥤ E`. -/
  functor : M ⥤ N ⥤ E
  isBilinearCocontinuous : IsBilinearCocontinuous k functor
  /-- The balancing `F (m ⊙ᵣ a) n ≅ F m (a ⊙ₗ n)`. -/
  balancing (m : M) (a : A) (n : N) :
    (functor.obj (m ⊙ᵣ a)).obj n ≅ (functor.obj m).obj (a ⊙ₗ n)
  naturality_left {m m' : M} (f : m ⟶ m') (a : A) (n : N) :
    (functor.map (f ⊵ᵣ a)).app n ≫ (balancing m' a n).hom =
      (balancing m a n).hom ≫ (functor.map f).app (a ⊙ₗ n)
  naturality_mid (m : M) {a a' : A} (g : a ⟶ a') (n : N) :
    (functor.map (m ⊴ᵣ g)).app n ≫ (balancing m a' n).hom =
      (balancing m a n).hom ≫ (functor.obj m).map (g ⊵ₗ n)
  naturality_right (m : M) (a : A) {n n' : N} (h : n ⟶ n') :
    (functor.obj (m ⊙ᵣ a)).map h ≫ (balancing m a n').hom =
      (balancing m a n).hom ≫ (functor.obj m).map (a ⊴ₗ h)
  balancing_assoc (m : M) (a a' : A) (n : N) :
    (balancing m (a ⊗ a') n).hom ≫ (functor.obj m).map (αₗ a a' n).hom =
      (functor.map (αᵣ m a a').hom).app n ≫ (balancing (m ⊙ᵣ a) a' n).hom ≫
        (balancing m a (a' ⊙ₗ n)).hom
  balancing_unit (m : M) (n : N) :
    (balancing m (𝟙_ A) n).hom ≫ (functor.obj m).map (λₗ n).hom = (functor.map (ρᵣ m).hom).app n

/-- `η : P ⟶ Q` intertwines the balancings `β`, `β'` (a morphism of `A`-balanced functors).
Regime: `P`, `Q` are any functors `M ⥤ N ⥤ E` and `β`, `β'` any families of isomorphisms, for
`M`, `N`, `E` in the same `Pr.{w, v, u} k` and any monoidal structure on `A`; a `Prop`. No
naturality or coherence of `β`, `β'`, no bilinearity of `P`, `Q` and no `IsTensorCategory k A`
is assumed.
Not claimed: that `η` is invertible. The source speaks of a category of balanced functors and
does not spell out its morphisms; this is the evident condition.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26.
Catalogue: qt-def-relative-tensor-product-of-module-categories. -/
def IsBalancedNatTrans {M N E : Pr.{w, v, u} k} [MonoidalRightAction A M]
    [MonoidalLeftAction A N] {P Q : M ⥤ N ⥤ E} (η : P ⟶ Q)
    (β : ∀ (m : M) (a : A) (n : N), (P.obj (m ⊙ᵣ a)).obj n ≅ (P.obj m).obj (a ⊙ₗ n))
    (β' : ∀ (m : M) (a : A) (n : N), (Q.obj (m ⊙ᵣ a)).obj n ≅ (Q.obj m).obj (a ⊙ₗ n)) : Prop :=
  ∀ (m : M) (a : A) (n : N),
    (β m a n).hom ≫ (η.app m).app (a ⊙ₗ n) = (η.app (m ⊙ᵣ a)).app n ≫ (β' m a n).hom

/-- The *balanced (relative) Deligne–Kelly tensor product* `M ⊠_A N`: `pt : Pr k` with an
`A`-balanced `ι : M ⊠ N ⟶ pt` such that for every `E`, precomposition with `ι` is an equivalence
from the category `pt ⟶ E` of `Pr k` onto `A`-balanced functors `M ⊠ N ⟶ E` and balanced natural
transformations: full and faithful, and every balanced functor is balanced-isomorphic to some
`ι ⋙ F`.
Regime: `A`, `M`, `N`, `pt` and the test objects `E` in the same `Pr.{w, v, u} k`; a structure of
data in `Type (max w (u + 1) (v + 1))`, each term being one such product. The universal property
is for all balanced natural transformations, where `Pr.DeligneKellyTensor` has the invertible
ones only.
Not claimed: existence (the source refers to [BZBJ15, Def. 3.13, Rem. 3.14]) or uniqueness up to
equivalence of `pt`; neither is stated in this module.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26.
Catalogue: qt-def-relative-tensor-product-of-module-categories. -/
structure RelativeDeligneKellyTensor (M N : Pr.{w, v, u} k) [MonoidalRightAction A M]
    [MonoidalLeftAction A N] [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N] where
  /-- The relative tensor product `M ⊠_A N`. -/
  pt : Pr.{w, v, u} k
  /-- The universal `A`-balanced functor `M ⊠ N ⟶ M ⊠_A N`. -/
  ι : BalancedFunctor A M N pt
  existsUnique_hom (E : Pr.{w, v, u} k) (F F' : pt ⟶ E)
      (η : (precomp ι.functor E).obj F ⟶ (precomp ι.functor E).obj F')
      (_ : IsBalancedNatTrans A η (fun m a n => F.functor.mapIso (ι.balancing m a n))
        (fun m a n => F'.functor.mapIso (ι.balancing m a n))) :
    ∃! θ : F ⟶ F', (precomp ι.functor E).map θ = η
  exists_iso (E : Pr.{w, v, u} k) (G : BalancedFunctor A M N E) :
    ∃ (F : pt ⟶ E) (e : (precomp ι.functor E).obj F ≅ G.functor),
      IsBalancedNatTrans A e.hom (fun m a n => F.functor.mapIso (ι.balancing m a n)) G.balancing

end CategoryTheory.Pr
