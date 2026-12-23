import Canon.AlgebraicGeometry.Variety.Smooth
import Canon.Algebra.Homology.DerivedCategory.Basic
import Canon.Topology.Sheaves.ProperPushforward
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Limits TopologicalSpace Opposite Simplicial

/-- The category `(Δ)` of BBD §3.2.6: the finite ordinals `Δ_n = [0, n]` for `n ≥ -1` with the
increasing injections. It is Mathlib's `SemiSimplexCategory` (the `Δ_n`, `n ≥ 0`, with order
embeddings: the source's `(Δ)_+`) with the empty ordinal `Δ_{-1}` adjoined as an initial object.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
abbrev AugmentedSemiSimplexCategory : Type :=
  WithInitial SemiSimplexCategory

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- A functor `p : 𝒳 ⥤ 𝒮` is precofibred if every `f : p(a) ⟶ S` has a cocartesian lift `a ⟶ b`
(Mathlib's `IsCocartesian`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6 (SGA 1 VI.10).
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
class IsPreCofibered (p : 𝒳 ⥤ 𝒮) : Prop where
  /-- Every arrow out of `p(a)` has a cocartesian lift starting at `a`. -/
  exists_isCocartesian' {a : 𝒳} {S : 𝒮} (f : p.obj a ⟶ S) :
    ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ

/-- A functor `p : 𝒳 ⥤ 𝒮` is cofibred (`𝒳` is a category cofibred over `𝒮`) if every
`f : p(a) ⟶ S` has a cocartesian lift `a ⟶ b` and cocartesian arrows compose: Mathlib's
`IsFibered` with cocartesian for cartesian arrows.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6 (SGA 1 VI.10).
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
class IsCofibered (p : 𝒳 ⥤ 𝒮) : Prop extends p.IsPreCofibered where
  /-- A composite of cocartesian arrows is cocartesian. -/
  comp {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T) {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c)
    [p.IsCocartesian f φ] [p.IsCocartesian g ψ] : p.IsCocartesian (f ≫ g) (φ ≫ ψ)

namespace IsPreCofibered

variable {p : 𝒳 ⥤ 𝒮} [p.IsPreCofibered] {R S : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S)

/-- For `p` precofibred, `a` over `R` and `f : R ⟶ S`, the codomain of a chosen cocartesian lift
of `f` starting at `a`: the object `p(f)^* a` of the fibre over `S`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
noncomputable def pushforwardObj : 𝒳 :=
  Classical.choose (show ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ by
    subst ha; exact exists_isCocartesian' f)

/-- For `p` precofibred, `a` over `R` and `f : R ⟶ S`, a chosen cocartesian lift
`a ⟶ p(f)^* a` of `f`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
noncomputable def pushforwardMap : a ⟶ pushforwardObj ha f :=
  Classical.choose (Classical.choose_spec (show ∃ (b : 𝒳) (φ : a ⟶ b), p.IsCocartesian f φ by
    subst ha; exact exists_isCocartesian' f))

/-- The chosen lift `pushforwardMap ha f` is cocartesian over `f`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
instance pushforwardMap.isCocartesian : p.IsCocartesian f (pushforwardMap ha f) :=
  Classical.choose_spec (Classical.choose_spec (show ∃ (b : 𝒳) (φ : a ⟶ b),
    p.IsCocartesian f φ by subst ha; exact exists_isCocartesian' f))

end IsPreCofibered

open Fiber

/-- The transition functor `p(f)^* : A(R) ⥤ A(S)` of a precofibred `p` along `f : R ⟶ S`, on
Mathlib's fibres: cocartesian push along chosen lifts, with `p(f)^*(φ)` given by the universal
property of the cocartesian lift.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
@[reducible] noncomputable def IsPreCofibered.pushforwardFunctor (p : 𝒳 ⥤ 𝒮) [p.IsPreCofibered]
    {R S : 𝒮} (f : R ⟶ S) : Fiber p R ⥤ Fiber p S where
  obj a := ⟨pushforwardObj a.2 f, IsHomLift.codomain_eq p f (pushforwardMap a.2 f)⟩
  map {a b} φ := have := φ.2
    homMk p S (IsCocartesian.map p f (pushforwardMap a.2 f) (φ.1 ≫ pushforwardMap b.2 f))
  map_id a := by
    have := IsHomLift.id (IsHomLift.codomain_eq p f (pushforwardMap a.2 f))
    exact Subtype.ext (IsCocartesian.map_uniq p f (pushforwardMap a.2 f)
      (𝟙 a.1 ≫ pushforwardMap a.2 f) (𝟙 _)
      (by simp only [Category.comp_id, Category.id_comp])).symm
  map_comp {a b c} φ ψ := by
    have := φ.2; have := ψ.2
    exact Subtype.ext (IsCocartesian.map_uniq p f (pushforwardMap a.2 f)
      ((φ.1 ≫ ψ.1) ≫ pushforwardMap c.2 f)
      (IsCocartesian.map p f (pushforwardMap a.2 f) (φ.1 ≫ pushforwardMap b.2 f) ≫
        IsCocartesian.map p f (pushforwardMap b.2 f) (ψ.1 ≫ pushforwardMap c.2 f))
      (by simp only [IsCocartesian.fac_assoc, Category.assoc, IsCocartesian.fac])).symm

open IsPreFibered in
/-- The transition functor `p(f)_* : A(S) ⥤ A(R)` of a prefibred `p` along `f : R ⟶ S`, on
Mathlib's fibres: cartesian pull along Mathlib's chosen lifts `IsPreFibered.pullbackMap`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.6.
Catalogue: rt-con-fibered-cofibered-category-adjoint-transition-functors. -/
@[reducible] noncomputable def IsPreFibered.pullbackFunctor (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered]
    {R S : 𝒮} (f : R ⟶ S) : Fiber p S ⥤ Fiber p R where
  obj b := ⟨pullbackObj b.2 f, pullbackObj_proj b.2 f⟩
  map {b c} ψ := have := ψ.2
    homMk p R (IsCartesian.map p f (pullbackMap c.2 f) (pullbackMap b.2 f ≫ ψ.1))
  map_id b := by
    have := IsHomLift.id (pullbackObj_proj b.2 f)
    exact Subtype.ext (IsCartesian.map_uniq p f (pullbackMap b.2 f)
      (pullbackMap b.2 f ≫ 𝟙 b.1) (𝟙 _)
      (by simp only [Category.id_comp, Category.comp_id])).symm
  map_comp {a b c} φ ψ := by
    have := φ.2; have := ψ.2
    exact Subtype.ext (IsCartesian.map_uniq p f (pullbackMap c.2 f)
      (pullbackMap a.2 f ≫ φ.1 ≫ ψ.1)
      (IsCartesian.map p f (pullbackMap b.2 f) (pullbackMap a.2 f ≫ φ.1) ≫
        IsCartesian.map p f (pullbackMap c.2 f) (pullbackMap b.2 f ≫ ψ.1))
      (by simp only [Category.assoc, IsCartesian.fac, IsCartesian.fac_assoc])).symm

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The category `M_qc(𝒪_X)` of quasicoherent `𝒪_X`-modules: the full subcategory of
`M(𝒪_X) = X.Modules` on the sheaves of modules that are locally cokernels of maps of free modules.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §4, unnumbered, p. 86.
Catalogue: rt-not-category-o-x-modules-quasicoherent-subcategory. -/
abbrev QCoh : Type _ :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

/-- The coherentor `Q_X : M(𝒪_X) ⥤ M_qc(𝒪_X)`: the right adjoint of the inclusion
`For : M_qc(𝒪_X) ⥤ M(𝒪_X)`, whose existence (Lemma 4.1 of the source) is assumed.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §4, unnumbered, p. 87 (after
Lemma 4.1).
Catalogue: rt-def-coherentor. -/
noncomputable def coherentor [(ObjectProperty.ι _ : X.QCoh ⥤ X.Modules).IsLeftAdjoint] :
    X.Modules ⥤ X.QCoh :=
  (ObjectProperty.ι _ : X.QCoh ⥤ X.Modules).rightAdjoint

section ReducedPullback

variable {X Y S : Scheme.{u}} (φ : X ⟶ S) (ψ : Y ⟶ S)

/-- The fibre product `X ×_S Y` of Miličić: the reduced closed subscheme on the points
`{(x, y) | φ(x) = ψ(y)}` of `X × Y`, i.e. the reduction `(pullback φ ψ)_red` of the scheme fibre
product (the closed subscheme cut out by its nilradical). Defined for any schemes.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 128.
Catalogue: rt-con-fiber-product. -/
noncomputable def reducedPullback : Scheme.{u} :=
  (pullback φ ψ).nilradical.subscheme

/-- The closed immersion `(X ×_S Y)_red ⟶ X ×_S Y` of the reduced fibre product into the scheme
fibre product.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 128.
Catalogue: rt-con-fiber-product. -/
noncomputable def reducedPullback.ι : reducedPullback φ ψ ⟶ pullback φ ψ :=
  (pullback φ ψ).nilradical.subschemeι

/-- The first projection `ψ' : X ×_S Y ⟶ X` of the reduced fibre product.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 128.
Catalogue: rt-con-fiber-product. -/
noncomputable def reducedPullback.fst : reducedPullback φ ψ ⟶ X :=
  reducedPullback.ι φ ψ ≫ pullback.fst φ ψ

/-- The second projection `φ' : X ×_S Y ⟶ Y` of the reduced fibre product.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 128.
Catalogue: rt-con-fiber-product. -/
noncomputable def reducedPullback.snd : reducedPullback φ ψ ⟶ Y :=
  reducedPullback.ι φ ψ ≫ pullback.snd φ ψ

end ReducedPullback

end AlgebraicGeometry.Scheme

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  [HasPullbacks C]

/-- For `f : V ⟶ U` in a site with a sheaf of rings `𝒪`, `K ∈ D(U)` and `L ∈ D(V)` (derived
categories of `𝒪`-modules on the induced sites `S|U`, `S|V`), an `f`-morphism from `K` to `L` is a
morphism `f^* K ⟶ L` in `D(V)`, where `f^*` is the (exact) restriction along `f`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.2.1.
Catalogue: rt-def-f-morphism-between-objects-different-objects-site. -/
def FMorphism {U V : C} (f : V ⟶ U) [(overMap.{u} R f).Additive]
    [PreservesFiniteLimits (overMap.{u} R f)]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (R.over U))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (R.over V))]
    (K : DerivedCategory (SheafOfModules.{u} (R.over U)))
    (L : DerivedCategory (SheafOfModules.{u} (R.over V))) : Type w :=
  (overMap.{u} R f).mapDerivedCategory.obj K ⟶ L

end SheafOfModules

namespace TopCat.Sheaf

variable {R : Type u} [Ring R]

/-- The direct image `f_*` of sheaves of `R`-modules is additive.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 86.
Catalogue: rt-con-higher-direct-image-sheaves. -/
instance additive_pushforward_moduleCat {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (pushforward (ModuleCat.{u} R) f).Additive where
  map_add {F G φ ψ} := (sheafToPresheaf _ _).map_injective (by ext; rfl)

/-- The right adjoint `i^!` of a direct image `i_*` of sheaves of `R`-modules is additive.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.12, unnumbered.
Catalogue: rt-def-costalk. -/
instance additive_rightAdjoint_pushforward {Z X : TopCat.{u}} (i : Z ⟶ X)
    [(pushforward (ModuleCat.{u} R) i).IsLeftAdjoint] :
    (pushforward (ModuleCat.{u} R) i).rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint _).right_adjoint_additive

variable {X : TopCat.{u}} (x : X)

/-- The costalk `i_x^! : D⁺(X) ⥤ D⁺(pt) = D⁺(R)` at a point `x`, closed or not: with
`x --j--> Z = closure {x} --i--> X`, `i_x^! = j^* i^!`, where `i^!` is the right adjoint of `i_*`
(sections supported in `Z`) and `j^*` the stalk at `x`; the right derived functor of `j^* i^!`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §2.2.12, unnumbered.
Catalogue: rt-def-costalk. -/
noncomputable def costalk
    [(pushforward (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (closure ({x} : Set X)) ⟶ X)).IsLeftAdjoint]
    [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCategory.Plus (X.Sheaf (ModuleCat.{u} R)) ⥤ DerivedCategory.Plus (ModuleCat.{u} R) :=
  ((pushforward (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (closure ({x} : Set X)) ⟶ X)).rightAdjoint ⋙ forget _ _ ⋙
    Presheaf.stalkFunctor _ (⟨x, subset_closure (Set.mem_singleton x)⟩ :
      TopCat.of (closure ({x} : Set X)))).rightDerivedFunctorPlus

/-- The higher direct image `R^i f_* : Sh(X) ⥤ Sh(Y)` along a continuous map `f`: the `i`-th right
derived functor of `f_*`, computed by injective resolutions; `R^0 f_* = f_*`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 86.
Catalogue: rt-con-higher-direct-image-sheaves. -/
noncomputable def higherDirectImage {Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ) :
    X.Sheaf (ModuleCat.{u} R) ⥤ Y.Sheaf (ModuleCat.{u} R) :=
  (pushforward (ModuleCat.{u} R) f).rightDerived i

/-- The higher direct image with proper supports `R^i f_! : Sh(X) ⥤ Sh(Y)` along a continuous map
`f`, on sheaves of abelian groups: the `i`-th right derived functor of the direct image with proper
supports `f_!` (`TopCat.Sheaf.properPushforward`), computed by injective resolutions;
`R^0 f_! = f_!`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 86.
Catalogue: rt-con-higher-direct-image-sheaves. -/
noncomputable def higherProperDirectImage {Y : TopCat.{u}} (f : X ⟶ Y) (i : ℕ) :
    X.Sheaf AddCommGrpCat.{u} ⥤ Y.Sheaf AddCommGrpCat.{u} :=
  (properPushforward f).rightDerived i

end TopCat.Sheaf
