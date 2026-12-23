import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Base change of module categories

Crystals of categories attach to every test scheme `S` a category on which the monoidal category
`D-mod(S)` acts, and for `S' → S` the category over `S'` is the tensor product of `D-mod(S')` with
the category over `S`. This file says what that means for a monoidal functor `G : 𝒞 ⥤ 𝒞'` and
categories `ℳ` and `ℳ'` on which `𝒞` and `𝒞'` act. All module categories are cocomplete, and linear
functors preserve colimits.

## Main definitions

* `ComplementaryLemmas.ModuleAction.IsLinear`: functors `ℳ ⥤ ℳ'` that are linear along `G`.
* `ComplementaryLemmas.ModuleAction.IsBaseChange`: such a functor makes `ℳ'` the tensor product of `𝒞'`
  and `ℳ` over `𝒞`.
* `ComplementaryLemmas.ModuleAction.isBaseChange_unitLineator`: the tensor product of `𝒞'` and `𝒞` over
  `𝒞` is `𝒞'`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

/-- The action bifunctor `(M, c) ↦ M ⊙ₗ c` of a monoidal left action `A` of `𝒞` on `ℳ`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
def leftActionFunctor {𝒞 ℳ : Type*} [Category 𝒞] [Category ℳ] [MonoidalCategory 𝒞]
    (A : MonoidalLeftAction 𝒞 ℳ) : 𝒞 × ℳ ⥤ ℳ :=
  letI := A
  Functor.uncurry.obj (MonoidalLeftAction.curriedAction 𝒞 ℳ)

/-- The tensorator `G(M) ⊗ G(c) ≅ G(M ⊗ c)` of a monoidal functor is natural in `(M, c)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem μIso_naturality {𝒞 𝒞' : Type*} [Category 𝒞] [Category 𝒞'] [MonoidalCategory 𝒞]
    [MonoidalCategory 𝒞'] (G : 𝒞 ⥤ 𝒞') [G.Monoidal] {X X' : 𝒞 × 𝒞} (f : X ⟶ X') :
    (G.map f.1 ▷ G.obj X.2 ≫ G.obj X'.1 ◁ G.map f.2) ≫ (Functor.Monoidal.μIso G X'.1 X'.2).hom =
      (Functor.Monoidal.μIso G X.1 X.2).hom ≫ G.map (f.1 ▷ X.2 ≫ X'.1 ◁ f.2) := by
  simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.μIso_hom,
    Functor.LaxMonoidal.μ_natural_right, Functor.LaxMonoidal.μ_natural_left_assoc]

end AlgebraicGeometry

namespace ComplementaryLemmas.ModuleAction

open AlgebraicGeometry MonoidalLeftAction Functor.LaxMonoidal
open Functor.OplaxMonoidal (η)

section Defs

variable {𝒞 : Type u₁} {𝒞' : Type u₂} {𝒞'' : Type u₃} [Category.{v₁} 𝒞] [Category.{v₂} 𝒞']
  [Category.{v₃} 𝒞''] [MonoidalCategory 𝒞] [MonoidalCategory 𝒞'] [MonoidalCategory 𝒞'']
  {ℳ ℳ' ℳ'' : Type u} [Category.{v} ℳ] [Category.{v} ℳ'] [Category.{v} ℳ'']

/-- The component `G(M) ⊙ F(c) ≅ F(M ⊙ c)` at `(M, c)` of an isomorphism `e` by which a
functor `F` commutes with the actions. -/
def lineator {G : 𝒞 ⥤ 𝒞'} {A : MonoidalLeftAction 𝒞 ℳ} {A' : MonoidalLeftAction 𝒞' ℳ'}
    {F : ℳ ⥤ ℳ'} (e : G.prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F) (M : 𝒞) (c : ℳ) :
    G.obj M ⊙ₗ F.obj c ≅ F.obj (M ⊙ₗ c) :=
  e.app (M, c)

/-- A category `ℳ` with an action of `𝒞` is a *cocomplete module category*: it has all
colimits, and `M ⊙ c` preserves colimits in `M` and in `c`. -/
structure IsCocomplete (A : MonoidalLeftAction 𝒞 ℳ) : Prop where
  hasColimits : HasColimits ℳ
  preservesColimits_actionLeft (M : 𝒞) : PreservesColimits (actionLeft ℳ M)
  preservesColimits_actionRight (c : ℳ) : PreservesColimitsOfSize.{v, v} (actionRight (C := 𝒞) c)

/-- The isomorphisms `e : G(M) ⊙ F(c) ≅ F(M ⊙ c)` make `F : ℳ ⥤ ℳ'` *linear* along the
monoidal functor `G : 𝒞 ⥤ 𝒞'`: `F` preserves colimits, and `e` is compatible with the unit and with
the tensor product of `𝒞`. -/
structure IsLinear (G : 𝒞 ⥤ 𝒞') [G.Monoidal] (A : MonoidalLeftAction 𝒞 ℳ)
    (A' : MonoidalLeftAction 𝒞' ℳ') (F : ℳ ⥤ ℳ')
    (e : G.prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F) : Prop where
  preservesColimits : PreservesColimits F
  unit (c : ℳ) :
    ε G ⊵ₗ F.obj c ≫ (lineator e (𝟙_ 𝒞) c).hom ≫ F.map (λₗ c).hom = (λₗ (F.obj c)).hom
  assoc (M N : 𝒞) (c : ℳ) :
    μ G M N ⊵ₗ F.obj c ≫ (lineator e (M ⊗ N) c).hom ≫ F.map (αₗ M N c).hom =
      (αₗ (G.obj M) (G.obj N) (F.obj c)).hom ≫ G.obj M ⊴ₗ (lineator e N c).hom ≫
        (lineator e M (N ⊙ₗ c)).hom

/-- A natural transformation `τ : H ⟶ K` between functors that commute with the actions by
`h` and `k` is *linear*: it commutes with `h` and `k`. -/
def IsLinearMap {G : 𝒞 ⥤ 𝒞'} {A : MonoidalLeftAction 𝒞 ℳ} {A' : MonoidalLeftAction 𝒞' ℳ'}
    {H K : ℳ ⥤ ℳ'} (h : G.prod H ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ H)
    (k : G.prod K ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ K) (τ : H ⟶ K) : Prop :=
  ∀ (M : 𝒞) (c : ℳ),
    G.obj M ⊴ₗ τ.app c ≫ (lineator k M c).hom = (lineator h M c).hom ≫ τ.app (M ⊙ₗ c)

/-- The composite of two functors that commute with the actions commutes with the actions,
by `G'(G(M)) ⊙ H(F(c)) ≅ H(G(M) ⊙ F(c)) ≅ H(F(M ⊙ c))`. -/
def compLineator {G : 𝒞 ⥤ 𝒞'} {G' : 𝒞' ⥤ 𝒞''} {A : MonoidalLeftAction 𝒞 ℳ}
    {A' : MonoidalLeftAction 𝒞' ℳ'} {A'' : MonoidalLeftAction 𝒞'' ℳ''} {F : ℳ ⥤ ℳ'} {H : ℳ' ⥤ ℳ''}
    (e : G.prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F)
    (h : G'.prod H ⋙ leftActionFunctor A'' ≅ leftActionFunctor A' ⋙ H) :
    (G ⋙ G').prod (F ⋙ H) ⋙ leftActionFunctor A'' ≅ leftActionFunctor A ⋙ F ⋙ H :=
  Functor.isoWhiskerLeft (G.prod F) h ≪≫ Functor.isoWhiskerRight e H

/-- A functor `F : ℳ ⥤ ℳ'`, linear along `G : 𝒞 ⥤ 𝒞'` by `e`, exhibits the cocomplete
module category `ℳ'` as the *base change* `𝒞' ⊗_𝒞 ℳ`: for every cocomplete `𝒞'`-module category `𝒩`,
composition with `F` is an equivalence from the `𝒞'`-linear functors `ℳ' ⥤ 𝒩` to the functors
`ℳ ⥤ 𝒩` that are linear along `G` (essentially surjective, and bijective on linear
transformations). -/
structure IsBaseChange (G : 𝒞 ⥤ 𝒞') [G.Monoidal] (A : MonoidalLeftAction 𝒞 ℳ)
    (A' : MonoidalLeftAction 𝒞' ℳ') (F : ℳ ⥤ ℳ')
    (e : G.prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F) : Prop
    extends IsLinear G A A' F e where
  isCocomplete : IsCocomplete A'
  exists_extension {𝒩 : Type u} [Category.{v} 𝒩] (B : MonoidalLeftAction 𝒞' 𝒩)
    (hB : IsCocomplete B) (H : ℳ ⥤ 𝒩)
    (h : G.prod H ⋙ leftActionFunctor B ≅ leftActionFunctor A ⋙ H) (hH : IsLinear G A B H h) :
    ∃ (H' : ℳ' ⥤ 𝒩) (h' : (𝟭 𝒞').prod H' ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ H')
      (t : F ⋙ H' ≅ H),
      IsLinear (𝟭 𝒞') A' B H' h' ∧ IsLinearMap (G := G) (compLineator e h') h t.hom
  existsUnique_map {𝒩 : Type u} [Category.{v} 𝒩] (B : MonoidalLeftAction 𝒞' 𝒩)
    (hB : IsCocomplete B) {H K : ℳ' ⥤ 𝒩}
    (h : (𝟭 𝒞').prod H ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ H)
    (k : (𝟭 𝒞').prod K ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ K)
    (hH : IsLinear (𝟭 𝒞') A' B H h) (hK : IsLinear (𝟭 𝒞') A' B K k) (σ : F ⋙ H ⟶ F ⋙ K)
    (hσ : IsLinearMap (G := G) (compLineator e h) (compLineator e k) σ) :
    ∃! τ : H ⟶ K, IsLinearMap h k τ ∧ Functor.whiskerLeft F τ = σ

end Defs

section Naturality

variable {𝒞 : Type u₁} {𝒞' : Type u₂} [Category.{v₁} 𝒞] [Category.{v₂} 𝒞'] [MonoidalCategory 𝒞]
  [MonoidalCategory 𝒞'] {ℳ ℳ' : Type u} [Category.{v} ℳ] [Category.{v} ℳ'] {G : 𝒞 ⥤ 𝒞'}
  {A : MonoidalLeftAction 𝒞 ℳ} {A' : MonoidalLeftAction 𝒞' ℳ'} {F : ℳ ⥤ ℳ'}
  (e : G.prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F)

@[reassoc]
theorem lineator_naturality_left {M M' : 𝒞} (f : M ⟶ M') (c : ℳ) :
    G.map f ⊵ₗ F.obj c ≫ (lineator e M' c).hom = (lineator e M c).hom ≫ F.map (f ⊵ₗ c) := by
  have h : (G.map f ⊵ₗ F.obj c ≫ G.obj M' ⊴ₗ F.map (𝟙 c)) ≫ (lineator e M' c).hom =
      (lineator e M c).hom ≫ F.map (f ⊵ₗ c ≫ M' ⊴ₗ 𝟙 c) :=
    e.hom.naturality ((f, 𝟙 c) : (M, c) ⟶ (M', c))
  simpa only [Functor.map_id, actionHomRight_id, Category.comp_id] using h

@[reassoc]
theorem lineator_naturality_right (M : 𝒞) {c c' : ℳ} (g : c ⟶ c') :
    G.obj M ⊴ₗ F.map g ≫ (lineator e M c').hom = (lineator e M c).hom ≫ F.map (M ⊴ₗ g) := by
  have h : (G.map (𝟙 M) ⊵ₗ F.obj c ≫ G.obj M ⊴ₗ F.map g) ≫ (lineator e M c').hom =
      (lineator e M c).hom ≫ F.map (𝟙 M ⊵ₗ c ≫ M ⊴ₗ g) :=
    e.hom.naturality ((𝟙 M, g) : (M, c) ⟶ (M, c'))
  simpa only [Functor.map_id, id_actionHomLeft, Category.id_comp] using h

end Naturality

section Composition

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞]
  {ℳ ℳ' ℳ'' : Type u} [Category.{v} ℳ] [Category.{v} ℳ'] [Category.{v} ℳ'']
  {A : MonoidalLeftAction 𝒞 ℳ} {A' : MonoidalLeftAction 𝒞 ℳ'} {A'' : MonoidalLeftAction 𝒞 ℳ''}

/-- The identity functor is linear. -/
theorem isLinear_id (A : MonoidalLeftAction 𝒞 ℳ) : IsLinear (𝟭 𝒞) A A (𝟭 ℳ) (Iso.refl _) where
  preservesColimits := inferInstance
  unit c := by
    change 𝟙 _ ⊵ₗ c ≫ 𝟙 _ ≫ (λₗ c).hom = (λₗ c).hom
    rw [id_actionHomLeft, Category.id_comp, Category.id_comp]
  assoc M N c := by
    change 𝟙 _ ⊵ₗ c ≫ 𝟙 _ ≫ (αₗ M N c).hom = (αₗ M N c).hom ≫ M ⊴ₗ 𝟙 _ ≫ 𝟙 _
    rw [id_actionHomLeft, actionHomRight_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]

/-- The composite of two linear functors is linear. -/
theorem IsLinear.comp {F : ℳ ⥤ ℳ'} {H : ℳ' ⥤ ℳ''}
    {e : (𝟭 𝒞).prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F}
    {h : (𝟭 𝒞).prod H ⋙ leftActionFunctor A'' ≅ leftActionFunctor A' ⋙ H}
    (hF : IsLinear (𝟭 𝒞) A A' F e) (hH : IsLinear (𝟭 𝒞) A' A'' H h) :
    IsLinear (𝟭 𝒞) A A'' (F ⋙ H) (compLineator (G := 𝟭 𝒞) (G' := 𝟭 𝒞) e h) where
  preservesColimits :=
    have := hF.preservesColimits
    have := hH.preservesColimits
    inferInstance
  unit c := by
    have h1 : 𝟙 _ ⊵ₗ F.obj c ≫ (lineator e (𝟙_ 𝒞) c).hom ≫ F.map (λₗ c).hom = (λₗ (F.obj c)).hom :=
      hF.unit c
    have h2 : 𝟙 _ ⊵ₗ H.obj (F.obj c) ≫ (lineator h (𝟙_ 𝒞) (F.obj c)).hom ≫
      H.map (λₗ (F.obj c)).hom = (λₗ (H.obj (F.obj c))).hom := hH.unit (F.obj c)
    change 𝟙 _ ⊵ₗ H.obj (F.obj c) ≫ ((lineator h (𝟙_ 𝒞) (F.obj c)).hom ≫
      H.map (lineator e (𝟙_ 𝒞) c).hom) ≫ H.map (F.map (λₗ c).hom) = (λₗ (H.obj (F.obj c))).hom
    rw [id_actionHomLeft, Category.id_comp] at h1 h2 ⊢
    rw [Category.assoc, ← H.map_comp, h1, h2]
  assoc M N c := by
    have h1 : 𝟙 _ ⊵ₗ F.obj c ≫ (lineator e (M ⊗ N) c).hom ≫ F.map (αₗ M N c).hom =
      (αₗ M N (F.obj c)).hom ≫ M ⊴ₗ (lineator e N c).hom ≫ (lineator e M (N ⊙ₗ c)).hom :=
      hF.assoc M N c
    have h2 : 𝟙 _ ⊵ₗ H.obj (F.obj c) ≫ (lineator h (M ⊗ N) (F.obj c)).hom ≫
        H.map (αₗ M N (F.obj c)).hom =
      (αₗ M N (H.obj (F.obj c))).hom ≫ M ⊴ₗ (lineator h N (F.obj c)).hom ≫
        (lineator h M (N ⊙ₗ F.obj c)).hom := hH.assoc M N (F.obj c)
    have h3 : M ⊴ₗ H.map (lineator e N c).hom ≫ (lineator h M (F.obj (N ⊙ₗ c))).hom =
      (lineator h M (N ⊙ₗ F.obj c)).hom ≫ H.map (M ⊴ₗ (lineator e N c).hom) :=
      lineator_naturality_right h M (lineator e N c).hom
    change 𝟙 _ ⊵ₗ H.obj (F.obj c) ≫ ((lineator h (M ⊗ N) (F.obj c)).hom ≫
        H.map (lineator e (M ⊗ N) c).hom) ≫ H.map (F.map (αₗ M N c).hom) =
      (αₗ M N (H.obj (F.obj c))).hom ≫ M ⊴ₗ ((lineator h N (F.obj c)).hom ≫
        H.map (lineator e N c).hom) ≫ (lineator h M (F.obj (N ⊙ₗ c))).hom ≫
          H.map (lineator e M (N ⊙ₗ c)).hom
    rw [id_actionHomLeft, Category.id_comp] at h1 h2 ⊢
    rw [Category.assoc, ← H.map_comp, h1, H.map_comp, H.map_comp, reassoc_of% h2,
      actionHomRight_comp, Category.assoc, reassoc_of% h3]

end Composition

section Unit

variable {𝒞 𝒞' : Type u} [Category.{v} 𝒞] [Category.{v} 𝒞'] [MonoidalCategory 𝒞]
  [MonoidalCategory 𝒞'] (G : 𝒞 ⥤ 𝒞') [G.Monoidal]

/-- A monoidal functor `G : 𝒞 ⥤ 𝒞'` commutes with the actions of `𝒞` and `𝒞'` on themselves,
by its tensorator `G(M) ⊗ G(N) ≅ G(M ⊗ N)`. -/
def unitLineator : G.prod G ⋙ leftActionFunctor (selfLeftAction 𝒞') ≅
    leftActionFunctor (selfLeftAction 𝒞) ⋙ G :=
  NatIso.ofComponents (fun X => Functor.Monoidal.μIso G X.1 X.2) fun f => μIso_naturality G f

/-- A monoidal functor `G` that preserves colimits is linear along `G`. -/
theorem isLinear_unitLineator (hG : PreservesColimits G) :
    IsLinear G (selfLeftAction 𝒞) (selfLeftAction 𝒞') G (unitLineator G) where
  preservesColimits := hG
  unit c := (left_unitality G c).symm
  assoc M N c := associativity G M N c

variable {𝒩 : Type u} [Category.{v} 𝒩] (B : MonoidalLeftAction 𝒞' 𝒩)

/-- The functor `N ↦ N ⊙ n` commutes with the actions, by `M ⊙ (N ⊙ n) ≅ (M ⊗ N) ⊙ n`. -/
def freeLineator (n : 𝒩) : (𝟭 𝒞').prod (actionRight (C := 𝒞') n) ⋙ leftActionFunctor B ≅
    leftActionFunctor (selfLeftAction 𝒞') ⋙ actionRight (C := 𝒞') n :=
  NatIso.ofComponents (fun X => (αₗ X.1 X.2 n).symm) fun {X X'} f => by
    change (f.1 ⊵ₗ (X.2 ⊙ₗ n) ≫ X'.1 ⊴ₗ (f.2 ⊵ₗ n)) ≫ (αₗ X'.1 X'.2 n).inv =
      (αₗ X.1 X.2 n).inv ≫ (f.1 ▷ X.2 ≫ X'.1 ◁ f.2) ⊵ₗ n
    simp only [actionHomLeft_action, whiskerLeft_actionHomLeft, comp_actionHomLeft, Category.assoc]

/-- The functor `N ↦ N ⊙ n` is linear. -/
theorem isLinear_freeLineator (hB : IsCocomplete B) (n : 𝒩) :
    IsLinear (𝟭 𝒞') (selfLeftAction 𝒞') B (actionRight (C := 𝒞') n) (freeLineator B n) where
  preservesColimits := hB.preservesColimits_actionRight n
  unit c := by
    change 𝟙 _ ⊵ₗ (c ⊙ₗ n) ≫ (αₗ (𝟙_ 𝒞') c n).inv ≫ (λ_ c).hom ⊵ₗ n = (λₗ (c ⊙ₗ n)).hom
    rw [id_actionHomLeft, Category.id_comp, leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  assoc M N c := by
    change 𝟙 _ ⊵ₗ (c ⊙ₗ n) ≫ (αₗ (M ⊗ N) c n).inv ≫ (α_ M N c).hom ⊵ₗ n =
      (αₗ M N (c ⊙ₗ n)).hom ≫ M ⊴ₗ (αₗ N c n).inv ≫ (αₗ M (N ⊗ c) n).inv
    rw [id_actionHomLeft, Category.id_comp, Iso.inv_comp_eq, ← associator_actionHom_assoc,
      actionHomRight_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A functor `H : 𝒞 ⥤ 𝒩` linear along `G` is `N ↦ G(N) ⊙ H(𝟙)`, by
`G(N) ⊙ H(𝟙) ≅ H(N ⊗ 𝟙) ≅ H(N)`. -/
def freeComparison {H : 𝒞 ⥤ 𝒩}
    (h : G.prod H ⋙ leftActionFunctor B ≅ leftActionFunctor (selfLeftAction 𝒞) ⋙ H) :
    G ⋙ actionRight (C := 𝒞') (H.obj (𝟙_ 𝒞)) ≅ H :=
  NatIso.ofComponents (fun N => lineator h N (𝟙_ 𝒞) ≪≫ H.mapIso (ρ_ N)) fun {N N'} f => by
    change G.map f ⊵ₗ H.obj (𝟙_ 𝒞) ≫ (lineator h N' (𝟙_ 𝒞)).hom ≫ H.map (ρ_ N').hom =
      ((lineator h N (𝟙_ 𝒞)).hom ≫ H.map (ρ_ N).hom) ≫ H.map f
    have h1 : H.map (f ▷ 𝟙_ 𝒞) ≫ H.map (ρ_ N').hom = H.map (ρ_ N).hom ≫ H.map f := by
      rw [← H.map_comp, rightUnitor_naturality, H.map_comp]
    rw [lineator_naturality_left_assoc h f, Category.assoc, ← h1]
    rfl

/-- The isomorphism `G(N) ⊙ H(𝟙) ≅ H(N)` is linear. -/
theorem isLinearMap_freeComparison {H : 𝒞 ⥤ 𝒩}
    (h : G.prod H ⋙ leftActionFunctor B ≅ leftActionFunctor (selfLeftAction 𝒞) ⋙ H)
    (hH : IsLinear G (selfLeftAction 𝒞) B H h) :
    IsLinearMap (G := G) (compLineator (unitLineator G) (freeLineator B (H.obj (𝟙_ 𝒞)))) h
      (freeComparison G B h).hom := fun M N => by
  change G.obj M ⊴ₗ ((lineator h N (𝟙_ 𝒞)).hom ≫ H.map (ρ_ N).hom) ≫ (lineator h M N).hom =
    ((αₗ (G.obj M) (G.obj N) (H.obj (𝟙_ 𝒞))).inv ≫ μ G M N ⊵ₗ H.obj (𝟙_ 𝒞)) ≫
      (lineator h (M ⊗ N) (𝟙_ 𝒞)).hom ≫ H.map (ρ_ (M ⊗ N)).hom
  have h1 : μ G M N ⊵ₗ H.obj (𝟙_ 𝒞) ≫ (lineator h (M ⊗ N) (𝟙_ 𝒞)).hom ≫
      H.map (α_ M N (𝟙_ 𝒞)).hom =
      (αₗ (G.obj M) (G.obj N) (H.obj (𝟙_ 𝒞))).hom ≫ G.obj M ⊴ₗ (lineator h N (𝟙_ 𝒞)).hom ≫
        (lineator h M (N ⊗ 𝟙_ 𝒞)).hom := hH.assoc M N (𝟙_ 𝒞)
  have h2 : G.obj M ⊴ₗ H.map (ρ_ N).hom ≫ (lineator h M N).hom =
    (lineator h M (N ⊗ 𝟙_ 𝒞)).hom ≫ H.map (M ◁ (ρ_ N).hom) :=
      lineator_naturality_right h M (ρ_ N).hom
  rw [Category.assoc, rightUnitor_tensor_hom, H.map_comp, reassoc_of% h1, Iso.inv_hom_id_assoc,
    actionHomRight_comp, Category.assoc, h2]

variable {H K : 𝒞' ⥤ 𝒩} {B}
  (h : (𝟭 𝒞').prod H ⋙ leftActionFunctor B ≅ leftActionFunctor (selfLeftAction 𝒞') ⋙ H)
  (k : (𝟭 𝒞').prod K ⋙ leftActionFunctor B ≅ leftActionFunctor (selfLeftAction 𝒞') ⋙ K)

/-- `H(N) ≅ H(N ⊗ 𝟙) ≅ N ⊙ H(𝟙)` for a functor `H : 𝒞' ⥤ 𝒩` that commutes with the
actions. -/
def evalUnit (N : 𝒞') : H.obj N ≅ N ⊙ₗ H.obj (𝟙_ 𝒞') :=
  H.mapIso (ρ_ N).symm ≪≫ (lineator h N (𝟙_ 𝒞')).symm

theorem evalUnit_naturality {N N' : 𝒞'} (f : N ⟶ N') :
    H.map f ≫ (evalUnit h N').hom = (evalUnit h N).hom ≫ f ⊵ₗ H.obj (𝟙_ 𝒞') := by
  have h1 : f ⊵ₗ H.obj (𝟙_ 𝒞') ≫ (lineator h N' (𝟙_ 𝒞')).hom =
    (lineator h N (𝟙_ 𝒞')).hom ≫ H.map (f ▷ 𝟙_ 𝒞') := lineator_naturality_left h f (𝟙_ 𝒞')
  change H.map f ≫ H.map (ρ_ N').inv ≫ (lineator h N' (𝟙_ 𝒞')).inv =
    (H.map (ρ_ N).inv ≫ (lineator h N (𝟙_ 𝒞')).inv) ≫ f ⊵ₗ H.obj (𝟙_ 𝒞')
  rw [← cancel_mono (lineator h N' (𝟙_ 𝒞')).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h1, Iso.inv_hom_id_assoc]
  rw [← H.map_comp, ← H.map_comp, rightUnitor_inv_naturality]

theorem evalUnit_tensor (hH : IsLinear (𝟭 𝒞') (selfLeftAction 𝒞') B H h) (M N : 𝒞') :
    (lineator h M N).hom ≫ (evalUnit h (M ⊗ N)).hom ≫ (αₗ M N (H.obj (𝟙_ 𝒞'))).hom =
      M ⊴ₗ (evalUnit h N).hom := by
  have h1 : 𝟙 (M ⊗ N) ⊵ₗ H.obj (𝟙_ 𝒞') ≫ (lineator h (M ⊗ N) (𝟙_ 𝒞')).hom ≫
      H.map (α_ M N (𝟙_ 𝒞')).hom =
      (αₗ M N (H.obj (𝟙_ 𝒞'))).hom ≫ M ⊴ₗ (lineator h N (𝟙_ 𝒞')).hom ≫
        (lineator h M (N ⊗ 𝟙_ 𝒞')).hom := hH.assoc M N (𝟙_ 𝒞')
  have h2 : M ⊴ₗ H.map (ρ_ N).inv ≫ (lineator h M (N ⊗ 𝟙_ 𝒞')).hom =
      (lineator h M N).hom ≫ H.map (M ◁ (ρ_ N).inv) := lineator_naturality_right h M (ρ_ N).inv
  have h3 : M ◁ (ρ_ N).inv = (ρ_ (M ⊗ N)).inv ≫ (α_ M N (𝟙_ 𝒞')).hom := by
    rw [rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [id_actionHomLeft, Category.id_comp] at h1
  change (lineator h M N).hom ≫ (H.map (ρ_ (M ⊗ N)).inv ≫ (lineator h (M ⊗ N) (𝟙_ 𝒞')).inv) ≫
      (αₗ M N (H.obj (𝟙_ 𝒞'))).hom =
    M ⊴ₗ (H.map (ρ_ N).inv ≫ (lineator h N (𝟙_ 𝒞')).inv)
  rw [← cancel_mono (M ⊴ₗ (lineator h N (𝟙_ 𝒞')).hom),
    ← cancel_mono (lineator h M (N ⊗ 𝟙_ 𝒞')).hom]
  simp only [Category.assoc, ← h1, actionHomRight_comp, Iso.inv_hom_id_assoc,
    actionHomRight_inv_hom_assoc, h2, h3, H.map_comp]

theorem map_η_evalUnit_inv (N : 𝒞) :
    G.obj N ⊴ₗ H.map (η G) ≫ (evalUnit h (G.obj N)).inv =
      (lineator h (G.obj N) (G.obj (𝟙_ 𝒞))).hom ≫ H.map (μ G N (𝟙_ 𝒞)) ≫
        H.map (G.map (ρ_ N).hom) := by
  have h1 : G.obj N ⊴ₗ H.map (η G) ≫ (lineator h (G.obj N) (𝟙_ 𝒞')).hom =
      (lineator h (G.obj N) (G.obj (𝟙_ 𝒞))).hom ≫ H.map (G.obj N ◁ η G) :=
    lineator_naturality_right h (G.obj N) (η G)
  have h2 : G.obj N ◁ η G ≫ (ρ_ (G.obj N)).hom = μ G N (𝟙_ 𝒞) ≫ G.map (ρ_ N).hom := by
    rw [right_unitality G N, ← whiskerLeft_comp_assoc, Functor.Monoidal.η_ε, whiskerLeft_id,
      Category.id_comp]
  change G.obj N ⊴ₗ H.map (η G) ≫ (lineator h (G.obj N) (𝟙_ 𝒞')).hom ≫
    H.map (ρ_ (G.obj N)).hom = _
  rw [reassoc_of% h1, ← H.map_comp, h2, H.map_comp]

/-- The linear transformation `H ⟶ K` with the value `s` at the unit. -/
def ofUnit (s : H.obj (𝟙_ 𝒞') ⟶ K.obj (𝟙_ 𝒞')) : H ⟶ K where
  app N := (evalUnit h N).hom ≫ N ⊴ₗ s ≫ (evalUnit k N).inv
  naturality N N' f := by
    have h1 : f ⊵ₗ K.obj (𝟙_ 𝒞') ≫ (evalUnit k N').inv = (evalUnit k N).inv ≫ K.map f := by
      rw [Iso.comp_inv_eq, Category.assoc, evalUnit_naturality, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, evalUnit_naturality, Category.assoc, Category.assoc, Category.assoc,
      ← h1, ← Category.assoc (f ⊵ₗ _), ← action_exchange, Category.assoc]

theorem isLinearMap_ofUnit (hH : IsLinear (𝟭 𝒞') (selfLeftAction 𝒞') B H h)
    (hK : IsLinear (𝟭 𝒞') (selfLeftAction 𝒞') B K k) (s : H.obj (𝟙_ 𝒞') ⟶ K.obj (𝟙_ 𝒞')) :
    IsLinearMap h k (ofUnit h k s) := fun M N => by
  change M ⊴ₗ ((evalUnit h N).hom ≫ N ⊴ₗ s ≫ (evalUnit k N).inv) ≫ (lineator k M N).hom =
    (lineator h M N).hom ≫ (evalUnit h (M ⊗ N)).hom ≫ (M ⊗ N) ⊴ₗ s ≫ (evalUnit k (M ⊗ N)).inv
  have h1 := evalUnit_tensor h hH M N
  have h2 : M ⊴ₗ (evalUnit k N).inv ≫ (lineator k M N).hom =
      (αₗ M N (K.obj (𝟙_ 𝒞'))).inv ≫ (evalUnit k (M ⊗ N)).inv := by
    rw [← cancel_epi (M ⊴ₗ (evalUnit k N).hom), actionHomRight_hom_inv_assoc,
      ← evalUnit_tensor k hK M N]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, h2, ← h1,
    tensor_actionHomRight]
  simp only [Category.assoc]

variable {h k} in
/-- A linear transformation is determined by its value at the unit. -/
theorem IsLinearMap.app_eq {τ : H ⟶ K} (hτ : IsLinearMap h k τ) (N : 𝒞') :
    τ.app N = (evalUnit h N).hom ≫ N ⊴ₗ τ.app (𝟙_ 𝒞') ≫ (evalUnit k N).inv := by
  have h1 : N ⊴ₗ τ.app (𝟙_ 𝒞') ≫ (lineator k N (𝟙_ 𝒞')).hom =
    (lineator h N (𝟙_ 𝒞')).hom ≫ τ.app (N ⊗ 𝟙_ 𝒞') := hτ N (𝟙_ 𝒞')
  change τ.app N = (H.map (ρ_ N).inv ≫ (lineator h N (𝟙_ 𝒞')).inv) ≫ N ⊴ₗ τ.app (𝟙_ 𝒞') ≫
    (lineator k N (𝟙_ 𝒞')).hom ≫ K.map (ρ_ N).hom
  rw [reassoc_of% h1, Category.assoc, Iso.inv_hom_id_assoc, ← τ.naturality, ← H.map_comp_assoc,
    Iso.inv_hom_id, H.map_id, Category.id_comp]

/-- The base change of `𝒞` along `G : 𝒞 ⥤ 𝒞'` is `𝒞'`: a functor `H : 𝒞 ⥤ 𝒩` linear along
`G` extends to the linear functor `N ↦ N ⊙ H(𝟙)` on `𝒞'`. -/
theorem isBaseChange_unitLineator (hG : PreservesColimits G)
    (h𝒞' : IsCocomplete (selfLeftAction 𝒞')) :
    IsBaseChange G (selfLeftAction 𝒞) (selfLeftAction 𝒞') G (unitLineator G) where
  toIsLinear := isLinear_unitLineator G hG
  isCocomplete := h𝒞'
  exists_extension B hB H h hH :=
    ⟨_, freeLineator B (H.obj (𝟙_ 𝒞)), freeComparison G B h, isLinear_freeLineator B hB _,
      isLinearMap_freeComparison G B h hH⟩
  existsUnique_map {_} _ B hB H K h k hH hK σ hσ := by
    have hσ' (N : 𝒞) : G.obj N ⊴ₗ σ.app (𝟙_ 𝒞) ≫
        (lineator k (G.obj N) (G.obj (𝟙_ 𝒞))).hom ≫ K.map (μ G N (𝟙_ 𝒞)) =
      ((lineator h (G.obj N) (G.obj (𝟙_ 𝒞))).hom ≫ H.map (μ G N (𝟙_ 𝒞))) ≫ σ.app (N ⊗ 𝟙_ 𝒞) :=
      hσ N (𝟙_ 𝒞)
    let s : H.obj (𝟙_ 𝒞') ⟶ K.obj (𝟙_ 𝒞') := H.map (ε G) ≫ σ.app (𝟙_ 𝒞) ≫ K.map (η G)
    refine ⟨ofUnit h k s, ⟨isLinearMap_ofUnit h k hH hK s, ?_⟩, ?_⟩
    · ext N
      have h1 : H.map (G.map (ρ_ N).hom) ≫ σ.app N =
        σ.app (N ⊗ 𝟙_ 𝒞) ≫ K.map (G.map (ρ_ N).hom) := σ.naturality (ρ_ N).hom
      change (evalUnit h (G.obj N)).hom ≫ G.obj N ⊴ₗ (H.map (ε G) ≫ σ.app (𝟙_ 𝒞) ≫
        K.map (η G)) ≫ (evalUnit k (G.obj N)).inv = σ.app N
      rw [actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc,
        map_η_evalUnit_inv, reassoc_of% hσ' N, ← h1, ← reassoc_of% map_η_evalUnit_inv G h N,
        ← actionHomRight_comp_assoc, ← H.map_comp, Functor.Monoidal.ε_η, H.map_id,
        actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc]
    · rintro τ ⟨hτ, rfl⟩
      ext N
      have : τ.app (𝟙_ 𝒞') = s := by
        change τ.app (𝟙_ 𝒞') = H.map (ε G) ≫ τ.app (G.obj (𝟙_ 𝒞)) ≫ K.map (η G)
        rw [τ.naturality_assoc, ← K.map_comp, Functor.Monoidal.ε_η, K.map_id, Category.comp_id]
      rw [hτ.app_eq N, this]
      rfl

end Unit

section Presheaf

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v, u})
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- A presheaf `D` of monoidal categories is *cocomplete*, as `D-mod(−)` is: the categories
`D(S)` have all colimits, tensor products and pullbacks preserve them, and the pullback along a
composite is the composite of the pullbacks as a monoidal functor. -/
class IsCocompletePresheaf : Prop where
  isCocomplete (S : 𝒜ᵒᵖ) : IsCocomplete (selfLeftAction (D.obj S))
  preservesColimits {S S' : 𝒜ᵒᵖ} (f : S ⟶ S') : PreservesColimits (D.map f).toFunctor
  μ_comp {S S' S'' : 𝒜ᵒᵖ} (f : S ⟶ S') (g : S' ⟶ S'') (M N : D.obj S) :
    μ (D.map (f ≫ g)).toFunctor M N = eqToHom (by rw [D.map_comp]; rfl) ≫
      μ (D.map g).toFunctor ((D.map f).toFunctor.obj M) ((D.map f).toFunctor.obj N) ≫
        (D.map g).toFunctor.map (μ (D.map f).toFunctor M N) ≫ eqToHom (by rw [D.map_comp]; rfl)

end Presheaf

end ComplementaryLemmas.ModuleAction
