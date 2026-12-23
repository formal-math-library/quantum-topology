import Canon.DerivedGeometry.ClassicalStack.OfPseudofunctor
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackComp
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Squares
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# Inverse images of points of stacks of line bundles

Maps from one family of schemes to another give inverse images of line bundles.  If they are natural
these are a functor between the categories of points of the two stacks of line bundles.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.changePoints σ hσ`: the functor of inverse images.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsPullbackComp.squarePullback`: inverse images respect
  composites.
-/

universe u

open CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor.Grothendieck

/-- A functor between the categories of objects of two pseudofunctors, the second one in groupoids,
from values that respect composition. -/
def functorOfComp {D : Type (u + 1)} [Category.{u} D] {k : Type u} [CommRing k]
    {Φ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
    {Φ' : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}} (hΦ' : ∀ R, IsGroupoid (Φ'.obj R))
    (o : Grothendieck Φ → Grothendieck Φ') (m : ∀ {a b : Grothendieck Φ}, (a ⟶ b) → (o a ⟶ o b))
    (hi : ∀ a : Grothendieck Φ, IsIso (m (𝟙 a)).base)
    (hc : ∀ {a b c : Grothendieck Φ} (φ : a ⟶ b) (ψ : b ⟶ c), m (φ ≫ ψ) = m φ ≫ m ψ) :
    Grothendieck Φ ⥤ Grothendieck Φ' where
  obj := o
  map := m
  map_id a := by
    let Z := DerivedGeometry.ClassicalPrestack.ofPseudofunctor Φ' hΦ'
    have : IsIso (Z.p.map (m (𝟙 a))) := hi a
    have := Z.isStronglyCocartesian (m (𝟙 a))
    have : IsIso (m (𝟙 a)) :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map (m (𝟙 a))) (m (𝟙 a))
    refine (cancel_epi (m (𝟙 a))).1 ((hc (𝟙 a) (𝟙 a)).symm.trans ?_)
    exact (congrArg m (Category.id_comp (𝟙 a))).trans (Category.comp_id (m (𝟙 a))).symm
  map_comp := hc

end CategoryTheory.Pseudofunctor.Grothendieck

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z X' Y' Z' : Scheme.{u}}

/-- Inverse images of maps that compose do so too. -/
theorem IsPullbackComp.squarePullback {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} {e : g₁ ≫ g₂ = g₃}
    {L : Z.Modules} {M : Y.Modules} {N : X.Modules} {b : (pullback g₂).obj L ⟶ M}
    {a : (pullback g₁).obj M ⟶ N} {c : (pullback g₃).obj L ⟶ N} (H : IsPullbackComp g₁ g₂ e b a c)
    {g₁' : X' ⟶ Y'} {g₂' : Y' ⟶ Z'} {g₃' : X' ⟶ Z'} (e' : g₁' ≫ g₂' = g₃') {p : X' ⟶ X}
    {q : Y' ⟶ Y} {r : Z' ⟶ Z} (h₁ : p ≫ g₁ = g₁' ≫ q) (h₂ : q ≫ g₂ = g₂' ≫ r)
    (h₃ : p ≫ g₃ = g₃' ≫ r) :
    IsPullbackComp g₁' g₂' e' (squarePullback h₂ b) (squarePullback h₁ a)
      (squarePullback h₃ c) := by
  rw [IsPullbackComp] at H ⊢
  rw [(Iso.eq_inv_comp _).2 H.symm, squarePullback_comp h₂ h₁ e e' h₃ b a, Iso.hom_inv_id_assoc]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.LineBundleTensor

open Scheme.Modules (IsPullbackComp pullbackCompCongrIso squarePullback)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} D]
  [Category.{u} D'] {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ} {F' : C' ⥤ Scheme.{u}} {H' : D' ⥤ C'ᵒᵖ}
  {ρ : D ⥤ D'} (σ : ∀ R : D, F'.obj (H'.obj (ρ.obj R)).unop ⟶ F.obj (H.obj R).unop)

/-- The inverse image of a line bundle along a map of schemes. -/
def changeFiber {R : D} (x : (points F H).obj ⟨R⟩) : (points F' H').obj ⟨ρ.obj R⟩ :=
  ⟨⟨(Scheme.Modules.pullback (σ R)).obj x.of.obj, x.of.property.pullback (σ R)⟩⟩

variable (hσ : ∀ (R S : D) (f : R ⟶ S),
  σ S ≫ baseMap (F := F) (H := H) f = baseMap (F := F') (H := H') (ρ.map f) ≫ σ R)

/-- The inverse image of a morphism of line bundles. -/
def changeFiberHom {R S : D} (f : R ⟶ S) {x : (points F H).obj ⟨R⟩} {y : (points F H).obj ⟨S⟩}
    (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ y) :
    ((points F' H').map (ρ.map f).toLoc).toFunctor.obj (changeFiber σ x) ⟶ changeFiber σ y :=
  ⟨ObjectProperty.isoMk _ (Scheme.Modules.squarePullbackIso (hσ _ _ f)
    ((ObjectProperty.ι _).mapIso u.iso))⟩

/-- The map of modules of the inverse image of a morphism of line bundles. -/
theorem moduleHom_changeFiberHom {R S : D} (f : R ⟶ S) {x : (points F H).obj ⟨R⟩}
    {y : (points F H).obj ⟨S⟩} (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ y) :
    moduleHom (changeFiberHom σ hσ f u) = Scheme.Modules.squarePullback (hσ _ _ f) (moduleHom u) :=
  rfl

/-- The inverse image of a point. -/
def changeObj (a : Pseudofunctor.Grothendieck (points F H)) :
    Pseudofunctor.Grothendieck (points F' H') :=
  ⟨ρ.obj a.base, changeFiber σ a.fiber⟩

/-- The inverse image of a morphism of points. -/
def changeHom {a b : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) :
    changeObj σ a ⟶ changeObj σ b :=
  ⟨ρ.map φ.base, changeFiberHom σ hσ φ.base φ.fiber⟩

/-- The maps of modules of two morphisms of points compose to that of the composite. -/
theorem isPullbackComp_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b)
    (ψ : b ⟶ c) : IsPullbackComp (baseMap ψ.base) (baseMap φ.base) (baseMap_comp φ.base ψ.base)
      (moduleHom φ.fiber) (moduleHom ψ.fiber) (moduleHom (φ ≫ ψ).fiber) := by
  have h : moduleHom (φ ≫ ψ).fiber = moduleHom
      (((points F H).mapComp φ.base.toLoc ψ.base.toLoc).hom.toNatTrans.app a.fiber ≫
        ((points F H).map ψ.base.toLoc).toFunctor.map φ.fiber ≫ ψ.fiber) := by
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  rw [moduleHom_comp, moduleHom_comp, moduleHom_map, moduleHom_mapComp] at h
  exact (Iso.inv_comp_eq _).1 h.symm

/-- A morphism of points with the map of modules of a composite is the composite. -/
theorem eq_comp_of_isPullbackComp {a b c : Pseudofunctor.Grothendieck (points F H)} {φ : a ⟶ b}
    {ψ : b ⟶ c} {χ : a ⟶ c} (hχ : χ.base = φ.base ≫ ψ.base)
    (e : baseMap ψ.base ≫ baseMap φ.base = baseMap χ.base)
    (h : IsPullbackComp (baseMap ψ.base) (baseMap φ.base) e (moduleHom φ.fiber) (moduleHom ψ.fiber)
      (moduleHom χ.fiber)) : χ = φ ≫ ψ := by
  obtain ⟨f, u⟩ := χ
  obtain rfl : f = φ.base ≫ ψ.base := hχ
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans ?_)
  refine hom_ext_moduleHom ((cancel_epi (pullbackCompCongrIso e _).hom).1 ?_)
  exact h.symm.trans (isPullbackComp_comp φ ψ)

/-- The map of modules of an inverse image. -/
theorem moduleHom_changeHom {a b : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) :
    moduleHom (changeHom σ hσ φ).fiber = squarePullback (hσ _ _ φ.base) (moduleHom φ.fiber) :=
  moduleHom_changeFiberHom σ hσ φ.base φ.fiber

/-- The maps of modules of inverse images compose. -/
private theorem isPullbackComp_squarePullback {a b c : Pseudofunctor.Grothendieck (points F H)}
    (φ : a ⟶ b) (ψ : b ⟶ c) :
    IsPullbackComp (baseMap (F := F') (H := H') (changeHom σ hσ ψ).base)
      (baseMap (F := F') (H := H') (changeHom σ hσ φ).base)
      ((baseMap_comp (F := F') (H := H') (ρ.map φ.base) (ρ.map ψ.base)).trans
        (congrArg baseMap (ρ.map_comp φ.base ψ.base).symm))
      (squarePullback (hσ _ _ φ.base) (moduleHom φ.fiber))
      (squarePullback (hσ _ _ ψ.base) (moduleHom ψ.fiber))
      (squarePullback (hσ _ _ (φ ≫ ψ).base) (moduleHom (φ ≫ ψ).fiber)) :=
  (isPullbackComp_comp φ ψ).squarePullback _ (hσ _ _ ψ.base) (hσ _ _ φ.base) (hσ _ _ (φ ≫ ψ).base)

/-- Inverse images of morphisms of points compose. -/
theorem changeHom_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) (ψ : b ⟶ c) :
    changeHom σ hσ (φ ≫ ψ) = changeHom σ hσ φ ≫ changeHom σ hσ ψ := by
  refine eq_comp_of_isPullbackComp (ρ.map_comp φ.base ψ.base) ?_ ?_
  · exact (baseMap_comp (F := F') (H := H') (ρ.map φ.base) (ρ.map ψ.base)).trans
      (congrArg baseMap (ρ.map_comp φ.base ψ.base).symm)
  · exact (isPullbackComp_squarePullback σ hσ φ ψ).congr (moduleHom_changeHom σ hσ φ)
      (moduleHom_changeHom σ hσ ψ) (moduleHom_changeHom σ hσ (φ ≫ ψ))

theorem isIso_changeHom_base (a : Pseudofunctor.Grothendieck (points F H)) :
    IsIso (changeHom σ hσ (𝟙 a)).base :=
  inferInstanceAs (IsIso (ρ.map (𝟙 a.base)))

/-- The inverse images of line bundles along maps of schemes, as a functor of points. -/
def changePoints {k : Type u} [CommRing k] {H' : CommAlgCat.{u} k ⥤ C'ᵒᵖ}
    {ρ : D ⥤ CommAlgCat.{u} k} (σ : ∀ R : D, F'.obj (H'.obj (ρ.obj R)).unop ⟶ F.obj (H.obj R).unop)
    (hσ : ∀ (R S : D) (f : R ⟶ S),
      σ S ≫ baseMap (F := F) (H := H) f = baseMap (F := F') (H := H') (ρ.map f) ≫ σ R) :
    Pseudofunctor.Grothendieck (points F H) ⥤ Pseudofunctor.Grothendieck (points F' H') :=
  Pseudofunctor.Grothendieck.functorOfComp (fun _ => inferInstanceAs (IsGroupoid (Core _)))
    (changeObj σ) (@changeHom _ _ _ _ _ _ _ _ _ _ _ _ _ σ hσ) (isIso_changeHom_base σ hσ)
    (changeHom_comp σ hσ)

end AlgebraicGeometry.LineBundleTensor

end
