/-
Tests for the core of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Tests for the core of a bicategory

* The 1-morphisms of the core are exactly the equivalences (`exists_hom_eq_iff`), in the sense
  of adjoint equivalences as well (`isEquivalence_iff_exists_equivalence`); the 2-morphisms
  are exactly the invertible 2-morphisms between them (`exists_hom₂_eq_iff`), and such a
  2-morphism is determined by the underlying 2-morphism (`hom₂_ext`).
* The operations of the core are those of the bicategory (`id_val`, `comp_val`, `comp₂_hom`,
  `whiskerLeft_hom`, `whiskerRight_hom`, `associator_hom_hom`, `leftUnitor_hom_hom`,
  `rightUnitor_hom_hom`), and the core maps to the bicategory by a pseudofunctor (`inclusion`).
* In the core every 1-morphism is an equivalence (`isEquivalence_hom`) and every 2-morphism is
  invertible (`isIso_hom₂`, `isLocallyGroupoid`).
* Examples: in the bicategory of a category the equivalences are the isomorphisms, so that the
  1-morphisms of its core are those of the core of the category
  (`isEquivalence_locallyDiscrete_iff`, `exists_hom_eq_locallyDiscrete_iff`); in the bicategory
  of categories they are the equivalences of categories (`isEquivalence_cat_iff`), so that
  the 1-morphisms of its core are the functors that are equivalences of categories
  (`exists_hom_eq_cat_iff`), among them functors with no inverse functor
  (`exists_hom_cat_not_strictly_invertible`).
* Things that fail: the morphism `0 ≤ 1` of the ordered set of natural numbers gives no
  1-morphism of the core (`isEmpty_hom_zero_one`); the natural transformation with component `0`
  of the identity functor of the category of the monoid of natural numbers gives no 2-morphism
  of the core (`not_exists_hom₂_zeroNatTrans`).
* The core has the 1-morphisms and the 2-morphisms of `UnderlyingTwoGroupoid`
  (`homEquivUnderlying`, `hom₂EquivUnderlying`).
-/

namespace CategoryTheory.Bicategory.TwoCoreSanity

universe w v u

open CategoryTheory Bicategory

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism of a bicategory underlies a 1-morphism of the core exactly when it is an
equivalence. -/
theorem exists_hom_eq_iff {a b : B} (f : a ⟶ b) :
    (∃ g : TwoCore.of a ⟶ TwoCore.of b, g.1 = f) ↔ IsEquivalence f :=
  ⟨fun ⟨g, hg⟩ => hg ▸ g.2, fun h => ⟨⟨f, h⟩, rfl⟩⟩

/-- A 1-morphism is an equivalence exactly when it is the 1-morphism of an adjoint
equivalence. -/
theorem isEquivalence_iff_exists_equivalence {a b : B} (f : a ⟶ b) :
    IsEquivalence f ↔ ∃ e : a ≌ b, e.hom = f :=
  ⟨fun ⟨_, ⟨η⟩, ⟨ε⟩⟩ => ⟨Equivalence.mkOfAdjointifyCounit η ε, rfl⟩,
    fun ⟨e, he⟩ => he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩⟩

/-- A 2-morphism between two equivalences underlies a 2-morphism of the core exactly when it is
invertible. -/
theorem exists_hom₂_eq_iff {a b : TwoCore B} {f g : a ⟶ b} (θ : f.1 ⟶ g.1) :
    (∃ η : f ⟶ g, Iso.hom η = θ) ↔ IsIso θ :=
  ⟨fun ⟨η, hη⟩ => hη ▸ Iso.isIso_hom η, fun _ => ⟨asIso θ, rfl⟩⟩

/-- A 2-morphism of the core is determined by the underlying 2-morphism. -/
theorem hom₂_ext {a b : TwoCore B} {f g : a ⟶ b} {η θ : f ⟶ g} (h : Iso.hom η = Iso.hom θ) :
    η = θ :=
  Iso.ext h

/-- The identity 1-morphisms of the core are those of the bicategory. -/
theorem id_val (a : TwoCore B) : (𝟙 a : a ⟶ a).1 = 𝟙 a.as :=
  rfl

/-- The composition of 1-morphisms of the core is that of the bicategory. -/
theorem comp_val {a b c : TwoCore B} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

/-- The composition of 2-morphisms of the core is that of the bicategory. -/
theorem comp₂_hom {a b : TwoCore B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    Iso.hom (η ≫ θ) = Iso.hom η ≫ Iso.hom θ :=
  rfl

/-- The left whiskering of the core is that of the bicategory. -/
theorem whiskerLeft_hom {a b c : TwoCore B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    Iso.hom (f ◁ η) = f.1 ◁ Iso.hom η :=
  rfl

/-- The right whiskering of the core is that of the bicategory. -/
theorem whiskerRight_hom {a b c : TwoCore B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    Iso.hom (η ▷ h) = Iso.hom η ▷ h.1 :=
  rfl

/-- The associators of the core are those of the bicategory. -/
theorem associator_hom_hom {a b c d : TwoCore B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Iso.hom (α_ f g h).hom = (α_ f.1 g.1 h.1).hom :=
  rfl

/-- The left unitors of the core are those of the bicategory. -/
theorem leftUnitor_hom_hom {a b : TwoCore B} (f : a ⟶ b) : Iso.hom (λ_ f).hom = (λ_ f.1).hom :=
  rfl

/-- The right unitors of the core are those of the bicategory. -/
theorem rightUnitor_hom_hom {a b : TwoCore B} (f : a ⟶ b) :
    Iso.hom (ρ_ f).hom = (ρ_ f.1).hom :=
  rfl

/-- The inclusion of the core in the bicategory, as a pseudofunctor: it is the identity on
objects, and forgets that a 1-morphism is an equivalence and that a 2-morphism is
invertible. -/
def inclusion : Pseudofunctor (TwoCore B) B where
  obj a := a.as
  map f := f.1
  map₂ η := Iso.hom η
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left {_ _ _} f g h η := by
    change f.1 ◁ Iso.hom η = 𝟙 (f.1 ≫ g.1) ≫ f.1 ◁ Iso.hom η ≫ 𝟙 (f.1 ≫ h.1)
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right {_ _ _ f g} η h := by
    change Iso.hom η ▷ h.1 = 𝟙 (f.1 ≫ h.1) ≫ Iso.hom η ▷ h.1 ≫ 𝟙 (g.1 ≫ h.1)
    rw [Category.id_comp, Category.comp_id]
  map₂_associator f g h := by
    change (α_ f.1 g.1 h.1).hom = 𝟙 ((f.1 ≫ g.1) ≫ h.1) ≫ 𝟙 (f.1 ≫ g.1) ▷ h.1 ≫
      (α_ f.1 g.1 h.1).hom ≫ f.1 ◁ 𝟙 (g.1 ≫ h.1) ≫ 𝟙 (f.1 ≫ g.1 ≫ h.1)
    rw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id]
  map₂_left_unitor {a _} f := by
    change (λ_ f.1).hom = 𝟙 (𝟙 a.as ≫ f.1) ≫ 𝟙 (𝟙 a.as) ▷ f.1 ≫ (λ_ f.1).hom
    rw [Bicategory.id_whiskerRight, Category.id_comp, Category.id_comp]
  map₂_right_unitor {_ b} f := by
    change (ρ_ f.1).hom = 𝟙 (f.1 ≫ 𝟙 b.as) ≫ f.1 ◁ 𝟙 (𝟙 b.as) ≫ (ρ_ f.1).hom
    rw [Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp]

/-- In the core every 2-morphism is invertible. -/
theorem isIso_hom₂ {a b : TwoCore B} {f g : a ⟶ b} (η : f ⟶ g) : IsIso η :=
  ⟨Iso.symm η, Iso.self_symm_id η, Iso.symm_self_id η⟩

/-- The core is a (2,1)-category. -/
theorem isLocallyGroupoid : IsLocallyGroupoid (TwoCore B) :=
  fun _ _ => ⟨fun η => isIso_hom₂ η⟩

/-- In the core every 1-morphism is an equivalence. -/
theorem isEquivalence_hom {a b : TwoCore B} (f : a ⟶ b) : IsEquivalence f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := f.2
  have hg : IsEquivalence g := ⟨f.1, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  exact ⟨⟨g, hg⟩, ⟨TwoCore.isoMk η⟩, ⟨TwoCore.isoMk ε⟩⟩

end General

section LocallyDiscrete

variable {C : Type u} [Category.{v} C]

/-- In the bicategory of a category, whose only 2-morphisms are identities, the equivalences
are the isomorphisms of the category. -/
theorem isEquivalence_locallyDiscrete_iff {a b : LocallyDiscrete C} (f : a ⟶ b) :
    IsEquivalence f ↔ IsIso f.as := by
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    have h1 : 𝟙 a = f ≫ g := LocallyDiscrete.eq_of_hom η.hom
    have h2 : g ≫ f = 𝟙 b := LocallyDiscrete.eq_of_hom ε.hom
    exact ⟨g.as, (congrArg Discrete.as h1).symm, congrArg Discrete.as h2⟩
  · intro h
    exact ⟨⟨inv f.as⟩, ⟨eqToIso (Discrete.ext (IsIso.hom_inv_id f.as).symm)⟩,
      ⟨eqToIso (Discrete.ext (IsIso.inv_hom_id f.as))⟩⟩

/-- The 1-morphisms of the core of the bicategory of a category are the isomorphisms of the
category: the core of a bicategory extends the core of a category. -/
theorem exists_hom_eq_locallyDiscrete_iff {a b : C} (f : a ⟶ b) :
    (∃ g : TwoCore.of (LocallyDiscrete.mk a) ⟶ TwoCore.of (LocallyDiscrete.mk b), g.1.as = f) ↔
      IsIso f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (isEquivalence_locallyDiscrete_iff g.1).1 g.2
  · intro h
    exact ⟨⟨⟨f⟩, (isEquivalence_locallyDiscrete_iff (a := .mk a) (b := .mk b) ⟨f⟩).2 h⟩, rfl⟩

/-- In the core of the bicategory of the ordered set of natural numbers there is no 1-morphism
from `0` to `1`: the morphism `0 ≤ 1` is not invertible. -/
theorem isEmpty_hom_zero_one :
    IsEmpty (TwoCore.of (LocallyDiscrete.mk (0 : ℕ)) ⟶ TwoCore.of (LocallyDiscrete.mk (1 : ℕ))) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨g, -⟩ := f.2
  exact absurd (leOfHom g.as) (by decide)

end LocallyDiscrete

section Cat

/-- In the bicategory of categories, the equivalences are the functors that are equivalences of
categories. -/
theorem isEquivalence_cat_iff {C D : Cat.{v, u}} (F : C ⟶ D) :
    IsEquivalence F ↔ F.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨G, ⟨η⟩, ⟨ε⟩⟩
    exact (CategoryTheory.Equivalence.mk F.toFunctor G.toFunctor (Cat.Hom.toNatIso η)
      (Cat.Hom.toNatIso ε)).isEquivalence_functor
  · intro h
    exact ⟨F.toFunctor.asEquivalence.inverse.toCatHom,
      ⟨Cat.Hom.isoMk F.toFunctor.asEquivalence.unitIso⟩,
      ⟨Cat.Hom.isoMk F.toFunctor.asEquivalence.counitIso⟩⟩

/-- In the core of the bicategory of categories, the 1-morphisms from `C` to `D` are the
functors from `C` to `D` that are equivalences of categories. -/
theorem exists_hom_eq_cat_iff {C D : Cat.{v, u}} (F : C ⟶ D) :
    (∃ G : TwoCore.of C ⟶ TwoCore.of D, G.1 = F) ↔ F.toFunctor.IsEquivalence :=
  (exists_hom_eq_iff F).trans (isEquivalence_cat_iff F)

/-- A 1-morphism of the core need not be strictly invertible.  Let `P` be the category with one
object and one morphism and `Q` the category with two objects and exactly one morphism between
any two objects.  The functor from `P` to `Q` with value `true` is an equivalence of categories,
so it is a 1-morphism of the core of the bicategory of categories; but it has no inverse
functor, since it is not surjective on objects. -/
theorem exists_hom_cat_not_strictly_invertible :
    ∃ F : TwoCore.of (Cat.of (Codiscrete PUnit.{1})) ⟶ TwoCore.of (Cat.of (Codiscrete Bool)),
      (∀ x, F.1.toFunctor.obj x = ⟨true⟩) ∧
        ¬ ∃ G : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete PUnit.{1}),
          F.1 ≫ G = 𝟙 _ ∧ G ≫ F.1 = 𝟙 _ := by
  let F₀ : Codiscrete PUnit.{1} ⥤ Codiscrete Bool := Codiscrete.functor fun _ => true
  have hfull : F₀.Full := ⟨fun _ => ⟨(), rfl⟩⟩
  have hfaithful : F₀.Faithful := ⟨fun _ => rfl⟩
  have hess : F₀.EssSurj := ⟨fun y => ⟨⟨PUnit.unit⟩, ⟨Codiscrete.iso _ y⟩⟩⟩
  have hF : F₀.IsEquivalence := { }
  obtain ⟨F, hF'⟩ := (exists_hom_eq_cat_iff (C := Cat.of (Codiscrete PUnit.{1}))
    (D := Cat.of (Codiscrete Bool)) F₀.toCatHom).2 hF
  refine ⟨F, fun x => by rw [hF']; rfl, ?_⟩
  rintro ⟨G, -, h⟩
  have h' := congrArg (fun H : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) =>
    (H.toFunctor.obj ⟨false⟩).as) h
  rw [hF'] at h'
  exact absurd (show true = false from h') (by decide)

/-- The natural transformation from the identity functor of the category of the monoid of
natural numbers under multiplication to itself with component `0`. -/
def zeroNatTrans : 𝟭 (SingleObj ℕ) ⟶ 𝟭 (SingleObj ℕ) where
  app _ := (0 : ℕ)
  naturality _ _ f := (Nat.zero_mul f).trans (Nat.mul_zero f).symm

/-- A 2-morphism between equivalences that is not invertible is not a 2-morphism of the core:
in the core of the bicategory of categories, no 2-morphism from the identity functor of the
category of the monoid of natural numbers to itself has component `0`. -/
theorem not_exists_hom₂_zeroNatTrans :
    ¬ ∃ η : 𝟙 (TwoCore.of (Cat.of (SingleObj ℕ))) ⟶ 𝟙 (TwoCore.of (Cat.of (SingleObj ℕ))),
      (Iso.hom η).toNatTrans = zeroNatTrans := by
  rintro ⟨η, hη⟩
  have h := Cat.Hom.hom_inv_id_toNatTrans_app η (SingleObj.star ℕ)
  rw [hη] at h
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x * 0 = 1 := ⟨(Iso.inv η).toNatTrans.app (SingleObj.star ℕ), h⟩
  exact absurd hx (by rw [Nat.mul_zero]; decide)

end Cat

section Underlying

variable {B : Type u} [Bicategory.{w, v} B]

/-- The 1-morphisms of the core are the 1-morphisms of the underlying 2-groupoid
`UnderlyingTwoGroupoid B`. -/
def homEquivUnderlying (a b : B) :
    (TwoCore.of a ⟶ TwoCore.of b) ≃ ((⟨⟨a⟩⟩ : UnderlyingTwoGroupoid B) ⟶ ⟨⟨b⟩⟩) where
  toFun f := ⟨⟨f.1, f.2⟩⟩
  invFun f := ⟨f.of.1, f.of.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-morphisms of the core are the 2-morphisms of the underlying 2-groupoid
`UnderlyingTwoGroupoid B`. -/
def hom₂EquivUnderlying {a b : B} (f g : TwoCore.of a ⟶ TwoCore.of b) :
    (f ⟶ g) ≃ (homEquivUnderlying a b f ⟶ homEquivUnderlying a b g) where
  toFun η := ⟨⟨(η : f.1 ≅ g.1).hom, (η : f.1 ≅ g.1).inv, (η : f.1 ≅ g.1).hom_inv_id,
    (η : f.1 ≅ g.1).inv_hom_id⟩⟩
  invFun η := ⟨η.iso.hom, η.iso.inv, η.iso.hom_inv_id, η.iso.inv_hom_id⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Underlying

end CategoryTheory.Bicategory.TwoCoreSanity
