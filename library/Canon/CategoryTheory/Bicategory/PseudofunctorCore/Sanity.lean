/-
Tests for cores, equivalence and discrete products of category-valued pseudofunctors.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.PseudofunctorCore
import Canon.Lemmas.SharedLemmasB.PseudofunctorEquivalences
import Canon.Lemmas.CategoryTheory.Bicategory.CoreLift
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Tests for groupoid-valued pseudofunctors

The core is groupoid valued and acts as the given pseudofunctor on objects and isomorphisms. It has
the universal property of a core: transformations from a groupoid-valued pseudofunctor factor
through it, in one way up to a unique isomorphism. So a pseudofunctor is equivalent to its core if
and only if it is groupoid valued. For modules over commutative rings, the free module of rank `n`
has the automorphism group `GL n R` in the core; for a monoid with its elements as arrows, the core
has the group of units.

Equivalent pseudofunctors are the equivalent objects of the bicategory of pseudofunctors, so this is
an equivalence relation. The objects may differ in number, but two points are not one point, an
arrow is not a point, and neither is a group with more than one element. Equivalent values do not
suffice: the transition maps must agree.

The product with a one-point presheaf gives the pseudofunctor back up to equivalence. In general
each value of the product is a disjoint union of copies of the given category, one for each element
of the set, and an object has the automorphisms of its second component.
-/


namespace CategoryTheory.PseudofunctorCoreSanity

universe w v v' u u'

open Bicategory SatakeTheory
open scoped CategoryTheory.Bicategory

/-! ### Cores -/

section Core

variable {B : Type u} [Bicategory.{w, v} B] [IsLocallyDiscrete B] (Φ : B ⥤ᵖ Cat.{v', u'})

/-- Each value is the core of the given category. -/
theorem core_obj (b : B) : Φ.coreLocallyDiscrete.obj b = Cat.of (Core (Φ.obj b)) :=
  rfl

/-- All maps of the core are invertible. -/
theorem core_isIso {b : B} {x y : Φ.coreLocallyDiscrete.obj b} (f : x ⟶ y) : IsIso f :=
  IsIso.of_groupoid (C := Core (Φ.obj b)) f

/-- The core has the objects of the given pseudofunctor, moved in the same way. -/
theorem core_map_obj {a b : B} (f : a ⟶ b) (x : Core (Φ.obj a)) :
    ((Φ.coreLocallyDiscrete.map f).toFunctor.obj x : Core (Φ.obj b)).of =
      (Φ.map f).toFunctor.obj x.of :=
  rfl

/-- An isomorphism of the core is moved as by the given pseudofunctor. -/
theorem core_map_map {a b : B} (f : a ⟶ b) {x y : Core (Φ.obj a)} (e : x ⟶ y) :
    ((Φ.coreLocallyDiscrete.map f).toFunctor.map e).iso.hom = (Φ.map f).toFunctor.map e.iso.hom :=
  rfl

/-- The core composes as the given pseudofunctor does. -/
theorem core_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : Core (Φ.obj a)) :
    ((Φ.coreLocallyDiscrete.mapComp f g).hom.toNatTrans.app x).iso.hom =
      (Φ.mapComp f g).hom.toNatTrans.app x.of :=
  rfl

open scoped Pseudofunctor.StrongTrans

/-- **Universal property, existence.** Every transformation from a groupoid-valued pseudofunctor
factors through the core. -/
theorem exists_lift {Ψ : B ⥤ᵖ Cat.{v', u'}} (h : ∀ b, IsGroupoid (Ψ.obj b)) (η : Ψ ⟶ Φ) :
    ∃ θ : Ψ ⟶ Φ.coreLocallyDiscrete, Nonempty (θ ≫ coreInclusion Φ ≅ η) :=
  ⟨coreLift η h, ⟨coreLiftComp η h⟩⟩

/-- **Universal property, uniqueness.** Two transformations to the core that agree in the given
pseudofunctor agree. -/
theorem existsUnique_iso {Ψ : B ⥤ᵖ Cat.{v', u'}} (θ θ' : Ψ ⟶ Φ.coreLocallyDiscrete)
    (e : θ ≫ coreInclusion Φ ≅ θ' ≫ coreInclusion Φ) :
    ∃! e' : θ ≅ θ', whiskerRightIso e' (coreInclusion Φ) = e :=
  existsUnique_iso_core θ θ' e

/-- A pseudofunctor is equivalent to its core if and only if its values are groupoids. -/
theorem core_isEquivalentTo_iff :
    Φ.coreLocallyDiscrete.IsEquivalentTo Φ ↔ ∀ b, IsGroupoid (Φ.obj b) :=
  coreLocallyDiscrete_isEquivalentTo_iff

end Core

/-- An object has the same automorphisms in the core. -/
def autCore {C : Type u'} [Category.{v'} C] (x : Core C) : Aut x ≃* Aut x.of where
  toFun f := f.hom.iso
  invFun e := Core.isoMk e
  left_inv _ := Iso.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **Vector bundles.** In the core of the categories of modules, with extension of scalars, the
free module of rank `n` over `R` has the automorphism group `GL n R`. -/
theorem core_modules_aut (R : CommRingCat.{0}) (n : ℕ) :
    Nonempty (Aut (show CommRingCat.moduleCatExtendScalarsPseudofunctor.coreLocallyDiscrete.obj ⟨R⟩
      from (⟨ModuleCat.of R (Fin n → R)⟩ : Core (ModuleCat R))) ≃* GL (Fin n) R) :=
  let e : Aut (ModuleCat.of R (Fin n → R)) ≃* ((Fin n → R) ≃ₗ[R] (Fin n → R)) :=
    { toFun f := f.toLinearEquiv
      invFun g := g.toModuleIso
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  ⟨((autCore _).trans e).trans ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).symm.trans
    Matrix.GeneralLinearGroup.toLin.symm)⟩

/-! ### Equivalence -/

section Equivalence

open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] {Φ Ψ Χ : B ⥤ᵖ Cat.{v', u'}}

variable (Φ) in
/-- Every pseudofunctor is equivalent to itself. -/
theorem isEquivalentTo_refl : Φ.IsEquivalentTo Φ :=
  ⟨𝟙 Φ, fun b => inferInstanceAs (𝟭 (Φ.obj b)).IsEquivalence⟩

/-- Equivalence is the equivalence of Mathlib in the bicategory of pseudofunctors. -/
theorem isEquivalentTo_iff : Φ.IsEquivalentTo Ψ ↔ Nonempty (Φ ≌ Ψ) :=
  SharedLemmasB.isEquivalentTo_iff_nonempty_equivalence

/-- **Equivalent objects.** Two pseudofunctors are equivalent if and only if transformations in
both directions compose, up to invertible modifications, to the identities. -/
theorem isEquivalentTo_iff_equivalent :
    Φ.IsEquivalentTo Ψ ↔ Bicategory.Equivalent (B ⥤ᵖ Cat.{v', u'}) Φ Ψ :=
  isEquivalentTo_iff.trans ⟨fun ⟨e⟩ => ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩,
    fun ⟨_, _, ⟨η⟩, ⟨ε⟩⟩ => ⟨.mkOfAdjointifyCounit η ε⟩⟩

/-- Two pseudofunctors are equivalent if and only if there is a pseudonatural equivalence between
them. -/
theorem isEquivalentTo_iff_isPseudonaturalEquivalence : Φ.IsEquivalentTo Ψ ↔
    ∃ θ : Pseudofunctor.StrongTrans Φ Ψ, θ.IsPseudonaturalEquivalence :=
  exists_congr fun _ => forall_congr' fun _ => SharedLemmasB.isEquivalence_toFunctor_iff _

/-- Equivalence is symmetric. -/
theorem isEquivalentTo_symm (h : Φ.IsEquivalentTo Ψ) : Ψ.IsEquivalentTo Φ :=
  let ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalentTo_iff_equivalent.1 h
  isEquivalentTo_iff_equivalent.2 ⟨g, f, ⟨ε.symm⟩, ⟨η.symm⟩⟩

/-- Equivalence is transitive. -/
theorem isEquivalentTo_trans (h : Φ.IsEquivalentTo Ψ) (h' : Ψ.IsEquivalentTo Χ) :
    Φ.IsEquivalentTo Χ :=
  let ⟨η, hη⟩ := h
  let ⟨θ, hθ⟩ := h'
  ⟨.vcomp η θ, fun b =>
    have := hη b
    have := hθ b
    inferInstanceAs ((η.app b).toFunctor ⋙ (θ.app b).toFunctor).IsEquivalence⟩

/-- Equivalent pseudofunctors have equivalent values everywhere. -/
theorem nonempty_equivalence (h : Φ.IsEquivalentTo Ψ) (b : B) :
    Nonempty (CategoryTheory.Equivalence (Φ.obj b) (Ψ.obj b)) := by
  obtain ⟨η, hη⟩ := h
  have := hη b
  exact ⟨(η.app b).toFunctor.asEquivalence⟩

end Equivalence

/-! ### The arrow category and the point -/

/-- The constant pseudofunctor on the arrow category at the category `X`. -/
abbrev constAt (X : Type) [Category.{0} X] : LocallyDiscrete (Fin 2) ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Fin 2)).obj (Cat.of X)).toPseudofunctor'

/-- The pseudofunctor on the arrow category given by a functor. -/
abbrev arrowAt {X Y : Type} [Category.{0} X] [Category.{0} Y] (F : X ⥤ Y) :
    LocallyDiscrete (Fin 2) ⥤ᵖ Cat.{0, 0} :=
  (ComposableArrows.mk₁ F.toCatHom).toPseudofunctor'

/-- The core of a monoid, with its elements as arrows of one object, is the group of its units. -/
theorem core_monoid_aut (M : Type) [Monoid M]
    (x : (constAt (SingleObj M)).coreLocallyDiscrete.obj ⟨0⟩) : Nonempty (Aut x ≃* Mˣ) := by
  let y : Core (SingleObj M) := x
  exact ⟨show Aut y ≃* Mˣ from (autCore y).trans (Units.toAut M).symm⟩

/-- The core of the arrow category is not connected: the arrow is lost. -/
theorem exists_isEmpty_core_hom :
    ∃ x y : (constAt (Fin 2)).coreLocallyDiscrete.obj ⟨0⟩, IsEmpty (x ⟶ y) := by
  refine ⟨(⟨0⟩ : Core (Fin 2)), (⟨1⟩ : Core (Fin 2)), ⟨fun f => ?_⟩⟩
  have f' : (⟨(0 : Fin 2)⟩ : Core (Fin 2)) ⟶ ⟨1⟩ := f
  exact absurd (leOfHom f'.iso.inv) (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-- The arrow category is not equivalent to its core. -/
theorem not_isEquivalentTo_core :
    ¬ (constAt (Fin 2)).coreLocallyDiscrete.IsEquivalentTo (constAt (Fin 2)) := by
  intro h
  have : IsGroupoid (Fin 2) := coreLocallyDiscrete_isEquivalentTo_iff.1 h ⟨0⟩
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  exact absurd (leOfHom (inv f)) (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-- The point has one map between any two objects. -/
theorem hom_eq_point {x y : Discrete PUnit.{1}} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim f g

/-- The map to the point. -/
def toPoint (X : Type) [Category.{0} X] :
    Pseudofunctor.StrongTrans (constAt X) (constAt (Discrete PUnit.{1})) where
  app _ := (Functor.star X).toCatHom
  naturality _ := eqToIso rfl
  naturality_naturality _ := Cat.Hom₂.ext (by ext; exact hom_eq_point _ _)
  naturality_id _ := Cat.Hom₂.ext (by ext; exact hom_eq_point _ _)
  naturality_comp _ _ := Cat.Hom₂.ext (by ext; exact hom_eq_point _ _)

/-- Two isomorphic objects are as good as one: equivalent pseudofunctors need not have the same
number of objects. -/
theorem isEquivalentTo_codiscrete :
    (constAt (Codiscrete Bool)).IsEquivalentTo (constAt (Discrete PUnit.{1})) := by
  refine ⟨toPoint _, fun b => ?_⟩
  show (Functor.star (Codiscrete Bool)).IsEquivalence
  exact { full := ⟨fun _ => ⟨(), Subsingleton.elim _ _⟩⟩
          faithful := ⟨fun _ => rfl⟩
          essSurj := ⟨fun _ => ⟨⟨true⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩ }

/-- One point is not two points, though its inclusion is fully faithful. -/
theorem not_isEquivalentTo_point :
    ¬ (constAt (Discrete PUnit.{1})).IsEquivalentTo (constAt (Discrete Bool)) := by
  intro h
  obtain ⟨e₀⟩ := nonempty_equivalence h ⟨0⟩
  let e : Discrete PUnit.{1} ≌ Discrete Bool := e₀
  have hab : e.inverse.obj ⟨true⟩ = e.inverse.obj ⟨false⟩ :=
    Discrete.ext (Subsingleton.elim _ _)
  exact absurd (Discrete.eq_of_hom (e.inverse.preimage (eqToHom hab))) (by decide)

/-- The arrow category is not the point: its map to the point is not full. -/
theorem not_isEquivalentTo_interval :
    ¬ (constAt (Fin 2)).IsEquivalentTo (constAt (Discrete PUnit.{1})) := by
  intro h
  obtain ⟨e₀⟩ := nonempty_equivalence h ⟨0⟩
  let e : Fin 2 ≌ Discrete PUnit.{1} := e₀
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hf : IsIso f := isIso_of_fully_faithful e.functor f
  exact absurd (leOfHom (inv f)) (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-- A group with two elements is not the point: its map to the point is not faithful. -/
theorem not_isEquivalentTo_group :
    ¬ (constAt (SingleObj ℤˣ)).IsEquivalentTo (constAt (Discrete PUnit.{1})) := by
  intro h
  obtain ⟨e₀⟩ := nonempty_equivalence h ⟨0⟩
  let e : SingleObj ℤˣ ≌ Discrete PUnit.{1} := e₀
  let f (x : ℤˣ) : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ := x
  have key : e.functor.map (f 1) = e.functor.map (f (-1)) := Subsingleton.elim _ _
  exact absurd (e.functor.map_injective key) (show (1 : ℤˣ) ≠ -1 by decide)

/-- Equivalent values are not enough: the identity of two points and the map to one of them give
pseudofunctors with the same values, and their transition maps separate them. -/
theorem not_isEquivalentTo_transition :
    ¬ (arrowAt (𝟭 (Discrete Bool))).IsEquivalentTo
      (arrowAt ((Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool))) := by
  intro h
  obtain ⟨η, hη⟩ := h
  let f : (⟨0⟩ : LocallyDiscrete (Fin 2)) ⟶ ⟨1⟩ := (homOfLE (by decide) : (0 : Fin 2) ⟶ 1).toLoc
  let E : Discrete Bool ⥤ Discrete Bool := (η.app ⟨1⟩).toFunctor
  have : E.IsEquivalence := hη ⟨1⟩
  have key : ∀ x : Discrete Bool, E.obj x = ⟨true⟩ := fun x =>
    Discrete.ext (Discrete.eq_of_hom ((η.naturality f).hom.toNatTrans.app x))
  exact absurd (Discrete.eq_of_hom
    (E.preimage (eqToHom ((key ⟨true⟩).trans (key ⟨false⟩).symm)))) (by decide)

/-! ### Discrete products -/

section Prod

variable {C : Type u} [Category.{v} C] (G : C ⥤ Type v')
  (Φ : LocallyDiscrete C ⥤ᵖ Cat.{v', u'})

/-- A map acts factorwise on objects. -/
theorem discreteProd_map_obj {c d : C} (f : c ⟶ d) (a : G.obj c) (x : Φ.obj ⟨c⟩) :
    ((Pseudofunctor.discreteProd G Φ).map f.toLoc).toFunctor.obj (Discrete.mk a, x) =
      (Discrete.mk (G.map f a), (Φ.map f.toLoc).toFunctor.obj x) :=
  rfl

/-- A map acts on the maps of the pseudofunctor as before. -/
theorem discreteProd_map_map {c d : C} (f : c ⟶ d) (a : G.obj c) {x y : Φ.obj ⟨c⟩} (g : x ⟶ y) :
    ((Pseudofunctor.discreteProd G Φ).map f.toLoc).toFunctor.map
        (show (Discrete.mk a, x) ⟶ (Discrete.mk a, y) from (𝟙 _, g)) =
      (𝟙 (Discrete.mk (G.map f a)), (Φ.map f.toLoc).toFunctor.map g) :=
  rfl

/-- Over each object the product is the disjoint union of copies of the given category, one for each
element of the set. -/
theorem discreteProd_equivalence_sigma (c : C) :
    Nonempty ((Pseudofunctor.discreteProd G Φ).obj ⟨c⟩ ≌ Σ _ : G.obj c, Φ.obj ⟨c⟩) := by
  let F : (Σ _ : G.obj c, Φ.obj ⟨c⟩) ⥤ Discrete (G.obj c) × Φ.obj ⟨c⟩ :=
    Sigma.desc fun a => ((Functor.const _).obj (Discrete.mk a)).prod' (𝟭 _)
  have : F.Full := ⟨by
    rintro ⟨a, x⟩ ⟨a', x'⟩ f
    obtain rfl : a = a' := Discrete.eq_of_hom f.1
    exact ⟨.mk f.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  have : F.Faithful := ⟨by
    rintro _ _ ⟨f⟩ g h
    cases g with
    | mk g => exact congrArg Sigma.SigmaHom.mk (congrArg (fun t => t.2) h)⟩
  have : F.EssSurj := ⟨fun p => ⟨⟨p.1.as, p.2⟩, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence.symm⟩

/-- The automorphisms of an object of the product are those of its second component. -/
theorem discreteProd_aut {c : C} (a : G.obj c) (x : Φ.obj ⟨c⟩) :
    Nonempty
      (Aut (show (Pseudofunctor.discreteProd G Φ).obj ⟨c⟩ from (Discrete.mk a, x)) ≃* Aut x) :=
  ⟨{  toFun e := (CategoryTheory.Prod.snd _ _).mapIso e
      invFun e := Iso.prod (Iso.refl _) e
      left_inv _ := Iso.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      right_inv _ := rfl
      map_mul' _ _ := rfl }⟩

/-- Objects over different elements of the set have no maps between them. -/
theorem isEmpty_discreteProd_hom {c : C} {a a' : G.obj c} (h : a ≠ a') (x x' : Φ.obj ⟨c⟩) :
    IsEmpty ((show (Pseudofunctor.discreteProd G Φ).obj ⟨c⟩ from (Discrete.mk a, x)) ⟶
      (Discrete.mk a', x')) :=
  ⟨fun f => h (Discrete.eq_of_hom (show (Discrete.mk a, x) ⟶ (Discrete.mk a', x') from f).1)⟩

/-- Over an empty set the product is empty. -/
theorem isEmpty_discreteProd {c : C} [IsEmpty (G.obj c)] :
    IsEmpty ((Pseudofunctor.discreteProd G Φ).obj ⟨c⟩) :=
  ⟨fun p => IsEmpty.false (show Discrete (G.obj c) × Φ.obj ⟨c⟩ from p).1.as⟩

end Prod

/-- The projection off a presheaf of one-point sets. -/
def projection {C : Type u} [Category.{v} C] (Φ : LocallyDiscrete C ⥤ᵖ Cat.{v', v'}) :
    Pseudofunctor.StrongTrans
      (Pseudofunctor.discreteProd ((Functor.const C).obj PUnit.{v' + 1}) Φ) Φ where
  app b := (CategoryTheory.Prod.snd _ _).toCatHom
  naturality f := eqToIso rfl
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext p
    show 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext p
    exact (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext p
    show 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (Φ.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp only [Functor.map_id, Category.comp_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The product with one-point sets is equivalent to the given pseudofunctor. -/
theorem discreteProd_punit {C : Type u} [Category.{v} C]
    (Φ : LocallyDiscrete C ⥤ᵖ Cat.{v', v'}) :
    (Pseudofunctor.discreteProd ((Functor.const C).obj PUnit.{v' + 1}) Φ).IsEquivalentTo Φ := by
  refine ⟨projection Φ, fun b => ?_⟩
  show (CategoryTheory.Prod.snd (Discrete PUnit.{v' + 1}) (Φ.obj b)).IsEquivalence
  exact { full := ⟨fun {p q} f => ⟨(eqToHom (Subsingleton.elim _ _), f), rfl⟩⟩
          faithful := ⟨fun {p q f g} h => Prod.ext (Subsingleton.elim _ _) h⟩
          essSurj := ⟨fun x => ⟨(⟨PUnit.unit⟩, x), ⟨Iso.refl _⟩⟩⟩ }

end CategoryTheory.PseudofunctorCoreSanity
