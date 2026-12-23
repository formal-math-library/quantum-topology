/-
The pivotal cover of a fusion category as a category of equivariant objects.
-/
import Canon.TensorCat.EquivariantObject
import Canon.TensorCat.PivotalCover
import Canon.TensorCat.PivotalStructure
import Mathlib.Data.ZMod.Basic

/-!
# The pivotal cover is an equivariantization

The group of order two acts on a fusion category `C`: its generator acts by the double dual, and the
square of the double dual is identified with the identity functor by the canonical isomorphism
with the fourth dual. The pivotal cover of `C` is the category of equivariant objects of this
action (Drinfeld, Gelaki, Nikshych, Ostrik, Remark 2.10).

## Main statements

* `Checks.SphericalEquivariantization.isEquivalence_toEquivariant`: the functor from the pivotal
  cover to the equivariant objects, which keeps the underlying objects and morphisms, is an
  equivalence.
-/

noncomputable section

universe w v u

namespace Checks.SphericalEquivariantization

open CategoryTheory MonoidalCategory TensorCat

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The canonical isomorphism with the fourth dual as an isomorphism from the square of the double
dual functor to the identity functor. -/
def squareIso (g : canonicalFourthDual.Family C) :
    doubleDualFunctor C ⋙ doubleDualFunctor C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => (g.iso X).symm) fun {X Y} f => by
    change (((fᘁ)ᘁ)ᘁ)ᘁ ≫ (g.iso Y).inv = (g.iso X).inv ≫ f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, g.naturality]

/-- The functors of the action: the generator of the group of order two acts by the double dual. -/
def functor (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    Fin 2 → C ⥤ C
  | 0 => 𝟭 C
  | 1 => doubleDualFunctor C

/-- The composition isomorphisms of the action: the square of the generator is the unit. -/
def compIso (g : canonicalFourthDual.Family C) :
    (a b : Fin 2) → (functor C b ⋙ functor C a ≅ functor C (a + b))
  | 0, 0 => Functor.leftUnitor (𝟭 C)
  | 0, 1 => Functor.rightUnitor (doubleDualFunctor C)
  | 1, 0 => Functor.leftUnitor (doubleDualFunctor C)
  | 1, 1 => squareIso g

end

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The canonical isomorphism at a double dual is the double dual of the canonical isomorphism. -/
theorem iso_doubleDual (g : canonicalFourthDual.FamilyOver k C) (X : C) :
    (g.iso ((Xᘁ : C)ᘁ : C)).hom = rightAdjointMate (rightAdjointMate (g.iso X).hom) := by
  have h (Y : C) : (g.iso (Yᘁ : C)).hom ≫ rightAdjointMate (g.iso Y).hom = 𝟙 (Yᘁ : C) :=
    comp_rightAdjointMate_eq_id k g.naturality g.simple Y
  have h' : rightAdjointMate (rightAdjointMate (g.iso X).hom) ≫
      rightAdjointMate (g.iso (Xᘁ : C)).hom = 𝟙 ((Xᘁ : C)ᘁ : C) := by
    rw [← comp_rightAdjointMate, h, rightAdjointMate_id]
  have hi : rightAdjointMate (g.iso (Xᘁ : C)).hom ≫ rightAdjointMate (g.iso (Xᘁ : C)).inv =
      𝟙 _ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  rw [← Category.comp_id (g.iso ((Xᘁ : C)ᘁ : C)).hom, ← hi, ← Category.assoc, h, ← h',
    Category.assoc, hi, Category.comp_id]

/-- The functors of the action are equivalences. -/
theorem isEquivalence_functor (g : canonicalFourthDual.Family C) :
    (a : Fin 2) → (functor C a).IsEquivalence
  | 0 => inferInstanceAs (𝟭 C).IsEquivalence
  | 1 => Functor.IsEquivalence.mk' (doubleDualFunctor C) (squareIso g).symm (squareIso g)

include k in
/-- The composition isomorphisms are associative. -/
theorem compIso_assoc (g : canonicalFourthDual.Family C) (X : C) : (a b c : Fin 2) →
    (compIso g a b).hom.app ((functor C c).obj X) ≫ (compIso g (a + b) c).hom.app X =
      (functor C a).map ((compIso g b c).hom.app X) ≫ (compIso g a (b + c)).hom.app X ≫
        eqToHom (congrArg (fun m => (functor C m).obj X) (add_assoc a b c).symm)
  | 0, 0, 0 => by
    change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
    simp
  | 0, 0, 1 | 0, 1, 0 => by
    let Y := (doubleDualFunctor C).obj X
    change 𝟙 Y ≫ 𝟙 Y = 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y
    simp
  | 0, 1, 1 => by
    change 𝟙 _ ≫ (squareIso g).hom.app X = (squareIso g).hom.app X ≫ 𝟙 X ≫ 𝟙 X
    simp
  | 1, 0, 0 => by
    change 𝟙 _ ≫ 𝟙 _ = (doubleDualFunctor C).map (𝟙 X) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  | 1, 0, 1 => by
    change 𝟙 _ ≫ (squareIso g).hom.app X =
      (doubleDualFunctor C).map (𝟙 ((doubleDualFunctor C).obj X)) ≫ (squareIso g).hom.app X ≫ 𝟙 X
    simp
  | 1, 1, 0 => by
    change (squareIso g).hom.app X ≫ 𝟙 X =
      (doubleDualFunctor C).map (𝟙 ((doubleDualFunctor C).obj X)) ≫ (squareIso g).hom.app X ≫ 𝟙 X
    simp
  | 1, 1, 1 => by
    change (squareIso g).hom.app ((doubleDualFunctor C).obj X) ≫ 𝟙 _ =
      (doubleDualFunctor C).map ((squareIso g).hom.app X) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, Category.comp_id]
    change (g.iso ((Xᘁ : C)ᘁ : C)).inv = rightAdjointMate (rightAdjointMate (g.iso X).inv)
    refine ((Iso.hom_comp_eq_id _).1 ?_).symm
    rw [iso_doubleDual k, ← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id, rightAdjointMate_id]

variable {k} in
/-- The canonical action of the group of order two on a fusion category: the generator acts by the
double dual, and its square is identified with the identity functor by the canonical isomorphism
with the fourth dual. -/
def action (g : canonicalFourthDual.Family C) :
    CategoryGroupAction (Multiplicative (ZMod 2)) C where
  F a := functor C a.toAdd
  isEquivalence a := isEquivalence_functor g a.toAdd
  γ a b := compIso g a.toAdd b.toAdd
  assoc a b c X := compIso_assoc k g X a.toAdd b.toAdd c.toAdd

variable {k} {g : canonicalFourthDual.Family C}

/-- The isomorphisms that make the object `V` of an object `(V, ψ)` of the pivotal cover
equivariant: the one of the generator is the inverse of `ψ`. -/
def structureIso (X : PivotalCover.Obj g) : (a : Fin 2) → ((functor C a).obj X.obj ≅ X.obj)
  | 0 => Iso.refl X.obj
  | 1 => X.iso.symm

/-- The isomorphisms of an object of the pivotal cover are compatible with the composition
isomorphisms of the action. -/
theorem structureIso_comm (X : PivotalCover.Obj g) : (a b : Fin 2) →
    (compIso g a b).hom.app X.obj ≫ (structureIso X (a + b)).hom =
      (functor C a).map (structureIso X b).hom ≫ (structureIso X a).hom
  | 0, 0 => rfl
  | 0, 1 => by
    change 𝟙 _ ≫ X.iso.inv = X.iso.inv ≫ 𝟙 _
    simp
  | 1, 0 => by
    change 𝟙 _ ≫ X.iso.inv = (doubleDualFunctor C).map (𝟙 X.obj) ≫ X.iso.inv
    rw [CategoryTheory.Functor.map_id]
    rfl
  | 1, 1 => by
    change (g.iso X.obj).inv ≫ 𝟙 _ = rightAdjointMate (rightAdjointMate X.iso.inv) ≫ X.iso.inv
    rw [Category.comp_id]
    refine ((Iso.hom_comp_eq_id _).1 ?_).symm
    rw [← X.comp_eq, Category.assoc, ← Category.assoc (rightAdjointMate _),
      ← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
      rightAdjointMate_id, Category.id_comp, Iso.hom_inv_id]

/-- A morphism of the pivotal cover commutes with the isomorphisms of its source and its
target. -/
theorem structureIso_naturality {X Y : PivotalCover.Obj g} (f : X ⟶ Y) : (a : Fin 2) →
    (structureIso X a).hom ≫ f.1 = (functor C a).map f.1 ≫ (structureIso Y a).hom
  | 0 => (Category.id_comp _).trans (Category.comp_id _).symm
  | 1 => by
    change X.iso.inv ≫ f.1 = rightAdjointMate (rightAdjointMate f.1) ≫ Y.iso.inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← f.2, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (k g) in
/-- The functor from the pivotal cover to the equivariant objects, which keeps the underlying
objects and morphisms. -/
def toEquivariant : PivotalCover.Obj g ⥤ EquivariantObject (action (k := k) g) where
  obj X := ⟨X.obj, fun a => structureIso X a.toAdd, fun a b => structureIso_comm X a.toAdd b.toAdd⟩
  map f := ⟨f.1, fun a => structureIso_naturality f a.toAdd⟩

/-- An equivariant object `V` comes from the object `(V, ψ)` of the pivotal cover, where `ψ` is the
inverse of the isomorphism of the generator. -/
theorem essSurj_toEquivariant : (toEquivariant k g).EssSurj where
  mem_essImage := fun ⟨V, u, h⟩ => by
    obtain ⟨v, hv⟩ : ∃ v : V ≅ V, v = u 1 := ⟨u 1, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ((Vᘁ : C)ᘁ : C) ≅ V, w = u (Multiplicative.ofAdd 1) := ⟨_, rfl⟩
    have h₀ : 𝟙 V ≫ v.hom = v.hom ≫ v.hom := hv ▸ h 1 1
    have h₁ : (g.iso V).inv ≫ v.hom = rightAdjointMate (rightAdjointMate w.hom) ≫ w.hom := by
      subst hv hw
      exact h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    rw [cancel_mono] at h₀
    rw [← h₀, Category.comp_id] at h₁
    have h₂ : w.inv ≫ rightAdjointMate (rightAdjointMate w.inv) = (g.iso V).hom := by
      refine (Iso.comp_inv_eq_id _).1 ?_
      rw [h₁, Category.assoc, ← Category.assoc (rightAdjointMate _), ← comp_rightAdjointMate,
        ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id, rightAdjointMate_id,
        Category.id_comp, Iso.inv_hom_id]
    have hu : (a : Fin 2) → structureIso (g := g) ⟨V, w.symm, h₂⟩ a = u (Multiplicative.ofAdd a)
      | 0 => (Iso.ext h₀).trans hv
      | 1 => w.symm_symm_eq.trans hw
    obtain rfl : (fun a : Multiplicative (ZMod 2) =>
        structureIso (g := g) ⟨V, w.symm, h₂⟩ a.toAdd) = u :=
      funext fun a => hu a.toAdd
    exact ⟨⟨V, w.symm, h₂⟩, ⟨Iso.refl _⟩⟩

/-- The pivotal cover of a fusion category is the category of equivariant objects of the canonical
action of the group of order two. -/
theorem isEquivalence_toEquivariant :
    (toEquivariant k (canonicalFourthDual.family k C) :
      (PivotalCover k C).1 ⥤ _).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg EquivariantObject.Hom.hom h)⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨(f : X.obj ⟶ Y.obj), h⟩ := f
    have h : X.iso.inv ≫ f = rightAdjointMate (rightAdjointMate f) ≫ Y.iso.inv :=
      h (Multiplicative.ofAdd 1)
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h
    exact ⟨⟨f, h⟩, rfl⟩⟩
  essSurj := essSurj_toEquivariant

end Checks.SphericalEquivariantization
