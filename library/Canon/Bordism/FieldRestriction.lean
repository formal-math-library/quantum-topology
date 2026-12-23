/-
The closed manifolds and bordisms that carry the fields of a field theory, the maps along which
fields are restricted, and restriction of fields along them.
-/
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Glue
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Restriction of fields

In a field theory of dimension `m + 1` every closed `m`-manifold and every bordism between two
of them carries fields.  A field on a bordism restricts to the two ends of the bordism, a field
on a glued bordism restricts to the two pieces, and a diffeomorphism carries the fields of one
manifold to the fields of the other.  A system of fields is given here as a functor `F` to the
category of categories from the opposite of the category `Unoriented.BordismB.Restriction m`,
whose objects are the closed `m`-manifolds and the bordisms between them and whose morphisms
are the composites of the inclusions of ends, the inclusions of the pieces of a glued bordism
and the diffeomorphisms: `F` of a manifold is the category of the fields on that manifold,
whose morphisms are the symmetries of the fields, and `F` of a map restricts fields along it.

## Main definitions

* `Unoriented.BordismB.Domain m`: the closed `m`-manifolds and the bordisms between them, with
  all maps between their sets of points.
* `Unoriented.BordismB.Domain.restrictionMaps m`: the maps along which fields are restricted,
  the composites of those of `Unoriented.BordismB.Domain.basicRestrictionMaps m`.
* `Unoriented.BordismB.Restriction m`: the category of the closed manifolds and the bordisms
  with these maps.
* `Unoriented.BordismB.restrictFields F f`: the restriction of fields along `f`, as a functor.
* `Unoriented.BordismB.inEndHom X`, `Unoriented.BordismB.outEndHom X`: the inclusions of the
  two ends into a bordism, as morphisms of `Restriction m`.
* `Unoriented.BordismB.glueLeftHom X X'`, `Unoriented.BordismB.glueRightHom X X'`: the
  inclusions of two composable bordisms into their glue, as morphisms of `Restriction m`.

## Main results

* `Unoriented.BordismB.restrictFields_glue_comm`: restricting a field on the glued bordism to
  the first piece and then to its outgoing end is the same as restricting it to the second
  piece and then to its incoming end.
-/

universe v u

open CategoryTheory Opposite

open scoped Manifold ContDiff

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ} {Y₀ Y₁ Y₂ : ClosedManifold m}

/-- The manifolds that carry the fields of a field theory of dimension `m + 1`: a closed
`m`-manifold, or a bordism between two closed `m`-manifolds. -/
def Domain (m : ℕ) : Type 1 :=
  ClosedManifold m ⊕ (Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁)

/-- A closed manifold, as a manifold that carries fields. -/
abbrev ClosedManifold.toDomain (Y : ClosedManifold m) : Domain m :=
  Sum.inl Y

/-- A bordism, as a manifold that carries fields. -/
abbrev toDomain (X : BordismB Y₀ Y₁) : Domain m :=
  Sum.inr ⟨Y₀, Y₁, X⟩

namespace Domain

/-- The set of points of a closed manifold or of a bordism. -/
abbrev carrier : Domain m → Type
  | .inl Y => Y.carrier
  | .inr X => X.2.2.carrier

/-- The closed manifolds and the bordisms, with all maps between their sets of points. -/
instance : Category (Domain m) where
  Hom A B := A.carrier → B.carrier
  id _ := id
  comp f g := g ∘ f

/-- The basic maps along which fields are restricted:

* the inclusions of the incoming and of the outgoing end into a bordism,
* the inclusions of two composable bordisms into their glue,
* the diffeomorphisms between two closed manifolds and between two bordisms. -/
def basicRestrictionMaps (m : ℕ) : MorphismProperty (Domain m) :=
  MorphismProperty.ofHoms
      (X := fun X : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁ => X.1.toDomain)
      (Y := fun X => X.2.2.toDomain) (fun X => ⇑X.2.2.inEnd) ⊔
    MorphismProperty.ofHoms
      (X := fun X : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁ => X.2.1.toDomain)
      (Y := fun X => X.2.2.toDomain) (fun X => ⇑X.2.2.outEnd) ⊔
    MorphismProperty.ofHoms
      (X := fun P : Σ (Y₀ Y₁ Y₂ : ClosedManifold m) (_ : BordismB Y₀ Y₁), BordismB Y₁ Y₂ =>
        P.2.2.2.1.toDomain)
      (Y := fun P => (glue P.2.2.2.1 P.2.2.2.2).toDomain)
      (fun P => glueInl P.2.2.2.1 P.2.2.2.2) ⊔
    MorphismProperty.ofHoms
      (X := fun P : Σ (Y₀ Y₁ Y₂ : ClosedManifold m) (_ : BordismB Y₀ Y₁), BordismB Y₁ Y₂ =>
        P.2.2.2.2.toDomain)
      (Y := fun P => (glue P.2.2.2.1 P.2.2.2.2).toDomain)
      (fun P => glueInr P.2.2.2.1 P.2.2.2.2) ⊔
    MorphismProperty.ofHoms
      (X := fun e : Σ Y Y' : ClosedManifold m, Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier =>
        e.1.toDomain)
      (Y := fun e => e.2.1.toDomain) (fun e => ⇑e.2.2) ⊔
    MorphismProperty.ofHoms
      (X := fun e : Σ X X' : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁,
          X.2.2.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.2.2.carrier => e.1.2.2.toDomain)
      (Y := fun e => e.2.1.2.2.toDomain) (fun e => ⇑e.2.2)

/-- The maps along which fields are restricted: the identities, the basic maps and the
composites of basic maps. -/
def restrictionMaps (m : ℕ) : MorphismProperty (Domain m) :=
  (basicRestrictionMaps m).multiplicativeClosure

instance (m : ℕ) : (restrictionMaps m).IsMultiplicative :=
  inferInstanceAs (MorphismProperty.multiplicativeClosure _).IsMultiplicative

/-- A basic map is a map along which fields are restricted. -/
theorem restrictionMaps_of_basic {A B : Domain m} {f : A ⟶ B} (h : basicRestrictionMaps m f) :
    restrictionMaps m f :=
  .of f h

end Domain

/-- The category of the closed `m`-manifolds and the bordisms between them whose morphisms are
the maps along which fields are restricted (`Unoriented.BordismB.Domain.restrictionMaps`). -/
abbrev Restriction (m : ℕ) : Type 1 :=
  WideSubcategory (Domain.restrictionMaps m)

/-- A closed manifold, as an object of the category of the maps along which fields are
restricted. -/
abbrev ClosedManifold.toRestriction (Y : ClosedManifold m) : Restriction m :=
  ⟨Y.toDomain⟩

/-- A bordism, as an object of the category of the maps along which fields are restricted. -/
abbrev toRestriction (X : BordismB Y₀ Y₁) : Restriction m :=
  ⟨X.toDomain⟩

/-- The restriction of the fields of the system `F` along a map `f` from `A` to `B`: the
functor from the fields on `B` to the fields on `A` that `F` assigns to `f`. -/
def restrictFields (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) {A B : Restriction m} (f : A ⟶ B) :
    F.obj (op B) ⥤ F.obj (op A) :=
  (F.map f.op).toFunctor

/-- Restricting along a composite map is restricting twice. -/
theorem restrictFields_comp (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) {A B C : Restriction m}
    (f : A ⟶ B) (g : B ⟶ C) :
    restrictFields F (f ≫ g) = restrictFields F g ⋙ restrictFields F f := by
  simp only [restrictFields, op_comp, F.map_comp]
  rfl

/-- The inclusion of the incoming end into a bordism, a map along which fields are
restricted. -/
def inEndHom (X : BordismB Y₀ Y₁) : Y₀.toRestriction ⟶ X.toRestriction :=
  ⟨(X.inEnd : Y₀.toDomain ⟶ X.toDomain),
    Domain.restrictionMaps_of_basic (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (MorphismProperty.ofHoms.mk
        (⟨Y₀, Y₁, X⟩ : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁)))))))⟩

/-- The inclusion of the outgoing end into a bordism, a map along which fields are
restricted. -/
def outEndHom (X : BordismB Y₀ Y₁) : Y₁.toRestriction ⟶ X.toRestriction :=
  ⟨(X.outEnd : Y₁.toDomain ⟶ X.toDomain),
    Domain.restrictionMaps_of_basic (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (MorphismProperty.ofHoms.mk
        (⟨Y₀, Y₁, X⟩ : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁)))))))⟩

/-- The inclusion of the first of two composable bordisms into their glue, a map along which
fields are restricted. -/
def glueLeftHom (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    X.toRestriction ⟶ (glue X X').toRestriction :=
  ⟨(glueInl X X' : X.toDomain ⟶ (glue X X').toDomain),
    Domain.restrictionMaps_of_basic (Or.inl (Or.inl (Or.inl (Or.inr
      (MorphismProperty.ofHoms.mk (⟨Y₀, Y₁, Y₂, X, X'⟩ :
        Σ (Y₀ Y₁ Y₂ : ClosedManifold m) (_ : BordismB Y₀ Y₁), BordismB Y₁ Y₂))))))⟩

/-- The inclusion of the second of two composable bordisms into their glue, a map along which
fields are restricted. -/
def glueRightHom (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    X'.toRestriction ⟶ (glue X X').toRestriction :=
  ⟨(glueInr X X' : X'.toDomain ⟶ (glue X X').toDomain),
    Domain.restrictionMaps_of_basic (Or.inl (Or.inl (Or.inr
      (MorphismProperty.ofHoms.mk (⟨Y₀, Y₁, Y₂, X, X'⟩ :
        Σ (Y₀ Y₁ Y₂ : ClosedManifold m) (_ : BordismB Y₀ Y₁), BordismB Y₁ Y₂)))))⟩

/-- In the glued bordism, the outgoing end of the first piece is the incoming end of the
second. -/
theorem outEndHom_comp_glueLeftHom (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    X.outEndHom ≫ glueLeftHom X X' = X'.inEndHom ≫ glueRightHom X X' :=
  WideSubcategory.hom_ext _ (funext fun y => GluedSpace.inl_seam y)

/-- Restricting a field on the glued bordism to the first piece and then to its outgoing end is
the same as restricting it to the second piece and then to its incoming end. -/
theorem restrictFields_glue_comm (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂) :
    restrictFields F (glueLeftHom X X') ⋙ restrictFields F X.outEndHom =
      restrictFields F (glueRightHom X X') ⋙ restrictFields F X'.inEndHom := by
  rw [← restrictFields_comp, ← restrictFields_comp, outEndHom_comp_glueLeftHom]

end BordismB

end Unoriented
