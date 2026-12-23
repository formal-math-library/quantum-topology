/-
The symmetric monoidal category of extended spin surfaces and extended spin bordisms.
-/
import Canon.Lemmas.Bordism.SpinTheory.Category
import Canon.Published2.ExtendedSurface.Monoidal

/-!
# The category of extended spin bordisms

The extended spin surfaces and the classes of extended spin bordisms form a symmetric monoidal
category.  A morphism is a class of spin bordisms together with a weight, so it is a morphism of the
spin bordism category and one of the category of extended surfaces with the same bordisms, and the
laws are those of these two categories.

## Main definitions

* `BordismB.ExtendedSpinBordism.category`, `BordismB.ExtendedSpinBordism.monoidalCategory` and
  `BordismB.ExtendedSpinBordism.symmetricCategory`.
* `BordismB.ExtendedSpinBordism.Hom.of W`: the class of the extended spin bordism `W`.

## Implementation notes

The structures are definitions and not instances, like those for extended surfaces.
-/

open CategoryTheory MonoidalCategory Manifold
open Published2.ExtendedSurface (IsIsomorphism)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The disjoint union of two extended spin surfaces. -/
def ExtendedSpinSurface.union (S T : ExtendedSpinSurface) : ExtendedSpinSurface :=
  ⟨S.toExtendedSurface.sum T.toExtendedSurface, (S.toSpinSurface.union T.toSpinSurface).spin⟩

namespace ExtendedSpinBordism

variable {S T U S' T' : ExtendedSpinSurface}

/-- A **class of extended spin bordisms** from `S` to `T`: a class of spin bordisms and one of
extended bordisms, with the same bordisms underneath. -/
@[ext]
structure Hom (S T : ExtendedSpinSurface) where
  /-- The class of spin bordisms. -/
  spin : SpinBordism.Hom S.toSpinSurface T.toSpinSurface
  /-- The class of extended bordisms, which has the weight. -/
  extended : Published2.ExtendedSurface.Hom S.toExtendedSurface T.toExtendedSurface
  toBordism_eq : spin.toBordism = extended.bordism

namespace Hom

/-- The class of an extended spin bordism. -/
def of (W : ExtendedSpinBordism S T) : Hom S T :=
  ⟨.mk W.toSpinBordism, .of W.toExtendedBordismB, rfl⟩

/-- Every class is the class of an extended spin bordism. -/
theorem exists_rep (f : Hom S T) : ∃ W, of W = f := by
  obtain ⟨W, hW⟩ := f.spin.exists_rep
  exact ⟨.ofSpinBordism W f.extended.weight, Hom.ext hW (Published2.ExtendedSurface.Hom.ext
    ((congrArg SpinBordism.Hom.toBordism hW).trans f.toBordism_eq) rfl)⟩

/-- The composite of two classes, by gluing. -/
def comp (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f.spin.comp g.spin, f.extended.comp g.extended, (SpinBordism.Hom.toBordism_comp _ _).trans
    (congrArg₂ BordismB.Hom.comp f.toBordism_eq g.toBordism_eq)⟩

/-- The disjoint union of two classes. -/
def tensor (f : Hom S T) (g : Hom S' T') : Hom (S.union S') (T.union T') :=
  ⟨f.spin.tensor g.spin, f.extended.tensor g.extended, (SpinBordism.Hom.toBordism_tensor _ _).trans
    (congrArg₂ BordismB.Hom.tensor f.toBordism_eq g.toBordism_eq)⟩

/-- The class of the mapping cylinder of a diffeomorphism, of weight zero. -/
def ofDiffeo (f : S.toSpinSurface.Diffeo T.toSpinSurface) : Hom S T :=
  ⟨.ofDiffeo f, .of (.mappingCylinder f.toDiffeomorph f.preserves), rfl⟩

end Hom

attribute [local instance] SpinBordism.category SpinBordism.monoidalCategory
  SpinBordism.symmetricCategory Published2.ExtendedSurface.category
  Published2.ExtendedSurface.monoidalCategory Published2.ExtendedSurface.symmetricCategory

/-- The **category of extended spin surfaces**: the morphisms are the classes of extended spin
bordisms, composed by gluing; the identity is the class of the product cylinder of weight zero. -/
@[instance_reducible]
def category : Category ExtendedSpinSurface where
  Hom := Hom
  id S := ⟨𝟙 S.toSpinSurface, 𝟙 S.toExtendedSurface, rfl⟩
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp (obj := SpinSurface) f.spin)
    (Category.id_comp (obj := ExtendedSurface) f.extended)
  comp_id f := Hom.ext (Category.comp_id (obj := SpinSurface) f.spin)
    (Category.comp_id (obj := ExtendedSurface) f.extended)
  assoc f g h := Hom.ext (Category.assoc (obj := SpinSurface) f.spin g.spin h.spin)
    (Category.assoc (obj := ExtendedSurface) f.extended g.extended h.extended)

attribute [local instance] category

/-- The isomorphism given by a diffeomorphism that carries the spin structures and the Lagrangian
subspaces. -/
def isoOfDiffeo (f : S.toSpinSurface.Diffeo T.toSpinSurface)
    (h : IsIsomorphism S.toExtendedSurface T.toExtendedSurface f.toDiffeomorph.toHomeomorph) :
    S ≅ T where
  hom := Hom.ofDiffeo f
  inv := Hom.ofDiffeo f.symm
  hom_inv_id := Hom.ext (SpinBordism.isoOfDiffeo f).hom_inv_id
    (Published2.ExtendedSurface.isoOfDiffeo f.toDiffeomorph h).hom_inv_id
  inv_hom_id := Hom.ext (SpinBordism.isoOfDiffeo f).inv_hom_id
    (Published2.ExtendedSurface.isoOfDiffeo f.toDiffeomorph h).inv_hom_id

/-- The **monoidal structure of the category of extended spin surfaces**: the disjoint union, with
the direct sum of the Lagrangian subspaces and the sum of the weights. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory ExtendedSpinSurface where
  tensorObj := ExtendedSpinSurface.union
  whiskerLeft S _ _ f := Hom.tensor (𝟙 S) f
  whiskerRight f S := Hom.tensor f (𝟙 S)
  tensorHom f g := Hom.tensor f g
  tensorUnit := ExtendedSpinSurface.empty
  associator S T U := isoOfDiffeo (S := (S.union T).union U) (T := S.union (T.union U))
    (.sumAssoc S.toSpinSurface T.toSpinSurface U.toSpinSurface)
    (Published2.ExtendedSurface.isIsomorphism_sumAssoc _ _ _)
  leftUnitor S := isoOfDiffeo (S := ExtendedSpinSurface.empty.union S) (.emptySum S.toSpinSurface)
    (Published2.ExtendedSurface.isIsomorphism_emptySum _)
  rightUnitor S := isoOfDiffeo (S := S.union ExtendedSpinSurface.empty) (.sumEmpty S.toSpinSurface)
    (Published2.ExtendedSurface.isIsomorphism_sumEmpty _)
  tensorHom_def f g := Hom.ext (tensorHom_def (C := SpinSurface) f.spin g.spin)
    (tensorHom_def (C := ExtendedSurface) f.extended g.extended)
  id_tensorHom_id S T := Hom.ext
    (id_tensorHom_id (C := SpinSurface) S.toSpinSurface T.toSpinSurface)
    (id_tensorHom_id (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.ext
    (tensorHom_comp_tensorHom (C := SpinSurface) f₁.spin f₂.spin g₁.spin g₂.spin)
    (tensorHom_comp_tensorHom (C := ExtendedSurface) f₁.extended f₂.extended g₁.extended
      g₂.extended)
  whiskerLeft_id S T := Hom.ext (whiskerLeft_id (C := SpinSurface) S.toSpinSurface T.toSpinSurface)
    (whiskerLeft_id (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface)
  id_whiskerRight S T := Hom.ext
    (id_whiskerRight (C := SpinSurface) S.toSpinSurface T.toSpinSurface)
    (id_whiskerRight (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface)
  associator_naturality f g h := Hom.ext
    (associator_naturality (C := SpinSurface) f.spin g.spin h.spin)
    (associator_naturality (C := ExtendedSurface) f.extended g.extended h.extended)
  leftUnitor_naturality f := Hom.ext (leftUnitor_naturality (C := SpinSurface) f.spin)
    (leftUnitor_naturality (C := ExtendedSurface) f.extended)
  rightUnitor_naturality f := Hom.ext (rightUnitor_naturality (C := SpinSurface) f.spin)
    (rightUnitor_naturality (C := ExtendedSurface) f.extended)
  pentagon R S T U := Hom.ext (pentagon (C := SpinSurface) R.toSpinSurface S.toSpinSurface
    T.toSpinSurface U.toSpinSurface) (pentagon (C := ExtendedSurface) R.toExtendedSurface
      S.toExtendedSurface T.toExtendedSurface U.toExtendedSurface)
  triangle S T := Hom.ext (triangle (C := SpinSurface) S.toSpinSurface T.toSpinSurface)
    (triangle (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface)

attribute [local instance] monoidalCategory

/-- The **symmetry of the category of extended spin surfaces**: the exchange of the parts of a
disjoint union. -/
@[instance_reducible]
def symmetricCategory : SymmetricCategory ExtendedSpinSurface where
  braiding S T := isoOfDiffeo (S := S.union T) (T := T.union S)
    (.sumComm S.toSpinSurface T.toSpinSurface)
    (Published2.ExtendedSurface.isIsomorphism_sumComm _ _)
  braiding_naturality_right S _ _ f := Hom.ext
    (BraidedCategory.braiding_naturality_right (C := SpinSurface) S.toSpinSurface f.spin)
    (BraidedCategory.braiding_naturality_right (C := ExtendedSurface) S.toExtendedSurface
      f.extended)
  braiding_naturality_left f S := Hom.ext
    (BraidedCategory.braiding_naturality_left (C := SpinSurface) f.spin S.toSpinSurface)
    (BraidedCategory.braiding_naturality_left (C := ExtendedSurface) f.extended
      S.toExtendedSurface)
  hexagon_forward S T U := Hom.ext (BraidedCategory.hexagon_forward (C := SpinSurface)
    S.toSpinSurface T.toSpinSurface U.toSpinSurface) (BraidedCategory.hexagon_forward
      (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface U.toExtendedSurface)
  hexagon_reverse S T U := Hom.ext (BraidedCategory.hexagon_reverse (C := SpinSurface)
    S.toSpinSurface T.toSpinSurface U.toSpinSurface) (BraidedCategory.hexagon_reverse
      (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface U.toExtendedSurface)
  symmetry S T := Hom.ext
    (SymmetricCategory.symmetry (C := SpinSurface) S.toSpinSurface T.toSpinSurface)
    (SymmetricCategory.symmetry (C := ExtendedSurface) S.toExtendedSurface T.toExtendedSurface)

end ExtendedSpinBordism

end BordismB
