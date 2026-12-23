/-
The oriented bordism bicategory: manifolds, bordisms and classes of bordisms between bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue
import Canon.Lemmas.Bordism.Oriented.TwoClassTriangle
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The oriented bordism bicategory

Closed oriented manifolds, collared oriented bordisms between them and classes of oriented
bordisms with corners between those form a bicategory, in which all compositions are gluings
(Schommer-Pries, Proposition 3.13).

## Main definitions

* `Oriented.CobBicat m`: the objects, a copy of the closed oriented manifolds of dimension `m`.
* `Oriented.CobBicat.mapCyl p`: the invertible 2-morphism of an isomorphism of bordisms.
* `Oriented.CobBicat.bicategory`: the bicategory.

## Implementation notes

The type `BordismB.ClosedOrientedManifold m` already carries the category whose morphisms are
classes of bordisms, so the bicategory lives on a copy of it.
-/

open scoped Manifold ContDiff
open CategoryTheory Set

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

/-- The objects of the oriented bordism bicategory constructed from gluings: a copy of the type
of closed oriented manifolds of dimension `m`. -/
def CobBicat (m : ℕ) : Type 1 :=
  ClosedOrientedManifold m

namespace CobBicat

variable {m : ℕ}

/-- The closed oriented manifold of an object. -/
@[reducible]
def as (X : CobBicat m) : ClosedOrientedManifold m :=
  X

/-- The object of a closed oriented manifold. -/
@[reducible]
def of (M : ClosedOrientedManifold m) : CobBicat m :=
  M

/-- The 1-morphisms are the oriented bordisms, the identities are the cylinders, and the
composition is the gluing. -/
@[reducible]
def categoryStruct : CategoryStruct.{1} (CobBicat m) where
  Hom X Y := BordismB X.as Y.as
  id X := cylinder X.as
  comp f g := glue f g

attribute [local instance] categoryStruct

/-- The 2-morphisms are the classes of oriented bordisms between bordisms, composed by vertical
gluing. -/
@[reducible]
def homCategory (X Y : CobBicat m) : Category.{1} (X ⟶ Y) where
  Hom f g := TwoBordism.Class (M := X.as) (N := Y.as) f g
  id f := Class.id (M := X.as) (N := Y.as) f
  comp η θ := Class.vcomp η θ
  id_comp := Class.id_vcomp
  comp_id := Class.vcomp_id
  assoc := Class.vcomp_assoc

attribute [local instance] homCategory

/-- **The 2-morphism of an isomorphism of bordisms.**  An orientation-preserving diffeomorphism
`p` from `f` onto `g` which respects the collars near the boundary gives an invertible
2-morphism, the class of its mapping cylinder, whose inverse is that of `p.symm`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the ends of `f` and `g` are the same and `p` is the identity on them; diffeomorphisms of the ends are allowed in `Oriented.CobBicat.cell`. -/
def mapCyl {X Y : CobBicat m} {f g : X ⟶ Y}
    (p : CollarDiffeo (M := X.as) (N := Y.as) f g) : f ≅ g where
  hom := Class.ofDiffeo p
  inv := Class.ofDiffeo p.symm
  hom_inv_id := Class.vcomp_ofDiffeo_symm p
  inv_hom_id := Class.vcomp_ofDiffeo_symm' p

/-- **The oriented bordism bicategory** of dimensions `m`, `m + 1` and `m + 2`, before its
monoidal structure.  An object is a closed oriented manifold of dimension `m`, a 1-morphism is an
oriented bordism with its collars, not a class of such, and a 2-morphism is a class of oriented
bordisms with corners between two bordisms.  Bordisms compose by gluing along their collars, and
the identity of an object is its cylinder.  Classes compose vertically by gluing along the middle
bordism and horizontally by gluing along the cylinder over the middle object; whiskering is the
horizontal composition with the class of a cylinder.  The associator is the class of the mapping
cylinder of the isomorphism between the two iterated gluings that respects the three pieces, the
unitors are the classes of the mapping cylinders of the isomorphisms that push a glued cylinder
into the collar it is glued to.

See more: schommer-pries-thesis-2d-extended-tqft p.210
See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: a bordism carries its collars as data, so composition chooses none; `f ≫ g` is `f` followed by `g`; the source's `d` is `m + 2`. The unitors use the standard width `1` of the pushing; other widths give the same classes. -/
instance bicategory : Bicategory.{1, 1} (CobBicat m) where
  toCategoryStruct := categoryStruct
  homCategory := homCategory
  whiskerLeft {X Y Z} f {g h} η :=
    Class.hglue (Class.id (M := X.as) (N := Y.as) f) η
  whiskerRight {X Y Z} {f g} η h :=
    Class.hglue η (Class.id (M := Y.as) (N := Z.as) h)
  associator {W X Y Z} f g h :=
    mapCyl (assocDiffeo (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h)
  leftUnitor {X Y} f := mapCyl (leftUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos)
  rightUnitor {X Y} f := mapCyl (rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos)
  whiskerLeft_id f g := Class.hglue_id_id _ _
  whiskerLeft_comp {X Y Z} f g h i η θ := by
    change Class.hglue (Class.id (M := X.as) (N := Y.as) f) (Class.vcomp η θ) =
      Class.vcomp (Class.hglue (Class.id (M := X.as) (N := Y.as) f) η)
        (Class.hglue (Class.id (M := X.as) (N := Y.as) f) θ)
    rw [← Class.hglue_vcomp, Class.vcomp_id]
  id_whiskerLeft η :=
    Class.eq_vcomp_vcomp_ofDiffeo_symm (Class.hcomp_id_vcomp_leftUnitDiffeo η one_pos)
  comp_whiskerLeft {W X Y Z} f g h h' η := by
    have e := Class.hglue_hglue_vcomp_assoc (Class.id (M := W.as) (N := X.as) f)
      (Class.id (M := X.as) (N := Y.as) g) η
    rw [Class.hglue_id_id] at e
    exact Class.eq_vcomp_vcomp_ofDiffeo_symm e
  id_whiskerRight f g := Class.hglue_id_id _ _
  comp_whiskerRight {X Y Z} f g h η θ i := by
    change Class.hglue (Class.vcomp η θ) (Class.id (M := Y.as) (N := Z.as) i) =
      Class.vcomp (Class.hglue η (Class.id (M := Y.as) (N := Z.as) i))
        (Class.hglue θ (Class.id (M := Y.as) (N := Z.as) i))
    rw [← Class.hglue_vcomp, Class.vcomp_id]
  whiskerRight_id η :=
    Class.eq_vcomp_vcomp_ofDiffeo_symm (Class.hcomp_id_vcomp_rightUnitDiffeo η one_pos)
  whiskerRight_comp {W X Y Z} f f' η g h := by
    have e := Class.hglue_hglue_vcomp_assoc η (Class.id (M := X.as) (N := Y.as) g)
      (Class.id (M := Y.as) (N := Z.as) h)
    rw [Class.hglue_id_id] at e
    exact Class.eq_ofDiffeo_symm_vcomp_vcomp e
  whisker_assoc {W X Y Z} f g g' η h :=
    Class.eq_vcomp_vcomp_ofDiffeo_symm (Class.hglue_hglue_vcomp_assoc
      (Class.id (M := W.as) (N := X.as) f) η (Class.id (M := Y.as) (N := Z.as) h))
  whisker_exchange η θ := (Class.hglue_eq_vcomp' η θ).symm.trans (Class.hglue_eq_vcomp η θ)
  pentagon {V W X Y Z} f g h i := by
    change Class.vcomp
        (Class.hglue (Class.ofDiffeo
            (assocDiffeo (M := V.as) (N := W.as) (P := X.as) (Q := Y.as) f g h))
          (Class.id (M := Y.as) (N := Z.as) i))
        (Class.vcomp (Class.ofDiffeo (assocDiffeo f (glue g h) i))
          (Class.hglue (Class.id (M := V.as) (N := W.as) f)
            (Class.ofDiffeo (assocDiffeo g h i)))) =
      Class.vcomp (Class.ofDiffeo (assocDiffeo (glue f g) h i))
        (Class.ofDiffeo (assocDiffeo f g (glue h i)))
    rw [← Class.ofDiffeo_refl, ← Class.ofDiffeo_refl, Class.hglue_ofDiffeo, Class.hglue_ofDiffeo,
      Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo, pentagon_assocDiffeo]
  triangle f g := Class.triangle f g

section Cells

variable {X Y Z W : CobBicat m}

/-- The 1-morphisms of the oriented bordism bicategory are the oriented bordisms. -/
theorem hom_eq (X Y : CobBicat m) : (X ⟶ Y) = BordismB X.as Y.as :=
  rfl

/-- The identity 1-morphisms of the oriented bordism bicategory are the cylinders. -/
theorem id_eq (X : CobBicat m) : 𝟙 X = cylinder X.as :=
  rfl

/-- The composition of 1-morphisms of the oriented bordism bicategory is the gluing. -/
theorem comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = glue (M := X.as) (N := Y.as) (P := Z.as) f g :=
  rfl

/-- The 2-morphisms of the oriented bordism bicategory are the classes of oriented bordisms
between bordisms. -/
theorem hom₂_eq (f g : X ⟶ Y) : (f ⟶ g) = TwoBordism.Class (M := X.as) (N := Y.as) f g :=
  rfl

/-- The identity 2-morphisms of the oriented bordism bicategory are the classes of the
cylinders. -/
theorem id₂_eq (f : X ⟶ Y) : 𝟙 f = Class.id (M := X.as) (N := Y.as) f :=
  rfl

/-- The composition of 2-morphisms of the oriented bordism bicategory is the vertical
composition of classes. -/
theorem comp₂_eq {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) :
    η ≫ θ = Class.vcomp (M := X.as) (N := Y.as) η θ :=
  rfl

/-- Whiskering on the left is the horizontal composition with the class of the cylinder. -/
theorem whiskerLeft_eq (f : X ⟶ Y) {g h : Y ⟶ Z} (η : g ⟶ h) :
    Bicategory.whiskerLeft f η = Class.hglue (Class.id (M := X.as) (N := Y.as) f) η :=
  rfl

/-- Whiskering on the right is the horizontal composition with the class of the cylinder. -/
theorem whiskerRight_eq {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ Z) :
    Bicategory.whiskerRight η h = Class.hglue η (Class.id (M := Y.as) (N := Z.as) h) :=
  rfl

/-- The horizontal composite of two 2-morphisms, as the composite of the two whiskerings, is the
horizontal composite of the classes. -/
theorem whiskerRight_comp_whiskerLeft_eq {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (η : f ⟶ f')
    (θ : g ⟶ g') :
    Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' θ =
      Class.hglue (M := X.as) (N := Y.as) (P := Z.as) η θ :=
  (Class.hglue_eq_vcomp η θ).symm

/-- The associator is the class of the mapping cylinder of the associativity isomorphism of the
gluing. -/
theorem associator_hom_eq (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (Bicategory.associator f g h).hom =
      Class.ofDiffeo (assocDiffeo (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h) :=
  rfl

/-- The left unitor is the class of the mapping cylinder of the left unit isomorphism of the
gluing. -/
theorem leftUnitor_hom_eq (f : X ⟶ Y) :
    (Bicategory.leftUnitor f).hom =
      Class.ofDiffeo (leftUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos) :=
  rfl

/-- The right unitor is the class of the mapping cylinder of the right unit isomorphism of the
gluing. -/
theorem rightUnitor_hom_eq (f : X ⟶ Y) :
    (Bicategory.rightUnitor f).hom =
      Class.ofDiffeo (rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos) :=
  rfl

end Cells

end CobBicat

end

end Oriented
