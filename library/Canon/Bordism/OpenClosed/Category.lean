/-
The open-closed cobordism category.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.Glue
import Canon.Lemmas.OpenClosedBordism.CylinderUnit
import Canon.Lemmas.OpenClosedBordism.Equiv
import Canon.Lemmas.OpenClosedBordism.GluingAssoc
import Canon.Lemmas.OpenClosedBordism.GluingUnique
import Mathlib.CategoryTheory.Category.Basic

/-!
# The open-closed cobordism category

Compact oriented one-manifolds are the objects of a category whose morphisms from `X` to `Y` are
the classes of open-closed cobordisms from `X` to `Y` under `OpenClosedBordism.Equiv`. Two
morphisms are composed by gluing, and the identity of `X` is the class of the cylinder.

## Main definitions

* `OpenClosedBordism.Hom X Y`: the classes of cobordisms from `X` to `Y`.
* `OpenClosedBordism.Hom.mk W`: the class of `W`.
* `OpenClosedBordism.Hom.IsComp f g h`: some gluing of representatives of `f` and `g` lies in `h`.
* `CompactOrientedCurve.category`: the category.
-/

open CategoryTheory

noncomputable section

namespace OpenClosedBordism

variable {X Y Z T : CompactOrientedCurve}

/-- Equivalence of cobordisms from `X` to `Y`, as a setoid. -/
def setoid (X Y : CompactOrientedCurve) : Setoid (OpenClosedBordism X Y) :=
  ⟨OpenClosedBordism.Equiv, equivalence_equiv X Y⟩

/-- The classes of open-closed cobordisms from `X` to `Y` under `OpenClosedBordism.Equiv`.

See more: lauda-pfeiffer-open-closed-strings p.14, lauda-pfeiffer-open-closed-strings p.15
Convention: open-closed cobordisms are those of Definition 3.2 with one colour, `S` a single point, so there is no colouring for equivalences to preserve; `X` and `Y` are any compact oriented one-manifolds. -/
def Hom (X Y : CompactOrientedCurve) : Type 1 :=
  Quotient (setoid X Y)

namespace Hom

/-- The class of a cobordism. -/
def mk (W : OpenClosedBordism X Y) : Hom X Y :=
  Quotient.mk (setoid X Y) W

/-- Every class is the class of a cobordism. -/
theorem exists_rep (f : Hom X Y) : ∃ W : OpenClosedBordism X Y, mk W = f :=
  Quotient.exists_rep f

/-- Two cobordisms have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {W W' : OpenClosedBordism X Y} : mk W = mk W' ↔ W.Equiv W' :=
  Quotient.eq

/-- The class `h` is a composite of `f` and `g`: some cobordism in `h` is a gluing of one in `f`
and one in `g`. -/
def IsComp (f : Hom X Y) (g : Hom Y Z) (h : Hom X Z) : Prop :=
  ∃ (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z) (V : OpenClosedBordism X Z)
    (j₁ : W₁.carrier → V.carrier) (j₂ : W₂.carrier → V.carrier),
    mk W₁ = f ∧ mk W₂ = g ∧ mk V = h ∧ IsGluing W₁ W₂ V j₁ j₂

/-- Two composable classes have exactly one composite. -/
theorem existsUnique_isComp (f : Hom X Y) (g : Hom Y Z) : ∃! h : Hom X Z, IsComp f g h := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  refine ⟨mk (glue W₁ W₂), ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, isGluing_glue W₁ W₂⟩, ?_⟩
  rintro _ ⟨W₁', W₂', V, j₁, j₂, h₁, h₂, rfl, hV⟩
  exact Quotient.sound
    (hV.equiv_of_equiv (isGluing_glue W₁ W₂) (Quotient.exact h₁) (Quotient.exact h₂))

/-- The composite of two classes: the class of the gluings of their members. -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Exists.choose (existsUnique_isComp f g)

/-- A composite of two classes is their composite. -/
theorem comp_eq_of_isComp {f : Hom X Y} {g : Hom Y Z} {h : Hom X Z} (H : IsComp f g h) :
    f.comp g = h :=
  ((Exists.choose_spec (existsUnique_isComp f g)).2 h H).symm

/-- The composite of the classes of two cobordisms is the class of every gluing of them. -/
theorem mk_comp_mk {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) : (mk W₁).comp (mk W₂) = mk V :=
  comp_eq_of_isComp ⟨W₁, W₂, V, j₁, j₂, rfl, rfl, rfl, h⟩

/-- The identity of `X`: the class of the cylinder. -/
def id (X : CompactOrientedCurve) : Hom X X :=
  mk (cylinder X)

/-- The class of the cylinder over the source is a left unit. -/
theorem id_comp (f : Hom X Y) : (id X).comp f = f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self W
  exact mk_comp_mk h

/-- The class of the cylinder over the target is a right unit. -/
theorem comp_id (f : Hom X Y) : f.comp (id Y) = f := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder W
  exact mk_comp_mk h

/-- Composition of classes is associative. -/
theorem comp_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  obtain ⟨W₃, rfl⟩ := exists_rep h
  rw [mk_comp_mk (isGluing_glue W₁ W₂), mk_comp_mk (isGluing_glue W₂ W₃),
    mk_comp_mk (isGluing_glue (glue W₁ W₂) W₃),
    mk_comp_mk (exists_isGluing_glue_glue W₁ W₂ W₃).choose_spec.choose_spec]

end Hom

end OpenClosedBordism

/-- The open-closed cobordism category on all compact oriented one-manifolds: the morphisms from
`X` to `Y` are the classes of open-closed cobordisms from `X` to `Y`, composed by gluing along
the common end, and the identity of `X` is the class of the cylinder `[0, 1] × X`.

See more: lauda-pfeiffer-open-closed-strings p.16, lauda-pfeiffer-open-closed-strings p.15, moore-segal-dbranes-ktheory-2d-tft p.6
Convention: one boundary label, `S = {*}` as in `2Cob^ext`, so no colours on ends or free boundary; all one-manifolds, of which the sequences are a skeleton; `f ≫ g` glues `f` before `g`; disjoint union is a separate instance. -/
instance CompactOrientedCurve.category : Category.{1} CompactOrientedCurve where
  Hom := OpenClosedBordism.Hom
  id := OpenClosedBordism.Hom.id
  comp := OpenClosedBordism.Hom.comp
  id_comp := OpenClosedBordism.Hom.id_comp
  comp_id := OpenClosedBordism.Hom.comp_id
  assoc := OpenClosedBordism.Hom.comp_assoc
