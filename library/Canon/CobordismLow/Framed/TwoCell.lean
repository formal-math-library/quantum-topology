import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.VerticalComp
import Mathlib.CategoryTheory.EqToHom

/-!
# The categories of framed 1-bordisms

A 2-cell between framed 1-bordisms is an isomorphism-isotopy class of framed 2-bordisms. Gluing
along the common 1-bordism gives a vertical composition of classes, and framed 1-bordisms between
two objects with these classes form a category, in which identities are the cylinders.

## Main definitions

* `CobordismLow.FramedTwoCell M N`: the classes, with `CobordismLow.FramedTwoCell.mk`.
* `CobordismLow.FramedTwoCell.vcomp`: vertical composition of classes.
* `CobordismLow.FramedBordism.category`: the category of framed 1-bordisms between two objects.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

variable {X Y : FramedPoints} {M N P Q : FramedBordism X Y}

/-- Isomorphism-isotopy of framed 2-bordisms, as a setoid. -/
def FramedTwoBordism.setoid (M N : FramedBordism X Y) : Setoid (FramedTwoBordism M N) :=
  ⟨IsEquivalent, equivalence_isEquivalent⟩

/-- A 2-cell of the framed bordism bicategory from `M` to `N`: an isomorphism-isotopy class of
framed 2-bordisms.

See more: pstragowski-dualizable-objects-bicategories p.60
-/
def FramedTwoCell (M N : FramedBordism X Y) : Type :=
  Quotient (FramedTwoBordism.setoid M N)

namespace FramedTwoCell

/-- The class of a framed 2-bordism. -/
def mk (S : FramedTwoBordism M N) : FramedTwoCell M N :=
  Quotient.mk (FramedTwoBordism.setoid M N) S

/-- Two framed 2-bordisms have one class exactly when they are equivalent. -/
theorem mk_eq_mk_iff {S T : FramedTwoBordism M N} : mk S = mk T ↔ S.IsEquivalent T :=
  Quotient.eq (r := FramedTwoBordism.setoid M N)

/-- Each class has a representative. -/
theorem exists_rep (x : FramedTwoCell M N) : ∃ S, mk S = x :=
  Quotient.exists_rep x

/-- Vertical composition: the class of a vertical composite of representatives. It does not
depend on the representatives or on the composite, by `vcomp_mk`.

See more: pstragowski-dualizable-objects-bicategories p.60
-/
def vcomp (x : FramedTwoCell M N) (y : FramedTwoCell N P) : FramedTwoCell M P :=
  mk (FramedTwoBordism.exists_isVertComp x.exists_rep.choose y.exists_rep.choose).choose

/-- Vertical composition is computed by any composite of any representatives. -/
theorem vcomp_mk {S : FramedTwoBordism M N} {T : FramedTwoBordism N P}
    {U : FramedTwoBordism M P} (h : S.IsVertComp T U) : (mk S).vcomp (mk T) = mk U :=
  mk_eq_mk_iff.2 (FramedTwoBordism.IsVertComp.isEquivalent
    (FramedTwoBordism.exists_isVertComp _ _).choose_spec h
    (mk_eq_mk_iff.1 (mk S).exists_rep.choose_spec)
    (mk_eq_mk_iff.1 (mk T).exists_rep.choose_spec))

end FramedTwoCell

/-- Framed 1-bordisms between two objects, with 2-cells as morphisms, vertical composition, and
the classes of the cylinders as identities. These are the hom-categories of the framed bordism
bicategory `CobordismLow.framedBord`.

See more: schommer-pries-thesis-2d-extended-tqft p.209 ; pstragowski-dualizable-objects-bicategories p.60
Convention: this is one hom-category of the framed bordism bicategory, between two fixed objects: 1-bordisms and 2-bordisms are framed, classes are up to isomorphism-isotopy; gluing of 1-bordisms is in FramedPoints.bicategory and disjoint union in framedBord. -/
instance FramedBordism.category (X Y : FramedPoints) : Category (FramedBordism X Y) where
  Hom M N := FramedTwoCell M N
  id M := FramedTwoCell.mk (FramedTwoBordism.id M)
  comp x y := FramedTwoCell.vcomp x y
  id_comp x := by
    obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
    exact FramedTwoCell.vcomp_mk (FramedTwoBordism.id_isVertComp (FramedTwoBordism.id _) rfl S)
  comp_id x := by
    obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
    exact FramedTwoCell.vcomp_mk (FramedTwoBordism.isVertComp_id S (FramedTwoBordism.id _) rfl)
  assoc x y z := by
    obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
    obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
    obtain ⟨R, rfl⟩ := FramedTwoCell.exists_rep z
    obtain ⟨A, hA⟩ := FramedTwoBordism.exists_isVertComp S T
    obtain ⟨B, hB⟩ := FramedTwoBordism.exists_isVertComp T R
    obtain ⟨W, hW⟩ := FramedTwoBordism.exists_isVertComp A R
    obtain ⟨W', hW'⟩ := FramedTwoBordism.exists_isVertComp S B
    rw [FramedTwoCell.vcomp_mk hA, FramedTwoCell.vcomp_mk hW, FramedTwoCell.vcomp_mk hB,
      FramedTwoCell.vcomp_mk hW']
    exact FramedTwoCell.mk_eq_mk_iff.2 (hA.assoc hW hB hW')

namespace FramedTwoBordism

variable {M' N' : FramedBordism X Y}

/-- A framed 2-bordism read between equal framed 1-bordisms. -/
def copy (S : FramedTwoBordism M N) (hM : M = M') (hN : N = N') : FramedTwoBordism M' N' :=
  hM ▸ hN ▸ S

/-- Reading between equal framed 1-bordisms keeps the surface. -/
theorem copy_toSurface (S : FramedTwoBordism M N) (hM : M = M') (hN : N = N') :
    (S.copy hM hN).toSurface = S.toSurface := by
  subst hM hN
  rfl

end FramedTwoBordism

/-- An equality of framed 1-bordisms gives the class of their common cylinder. -/
theorem FramedTwoCell.eqToHom_eq_mk (h : M = N) :
    eqToHom h = FramedTwoCell.mk ((FramedTwoBordism.id M).copy rfl h) := by
  subst h
  rfl

end CobordismLow
