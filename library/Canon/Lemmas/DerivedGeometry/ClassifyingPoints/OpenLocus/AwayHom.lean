import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Maps out of the localisation of an algebra at an element

In the category of commutative `k`-algebras, maps out of `A[1/c]` are the maps out of `A` under
which `c` is invertible.

## Main definitions and results

* `CommAlgCat.awayMap`, `CommAlgCat.awayDesc`: the localisation and the maps out of it.
* `CommAlgCat.awayHom_ext`: they are determined by their restriction.
-/

universe u

open CategoryTheory

noncomputable section

namespace CommAlgCat

variable {k : Type u} [CommRing k] {A R : CommAlgCat.{u} k} (c : A)

/-- The localisation of an algebra at an element. -/
abbrev away : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away c)

/-- The map to the localisation. -/
abbrev awayMap : A ⟶ away c :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away c))

/-- The element is invertible in the localisation. -/
theorem isUnit_awayMap : IsUnit ((awayMap c).hom c) :=
  IsLocalization.Away.algebraMap_isUnit c

variable {c}

/-- The map out of the localisation of a map inverting the element. -/
def awayDesc (g : A ⟶ R) (h : IsUnit (g.hom c)) : away c ⟶ R :=
  CommAlgCat.ofHom
    { IsLocalization.Away.lift (S := Localization.Away c) c (g := g.hom.toRingHom) h with
      commutes' := fun x => by
        show IsLocalization.Away.lift (S := Localization.Away c) c (g := g.hom.toRingHom) h
          (algebraMap k _ x) = _
        rw [IsScalarTower.algebraMap_apply k A]
        exact (IsLocalization.Away.lift_eq c h _).trans (g.hom.commutes x) }

/-- It extends the given map. -/
theorem awayMap_awayDesc (g : A ⟶ R) (h : IsUnit (g.hom c)) : awayMap c ≫ awayDesc g h = g :=
  CommAlgCat.hom_ext (AlgHom.ext fun y => IsLocalization.Away.lift_eq c h y)

/-- Maps out of the localisation are determined by their restriction. -/
theorem awayHom_ext {f f' : away c ⟶ R} (h : awayMap c ≫ f = awayMap c ≫ f') : f = f' :=
  CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers c)
      (RingHom.ext fun y => congrArg (fun m => m.hom y) h)))

end CommAlgCat
