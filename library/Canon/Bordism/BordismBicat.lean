/-
The oriented bordism bicategory as a symmetric monoidal bicategory under disjoint union.
-/
import Canon.Bordism.TensorFunctor
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bordism.Oriented.BordismData

/-!
# The oriented symmetric monoidal bordism bicategory

The bicategory `Oriented.CobBicat m` of closed oriented manifolds, oriented bordisms and classes
of oriented bordisms between bordisms is symmetric monoidal under disjoint union.  Diffeomorphisms
of manifolds become cylinders and diffeomorphisms of bordisms become mapping cylinders, so the
canonical bijections between iterated disjoint unions give all the constraints.

## Main definitions

* `BordismB.BordismBicat m`: the symmetric monoidal bicategory; for `m = 1` it is the bicategory
  of oriented bordisms of dimensions one, two and three.
-/

namespace BordismB

open CategoryTheory CategoryTheory.Bicategory Oriented

noncomputable section

set_option maxHeartbeats 4000000 in
-- comparing the axioms with those of the companion calculus unfolds the constraints
/-- The *oriented bordism bicategory* of dimensions `m`, `m + 1` and `m + 2`, with its symmetric
monoidal structure.  It is the bicategory `Oriented.CobBicat m`: closed oriented `m`-manifolds,
oriented bordisms between them composed by gluing with cylinders as identities, and classes of
oriented bordisms between bordisms up to orientation-preserving diffeomorphism relative to the
boundary, composed by gluing: the 2-morphisms from `f` to `g` are `TwoBordism.Class f g`, all
`(m + 2)`-dimensional bordisms and not only the mapping cylinders of diffeomorphisms.  The
product is the disjoint union `Oriented.CobBicat.tensor m`, the unit is the empty manifold, and
the associator, the unitors and the symmetry are the cylinders read through the canonical
diffeomorphisms `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`, `∅ ⊔ X ≅ X`, `X ⊔ ∅ ≅ X` and `X ⊔ Y ≅ Y ⊔ X`, with
the classes of the mapping cylinders of the same diffeomorphisms of bordisms as naturality and
coherence 2-morphisms. For `m = 1` it is the bicategory of closed oriented 1-manifolds, oriented
surfaces and classes of oriented 3-manifolds with corners.

See more: bdsv-extended-3d-bordism-modular-objects p.1
See more: carqueville-runkel-introductory-lectures-tqft p.33
See more: carqueville-runkel-introductory-lectures-tqft p.33
See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: `BordismBicat m` is Bord_{m+2,m+1,m}, oriented: Bord^or_123 for `m = 1`, the 2-dimensional one for `m = 0`; bordisms carry their collars, so gluing chooses none; `X ⊔ Y` is `X ⊕ Y`, first summand on the left. -/
def BordismBicat (m : ℕ) : SymMonBicat.{1, 1, 1} where
  carrier := CobBicat m
  bicategory :=
    { CobBicat.bicategory with
      Hom := fun X Y => BordismB X.as Y.as
      homCategory := fun X Y =>
        { CobBicat.bicategory.homCategory X Y with
          Hom := fun f g => TwoBordism.Class (M := X.as) (N := Y.as) f g } }
  monoidal :=
    { toTensorAssociator := CobBicat.tensorAssociator m
      pentagonator := CobBicat.pentagonator m
      associahedron := by
        with_unfolding_all exact (CobBicat.monoidalCompanions m).associahedron
      tensorUnit := CobBicat.tensorUnit m
      twoUnitors := CobBicat.twoUnitors m
      unitPrism₂ := by
        with_unfolding_all exact (CobBicat.monoidalCompanions m).toMonoidalBicategory.unitPrism₂
      unitPrism₃ := by
        with_unfolding_all exact (CobBicat.monoidalCompanions m).toMonoidalBicategory.unitPrism₃ }
  sylleptic :=
    { braiding := CobBicat.braiding m
      hexagonators := CobBicat.hexagonators m
      shuffleOneThree := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.shuffleOneThree
      shuffleThreeOne := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.shuffleThreeOne
      shuffleTwoTwo := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.shuffleTwoTwo
      breenPolytope := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.breenPolytope
      syllepsis := CobBicat.syllepsis m
      compatR := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.compatR
      compatS := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.compatS }
  isSymmetric := by
    with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.symmetric

end

end BordismB
