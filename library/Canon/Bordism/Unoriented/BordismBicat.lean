/-
The unoriented bordism bicategory as a symmetric monoidal bicategory under disjoint union.
-/
import Canon.Bordism.Unoriented.TensorFunctor
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bordism.Unoriented.BordismData

/-!
# The symmetric monoidal bordism bicategory

The bordism bicategory `Unoriented.CobBicat m` of closed `m`-manifolds, bordisms and classes of
bordisms between bordisms is symmetric monoidal under disjoint union.  Diffeomorphisms of
manifolds become cylinders and diffeomorphisms of bordisms become mapping cylinders, so the
canonical bijections between iterated disjoint unions give all the constraints.  The
modifications all compare two composites of such cylinders through the cylinder of the one
diffeomorphism that both are.

## Main definitions

* `Unoriented.CobBicat.compareMarks`: the comparison of two 1-morphisms which are cylinders of
  one diffeomorphism; the pentagonator, the 2-unitors, the hexagonators and the syllepsis are
  made with it.
* `Unoriented.BordismBicat m`: the symmetric monoidal bicategory; for `m = 0` it is the
  2-dimensional bordism bicategory.
-/

namespace Unoriented

open scoped ContDiff
open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace CobBicat

open Unoriented.BordismB
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {m : ℕ} {X Y : CobBicat m}

/-- Two 1-morphisms which are cylinders of equal diffeomorphisms are isomorphic. -/
def compareMarks {f g : X ⟶ Y} {φ ψ : Tight X Y} (i : f ≅ companion φ) (j : g ≅ companion ψ)
    (h : φ = ψ) : f ≅ g :=
  i ≪≫ eqToIso (congrArg companion h) ≪≫ j.symm

/-- The comparison passes through the cylinder of the common diffeomorphism. -/
theorem compareMarks_eq {f g : X ⟶ Y} {φ ψ : Tight X Y} (i : f ≅ companion φ)
    (j : g ≅ companion ψ) (h : φ = ψ) :
    compareMarks i j h = i ≪≫ eqToIso (congrArg companion h) ≪≫ j.symm :=
  rfl

end CobBicat

open Unoriented.BordismB Unoriented.CobBicat in
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans in
set_option maxHeartbeats 8000000 in
-- comparing the axioms with those of the companion calculus unfolds the constraints
/-- The *unoriented bordism bicategory* of dimensions `m`, `m + 1` and `m + 2`, with its
symmetric monoidal structure.  It is the bicategory `Unoriented.CobBicat m`: closed
`m`-manifolds, bordisms between them composed by gluing with cylinders as identities, and classes
of bordisms between bordisms up to diffeomorphism relative to the boundary, composed by gluing.
The product is the disjoint union `Unoriented.CobBicat.tensor m`, the unit is the empty manifold,
and the associator, the unitors and the symmetry are the cylinders read through the canonical
diffeomorphisms `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)`, `∅ ⊔ X ≅ X`, `X ⊔ ∅ ≅ X` and `X ⊔ Y ≅ Y ⊔ X`, with
the classes of the mapping cylinders of the same diffeomorphisms of bordisms as naturality and
coherence 2-morphisms.  For `m = 0` it is the 2-dimensional bordism bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.14
See more: schommer-pries-thesis-2d-extended-tqft p.222; schommer-pries-thesis-2d-extended-tqft p.14
Convention: `BordismBicat m` has dimensions `m`, `m + 1`, `m + 2`, so the 2-dimensional one is `m = 0`; bordisms carry their collars; `X ⊔ Y` is `X ⊕ Y`, first summand on the left. -/
def BordismBicat (m : ℕ) : SymMonBicat.{1, 1, 1} where
  carrier := CobBicat m
  monoidal :=
    { toTensorAssociator := CobBicat.tensorAssociator m
      pentagonator :=
        { app A B C D := compareMarks
            (markComp (markSum (Iso.refl (companion (ClosedManifold.sumAssoc A B C))) (markId D))
              (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A (B.sum C) D)))
                (markSum (markId A) (Iso.refl (companion (ClosedManifold.sumAssoc B C D))))))
            (markComp (Iso.refl (companion (ClosedManifold.sumAssoc (A.sum B) C D)))
              (Iso.refl (companion (ClosedManifold.sumAssoc A B (C.sum D)))))
            ((monoidalCompanions m).pentagon_app A B C D)
          naturality {A B C D A' B' C' D'} f g h k := by
            with_unfolding_all
              exact @Pentagonator.naturality _ _ _ (monoidalCompanions m).pentagonator
                A B C D A' B' C' D' f g h k }
      associahedron := by
        with_unfolding_all exact (CobBicat.monoidalCompanions m).associahedron
      tensorUnit := CobBicat.tensorUnit m
      twoUnitors :=
        { lambda A B := (compareMarks
            (markComp (Iso.refl (companion (ClosedManifold.sumAssoc (emptyObj m) A B)))
              (Iso.refl (companion (ClosedManifold.emptySum (A.sum B)))))
            (markSum (Iso.refl (companion (ClosedManifold.emptySum A))) (markId B))
            ((monoidalCompanions m).left_triangle_app A B)).symm
          lambda_naturality {A B A' B'} f g := by
            with_unfolding_all
              exact @TwoUnitors.lambda_naturality _ _ _ _ (monoidalCompanions m).twoUnitors
                A B A' B' f g
          mu A B := (compareMarks
            (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A (emptyObj m) B)))
              (markSum (markId A) (Iso.refl (companion (ClosedManifold.emptySum B)))))
            (markSum (Iso.refl (companion (ClosedManifold.sumEmpty A))) (markId B))
            ((monoidalCompanions m).middle_triangle_app A B)).symm
          mu_naturality {A B A' B'} f g := by
            with_unfolding_all
              exact @TwoUnitors.mu_naturality _ _ _ _ (monoidalCompanions m).twoUnitors
                A B A' B' f g
          rho A B := (compareMarks
            (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A B (emptyObj m))))
              (markSum (markId A) (Iso.refl (companion (ClosedManifold.sumEmpty B)))))
            (Iso.refl (companion (ClosedManifold.sumEmpty (A.sum B))))
            ((monoidalCompanions m).right_triangle_app A B)).symm
          rho_naturality {A B A' B'} f g := by
            with_unfolding_all
              exact @TwoUnitors.rho_naturality _ _ _ _ (monoidalCompanions m).twoUnitors
                A B A' B' f g }
      unitPrism₂ := by
        with_unfolding_all exact (CobBicat.monoidalCompanions m).toMonoidalBicategory.unitPrism₂
      unitPrism₃ := by
        with_unfolding_all exact (CobBicat.monoidalCompanions m).toMonoidalBicategory.unitPrism₃ }
  sylleptic :=
    { unitLaws := ⟨rfl,
        by with_unfolding_all exact (CobBicat.monoidalCompanions m).toMonoidalBicategory.unitPrism₂,
        by with_unfolding_all exact (CobBicat.monoidalCompanions m).toMonoidalBicategory.unitPrism₃⟩
      braiding := CobBicat.braiding m
      hexagonators :=
        { hexR A B C := compareMarks
            (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A B C)))
              (markComp (Iso.refl (companion (ClosedManifold.sumComm A (B.sum C))))
                (Iso.refl (companion (ClosedManifold.sumAssoc B C A)))))
            (markComp (markSum (Iso.refl (companion (ClosedManifold.sumComm A B))) (markId C))
              (markComp (Iso.refl (companion (ClosedManifold.sumAssoc B A C)))
                (markSum (markId B) (Iso.refl (companion (ClosedManifold.sumComm A C))))))
            ((symMonCompanions m).hexR_app A B C)
          hexR_naturality {A B C A' B' C'} f g h := by
            with_unfolding_all
              exact @Hexagonators.hexR_naturality _ _ _ _ (symMonCompanions m).hexagonators
                A B C A' B' C' f g h
          hexS A B C := compareMarks
            (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A B C).symm))
              (markComp (Iso.refl (companion (ClosedManifold.sumComm (A.sum B) C)))
                (Iso.refl (companion (ClosedManifold.sumAssoc C A B).symm))))
            (markComp (markSum (markId A) (Iso.refl (companion (ClosedManifold.sumComm B C))))
              (markComp (Iso.refl (companion (ClosedManifold.sumAssoc A C B).symm))
                (markSum (Iso.refl (companion (ClosedManifold.sumComm A C))) (markId B))))
            ((symMonCompanions m).hexS_app A B C)
          hexS_naturality {A B C A' B' C'} f g h := by
            with_unfolding_all
              exact @Hexagonators.hexS_naturality _ _ _ _ (symMonCompanions m).hexagonators
                A B C A' B' C' f g h }
      shuffleOneThree := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.shuffleOneThree
      shuffleThreeOne := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.shuffleThreeOne
      shuffleTwoTwo := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.shuffleTwoTwo
      breenPolytope := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.breenPolytope
      syllepsis :=
        { app A B := compareMarks (Iso.refl (companion (ClosedManifold.sumComm A B)))
            (Iso.refl (companion (ClosedManifold.sumComm B A).symm))
            ((symMonCompanions m).symm_app A B)
          naturality {A B A' B'} f g := by
            with_unfolding_all
              exact @Syllepsis.naturality _ _ _ _ (symMonCompanions m).syllepsis
                A B A' B' f g }
      compatR := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.compatR
      compatS := by
        with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.compatS }
  isSymmetric := by
    with_unfolding_all exact (CobBicat.symMonCompanions m).toSymmetric.symmetric

end

end Unoriented
