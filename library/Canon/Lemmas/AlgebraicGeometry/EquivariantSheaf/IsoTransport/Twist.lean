/-
Twists of sheaves in one degree under isomorphisms of diagrams of graded rings.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.IsoTransport.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Twists and transport

The transport of a sheaf in one degree, twisted, is the restricted sheaf in that degree, twisted.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.transportTwistSingleIso`
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

variable {P P' : Type} [Preorder P] [Preorder P'] {X : GradedRingDiagram P}
  {X' : GradedRingDiagram P'} {φ : Map X' X} (hφ : φ.IsReindexing)

/-- Restriction commutes with twists of modules. -/
def twistRestrictIso (k : ℤ) (M : X.Modules) :
    hφ.restriction.obj ((X.twist k).obj M) ≅ (X'.twist k).obj (hφ.restriction.obj M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Transport of a twisted sheaf in one degree.** -/
def transportTwistSingleIso (k n : ℤ) (M : X.Modules) :
    hφ.transport.obj ((X.derivedTwist k).obj ((DerivedCategory.singleFunctor X.Modules n).obj M)) ≅
      (X'.derivedTwist k).obj
        ((DerivedCategory.singleFunctor X'.Modules n).obj (hφ.restriction.obj M)) :=
  hφ.transport.mapIso (((X.twist k).mapDerivedCategorySingleFunctor n).app M) ≪≫
    (hφ.restriction.mapDerivedCategorySingleFunctor n).app ((X.twist k).obj M) ≪≫
    (DerivedCategory.singleFunctor X'.Modules n).mapIso (twistRestrictIso hφ k M) ≪≫
    (((X'.twist k).mapDerivedCategorySingleFunctor n).app (hφ.restriction.obj M)).symm

end AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing

end
