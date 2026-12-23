import Canon.Lemmas.ClassicalLanglands.Fourier.InductionExact
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Induction of D-modules keeps monomorphisms

On a smooth scheme in characteristic zero the operators are, near every point, free as a right
module over the functions, so induction keeps monomorphisms of arbitrary modules and forgetting
the action keeps injective objects.

## Main results

* `ClassicalLanglands.preservesMonomorphisms_induceAction`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

attribute [local instance] sectionsAlgebra inductionSectionsModule

/-- Induction keeps monomorphisms. -/
theorem preservesMonomorphisms_induceAction : (induceAction X).PreservesMonomorphisms where
  preserves {M N} f _ := by
    let J := Opens.grothendieckTopology X.left
    let α : (operatorBimodule X).tensorObj M.val ⟶ (operatorBimodule X).tensorObj N.val :=
      (operatorBimodule X).tensorMap f.val
    have hα : PresheafOfModules.IsLocallyInjective J α := by
      refine ⟨fun {V} x y h => ?_⟩
      intro p hp
      obtain ⟨W, hpW, hW, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X p
      obtain ⟨g, hgV, hpg⟩ := hW.exists_basicOpen_le (V := V.unop ⊓ W) ⟨p, hp, hpW⟩ hpW
      let i : X.left.basicOpen g ⟶ V.unop := homOfLE (hgV.trans inf_le_left)
      refine ⟨X.left.basicOpen g, i, ?_, hpg⟩
      exact inductionMap_injective f
        (differentialFrameOn X (hW.basicOpen g) (basicOpenCoordinates X hW g c))
        (coe_differentialFrameOn_coeff X (hW.basicOpen g) _)
        ((PresheafOfModules.naturality_apply α i.op x).trans <|
          (congrArg _ h).trans (PresheafOfModules.naturality_apply α i.op y).symm)
    refine (SheafOfModules.toSheaf.{u} (differentialOperatorSheaf X)).mono_of_mono_map ?_
    have : Sheaf.IsLocallyInjective
        ((SheafOfModules.toSheaf.{u} (differentialOperatorSheaf X)).map ((induceAction X).map f)) :=
      (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J
        ((PresheafOfModules.toPresheaf _).map α)).2 hα
    exact Sheaf.mono_of_isLocallyInjective _

end ClassicalLanglands

end
