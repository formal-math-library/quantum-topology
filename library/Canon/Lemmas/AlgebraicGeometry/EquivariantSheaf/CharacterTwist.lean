/-
The twist by a character is the tensor product with it.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistAdd
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistDerivedTensor

/-!
# The twist by a character is the tensor product with it

The character `t ↦ t ^ m` is the structure sheaf with all weights raised by `m`.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.nonempty_tensor_iso_twist`: on sheaves.
* `AlgebraicGeometry.GradedRingDiagram.nonempty_tensor_iso_derivedTwist`: on the derived category.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) (m : ℤ)

/-- **The twist of complexes by `t ↦ t ^ m` is the tensor product with this character**, the
structure sheaf twisted by `m`. -/
theorem nonempty_tensor_iso_derivedTwist :
    Nonempty ((derivedTensor X).obj ((singleFunctor X.Modules 0).obj
      ((X.twist m).obj (unitSheaf X))) ≅ X.derivedTwist m) :=
  ⟨(derivedTensor X).mapIso ((derivedTwistSingleIso X m 0).app _).symm ≪≫
    (derivedTensorTwistLeftIso X m).app _ ≪≫
    Functor.isoWhiskerRight (derivedTensorUnitIso X) (X.derivedTwist m)⟩

/-- **The twist of a sheaf `M` by `t ↦ t ^ m` is its tensor product with this character**, the
structure sheaf twisted by `m`. -/
theorem nonempty_tensor_iso_twist (M : X.Modules) :
    Nonempty (((derivedTensor X).obj ((singleFunctor X.Modules 0).obj
        ((X.twist m).obj (unitSheaf X)))).obj ((singleFunctor X.Modules 0).obj M) ≅
      (singleFunctor X.Modules 0).obj ((X.twist m).obj M)) := by
  obtain ⟨e⟩ := nonempty_tensor_iso_derivedTwist X m
  exact ⟨e.app _ ≪≫ (derivedTwistSingleIso X m 0).app M⟩

end AlgebraicGeometry.GradedRingDiagram

end
