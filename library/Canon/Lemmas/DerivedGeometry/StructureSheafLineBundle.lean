import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.TensorOfUnit

/-!
# The structure sheaf is a line bundle

The structure sheaf is connective and is its own inverse.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- The structure sheaf is connective and is its own inverse, so a line bundle. -/
theorem isLineBundle_structureSheaf : IsLineBundle Y (structureSheaf Y) := by
  have := quasicategory_dgAlgebra k
  have hc : IsConnectiveSheaf Y (structureSheaf Y) := fun y a i hi => by
    obtain ⟨R, hR⟩ := tupleOf_evaluation_structureSheaf Y y
    revert a
    rw [hR]
    intro a
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
    exact homologyVanishes_free fun _ hr => G.eq_zero_of_neg (by omega) hr
  have hu := isUnitVertex_structureSheaf Y
  obtain ⟨e, he, hce, h0⟩ := id hu
  refine ⟨hc, _, hc, (structureSheaf Y).1, ?_,
    ⟨(QCohTensor Y : SSet.{u + 1}).δ 1 e, fun i => i.elim0, SSet.Edge.mk e rfl h0, hce, he⟩⟩
  refine (congrArg (fun x => InfinityCat.IsTensorOf (qcohProj Y) x (structureSheaf Y).1) ?_).mp
    (hu.isTensorOf_const (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
      Y).isCoCartesianFibration 2)
  funext i
  fin_cases i <;> rfl

end DerivedGeometry.Prestack

end
