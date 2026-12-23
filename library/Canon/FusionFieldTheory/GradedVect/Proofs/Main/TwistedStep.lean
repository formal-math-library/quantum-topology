/-
Rotation fixed points at categories of twisted graded spaces.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget

/-!
# Rotation fixed points at categories of twisted graded spaces

* `FusionFieldTheory.hasRotationFixedPoint_twisted`: `Vec_G^ω` has a rotation fixed point in
  every presentation.
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **Rotation fixed points at `Vec_G^ω`**: over an algebraically closed field of characteristic
zero every twisted category of graded spaces has a rotation fixed point in every presentation of
the 3-category of finite tensor categories. -/
theorem hasRotationFixedPoint_twisted (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k A)
    {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    HasRotationFixedPoint A (P.obj (VecG.finTensorCat k ω)) := by
  obtain ⟨D, ι, d, hC, hι, harr, hD, hd, hdx, hreg, helb⟩ :=
    exists_separableTarget_twisted P hA ω
  exact hasRotationFixedPoint_of_part A hA P ω ι d hC
    (Dualizable.generatedEdges_subset
    (Dualizable.isClosedEdges_separableEdges P) (Dualizable.adjointEdges_subset P))
    hι harr hD hd hdx hreg helb

end FusionFieldTheory
