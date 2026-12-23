import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# The slice of a classifying stack under the trivial torsor

The point `pt ⟶ pt/G` of the trivial torsor lifts to the slice of `pt/G` under the trivial torsor
so that its value at the ground ring is an initial point of the slice.  So sheaves on the slice
are modules over the ground ring, by evaluation at this point.

## Main results

* `DerivedGeometry.Prestack.exists_lift_pointSlice_trivialTorsor`: the lift.
* `DerivedGeometry.Prestack.isEquivalence_evaluation_lift`: evaluation at its value.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The point of the trivial torsor lifts to the slice under the trivial torsor**, with value
at the ground ring an initial point. -/
theorem exists_lift_pointSlice_trivialTorsor (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k H η π) :
    ∃ j : Prestack.point k ⟶ pointSlice Z (η.left.app _ (trivialTorsor k H)),
      j ≫ pointSlice.toBase Z _ = π ∧
        IsStronglyInitial ((Hom.points j).app _ (groundPoint k).1.1) := by
  obtain ⟨e⟩ := hπ
  let b : Z.points _⦋0⦌ := η.left.app _ (trivialTorsor k H)
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  have hg : IsStronglyInitial (groundPoint k).1.1 :=
    hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k)
  let w : (pointSlice Z b).points _⦋0⦌ :=
    altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm e.edge) _
      (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq])
      (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq])
  have hw : (Hom.points (pointSlice.toBase Z b)).app _ w =
      (Hom.points π).app _ (groundPoint k).1.1 :=
    SSet.yonedaEquiv_const _
  obtain ⟨σ, hσ, hσw⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice.leftFibrations_points Z b) (Hom.points π) hg w hw
  have hσp : σ ≫ (pointSlice Z b).proj = (Prestack.point k).proj :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.proj) hσ).trans (Hom.points_proj π))
  refine ⟨ObjectProperty.homMk (Over.homMk σ hσp),
    InducedCategory.hom_ext (Over.OverMorphism.ext hσ), ?_⟩
  change IsStronglyInitial (σ.app _ (groundPoint k).1.1)
  rw [hσw]
  have hi := HomInitial.isStronglyInitial_identity b
  obtain ⟨d⟩ := hi.nonempty_edge w
  have h₀ : IsStronglyInitial ((pointSlice Z b).proj.app _ (pointSlice.identityPoint Z b)) := by
    have hb : Z.proj.app _ b = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    refine (congrArg IsStronglyInitial
      ((congrArg (Z.proj.app _) (pointSlice.toBase_identityPoint Z b)).trans hb)).mpr ?_
    exact isStronglyInitial_ofAlgebraFunctor_ground k
  have h₁ : IsStronglyInitial ((pointSlice Z b).proj.app _ w) := by
    refine (congrArg IsStronglyInitial ((congrArg (Z.proj.app _) hw).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj π) (op ⦋0⦌)) _))).mpr ?_
    exact hg
  obtain ⟨I⟩ := (pointSlice Z b).2.isInvertibleEdge_of_map (e := d.edge)
    ((h₀.isInvertibleEdge h₁ (d.map (pointSlice Z b).proj)).nonempty_invStruct.map
      fun I => I.ofEq rfl)
  exact hi.of_invStruct (I.ofEq rfl : d.InvStruct)

/-- Evaluation at an initial point of a prestack is an equivalence of sheaves with modules. -/
theorem isEquivalence_evaluation_lift [Quasicategory (DGAlgebra k)]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hq : IsCoCartesianFibration (moduleFamilyProj k)) {P : Prestack k} {j : Prestack.point k ⟶ P}
    (hj : IsStronglyInitial ((Hom.points j).app _ (groundPoint k).1.1)) :
    InfinityCat.IsEquivalence
      (evaluation P ((dgPointsMap j).app _ (groundPoint k))) :=
  isEquivalence_evaluation_of_isStronglyInitial hq _
    (isStronglyInitial_dgPoint_of_point hT P hj)

end DerivedGeometry.Prestack

end
