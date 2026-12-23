import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Connective
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Connective sheaves on the classifying stack, at the point of the trivial torsor

The discrete animated algebra of the ground ring is strongly initial, being that of a resolution
quasi-isomorphic to the ground dg algebra.  So the value of the point of the trivial torsor at the
ground dg point is isomorphic to the trivial torsor, and a sheaf on the classifying stack is
connective exactly when its module at this dg point has no homology in negative degrees.

## Main results

* `DerivedGeometry.isStronglyInitial_ofAlgebraFunctor_self`: the ground ring is initial.
* `DerivedGeometry.mem_connectiveSheaves_iff_groundPoint`: connective sheaves at the point.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The resolution of the ground ring is quasi-isomorphic to the ground dg algebra. -/
theorem isHomologyBijective_fromGround_resolved :
    IsHomologyBijective (fromGround (resolvedObj k (CommAlgCat.of k k)).1) := by
  let A : CommDGAlgCat.{u} k := CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k)
  refine IsHomologyBijective.of_trans (g := resolutionProj A)
    (isHomologyBijective_of_surjective _
      (surjective_resolutionProj A fun m hm a ha =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := CommAlgCat.of k k) hm.ne ha)
      (resolutionProj_exists_primitive A)) ?_
  rw [groundAlgebra_hom_ext (fromGround (resolvedObj k (CommAlgCat.of k k)).1 ≫ resolutionProj A)
    (fromGround A)]
  refine isHomologyBijective_of_surjective _
    (fun y => ⟨algebraMap k _ y, (fromGround A).hom.toAlgHom.commutes _⟩) fun a ha _ => ?_
  obtain ⟨c, rfl⟩ := (Function.bijective_id : Function.Bijective (algebraMap k k)).2 a
  have hc : c = 0 := ((fromGround A).hom.toAlgHom.commutes c).symm.trans ha
  exact ⟨0, map_zero _, by rw [hc]; simp⟩

variable (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- The ground ring is strongly initial among animated algebras. -/
theorem isStronglyInitial_ofAlgebraFunctor_self :
    IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := areNaturallyEquivalent_resolvedPoints_toAnimated (k := k).exists_edge
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  have := quasicategory_dgAlgebra k
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct
    ((isHomologyBijective_fromGround_resolved (k := k)).isInvertibleEdge_algebraEdge
      (R := groundSemifree k) (S := resolvedObj k (CommAlgCat.of k k)))
  obtain ⟨J⟩ := he.nonempty_invStruct
  refine IsStronglyInitial.of_invStruct ?_ J
  have hR : IsStronglyInitial (algebraVertex (resolvedObj k (CommAlgCat.of k k))) :=
    (isStronglyInitial_groundSemifree k).of_invStruct I
  have h : IsStronglyInitial ((resolvedPoints k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) :=
    (congrArg IsStronglyInitial ((congrArg
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl : (nerveMap (resolvedSemifree k)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) =
          ComposableArrows.mk₀ (resolvedObj k (CommAlgCat.of k k)))).trans rfl :
      (resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k k)) =
        algebraVertex (resolvedObj k (CommAlgCat.of k k)))).mpr hR
  exact InfinityCat.IsEquivalence.isStronglyInitial_app hT h

/-- The point of the trivial torsor has the trivial torsor as its value at the ground ring. -/
theorem nonempty_iso_of_isTrivialTorsorPoint {H : Type u} [CommRing H] [HopfAlgebra k H]
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}
    (h : IsTrivialTorsorPoint k H η π) :
    Nonempty (hoObj (((Prestack.dgPoints Z).ι ≫ fst _ _).app (op ⦋0⦌)
        ((Prestack.dgPointsMap π).app _ (Prestack.groundPoint k))) ≅
      hoObj (η.left.app (op ⦋0⦌) (trivialTorsor k H))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e⟩ := h
  have h₀ : IsStronglyInitial (Z.proj.app (op ⦋0⦌) (η.left.app _ (trivialTorsor k H))) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_self hT)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have h₁ : IsStronglyInitial (Z.proj.app (op ⦋0⦌) ((Prestack.Hom.points π).app _
      ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) :=
    (congrArg IsStronglyInitial
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj π) (op ⦋0⦌)) _)).mpr
      (InfinityCat.IsEquivalence.isStronglyInitial_app hT (isStronglyInitial_groundSemifree k))
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨I⟩ := (h₀.isInvertibleEdge h₁ (e.map Z.proj)).nonempty_invStruct
  have he := leftFibrations.isInvertibleEdge_of_map Z.property (e := e.edge)
    ((isInvertibleEdge_iff_isIso_homMk (e.map Z.proj)).2 (isIso_homMk_of_invStruct I))
  have := (isInvertibleEdge_iff_isIso_homMk e).1 he
  exact ⟨(asIso (homMk e.toTruncated)).symm⟩

/-- **A sheaf on the classifying stack is connective exactly when its module at the ground dg point
of the trivial torsor has no homology in negative degrees.** -/
theorem mem_connectiveSheaves_iff_groundPoint {H : Type u} [CommRing H] [HopfAlgebra k H]
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}
    (hη : IsClassifyingStack k H η) (hπ : IsTrivialTorsorPoint k H η π)
    (F : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    F ∈ Prestack.connectiveSheaves Z ↔ ∀ a, ∀ n : ℤ, n < 0 →
      ((Prestack.valueTuple Z F ((Prestack.dgPointsMap π).app _ (Prestack.groundPoint k))).obj
        a).toDGModule.HomologyVanishes n :=
  mem_connectiveSheaves_iff_of_isClassifyingStack hT hη F _
    (nonempty_iso_of_isTrivialTorsorPoint hT hπ)

end DerivedGeometry

end
