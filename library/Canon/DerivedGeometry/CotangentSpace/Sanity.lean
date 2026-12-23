import Canon.DerivedGeometry.CotangentSpace
import Canon.Lemmas.DerivedGeometry.CotangentSpace.LineSelfIntersection
import Canon.Models.FurtherNotions.LinearStack

/-!
# Tests for cotangent spaces

* `leftFibrations_mapsFrom_proj`, `leftFibrations_deformations_proj`: the two simplicial sets over
  simplicial modules are left fibrations, that is functors to spaces.
* `isCotangentSpace_iff_nonempty_homotopyEquiv`: the cotangent spaces at a point are a full homotopy
  class of bounded below complexes of projective modules.
* `isCotangentSpace_point`, `not_isCotangentSpace_point`: the cotangent space of the point is zero,
  and the module `K` is not one.
* `isCotangentSpace_affineLine`, `not_isCotangentSpace_affineLine`: the cotangent space of the
  affine line is `K` in degree `0`, and `K` in another degree is not one.
* `isCotangentSpace_selfIntersection`: the derived self-intersection of a point of the affine line
  has the cotangent space `K` in degree `1`.
* `exists_isCotangentSpace`: every bounded below complex of projective modules is a cotangent space,
  such as the ground ring in a negative degree (`exists_isCotangentSpace_single`) or in all
  nonnegative ones (`exists_isCotangentSpace_not_bounded_above`).
-/

namespace DerivedGeometry.CotangentSpaceSanity

universe u

open CategoryTheory Simplicial Opposite Limits SSet
open DerivedGeometry.Prestack DerivedGeometry.CotangentSpacePoint
open scoped ZeroObject

noncomputable section

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The maps out of a complex form a left fibration over simplicial modules. -/
theorem leftFibrations_mapsFrom_proj (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    leftFibrations (mapsFrom.proj L) :=
  leftFibrations_mapsFromOver L

/-- The deformations of a point over `K` form a left fibration over simplicial modules. -/
theorem leftFibrations_deformations_proj {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (constantSimplicialAlgebra K))) :
    leftFibrations (deformations.proj K Y σ) :=
  LanglandsSpectral.leftFibrations_deformationsOver hσ

/-- **The cotangent spaces at a point are one homotopy class of complexes.** -/
theorem isCotangentSpace_iff_nonempty_homotopyEquiv {Y : Prestack k} {σ : Y.points _⦋0⦌}
    {L L' : ChainComplex (ModuleCat.{u} K) ℤ} (h : IsCotangentSpace K Y σ L) :
    IsCotangentSpace K Y σ L' ↔ (∀ i, Projective (L'.X i)) ∧ (∃ n : ℤ, ∀ i < n, IsZero (L'.X i)) ∧
      Nonempty (HomotopyEquiv L L') :=
  MainEquivalence.isCotangentSpace_iff_nonempty_homotopyEquiv h

/-- Example: the cotangent space of the point is zero. -/
theorem isCotangentSpace_point {L : ChainComplex (ModuleCat.{u} K) ℤ} (hL : ∀ i, IsZero (L.X i)) :
    IsCotangentSpace K (Prestack.point k) (CotangentSpacePoint.pointVertex K) L :=
  isCotangentSpace_of_isZero hL

/-- The module `K` in one degree is not the cotangent space of the point. -/
theorem not_isCotangentSpace_point [Nontrivial K] (n : ℤ) :
    ¬ IsCotangentSpace K (Prestack.point k) (CotangentSpacePoint.pointVertex K)
      ((HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) n).obj
        (ModuleCat.of K K)) := by
  intro h
  have h₀ : IsZero (0 : ChainComplex (ModuleCat.{u} K) ℤ) := isZero_zero _
  obtain ⟨-, -, ⟨e⟩⟩ := (isCotangentSpace_iff_nonempty_homotopyEquiv h).1
    (isCotangentSpace_point fun i => (HomologicalComplex.eval _ _ i).map_isZero h₀)
  exact not_subsingleton K (ModuleCat.subsingleton_of_isZero
    (((HomologicalComplex.homologyFunctor _ _ n).map_isZero h₀).of_iso
      ((HomologicalComplex.singleObjHomologySelfIso _ n _).symm ≪≫ e.toHomologyIso n)))

/-- Example: the cotangent space of the affine line at a point over `K` is `K`, in degree `0`. -/
theorem isCotangentSpace_affineLine (x : K) :
    IsCotangentSpace K (FurtherNotions.affineLine k) (FurtherNotions.linePoint x)
      ((HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of K K)) :=
  FurtherNotions.isCotangentSpace_affineLine x

/-- The module `K` in another degree than `0` is not the cotangent space of the affine line. -/
theorem not_isCotangentSpace_affineLine [Nontrivial K] (x : K) {n : ℤ} (hn : n ≠ 0) :
    ¬ IsCotangentSpace K (FurtherNotions.affineLine k) (FurtherNotions.linePoint x)
      ((HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) n).obj
        (ModuleCat.of K K)) := fun h =>
  hn (MainEquivalence.eq_of_isCotangentSpace_single h (isCotangentSpace_affineLine x))

/-- Example: the cotangent space of the derived self-intersection of a point of the affine line is
`K`, in degree `1`.  Every element of `k` is such a point (`exists_point_affineLine`). -/
theorem isCotangentSpace_selfIntersection (z : Prestack.point k ⟶ FurtherNotions.affineLine k) :
    IsCotangentSpace K (Prestack.fibreProduct z z) (MainEquivalence.constantPath z K)
      ((HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) 1).obj
        (ModuleCat.of K K)) :=
  MainEquivalence.isCotangentSpace_affineLine_selfIntersection z

/-- **Every bounded below complex of projective modules is a cotangent space**: that of its linear
stack at the origin. -/
theorem exists_isCotangentSpace {L : ChainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ}
    (hL : ∀ i, Projective (L.X i)) {n : ℤ} (hn : ∀ i < n, IsZero (L.X i)) :
    ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌), IsCotangentSpace (CommAlgCat.of k k) Y σ L :=
  DerivedGeometry.exists_isCotangentSpace hL hn

/-- Example: the ground ring is a cotangent space in every degree, in negative ones too. -/
theorem exists_isCotangentSpace_single (n : ℤ) : ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌),
    IsCotangentSpace (CommAlgCat.of k k) Y σ
      ((HomologicalComplex.single _ (ComplexShape.down ℤ) n).obj (ModuleCat.of _ k)) := by
  refine exists_isCotangentSpace (fun i => ?_) (n := n) fun i hi =>
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hi.ne
  by_cases hi : i = n
  · subst hi
    exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm
      (ModuleCat.projective_of_free (Module.Basis.singleton PUnit.{u + 1} k))
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).projective

/-- Example: a cotangent space is bounded below only: one has the ground ring for homology in every
nonnegative degree. -/
theorem exists_isCotangentSpace_not_bounded_above [Nontrivial k] :
    ∃ (Y : Prestack k) (σ : Y.points _⦋0⦌) (L : ChainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ),
      IsCotangentSpace (CommAlgCat.of k k) Y σ L ∧ ∀ i ≥ 0, ¬ IsZero (L.homology i) := by
  let L : ChainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ :=
    { X := fun i => ModuleCat.of _ (PLift (0 ≤ i) → k)
      d := 0 }
  obtain ⟨Y, σ, h⟩ := exists_isCotangentSpace (L := L)
    (fun i => (IsProjective.iff_projective (R := CommAlgCat.of k k) (PLift (0 ≤ i) → k)).1
      inferInstance) (n := 0) fun i hi => by
    have : IsEmpty (PLift (0 ≤ i)) := ⟨fun h => hi.not_ge h.down⟩
    exact ModuleCat.isZero_of_subsingleton _
  refine ⟨Y, σ, L, h, fun i hi h₀ => ?_⟩
  have : Subsingleton (PLift (0 ≤ i) → k) := ModuleCat.subsingleton_of_isZero (M := L.X i)
    (h₀.of_iso (ShortComplex.HomologyData.ofZeros (L.sc i) rfl rfl).left.homologyIso.symm)
  exact one_ne_zero (α := k) (congrFun (Subsingleton.elim (α := PLift (0 ≤ i) → k) 1 0) ⟨hi⟩)

end

end DerivedGeometry.CotangentSpaceSanity
