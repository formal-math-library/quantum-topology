import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LocusCharts
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothCharts
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.FurtherNotions.DerivedSchemes.OpenSubscheme

/-!
# Open subschemes of `Spec k` are smooth of dimension zero

## Main results

* `DerivedGeometry.Prestack.isSmoothOfDimension_point`: the point.
* `DerivedGeometry.Prestack.isSmoothOfDimension_openLocus`: open subschemes of `Spec k`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory FurtherNotions

noncomputable section

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **The point** is a smooth scheme of dimension zero. -/
theorem isSmoothOfDimension_point : IsSmoothOfDimension (point k) 0 := by
  have h₁ : InfinityCat.IsStronglyInitial (groundPoint k).1.1 :=
    isStronglyInitial_toAnimated_ground k
  refine (isSmoothOfDimension_iff_of_isStronglyInitial (point.isDerivedStack k)
    ⟨groundPoint k, AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial h₁⟩
    ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k))).2 ⟨fun n hn x hx => ?_, ?_⟩
  · obtain rfl : x = 0 := eq_zero_of_mem_groundDeg k hn hx.1
    exact zero_mem _
  · have : IsIso (CommRingCat.ofHom (algebraMap k (groundAlgebra k).zeroHomology)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 bijective_algebraMap_zeroHomology_groundAlgebra
    exact inferInstanceAs (AlgebraicGeometry.SmoothOfRelativeDimension 0
      (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap k (groundAlgebra k).zeroHomology))))

variable {k}

/-- **Open subschemes of `Spec k`** are smooth schemes of dimension zero. -/
theorem isSmoothOfDimension_openLocus (U : TopologicalSpace.Opens (PrimeSpectrum k)) :
    IsSmoothOfDimension (openLocus U) 0 := by
  let ι := {c : k // PrimeSpectrum.basicOpen c ≤ U}
  choose y ho _ hedge using fun c : ι => exists_chart_algebraLocus (c := c.1)
    (hP := range_comap_algebraMap_subset (U := (U : Set (PrimeSpectrum k)))) fun R h =>
      (range_comap_algebraMap_subset_basicOpen_iff.2 h).trans c.2
  have halg : ∀ c : ι, (y c).algebra = AffineChart.algebra ⟨_, ho c⟩ := fun c =>
    congrArg (fun g => algebraOf (g.app (op ⦋0⦌) (y c).1)) (dgPointsMap_algebra (toPoint _)).symm
  have h := fun c => (isSmoothOfDimension_iff_charts.1 (isSmoothOfDimension_point k)).2.2 ⟨_, ho c⟩
  refine isSmoothOfDimension_of_charts (c := y) (fun x hx => ?_) (isDerivedStack_openLocus U)
    (fun c => ?_) fun c => ?_
  · obtain ⟨t, ht⟩ := (PrimeSpectrum.isOpen_iff _).1 U.isOpen
    obtain ⟨w, ⟨e⟩, ⟨e'⟩⟩ := exists_dgPoint_edges (openLocus U) x
    obtain ⟨f, hf, hu⟩ := exists_isUnit_algebraMap_of_isField (R := piZeroObj x.1) (t := t) hx
      (((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2).trans (compl_eq_comm.1 ht).superset)
    obtain ⟨g⟩ := hedge ⟨f, fun q hq => not_not.1 fun h => hq (ht.le h hf)⟩ w
      (((pointMap (animatedAlgebras.piZero k) (openLocus U).proj e').hom.commutes f) ▸ hu.map _)
    have : Quasicategory (openLocus U).points := (isEquivalence_dgPoints_fst
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (openLocus U)).2.1
    exact ⟨_, (exists_comp_edge (animatedAlgebras.piZero k) (openLocus U).proj
      (g.map ((dgPoints (openLocus U)).ι ≫ fst _ _)) e).nonempty⟩
  · rw [halg]
    exact (h c).1
  · rw [halg]
    exact (h c).2

end DerivedGeometry.Prestack

end
