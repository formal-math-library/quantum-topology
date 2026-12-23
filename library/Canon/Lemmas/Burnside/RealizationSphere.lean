/-
The realisation of a spatial refinement on the cube of dimension zero is a wedge of spheres.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.Burnside.RealizationZero
import Canon.Lemmas.Topology.FormalSuspensionCohomology

/-!
# The realisation on the cube of dimension zero

The cube `2^0` has one vertex `v`.  The space of the realisation of a `k`-dimensional spatial
refinement of a functor `F` on `2^0` is the wedge `⋁_{a ∈ F(v)} S^k` of spheres at the vertex,
and the realisation is its `k`-fold formal desuspension.  So it is stably homotopy equivalent to
the discrete space `F(v)` with a disjoint base point, without formal suspensions: for a set
`F(v)` with one element this is the sphere spectrum, and for the empty set a point.

## Main results

* `Burnside.SpatialRefinement.exists_homeomorph_realization_zero`: the space of the realisation
  is the wedge of spheres at the vertex.
* `Burnside.SpatialRefinement.stablyEquivalent_realization_zero`: the realisation is stably
  homotopy equivalent to the wedge of spheres of dimension `0` at the vertex.
* `Burnside.SpatialRefinement.stablyEquivalent_realization_zero_of_unique`: for one element, it
  is the sphere spectrum.
* `Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_zero_of_unique`,
  `Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_zero_of_unique`,
  `Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_zero_of_isEmpty`: its
  reduced cohomology.
-/

universe u v w

open CategoryTheory Topology Topology.FormalSuspension AlgebraicTopology

namespace Burnside

namespace SpatialRefinement

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 0)) FiniteSet.{u}} {k : ℕ}

/-- For the cube of dimension zero, the space of the realisation of a spatial refinement is the
wedge of spheres at the vertex of the cube, by a homeomorphism that keeps the base points. -/
theorem exists_homeomorph_realization_zero (R : SpatialRefinement F k) (v : Cube 0) :
    ∃ e : BoxMap.Wedge (F.obj ⟨v⟩).carrier k ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt := by
  obtain ⟨e, he, -⟩ := CubePlus.exists_homeomorph_hocolim_extend_zero R.diagram v
  exact ⟨e, he⟩

/-- For the cube of dimension zero, the realisation of a `k`-dimensional spatial refinement is
the `k`-fold formal desuspension of the wedge of spheres of dimension `k` at the vertex. -/
theorem stablyEquivalent_realization_zero_wedge (R : SpatialRefinement F k) (v : Cube 0) :
    R.realization.StablyEquivalent ⟨BoxMap.Wedge.pointed (F.obj ⟨v⟩).carrier k, -(k : ℤ)⟩ := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_zero R v
  exact stablyEquivalent_of_basedHomotopyEquiv rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_symm
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he))

/-- **The realisation on the cube of dimension zero.**  The realisation of a spatial refinement
of a functor `F` on the cube `2^0` is stably homotopy equivalent to the wedge of spheres of
dimension `0` at the vertex, the discrete space `F(v)` with a disjoint base point, without
formal suspensions. -/
theorem stablyEquivalent_realization_zero (R : SpatialRefinement F k) (v : Cube 0) :
    R.realization.StablyEquivalent ⟨BoxMap.Wedge.pointed (F.obj ⟨v⟩).carrier 0, 0⟩ := by
  have h₁ := stablyEquivalent_realization_zero_wedge R v
  have h₂ : StablyEquivalent
      (⟨BoxMap.Wedge.pointed (F.obj ⟨v⟩).carrier k, -(k : ℤ)⟩ : FormalSuspension)
      ⟨(PointedTopCat.iteratedSuspension k).obj (BoxMap.Wedge.pointed (F.obj ⟨v⟩).carrier 0),
        -(k : ℤ)⟩ :=
    stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_symm
        (BoxMap.Wedge.nonempty_basedHomotopyEquiv_iteratedSuspension (F.obj ⟨v⟩).carrier k))
  have h₃ := stablyEquivalent_iteratedSuspension
    (BoxMap.Wedge.pointed (F.obj ⟨v⟩).carrier 0) k (-(k : ℤ))
  rw [neg_add_cancel] at h₃
  exact (h₁.trans h₂).trans h₃

/-- **The sphere spectrum.**  If the set `F(v)` at the vertex of the cube `2^0` has one element,
the realisation of a spatial refinement of `F` is stably homotopy equivalent to the sphere
spectrum: the space of the two truth values with the base point `true`, without formal
suspensions. -/
theorem stablyEquivalent_realization_zero_of_unique (R : SpatialRefinement F k) (v : Cube 0)
    [Unique (F.obj ⟨v⟩).carrier] :
    R.realization.StablyEquivalent (⟨PointedTopCat.of Bool true, 0⟩ : FormalSuspension.{0}) :=
  (stablyEquivalent_realization_zero R v).trans
    (stablyEquivalent_of_basedHomotopyEquiv rfl
      (BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool (F.obj ⟨v⟩).carrier))

variable (S : Type w) [CommRing S] (A : Type v) [AddCommGroup A] [Module S A]

/-- For the cube of dimension zero, the reduced cohomology of the realisation of a
`k`-dimensional spatial refinement in degree `m - k` is the cohomology of the wedge of spheres at
the vertex, relative to its base point, in degree `m`. -/
theorem nonempty_reducedCohomology_realization_zero (R : SpatialRefinement F k) (v : Cube 0)
    {i : ℤ} {m : ℕ} (hm : (m : ℤ) + -(k : ℤ) = i) :
    Nonempty (R.realization.reducedCohomology S A i ≃ₗ[S]
      relativeCohomology S (BoxMap.Wedge (F.obj ⟨v⟩).carrier k) A
        {(BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨v⟩).carrier k)} m) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_zero R v
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := S) (A := A)
    (ContinuousMap.nonempty_basedHomotopyEquiv_symm
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he)) m
  exact ⟨(reducedCohomologyEquiv S A R.realization hm).trans e'.symm⟩

/-- **The cohomology of the sphere spectrum.**  If the set `F(v)` at the vertex of the cube `2^0`
has one element, the reduced cohomology of the realisation of a spatial refinement of `F` in
degree `0` is the coefficient module. -/
theorem nonempty_reducedCohomology_realization_zero_of_unique (R : SpatialRefinement F k)
    (v : Cube 0) [Unique (F.obj ⟨v⟩).carrier] :
    Nonempty (R.realization.reducedCohomology S A 0 ≃ₗ[S] A) := by
  obtain ⟨e⟩ := nonempty_reducedCohomology_realization_zero S A R v (i := 0) (m := k)
    (add_neg_cancel _)
  obtain ⟨e'⟩ := BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv_of_unique S A
    (F.obj ⟨v⟩).carrier k
  exact ⟨e.trans e'⟩

/-- If the set `F(v)` at the vertex of the cube `2^0` has one element, the reduced cohomology of
the realisation of a spatial refinement of `F` vanishes in every degree other than `0`. -/
theorem subsingleton_reducedCohomology_realization_zero_of_unique (R : SpatialRefinement F k)
    (v : Cube 0) [Unique (F.obj ⟨v⟩).carrier] {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (R.realization.reducedCohomology S A i) := by
  by_cases h : -(k : ℤ) ≤ i
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + -(k : ℤ) = i := ⟨(i + k).toNat, by omega⟩
    obtain ⟨e⟩ := nonempty_reducedCohomology_realization_zero S A R v hm
    have := BoxMap.Wedge.subsingleton_relativeCohomology_of_unique S A (F.obj ⟨v⟩).carrier
      (k := k) (m := m) (by omega)
    exact e.toEquiv.subsingleton
  · exact subsingleton_reducedCohomology S A R.realization (lt_of_not_ge h)

/-- If the set `F(v)` at the vertex of the cube `2^0` is empty, the reduced cohomology of the
realisation of a spatial refinement of `F` vanishes in every degree: the space is a point. -/
theorem subsingleton_reducedCohomology_realization_zero_of_isEmpty (R : SpatialRefinement F k)
    (v : Cube 0) [IsEmpty (F.obj ⟨v⟩).carrier] (i : ℤ) :
    Subsingleton (R.realization.reducedCohomology S A i) := by
  by_cases h : -(k : ℤ) ≤ i
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + -(k : ℤ) = i := ⟨(i + k).toNat, by omega⟩
    obtain ⟨e⟩ := nonempty_reducedCohomology_realization_zero S A R v hm
    have := BoxMap.Wedge.subsingleton_relativeCohomology_of_isEmpty S A (F.obj ⟨v⟩).carrier k m
    exact e.toEquiv.subsingleton
  · exact subsingleton_reducedCohomology S A R.realization (lt_of_not_ge h)

/-- If the set `F(v)` at the vertex of the cube `2^0` is empty, the space of the realisation of a
spatial refinement of `F` has one point. -/
theorem subsingleton_realization_zero_of_isEmpty (R : SpatialRefinement F k) (v : Cube 0)
    [IsEmpty (F.obj ⟨v⟩).carrier] : Subsingleton R.realization.space.right := by
  obtain ⟨e, -⟩ := exists_homeomorph_realization_zero R v
  have := BoxMap.Wedge.subsingleton_of_isEmpty (F.obj ⟨v⟩).carrier k
  exact e.symm.injective.subsingleton

end SpatialRefinement

end Burnside
