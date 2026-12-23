/-
The realisation of a spatial refinement on the cube of dimension one with one empty value.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.EmptyRefinement
import Canon.Lemmas.Burnside.RealizationOne
import Canon.Lemmas.Topology.FormalSuspensionWedge

/-!
# The realisation on the cube of dimension one, with an empty value at one vertex

The cube `2^1` has the vertices `1` and `0` and a morphism `1 ⟶ 0`. Let `F` be a functor on
`2^1` with values in the Burnside category, with a `k`-dimensional spatial refinement.

If `F(0)` is empty, the space of the realisation is the reduced suspension of the wedge of
`k`-dimensional spheres over `F(1)`, which is the wedge of spheres of dimension `k + 1`. So
the realisation is stably homotopy equivalent to the formal suspension of the discrete space
`F(1)` with a disjoint base point: the elements at the vertex `1` appear one dimension higher.

If `F(1)` is empty, the space of the realisation is the wedge of `k`-dimensional spheres over
`F(0)`, and the realisation is stably homotopy equivalent to the discrete space `F(0)` with a
disjoint base point, without formal suspensions.

## Main results

* `Burnside.nonempty_spatialRefinement_one_of_isEmpty`: such a functor has spatial
  refinements of every dimension.
* `Burnside.SpatialRefinement.exists_homeomorph_realization_one_suspension`,
  `Burnside.SpatialRefinement.stablyEquivalent_realization_one_suspension`,
  `Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_suspension`: the case
  of an empty set at the vertex `0`.
* `Burnside.SpatialRefinement.exists_homeomorph_realization_one_zero`,
  `Burnside.SpatialRefinement.stablyEquivalent_realization_one_zero`,
  `Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_one_zero`: the case of an
  empty set at the vertex `1`.
-/

universe u v w

open CategoryTheory Topology AlgebraicTopology

namespace Burnside

/-- A functor on the cube `2^1` with an empty set at one of the two vertices has spatial
refinements of every dimension: the correspondence of the morphism `1 ⟶ 0` is empty. -/
theorem nonempty_spatialRefinement_one_of_isEmpty
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{u}) (k : ℕ)
    (h : IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier ∨
      IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier) :
    Nonempty (SpatialRefinement F k) := by
  refine nonempty_spatialRefinement_of_isEmpty (chainLengthLE_cube 1) F k fun x y p hp => ?_
  have hw := Cube.weight_add_length_le p hp.1
  have hlen := hp.2.1
  have h₀ : (⟨fun _ => false⟩ : Cube 1).weight = 0 := rfl
  have h₁ : (⟨fun _ => true⟩ : Cube 1).weight = 1 := rfl
  have hx : x = ⟨fun _ => true⟩ := by
    rcases CubePlus.eq_or_eq_of_cube_one x with rfl | rfl
    · rfl
    · omega
  have hy : y = ⟨fun _ => false⟩ := by
    rcases CubePlus.eq_or_eq_of_cube_one y with rfl | rfl
    · subst hx
      omega
    · rfl
  subst hx hy
  rcases h with h | h
  · exact ⟨fun a => h.false ((F.map (composePath p).toLoc).source a)⟩
  · exact ⟨fun a => h.false ((F.map (composePath p).toLoc).target a)⟩

namespace SpatialRefinement

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{u}} {k : ℕ}

/-- For the cube of dimension one and a functor with no element at the vertex `0`, the space
of the realisation of a `k`-dimensional spatial refinement is the wedge of spheres of
dimension `k + 1` over the set at the vertex `1`, by a homeomorphism that keeps the base
points: it is the reduced suspension of the wedge of spheres of dimension `k`. -/
theorem exists_homeomorph_realization_one_suspension (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier] :
    ∃ e : BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier (k + 1) ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt := by
  have : Subsingleton (BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k) :=
    BoxMap.Wedge.subsingleton_of_isEmpty _ k
  obtain ⟨e, he⟩ := CubePlus.exists_homeomorph_hocolim_extend_one_suspension R.diagram
  let e₂ : (PointedTopCat.suspension.obj (PointedTopCat.of
      (BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier k) BoxMap.Wedge.base)).right ≃ₜ
        BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier (k + 1) :=
    BoxMap.Wedge.suspensionHomeomorph _ k
  have he₂ : e₂ (e (HomotopyCoherentDiagram.Hocolim (CubePlus.extend R.diagram)).pt) =
      BoxMap.Wedge.base :=
    (congrArg e₂ he).trans BoxMap.Wedge.suspensionHomeomorph_pt
  exact ⟨(e.trans e₂).symm, (Homeomorph.symm_apply_eq _).2 he₂.symm⟩

/-- For the cube of dimension one and a functor with no element at the vertex `1`, the space
of the realisation of a `k`-dimensional spatial refinement is the wedge of spheres of
dimension `k` over the set at the vertex `0`, by a homeomorphism that keeps the base
points. -/
theorem exists_homeomorph_realization_one_zero (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier] :
    ∃ e : BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt := by
  have : Subsingleton (BoxMap.Wedge (F.obj ⟨⟨fun _ => true⟩⟩).carrier k) :=
    BoxMap.Wedge.subsingleton_of_isEmpty _ k
  exact CubePlus.exists_homeomorph_hocolim_extend_one_zero R.diagram

/-- **The realisation of a functor on `2^1` with no element at the vertex `0`.** It is stably
homotopy equivalent to the formal suspension of the discrete space `F(1)` with a disjoint
base point: the elements at the vertex `1` appear one dimension higher. -/
theorem stablyEquivalent_realization_one_suspension (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier] :
    R.realization.StablyEquivalent
      ⟨BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => true⟩⟩).carrier 0, 1⟩ := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_one_suspension R
  have h := FormalSuspension.stablyEquivalent_of_homeomorph_wedge R.realization e he
  have hd : R.realization.degree + ((k + 1 : ℕ) : ℤ) = 1 := by
    change -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1
    push_cast
    ring
  rwa [hd] at h

/-- **The realisation of a functor on `2^1` with no element at the vertex `1`.** It is stably
homotopy equivalent to the discrete space `F(0)` with a disjoint base point, without formal
suspensions. -/
theorem stablyEquivalent_realization_one_zero (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier] :
    R.realization.StablyEquivalent
      ⟨BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => false⟩⟩).carrier 0, 0⟩ := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_one_zero R
  have h := FormalSuspension.stablyEquivalent_of_homeomorph_wedge R.realization e he
  have hd : R.realization.degree + ((k : ℕ) : ℤ) = 0 := neg_add_cancel _
  rwa [hd] at h

variable (S : Type w) [CommRing S] (A : Type v) [AddCommGroup A] [Module S A]

/-- If `F(0)` is empty and `F(1)` has one element, the reduced cohomology of the realisation
is the coefficient module in degree `1`. -/
theorem nonempty_reducedCohomology_realization_one_suspension (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier] :
    Nonempty (R.realization.reducedCohomology S A 1 ≃ₗ[S] A) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_one_suspension R
  refine FormalSuspension.nonempty_reducedCohomology_of_homeomorph_sphere R.realization e he S A
    ?_
  change (1 : ℤ) = -(k : ℤ) + ((k + 1 : ℕ) : ℤ)
  push_cast
  ring

/-- If `F(0)` is empty and `F(1)` has one element, the reduced cohomology of the realisation
vanishes in every degree other than `1`. -/
theorem subsingleton_reducedCohomology_realization_one_suspension (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => false⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => true⟩⟩).carrier]
    {i : ℤ} (hi : i ≠ 1) : Subsingleton (R.realization.reducedCohomology S A i) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_one_suspension R
  refine FormalSuspension.subsingleton_reducedCohomology_of_homeomorph_sphere R.realization e he
    S A ?_
  change i ≠ -(k : ℤ) + ((k + 1 : ℕ) : ℤ)
  push_cast
  intro h
  exact hi (h.trans (by ring))

/-- If `F(1)` is empty and `F(0)` has one element, the reduced cohomology of the realisation
is the coefficient module in degree `0`. -/
theorem nonempty_reducedCohomology_realization_one_zero (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier] :
    Nonempty (R.realization.reducedCohomology S A 0 ≃ₗ[S] A) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_one_zero R
  exact FormalSuspension.nonempty_reducedCohomology_of_homeomorph_sphere R.realization e he S A
    (neg_add_cancel _).symm

/-- If `F(1)` is empty and `F(0)` has one element, the reduced cohomology of the realisation
vanishes in every degree other than `0`. -/
theorem subsingleton_reducedCohomology_realization_one_zero (R : SpatialRefinement F k)
    [IsEmpty (F.obj ⟨⟨fun _ => true⟩⟩).carrier] [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier]
    {i : ℤ} (hi : i ≠ 0) : Subsingleton (R.realization.reducedCohomology S A i) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_one_zero R
  refine FormalSuspension.subsingleton_reducedCohomology_of_homeomorph_sphere R.realization e he
    S A ?_
  intro h
  exact hi (h.trans (neg_add_cancel _))

end SpatialRefinement

end Burnside
