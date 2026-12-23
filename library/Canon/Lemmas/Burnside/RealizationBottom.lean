/-
The realisation of a spatial refinement of a functor that is empty away from the vertex
`(0, …, 0)` of the cube.
-/
import Canon.Lemmas.Burnside.RealizationSphere

/-!
# The realisation of a functor concentrated at the vertex `(0, …, 0)`

No morphism of `2^n_+` other than the identity leaves the vertex `(0, …, 0)` of the cube: it is
the terminal vertex of the cube, and it has no morphism to the further object `∗`.  So if the
spaces of a diagram on the cube at all the other vertices are points, the homotopy colimit of
its extension to `2^n_+` is the space at the vertex `(0, …, 0)`.

For a functor `F` on the cube with values in the Burnside category whose sets `F(w)` are empty
for `w ≠ (0, …, 0)`, the realisation of a `k`-dimensional spatial refinement is therefore the
`k`-fold formal desuspension of the wedge of spheres over the set `F(0, …, 0)`: no cell of the
cube is attached, and the realisation is stably homotopy equivalent to the discrete space
`F(0, …, 0)` with a disjoint base point, without formal suspensions.

## Main results

* `Burnside.CubePlus.exists_homeomorph_hocolim_extend_of_subsingleton`: the homotopy colimit
  is the space at the vertex `(0, …, 0)`.
* `Burnside.SpatialRefinement.stablyEquivalent_realization_of_isEmpty`,
  `Burnside.SpatialRefinement.stablyEquivalent_realization_of_isEmpty_of_unique`: the
  realisation up to stable homotopy equivalence.
* `Burnside.SpatialRefinement.nonempty_reducedCohomology_realization_of_isEmpty_of_unique`,
  `Burnside.SpatialRefinement.subsingleton_reducedCohomology_realization_of_isEmpty_of_unique`:
  its reduced cohomology, for a set `F(0, …, 0)` with one element.
-/

universe u v w

open CategoryTheory Topology Topology.FormalSuspension AlgebraicTopology HomotopyCoherentDiagram

namespace Burnside

namespace CubePlus

variable {n : ℕ}

/-- Every morphism of `2^n_+` with source the vertex `(0, …, 0)` is an identity. -/
theorem exists_eq_eqToHom_of_zeroVertex {y : CubePlus n}
    (f : (vertex ⟨fun _ => false⟩ : CubePlus n) ⟶ y) :
    ∃ h : (vertex ⟨fun _ => false⟩ : CubePlus n) = y, f = eqToHom h := by
  cases y with
  | vertex w =>
    obtain ⟨w⟩ := w
    have hw : w = fun _ => false := by
      funext i
      obtain ⟨g⟩ := f.down.down
      exact le_antisymm (g.down.down i) (Bool.false_le _)
    subst hw
    exact ⟨rfl, rfl⟩
  | star => exact absurd rfl f.down.down

/-- If the spaces of a homotopy coherent diagram on the cube `2^n` at the vertices other than
`(0, …, 0)` have at most one point, the homotopy colimit of its extension to `2^n_+` is the
space at the vertex `(0, …, 0)`: the inclusion of that space is a homeomorphism onto the
homotopy colimit, and it preserves the base points. -/
theorem exists_homeomorph_hocolim_extend_of_subsingleton {X : Cube n → Type w}
    [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v} (G : HomotopyCoherentDiagram X base)
    (hX : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → Subsingleton (X w)) :
    ∃ e : X ⟨fun _ => false⟩ ≃ₜ (Hocolim (extend G)).right,
      e (base ⟨fun _ => false⟩) = (Hocolim (extend G)).pt := by
  have hS : ∀ c : CubePlus n, c ≠ vertex ⟨fun _ => false⟩ → Subsingleton (Space X c) := by
    intro c hc
    cases c with
    | vertex w => exact hX w fun h => hc (congrArg vertex h)
    | star => exact inferInstanceAs (Subsingleton PUnit)
  obtain ⟨e, he, -⟩ := Hocolim.exists_homeomorph_of_forall_eqToHom (extend G)
    (x₀ := vertex ⟨fun _ => false⟩) exists_eq_eqToHom_of_zeroVertex hS
  exact ⟨e, he⟩

end CubePlus

namespace SpatialRefinement

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- If the sets `F(w)` are empty for the vertices `w` other than `(0, …, 0)`, the space of the
realisation of a spatial refinement of `F` is the wedge of spheres at the vertex `(0, …, 0)`, by
a homeomorphism that keeps the base points. -/
theorem exists_homeomorph_realization_of_isEmpty (R : SpatialRefinement F k)
    (hF : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → IsEmpty (F.obj ⟨w⟩).carrier) :
    ∃ e : BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k ≃ₜ R.realization.space.right,
      e BoxMap.Wedge.base = R.realization.space.pt :=
  CubePlus.exists_homeomorph_hocolim_extend_of_subsingleton R.diagram fun w hw =>
    haveI := hF w hw
    BoxMap.Wedge.subsingleton_of_isEmpty (F.obj ⟨w⟩).carrier k

/-- **The realisation of a functor concentrated at the vertex `(0, …, 0)`.**  If the sets `F(w)`
are empty for the vertices `w` other than `(0, …, 0)`, the realisation of a spatial refinement
of `F` is stably homotopy equivalent to the wedge of spheres of dimension `0` at the vertex
`(0, …, 0)`, the discrete space `F(0, …, 0)` with a disjoint base point, without formal
suspensions. -/
theorem stablyEquivalent_realization_of_isEmpty (R : SpatialRefinement F k)
    (hF : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → IsEmpty (F.obj ⟨w⟩).carrier) :
    R.realization.StablyEquivalent
      ⟨BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => false⟩⟩).carrier 0, 0⟩ := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_of_isEmpty R hF
  have h₁ : R.realization.StablyEquivalent
      ⟨BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => false⟩⟩).carrier k, -(k : ℤ)⟩ :=
    stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_symm
        (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he))
  have h₂ : StablyEquivalent
      (⟨BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => false⟩⟩).carrier k, -(k : ℤ)⟩ : FormalSuspension)
      ⟨(PointedTopCat.iteratedSuspension k).obj
        (BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => false⟩⟩).carrier 0), -(k : ℤ)⟩ :=
    stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_symm
        (BoxMap.Wedge.nonempty_basedHomotopyEquiv_iteratedSuspension
          (F.obj ⟨⟨fun _ => false⟩⟩).carrier k))
  have h₃ := stablyEquivalent_iteratedSuspension
    (BoxMap.Wedge.pointed (F.obj ⟨⟨fun _ => false⟩⟩).carrier 0) k (-(k : ℤ))
  rw [neg_add_cancel] at h₃
  exact (h₁.trans h₂).trans h₃

/-- **The sphere spectrum.**  If the set `F(0, …, 0)` has one element and the sets `F(w)` at the
other vertices are empty, the realisation of a spatial refinement of `F` is stably homotopy
equivalent to the sphere spectrum: the space of the two truth values with the base point
`true`, without formal suspensions. -/
theorem stablyEquivalent_realization_of_isEmpty_of_unique (R : SpatialRefinement F k)
    (hF : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → IsEmpty (F.obj ⟨w⟩).carrier)
    [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier] :
    R.realization.StablyEquivalent (⟨PointedTopCat.of Bool true, 0⟩ : FormalSuspension.{0}) :=
  (stablyEquivalent_realization_of_isEmpty R hF).trans
    (stablyEquivalent_of_basedHomotopyEquiv rfl
      (BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool (F.obj ⟨⟨fun _ => false⟩⟩).carrier))

variable (S : Type w) [CommRing S] (A : Type v) [AddCommGroup A] [Module S A]

/-- If the sets `F(w)` are empty for the vertices `w` other than `(0, …, 0)`, the reduced
cohomology of the realisation of a `k`-dimensional spatial refinement in degree `m - k` is the
cohomology of the wedge of spheres at the vertex `(0, …, 0)`, relative to its base point, in
degree `m`. -/
theorem nonempty_reducedCohomology_realization_of_isEmpty (R : SpatialRefinement F k)
    (hF : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → IsEmpty (F.obj ⟨w⟩).carrier)
    {i : ℤ} {m : ℕ} (hm : (m : ℤ) + -(k : ℤ) = i) :
    Nonempty (R.realization.reducedCohomology S A i ≃ₗ[S]
      relativeCohomology S (BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k) A
        {(BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨⟨fun _ => false⟩⟩).carrier k)} m) := by
  obtain ⟨e, he⟩ := exists_homeomorph_realization_of_isEmpty R hF
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := S) (A := A)
    (ContinuousMap.nonempty_basedHomotopyEquiv_symm
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he)) m
  exact ⟨(reducedCohomologyEquiv S A R.realization hm).trans e'.symm⟩

/-- If the set `F(0, …, 0)` has one element and the sets `F(w)` at the other vertices are empty,
the reduced cohomology of the realisation of a spatial refinement of `F` in degree `0` is the
coefficient module. -/
theorem nonempty_reducedCohomology_realization_of_isEmpty_of_unique (R : SpatialRefinement F k)
    (hF : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → IsEmpty (F.obj ⟨w⟩).carrier)
    [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier] :
    Nonempty (R.realization.reducedCohomology S A 0 ≃ₗ[S] A) := by
  obtain ⟨e⟩ := nonempty_reducedCohomology_realization_of_isEmpty S A R hF (i := 0) (m := k)
    (add_neg_cancel _)
  obtain ⟨e'⟩ := BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv_of_unique S A
    (F.obj ⟨⟨fun _ => false⟩⟩).carrier k
  exact ⟨e.trans e'⟩

/-- If the set `F(0, …, 0)` has one element and the sets `F(w)` at the other vertices are empty,
the reduced cohomology of the realisation of a spatial refinement of `F` vanishes in every
degree other than `0`. -/
theorem subsingleton_reducedCohomology_realization_of_isEmpty_of_unique
    (R : SpatialRefinement F k)
    (hF : ∀ w : Cube n, w ≠ ⟨fun _ => false⟩ → IsEmpty (F.obj ⟨w⟩).carrier)
    [Unique (F.obj ⟨⟨fun _ => false⟩⟩).carrier] {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (R.realization.reducedCohomology S A i) := by
  by_cases h : -(k : ℤ) ≤ i
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + -(k : ℤ) = i := ⟨(i + k).toNat, by omega⟩
    obtain ⟨e⟩ := nonempty_reducedCohomology_realization_of_isEmpty S A R hF hm
    have := BoxMap.Wedge.subsingleton_relativeCohomology_of_unique S A
      (F.obj ⟨⟨fun _ => false⟩⟩).carrier (k := k) (m := m) (by omega)
    exact e.toEquiv.subsingleton
  · exact subsingleton_reducedCohomology S A R.realization (lt_of_not_ge h)

end SpatialRefinement

end Burnside
