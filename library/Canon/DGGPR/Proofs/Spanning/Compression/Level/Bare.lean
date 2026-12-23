/-
A closed surface as a surface without points of the unrolled theory.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# Surfaces without points

The surgery of a cylinder along a band, its height and its middle level use nothing of a
decorated surface but the surface.  A closed surface with a point in each component is such a
surface, without marked points and with the class `0`.

## Main definitions

* `DGGPR.Spanning.bareSurface`.

## Main results

* `DGGPR.Spanning.exists_bareSurface`: the points can be chosen off a set that contains no
  component.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace DGGPR.Spanning

/-- A surface of this library has a Lagrangian in the first cohomology of the other part of the library. -/
theorem exists_lagrangian_toOther (M : BordismB.ClosedOrientedManifold 2) :
    ∃ L, Canon.IsLagrangian M.toOther.cupForm L :=
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology M.toOther
  Canon.exists_isLagrangian M.toOther.cupForm_isAlt

/-- The surface `M` with the points `b`, one in each component, without marked points. -/
@[reducible]
def bareSurface (M : BordismB.ClosedOrientedManifold 2) {n : ℕ} (b : Fin n → M.carrier)
    (hb : Bijective fun i => (ConnectedComponents.mk (b i) : ConnectedComponents M.carrier)) :
    Canon.DecoratedSurface 2 where
  surface := M.toOther
  lagrangian := (exists_lagrangian_toOther M).choose
  isLagrangian := (exists_lagrangian_toOther M).choose_spec
  numComponents := n
  basePoint := b
  bijective_component := hb
  numPoints := 0
  point := Fin.elim0
  vector_ne_zero i := i.elim0
  injective_point i := i.elim0
  point_ne_basePoint i := i.elim0
  sign := Fin.elim0
  colour := Fin.elim0
  omega := 0
  omega_meridian i := i.elim0

/-- A point can be chosen in each component, off a set that contains no component. -/
theorem exists_bareSurface (M : BordismB.ClosedOrientedManifold 2) {A : Set M.carrier}
    (hA : ∀ x, ¬ connectedComponent x ⊆ A) :
    ∃ (n : ℕ) (b : Fin n → M.carrier),
      (Bijective fun i => (ConnectedComponents.mk (b i) : ConnectedComponents M.carrier)) ∧
        ∀ i, b i ∉ A := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents M.carrier)
  have h : ∀ i, ∃ x, x ∉ A ∧ ConnectedComponents.mk x = e.symm i := fun i => by
    obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (e.symm i)
    obtain ⟨x, hx, hxA⟩ := not_subset.1 (hA z)
    exact ⟨x, hxA, (ConnectedComponents.coe_eq_coe'.2 hx).trans hz⟩
  choose b hbA hb using h
  refine ⟨n, b, ?_, hbA⟩
  rw [show (fun i => (ConnectedComponents.mk (b i) : ConnectedComponents M.carrier)) = e.symm from
    funext hb]
  exact e.symm.bijective

/-- A component is not contained in a circle with a band about it. -/
theorem not_connectedComponent_subset_core {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ℝ × ℝ → M}
    (he : Canon.IsAnnularBand (𝓡 2) e) (x : M) :
    ¬ connectedComponent x ⊆ range fun t => e (t, 0) := fun h => by
  obtain ⟨t, ht⟩ := h mem_connectedComponent
  have hmem : e (t, 1) ∈ connectedComponent x := by
    rw [← ht]
    exact (isPreconnected_range he.contMDiff.continuous).subset_connectedComponent ⟨(t, 0), rfl⟩
      ⟨(t, 1), rfl⟩
  obtain ⟨s, hs⟩ := h hmem
  exact one_ne_zero (α := ℝ) (he.injective_mod (s, 0) (t, 1) hs).1.symm

end DGGPR.Spanning

end
