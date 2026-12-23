/-
When the first cohomology of a surface vanishes.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Count
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.Lemmas.Topology.SumComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedSphere
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model

/-!
# Surfaces without first cohomology

A connected closed oriented surface has vanishing first real cohomology exactly when it is simply
connected.  The first Betti number of a disjoint union is the sum, so the first Betti number of
any closed oriented surface vanishes exactly when all its components are simply connected.

## Main results

* `BordismB.ClosedOrientedManifold.finrank_cohomologyOne_sum`.
* `BordismB.ClosedOrientedManifold.finrank_cohomologyOne_eq_zero_iff`.
* `DGGPR.Spanning.exists_not_simplyConnectedSpace_of_betti_ne_zero`.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology

noncomputable section

/-- A homeomorphism carries components onto components. -/
private theorem Homeomorph.image_connectedComponent' {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : X ≃ₜ Y) (x : X) :
    φ '' connectedComponent x = connectedComponent (φ x) := by
  refine (φ.continuous.image_connectedComponent_subset x).antisymm fun y hy => ?_
  refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
  simpa using φ.symm.continuous.image_connectedComponent_subset (φ x) ⟨y, hy, rfl⟩

namespace BordismB.ClosedOrientedManifold

/-- Homeomorphic surfaces have the same first Betti number. -/
theorem finrank_cohomologyOne_congr {A B : ClosedOrientedManifold 2}
    (φ : A.carrier ≃ₜ B.carrier) :
    finrank ℝ (singularCohomologyB ℝ A.carrier ℝ 1) =
      finrank ℝ (singularCohomologyB ℝ B.carrier ℝ 1) := by
  let f : C(A.carrier, B.carrier) := ⟨φ, φ.continuous⟩
  let g : C(B.carrier, A.carrier) := ⟨φ.symm, φ.symm.continuous⟩
  have hfg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext φ.apply_symm_apply
  have hgf : g.comp f = ContinuousMap.id _ := ContinuousMap.ext φ.symm_apply_apply
  exact (LinearEquiv.ofLinearMap (singularCohomologyB.map ℝ ℝ 1 g)
    (singularCohomologyB.map ℝ ℝ 1 f)
    (by rw [← singularCohomologyB.map_comp, hfg, singularCohomologyB.map_id])
    (by rw [← singularCohomologyB.map_comp, hgf, singularCohomologyB.map_id])).finrank_eq

/-- The first Betti number of a disjoint union is the sum. -/
theorem finrank_cohomologyOne_sum (A B : ClosedOrientedManifold 2) :
    finrank ℝ (singularCohomologyB ℝ (A.sum B).carrier ℝ 1) =
      finrank ℝ (singularCohomologyB ℝ A.carrier ℝ 1) +
        finrank ℝ (singularCohomologyB ℝ B.carrier ℝ 1) := by
  have := A.finiteDimensional_cohomologyOne
  have := B.finiteDimensional_cohomologyOne
  rw [← Module.finrank_prod]
  exact (LinearEquiv.ofBijective _ (bijective_prod_map_sumInl_map_sumInr A B)).finrank_eq

/-- A connected closed oriented surface has no first real cohomology exactly when it is simply
connected. -/
theorem finrank_cohomologyOne_eq_zero_iff_simplyConnectedSpace (M : ClosedOrientedManifold 2)
    [ConnectedSpace M.carrier] :
    finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 1) = 0 ↔ SimplyConnectedSpace M.carrier := by
  have hS : SimplyConnectedSpace Canon.SphereCurves.sphere₂.carrier :=
    Canon.simplyConnectedSpace_sphere (by simp)
  have := Canon.Neck.subsingleton_realFirstCohomology_sphere
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface M.toOther
    obtain ⟨n, e', -⟩ :=
      Canon.StandardSurface.exists_diffeomorph_standardSurface Canon.SphereCurves.sphere₂
    have h₁ := (finrank_cohomologyOne_of_homeomorph e.toHomeomorph).symm.trans h
    have h₂ := finrank_cohomologyOne_of_homeomorph e'.toHomeomorph
    rw [(otherRealCohomologyEquiv _).finrank_eq, Module.finrank_zero_of_subsingleton] at h₂
    obtain rfl : g = n := by omega
    exact (e.trans e'.symm).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨D, -⟩ := M.toOther.exists_diffeomorph_sphere_of_simplyConnected
    exact (finrank_cohomologyOne_congr (B := ofOther Canon.SphereCurves.sphere₂)
      D.toHomeomorph).trans
      ((otherRealCohomologyEquiv _).finrank_eq.trans Module.finrank_zero_of_subsingleton)

/-- **A closed oriented surface has no first real cohomology exactly when every component is
simply connected.** -/
theorem finrank_cohomologyOne_eq_zero_iff (M : ClosedOrientedManifold 2) :
    finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 1) = 0 ↔
      ∀ x : M.carrier, SimplyConnectedSpace (connectedComponent x) := by
  refine induction_on_components (P := fun M => finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 1) =
    0 ↔ ∀ x : M.carrier, SimplyConnectedSpace (connectedComponent x)) ?_ ?_ ?_ M
  · intro A B φ _ h
    rw [← finrank_cohomologyOne_congr φ.toHomeomorph, h]
    have key : ∀ a : A.carrier, (connectedComponent a : Set A.carrier) ≃ₜ
        (connectedComponent (φ a) : Set B.carrier) := fun a =>
      (φ.toHomeomorph.image _).trans
        (Homeomorph.setCongr (φ.toHomeomorph.image_connectedComponent' a))
    refine ⟨fun ha b => ?_, fun hb a => ?_⟩
    · obtain ⟨a, rfl⟩ := φ.toEquiv.surjective b
      have := ha a
      exact (key a).symm.toHomotopyEquiv.simplyConnectedSpace
    · have := hb (φ a)
      exact (key a).toHomotopyEquiv.simplyConnectedSpace
  · have : IsEmpty (empty 2).carrier := inferInstance
    have := singularCohomologyB.subsingleton_of_isEmpty (R := ℝ) (X := (empty 2).carrier)
      (A := ℝ) (n := 1)
    exact ⟨fun _ x => isEmptyElim x, fun _ => Module.finrank_zero_of_subsingleton⟩
  · intro A B hA hB
    rw [finrank_cohomologyOne_sum, Nat.add_eq_zero_iff, hB,
      A.finrank_cohomologyOne_eq_zero_iff_simplyConnectedSpace]
    have kl : ∀ a : A.carrier, A.carrier ≃ₜ
        (connectedComponent (Sum.inl a : A.carrier ⊕ B.carrier) : Set (A.carrier ⊕ B.carrier)) :=
      fun a => (Homeomorph.Set.univ A.carrier).symm.trans
        ((Topology.IsEmbedding.inl.homeomorphImage univ).trans (Homeomorph.setCongr (by
          rw [connectedComponent_sumInl, PreconnectedSpace.connectedComponent_eq_univ])))
    have kr : ∀ b : B.carrier, (connectedComponent b : Set B.carrier) ≃ₜ
        (connectedComponent (Sum.inr b : A.carrier ⊕ B.carrier) : Set (A.carrier ⊕ B.carrier)) :=
      fun b => (Topology.IsEmbedding.inr.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponent_sumInr b).symm)
    refine ⟨?_, fun h => ⟨?_, fun b => ?_⟩⟩
    · rintro ⟨hsc, hb⟩ (a | b)
      · have := hsc
        exact (kl a).symm.toHomotopyEquiv.simplyConnectedSpace
      · have := hb b
        exact (kr b).symm.toHomotopyEquiv.simplyConnectedSpace
    · obtain ⟨a⟩ := hA.toNonempty
      exact (kl a).toHomotopyEquiv.simplyConnectedSpace_iff.2 (h (Sum.inl a))
    · exact (kr b).toHomotopyEquiv.simplyConnectedSpace_iff.2 (h (Sum.inr b))

end BordismB.ClosedOrientedManifold

namespace DGGPR.Spanning

universe u

variable {C : Type u}

/-- A surface with first cohomology has a component that is not simply connected. -/
theorem exists_not_simplyConnectedSpace_of_betti_ne_zero {S : DecoratedSurface C}
    (h : betti S ≠ 0) :
    ∃ x : S.surface.carrier, ¬ SimplyConnectedSpace (connectedComponent x) := by
  by_contra! hne
  exact h ((S.surface.finrank_cohomologyOne_eq_zero_iff).2 hne)

end DGGPR.Spanning

end
