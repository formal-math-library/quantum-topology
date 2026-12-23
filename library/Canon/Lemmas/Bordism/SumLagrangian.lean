/-
Direct sums of subspaces of the cohomology of disjoint unions and the canonical diffeomorphisms.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CylinderEnds

/-!
# Direct sums of subspaces and the canonical diffeomorphisms of disjoint unions

The direct sum `BordismB.sumLagrangian L L'` of two subspaces of the first real cohomology of two
closed oriented manifolds is a subspace of the cohomology of their disjoint union.  The canonical
diffeomorphisms of disjoint unions, which exchange two pieces, move brackets and remove an empty
piece, carry direct sums to direct sums: the disjoint union of surfaces with subspaces is
commutative, associative and has the empty surface as a unit.

## Main results

* `BordismB.sumLagrangian_comap_sumComm`, `BordismB.sumLagrangian_comap_sumAssoc`,
  `BordismB.sumLagrangian_comap_emptySum`, `BordismB.sumLagrangian_comap_sumEmpty`: the direct sums
  carried by the four canonical diffeomorphisms.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

namespace BordismB

variable {m : ℕ} {M M' M'' : ClosedOrientedManifold m}

/-- Pull-backs of classes compose: `f^* (g^* a) = (g ∘ f)^* a`. -/
theorem map_map_singularCohomology {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (a : singularCohomologyB ℝ Z ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 g a) =
      singularCohomologyB.map ℝ ℝ 1 (g.comp f) a :=
  (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 g f) a).symm

/-- The exchange of the two pieces of a disjoint union carries a direct sum of two subspaces to
the direct sum in the other order: the classes of `M' ⊔ M` in the sum of `L'` and `L` are those
whose pull-back along the exchange `M ⊔ M' ≃ M' ⊔ M` lies in the sum of `L` and `L'`. -/
theorem sumLagrangian_comap_sumComm (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    (sumLagrangian L L').comap (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩) =
      sumLagrangian L' L := by
  ext a
  have e1 : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩
        a) = singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(M.carrier, (M'.sum M).carrier)) a :=
    map_map_singularCohomology _ _ a
  have e2 : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩
        a) = singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(M'.carrier, (M'.sum M).carrier)) a :=
    map_map_singularCohomology _ _ a
  constructor
  · intro h
    have h1 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩
          a) ∈ L := h.1
    have h2 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.sumComm M M', (ClosedOrientedManifold.sumComm M M').continuous⟩
          a) ∈ L' := h.2
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h2, h1⟩
  · intro h
    have h1 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M'.carrier, (M'.sum M).carrier)) a ∈ L' := h.1
    have h2 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M.carrier, (M'.sum M).carrier)) a ∈ L := h.2
    rw [← e2] at h1
    rw [← e1] at h2
    exact ⟨h2, h1⟩

/-- The associativity diffeomorphism of disjoint unions carries direct sums of three subspaces to
each other: the classes of `M ⊔ (M' ⊔ M'')` in the sum of `L` and the sum of `L'` and `L''` are
those whose pull-back along `(M ⊔ M') ⊔ M'' ≃ M ⊔ (M' ⊔ M'')` lies in the sum of the sum of `L`
and `L'` and `L''`. -/
theorem sumLagrangian_comap_sumAssoc (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1))
    (L'' : Submodule ℝ (singularCohomologyB ℝ M''.carrier ℝ 1)) :
    (sumLagrangian (sumLagrangian L L') L'').comap (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumAssoc M M' M'',
          (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩) =
      sumLagrangian L (sumLagrangian L' L'') := by
  ext a
  have e1 : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C((M.sum M').carrier, ((M.sum M').sum M'').carrier))
        (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumAssoc M M' M'',
          (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ a)) =
      singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum (M'.sum M'')).carrier)) a :=
    (map_map_singularCohomology _ _ _).trans (map_map_singularCohomology _ _ a)
  have e2 : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C((M.sum M').carrier, ((M.sum M').sum M'').carrier))
        (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumAssoc M M' M'',
          (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ a)) =
      singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M'.carrier, (M'.sum M'').carrier)) (singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInr : C((M'.sum M'').carrier, (M.sum (M'.sum M'')).carrier)) a) :=
    ((map_map_singularCohomology _ _ _).trans (map_map_singularCohomology _ _ a)).trans
      (map_map_singularCohomology (ContinuousMap.sumInl : C(M'.carrier, (M'.sum M'').carrier))
        (ContinuousMap.sumInr : C((M'.sum M'').carrier, (M.sum (M'.sum M'')).carrier)) a).symm
  have e3 : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(M''.carrier, ((M.sum M').sum M'').carrier))
        (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumAssoc M M' M'',
          (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ a) =
      singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M''.carrier, (M'.sum M'').carrier))
        (singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInr : C((M'.sum M'').carrier, (M.sum (M'.sum M'')).carrier)) a) :=
    (map_map_singularCohomology _ _ a).trans
      (map_map_singularCohomology (ContinuousMap.sumInr : C(M''.carrier, (M'.sum M'').carrier))
        (ContinuousMap.sumInr : C((M'.sum M'').carrier, (M.sum (M'.sum M'')).carrier)) a).symm
  constructor
  · intro h
    have h1 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInl : C((M.sum M').carrier, ((M.sum M').sum M'').carrier))
          (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumAssoc M M' M'',
            (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ a)) ∈ L := h.1.1
    have h2 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)) (singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInl : C((M.sum M').carrier, ((M.sum M').sum M'').carrier))
          (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumAssoc M M' M'',
            (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ a)) ∈ L' := h.1.2
    have h3 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M''.carrier, ((M.sum M').sum M'').carrier))
          (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumAssoc M M' M'',
            (ClosedOrientedManifold.sumAssoc M M' M'').continuous⟩ a) ∈ L'' := h.2
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    exact ⟨h1, h2, h3⟩
  · intro h
    have h1 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum (M'.sum M'')).carrier)) a ∈ L := h.1
    have h2 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M'.carrier, (M'.sum M'').carrier)) (singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInr : C((M'.sum M'').carrier, (M.sum (M'.sum M'')).carrier)) a) ∈
        L' := h.2.1
    have h3 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M''.carrier, (M'.sum M'').carrier))
        (singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInr : C((M'.sum M'').carrier, (M.sum (M'.sum M'')).carrier)) a) ∈
        L'' := h.2.2
    rw [← e1] at h1
    rw [← e2] at h2
    rw [← e3] at h3
    exact ⟨⟨h1, h2⟩, h3⟩

/-- The diffeomorphism `∅ ⊔ M ≃ M` carries a subspace `L` to the direct sum of the zero subspace
of the empty manifold and `L`: the classes of `M` in `L` are those whose pull-back lies in the
direct sum. -/
theorem sumLagrangian_comap_emptySum (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (sumLagrangian (⊥ : Submodule ℝ
        (singularCohomologyB ℝ (ClosedOrientedManifold.empty m).carrier ℝ 1)) L).comap
      (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.emptySum M, (ClosedOrientedManifold.emptySum M).continuous⟩) =
      L := by
  ext a
  have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
    (X := (ClosedOrientedManifold.empty m).carrier) 1
  have e : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInr : C(M.carrier, ((ClosedOrientedManifold.empty m).sum M).carrier))
      (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.emptySum M, (ClosedOrientedManifold.emptySum M).continuous⟩ a) =
      a :=
    (map_map_singularCohomology _ _ a).trans
      (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a)
  constructor
  · intro h
    have h2 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M.carrier, ((ClosedOrientedManifold.empty m).sum M).carrier))
        (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.emptySum M, (ClosedOrientedManifold.emptySum M).continuous⟩
          a) ∈ L := h.2
    rwa [e] at h2
  · intro h
    refine ⟨?_, ?_⟩
    · exact (Submodule.mem_bot ℝ).2 (Subsingleton.elim _ _)
    · show singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(M.carrier, ((ClosedOrientedManifold.empty m).sum M).carrier))
        (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.emptySum M, (ClosedOrientedManifold.emptySum M).continuous⟩
          a) ∈ L
      rwa [e]

/-- The diffeomorphism `M ⊔ ∅ ≃ M` carries a subspace `L` to the direct sum of `L` and the zero
subspace of the empty manifold: the classes of `M` in `L` are those whose pull-back lies in the
direct sum. -/
theorem sumLagrangian_comap_sumEmpty (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (sumLagrangian L (⊥ : Submodule ℝ
        (singularCohomologyB ℝ (ClosedOrientedManifold.empty m).carrier ℝ 1))).comap
      (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumEmpty M, (ClosedOrientedManifold.sumEmpty M).continuous⟩) =
      L := by
  ext a
  have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
    (X := (ClosedOrientedManifold.empty m).carrier) 1
  have e : singularCohomologyB.map ℝ ℝ 1
      (ContinuousMap.sumInl : C(M.carrier, (M.sum (ClosedOrientedManifold.empty m)).carrier))
      (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumEmpty M, (ClosedOrientedManifold.sumEmpty M).continuous⟩ a) =
      a :=
    (map_map_singularCohomology _ _ a).trans
      (LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1) a)
  constructor
  · intro h
    have h1 : singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum (ClosedOrientedManifold.empty m)).carrier))
        (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.sumEmpty M, (ClosedOrientedManifold.sumEmpty M).continuous⟩
          a) ∈ L := h.1
    rwa [e] at h1
  · intro h
    refine ⟨?_, ?_⟩
    · show singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum (ClosedOrientedManifold.empty m)).carrier))
        (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.sumEmpty M, (ClosedOrientedManifold.sumEmpty M).continuous⟩
          a) ∈ L
      rwa [e]
    · exact (Submodule.mem_bot ℝ).2 (Subsingleton.elim _ _)

end BordismB
