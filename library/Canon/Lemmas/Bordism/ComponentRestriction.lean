/-
The cohomology classes of a space which vanish on the complement of a connected component.
-/
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Classes which vanish off a connected component

The cohomology of a space with finitely many connected components is the direct sum of the
cohomologies of the components.  The summand of a component is met here as the module of the
classes of the space whose restriction to the complement of the component vanishes.

## Main results

* `AlgebraicTopology.singularCohomologyB.ker_map_val_eq_top`,
  `AlgebraicTopology.singularCohomologyB.ker_map_val_eq_bot`: every class vanishes on the empty
  subset, and only zero vanishes on the whole space.
* `AlgebraicTopology.singularCohomologyB.ker_map_val_compl_connectedComponent`: in a connected
  space all classes vanish on the complement of the connected component of a point.
* `AlgebraicTopology.connectedComponent_inl`, `AlgebraicTopology.connectedComponent_inr`: the
  connected components of the points of a disjoint union of two connected spaces.
* `AlgebraicTopology.singularCohomologyB.ker_map_val_compl_connectedComponent_inl`,
  `AlgebraicTopology.singularCohomologyB.ker_map_val_compl_connectedComponent_inr`: in a disjoint
  union of two spaces the first of which is connected, the classes which vanish on the complement
  of the component of a point of the first summand are those which vanish on the second summand,
  and likewise with the two summands exchanged.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u v w

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (R : Type w) [CommRing R]
  (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)

/-- The cohomology of a space without points vanishes. -/
theorem singularCohomologyB.subsingleton_of_isEmpty [IsEmpty X] :
    Subsingleton (singularCohomologyB R X A n) := by
  have := isEmpty_singularSimplex (X := X) n
  unfold singularCohomologyB
  infer_instance

/-- Every cohomology class vanishes on the empty subset. -/
theorem singularCohomologyB.ker_map_val_eq_top {U : Set X} (hU : U = ∅) :
    LinearMap.ker (singularCohomologyB.map R A n
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X))) = ⊤ := by
  subst hU
  have : IsEmpty ↥(∅ : Set X) := isEmpty_coe_sort.2 rfl
  have := singularCohomologyB.subsingleton_of_isEmpty (X := ↥(∅ : Set X)) R A n
  exact LinearMap.ker_eq_top.2 (LinearMap.ext fun x => Subsingleton.elim _ _)

/-- Only the zero class vanishes on the whole space. -/
theorem singularCohomologyB.ker_map_val_eq_bot {U : Set X} (hU : U = univ) :
    LinearMap.ker (singularCohomologyB.map R A n
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X))) = ⊥ := by
  subst hU
  refine LinearMap.ker_eq_bot.2 fun a b hab => ?_
  have h := congrArg (singularCohomologyB.map R A n
    (⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩ : C(X, ↥(univ : Set X)))) hab
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h
  have hid : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(univ : Set X), X)).comp
      (⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩ : C(X, ↥(univ : Set X))) = ContinuousMap.id X :=
    rfl
  rwa [hid, singularCohomologyB.map_id, LinearMap.id_apply, LinearMap.id_apply] at h

/-- In a connected space every cohomology class vanishes on the complement of the connected
component of a point, which is empty. -/
theorem singularCohomologyB.ker_map_val_compl_connectedComponent [PreconnectedSpace X] (p : X) :
    LinearMap.ker (singularCohomologyB.map R A n
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent p)ᶜ, X))) = ⊤ :=
  singularCohomologyB.ker_map_val_eq_top R A n
    (by rw [PreconnectedSpace.connectedComponent_eq_univ p, compl_univ])

/-- In a disjoint union whose first summand is connected, the connected component of a point of
the first summand is the first summand. -/
theorem connectedComponent_inl [ConnectedSpace X] (x : X) :
    connectedComponent (Sum.inl x : X ⊕ Y) = range Sum.inl := by
  refine Subset.antisymm ?_ ?_
  · exact (isClopen_range_inl (X := X) (Y := Y)).connectedComponent_subset (mem_range_self x)
  · exact (isConnected_range continuous_inl).subset_connectedComponent (mem_range_self x)

/-- In a disjoint union whose second summand is connected, the connected component of a point of
the second summand is the second summand. -/
theorem connectedComponent_inr [ConnectedSpace Y] (y : Y) :
    connectedComponent (Sum.inr y : X ⊕ Y) = range Sum.inr := by
  refine Subset.antisymm ?_ ?_
  · exact (isClopen_range_inr (X := X) (Y := Y)).connectedComponent_subset (mem_range_self y)
  · exact (isConnected_range continuous_inr).subset_connectedComponent (mem_range_self y)

/-- The cohomology classes of a disjoint union which vanish on the second summand, as a subset,
are those whose restriction to the second summand vanishes. -/
theorem singularCohomologyB.ker_map_val_range_inr {U : Set (X ⊕ Y)} (hU : U = range Sum.inr) :
    LinearMap.ker (singularCohomologyB.map R A n
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X ⊕ Y))) =
      LinearMap.ker (singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) := by
  subst hU
  let h : Y ≃ₜ ↥(range (Sum.inr : Y → X ⊕ Y)) := Topology.IsEmbedding.inr.toHomeomorph
  have h1 : (ContinuousMap.sumInr : C(Y, X ⊕ Y)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range (Sum.inr : Y → X ⊕ Y)), X ⊕ Y)).comp
        ⟨h, h.continuous⟩ := rfl
  have h2 : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range (Sum.inr : Y → X ⊕ Y)), X ⊕ Y)) =
      (ContinuousMap.sumInr : C(Y, X ⊕ Y)).comp ⟨h.symm, h.symm.continuous⟩ :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (h.apply_symm_apply z)).symm
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [h1, singularCohomologyB.map_comp, LinearMap.comp_apply, hx, map_zero]
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [h2, singularCohomologyB.map_comp, LinearMap.comp_apply, hx, map_zero]

/-- The cohomology classes of a disjoint union which vanish on the first summand, as a subset,
are those whose restriction to the first summand vanishes. -/
theorem singularCohomologyB.ker_map_val_range_inl {U : Set (X ⊕ Y)} (hU : U = range Sum.inl) :
    LinearMap.ker (singularCohomologyB.map R A n
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X ⊕ Y))) =
      LinearMap.ker (singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y))) := by
  subst hU
  let h : X ≃ₜ ↥(range (Sum.inl : X → X ⊕ Y)) := Topology.IsEmbedding.inl.toHomeomorph
  have h1 : (ContinuousMap.sumInl : C(X, X ⊕ Y)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range (Sum.inl : X → X ⊕ Y)), X ⊕ Y)).comp
        ⟨h, h.continuous⟩ := rfl
  have h2 : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range (Sum.inl : X → X ⊕ Y)), X ⊕ Y)) =
      (ContinuousMap.sumInl : C(X, X ⊕ Y)).comp ⟨h.symm, h.symm.continuous⟩ :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (h.apply_symm_apply z)).symm
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [h1, singularCohomologyB.map_comp, LinearMap.comp_apply, hx, map_zero]
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [h2, singularCohomologyB.map_comp, LinearMap.comp_apply, hx, map_zero]

/-- In a disjoint union whose first summand is connected, the classes which vanish on the
complement of the connected component of a point of the first summand are the classes whose
restriction to the second summand vanishes. -/
theorem singularCohomologyB.ker_map_val_compl_connectedComponent_inl [ConnectedSpace X] (x : X) :
    LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(connectedComponent (Sum.inl x : X ⊕ Y))ᶜ, X ⊕ Y))) =
      LinearMap.ker (singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y))) :=
  singularCohomologyB.ker_map_val_range_inr R A n
    (by rw [connectedComponent_inl, compl_range_inl])

/-- In a disjoint union whose second summand is connected, the classes which vanish on the
complement of the connected component of a point of the second summand are the classes whose
restriction to the first summand vanishes. -/
theorem singularCohomologyB.ker_map_val_compl_connectedComponent_inr [ConnectedSpace Y] (y : Y) :
    LinearMap.ker (singularCohomologyB.map R A n (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(connectedComponent (Sum.inr y : X ⊕ Y))ᶜ, X ⊕ Y))) =
      LinearMap.ker (singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y))) :=
  singularCohomologyB.ker_map_val_range_inl R A n
    (by rw [connectedComponent_inr, compl_range_inr])

end AlgebraicTopology
