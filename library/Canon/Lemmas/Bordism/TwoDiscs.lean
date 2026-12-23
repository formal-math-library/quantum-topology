/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.Topology.HomotopyGroupTrivial
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Real.Basic

/-!
# The cohomology of two discs

The disjoint union of two discs has `H⁰ = ℝ²`, by the values on the two discs, which the exchange
of the discs swaps, and no cohomology in positive degrees.
-/

noncomputable section

open AlgebraicTopology

namespace BordismB

/-- The disc is contractible. -/
theorem contractibleSpace_carrier_disc : ContractibleSpace disc.carrier := by
  obtain ⟨ι, h⟩ := disc_spec
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  exact (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)).contractibleSpace

/-- Two discs, a bordism from nothing to two circles. -/
abbrev twoDiscs : BordismB ((ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1))
    (circle.sum circle) :=
  disc.sum disc

/-- The component of the first or of the second disc. -/
def discComponent (i : Fin 2) : ZerothHomotopy twoDiscs.carrier :=
  haveI := contractibleSpace_carrier_disc
  if i = 0 then ZerothHomotopy.mk (Sum.inl (Classical.arbitrary disc.carrier))
  else ZerothHomotopy.mk (Sum.inr (Classical.arbitrary disc.carrier))

theorem discComponent_bijective : Function.Bijective discComponent := by
  have := contractibleSpace_carrier_disc
  refine ⟨fun i j h => ?_, fun q => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [discComponent] at h ⊢
    · exact ZerothHomotopy.mk_inl_ne_mk_inr _ _ h
    · exact ZerothHomotopy.mk_inl_ne_mk_inr _ _ h.symm
  · obtain ⟨x | x, rfl⟩ := ZerothHomotopy.mk_surjective q
    · exact ⟨0, Quotient.sound ((PathConnectedSpace.joined _ _).map continuous_inl)⟩
    · exact ⟨1, Quotient.sound ((PathConnectedSpace.joined _ _).map continuous_inr)⟩

/-- `H⁰` of two discs is `ℝ²`, by the values on the two discs. -/
def degreeZeroEquiv : singularCohomologyB ℝ twoDiscs.carrier ℝ 0 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (singularCohomologyZeroEquiv ℝ twoDiscs.carrier ℝ).trans
    (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.ofBijective _ discComponent_bijective))

theorem singularCohomologyZeroEquiv_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : singularCohomologyB ℝ Y ℝ 0) (x : X) :
    singularCohomologyZeroEquiv ℝ X ℝ (singularCohomologyB.map ℝ ℝ 0 f c) (ZerothHomotopy.mk x) =
      singularCohomologyZeroEquiv ℝ Y ℝ c (ZerothHomotopy.mk (f x)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  rw [singularCohomologyB.map_mk, singularCohomologyZeroEquiv_mk, singularCohomologyZeroEquiv_mk,
    coe_singularCocycleMap, singularCochainMap_apply]
  rfl

/-- The exchange of the discs exchanges the two values. -/
theorem degreeZeroEquiv_map_swap (c : singularCohomologyB ℝ twoDiscs.carrier ℝ 0) (i : Fin 2) :
    degreeZeroEquiv (singularCohomologyB.map ℝ ℝ 0
      (⟨Sum.swap, continuous_sum_swap⟩ : C(twoDiscs.carrier, twoDiscs.carrier)) c) i =
      degreeZeroEquiv c (Equiv.swap 0 1 i) := by
  fin_cases i <;>
    simp [degreeZeroEquiv, discComponent, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply] <;>
    exact singularCohomologyZeroEquiv_map _ c _

/-- The cohomology of two discs vanishes in positive degrees. -/
theorem subsingleton_cohomology_twoDiscs {q : ℕ} (hq : q ≠ 0) :
    Subsingleton (singularCohomologyB ℝ twoDiscs.carrier ℝ q) := by
  have := contractibleSpace_carrier_disc
  have := subsingleton_singularCohomology_of_contractibleSpace (R := ℝ) (A := ℝ) disc.carrier hq
  refine ⟨fun a b => sub_eq_zero.1 ?_⟩
  exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ q _
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end BordismB

end
