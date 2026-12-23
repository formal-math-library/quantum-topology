/-
The states of perturbation theory are of bounded order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# States of perturbation theory

If every interaction vertex has at least three half-edges, then twice the power of `ħ` in a term of
the state plus the number of its fields is at least the number of vertices up to a constant.  So
the states of perturbation theory are of bounded order.

## Main results

* `FieldTheoryResults.BVBFV.mem_boundedOrderStates_iff_of_isNormalisedState`,
  `FieldTheoryResults.BVBFV.mem_boundedOrderStates_iff_of_isSummedState`: **the states of perturbation theory
  are of bounded order.**
-/

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : ResidualSpace P}

/-- The value at one of the Feynman series of a theory vanishes below a perturbative order. -/
theorem coeff_eq_zero_of_isValueAtOne {V : Interaction n P.M ι} (hV : ∀ t, 3 ≤ V.arity t)
    {f : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hf : IsValueAtOne (W.state V) f) {l : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point}
    {e : ℤ} (he : 2 * e + listWeight l < -1) : (f l).coeff e = 0 := by
  rw [(hf l e).2]
  refine finsum_eq_zero_of_forall_eq_zero fun K => ?_
  by_contra hne
  have h1 := hasWeightBound_state V hV W l K e hne
  have h2 : listWeight l = ((l.map variableWeight).sum : ℕ) := by
    simp only [listWeight, Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => by
      obtain ⟨_ | c, v⟩ := x <;> rfl)
  omega

/-- **The states of perturbation theory are of bounded order**: if every vertex of the theory has at
least three half-edges, then its normalised state is of bounded order as soon as it is in the space
of states. -/
theorem mem_boundedOrderStates_iff_of_isNormalisedState {V : Interaction n P.M ι}
    (hV : ∀ t, 3 ≤ V.arity t)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState V W ψ) :
    ψ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation ↔
      ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  obtain ⟨κ, f, hκ, hf, rfl⟩ := hψ
  have hκ0 : κ ≠ 0 := by
    obtain ⟨e, z, hz, rfl⟩ := Supplements.ResidualTorsion.exists_eq_single hκ
    exact HahnSeries.single_ne_zero hz
  refine Submodule.smul_mem _ κ ⟨?_, -1, fun l e => coeff_eq_zero_of_isValueAtOne hV hf⟩
  have := Submodule.smul_mem _ κ⁻¹ h
  rwa [inv_smul_smul₀ hκ0] at this

/-- The same for the state of a theory with the vertex variable set to one. -/
theorem mem_boundedOrderStates_iff_of_isSummedState {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    (hV : ∀ t, 3 ≤ V.arity t)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : W.IsSummedState V ψ) :
    ψ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation ↔
      ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation :=
  mem_boundedOrderStates_iff_of_isNormalisedState hV (isSummedState_iff.1 hψ)

end FieldTheoryResults.BVBFV
