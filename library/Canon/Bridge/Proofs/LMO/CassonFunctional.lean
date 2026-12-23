/-
The Casson invariant as a functional of the LMO invariant.
-/
import Canon.Bridge.Proofs.LMO.Universal
import Canon.Bridge.Proofs.WRT.LMODetermines
import Canon.Casson.Proofs.Existence

/-!
# The Casson invariant as a functional of the LMO invariant

Six times the Casson invariant is the coefficient of `q - 1` of the unified invariant, which has
degree three for the filtration by Y-graphs. So it is a linear functional of the terms of degree at
most one of the LMO invariant, which is universal.

## Main results

* `Canon.IsCassonInvariant.exists_eq_lmo`: the functional.
-/

noncomputable section

namespace Canon

open FiniteType

/-- **Six times the Casson invariant is a linear functional** of the terms of degree at most one of
the LMO invariant. -/
theorem IsCassonInvariant.exists_eq_lmo {lam : OrientedHomologySphere → ℤ}
    (hlam : IsCassonInvariant lam) :
    ∃ f : TrivalentSpace ℚ →ₗ[ℚ] ℚ, ∀ M : OrientedHomologySphere, ∃ z, M.IsLMOInvariant z ∧
      f (z 0 + z 1) = 6 * (lam M : ℚ) := by
  obtain ⟨J, hi, hJ⟩ := QuantumInvariant.exists_unifiedWRTInvariant_proved
  obtain ⟨⟨Z, hZ⟩, huniv⟩ := lmo_universality
  let J₀ : HomologySphereClass → HabiroRing ℤ :=
    Quot.lift (fun N : OrientedHomologySphere => J N.toClosedOrientedManifold)
      fun N N' h => hi N.toClosedOrientedManifold N'.toClosedOrientedManifold
        N.isIntegralHomologySphere h
  have hJ₀ : ∀ N : OrientedHomologySphere,
      N.IsUnifiedWRTInvariant N.isIntegralHomologySphere (J₀ (Quot.mk _ N)) := fun N =>
    hJ N.toClosedOrientedManifold N.isIntegralHomologySphere
  obtain ⟨f, hf⟩ := (huniv Z hZ _).2 _
    (Perturbative.isFiniteTypeHomologySphereInvariant_coeff_taylorOne
      yGraphFiltration_le_span_insertionBrackets J₀ (Perturbative.exists_insertion_order J₀ hJ₀) 1)
  have key : ∀ x : HomologySphereClass, ((PowerSeries.coeff 1 (HabiroRing.taylorOne (J₀ x)) : ℤ) :
      ℚ) = f (Z x 0 + Z x 1) := fun x => by
    simpa [Finset.sum_range_succ] using LinearMap.congr_fun hf (Finsupp.single x 1)
  refine ⟨f, fun M => ⟨_, hZ M, (key _).symm.trans ?_⟩⟩
  exact (congrArg Int.cast (hlam.coeff_one_taylorOne (hJ₀ M))).trans (by push_cast; rfl)

end Canon

end
