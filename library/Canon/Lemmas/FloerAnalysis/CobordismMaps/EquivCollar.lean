/-
Equivalences of based cobordisms may respect the collars.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.Bordism.CollarHomotopy

/-!
# Equivalences of based cobordisms and the collars

An equivalence of based cobordisms only respects the identifications of the ends.  It may be
replaced by one which respects the collars near the ends, with a homotopic image of the arc, so
that it carries collared heights and their standard ends along.

## Main results

* `FloerAnalysis.BasedCobordism.IsEquiv.exists_respects_collars`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BasedCobordism

variable {X X' : BasedThreeManifold} {W W' : BasedCobordism X X'}

/-- An equivalence of based cobordisms may be assumed to respect the collars near the ends. -/
theorem IsEquiv.exists_respects_collars (h : IsEquiv W W') :
    ∃ (φ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.bordism.carrier) (ε : ℝ),
      W.bordism.orientation.Preserves W'.bordism.orientation φ ∧ 0 < ε ∧
      (∀ p, p.1.1 0 < ε → φ (W.bordism.inCollar p) = W'.bordism.inCollar p) ∧
      (∀ p, p.1.1 0 < ε → φ (W.bordism.outCollar p) = W'.bordism.outCollar p) ∧
      ((⟨φ, φ.continuous⟩ : C(W.bordism.carrier, W'.bordism.carrier)).comp
        W.arc.toContinuousMap).HomotopicRel W'.arc.toContinuousMap {0, 1} := by
  obtain ⟨ψ, hψ, hin, hout, harc⟩ := h
  obtain ⟨φ, ε, hφ, hε, hi, ho, hh⟩ :=
    W.bordism.exists_homotopicRel_respects_collars ψ hψ hin hout
  refine ⟨φ, ε, hφ, hε, hi, ho, (Manifold.homotopicRel_comp_of_mapsTo hh.symm W.arc.toContinuousMap
    ?_).trans harc⟩
  have hb := W.bordism.boundary_eq
  rintro t (rfl | rfl)
  · change W.arc 0 ∈ _
    rw [W.arc.source, hb]
    exact .inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · change W.arc 1 ∈ _
    rw [W.arc.target, hb]
    exact .inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

end FloerAnalysis.BasedCobordism

end
