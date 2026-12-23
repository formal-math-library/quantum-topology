/-
Poincaré duality of a closed oriented manifold in integral cohomology.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualityClosed
import Canon.Lemmas.Bordism.PoincareDualityMap
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularHomology.SurfaceClass

/-!
# Poincaré duality of a closed oriented manifold in integral cohomology

The Poincaré duality map of a closed oriented manifold is bijective in positive degrees, and the
cohomology of these degrees is finitely generated.

## Main results

* `BordismB.ClosedOrientedManifold.bijective_poincareDualMap`: Poincaré duality.
* `BordismB.ClosedOrientedManifold.finite_singularCohomologyB_of_pos`: finite generation.
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

/-- **Poincaré duality** of a closed oriented manifold in positive degrees: sending an integral
cohomology class to its cap product with the fundamental class is bijective. -/
theorem bijective_poincareDualMap {q p : ℕ} (M : ClosedOrientedManifold (q + 1 + (p + 1))) :
    Function.Bijective M.poincareDualMap := by
  obtain ⟨μ, hμ⟩ := M.exists_isFundamentalCycle
  have : IsManifold (𝓡 (q + 1 + (p + 1))) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hval : ∀ α : singularCocyclesB ℤ M.carrier ℤ (p + 1),
      M.poincareDualMap (q := q + 1) (p := p + 1) (Submodule.Quotient.mk α) =
        cycleClass ℤ (singularChainComplexB ℤ M.carrier) (q + 1)
          ((singularChainLinearEquivFinsupp ℤ M.carrier (q + 1)).symm
            (capChain (q + 1) (p + 1) (q + 1 + (p + 1)) α.1 μ)) := fun α =>
    (isPoincareDual_mk_iff α hμ).1 (isPoincareDual_poincareDualMap _)
  have hcyc : ∀ α : singularCocyclesB ℤ M.carrier ℤ (p + 1),
      singularChainBoundary M.carrier (q + 1)
        (capChain (q + 1) (p + 1) (q + 1 + (p + 1)) α.1 μ) = 0 := fun α =>
    singularChainBoundary_capChain_cocycle α hμ
  constructor
  · rw [injective_iff_map_eq_zero]
    intro γ hγ
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
    rw [hval] at hγ
    refine singularCohomologyB.mk_eq_zero_iff.2
      (hμ.mem_singularCoboundaries_of_capChain_eq_boundary rfl α.2 ?_)
    obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff _ 0 (hcyc α) (map_zero _)).1 (hγ.trans (by
      rw [map_zero (singularChainLinearEquivFinsupp ℤ M.carrier (q + 1)).symm]
      exact (cycleClass_zero ℤ (q + 1)).symm))
    exact ⟨a, ha.trans (sub_zero _)⟩
  · intro y
    obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi ((singularChainComplexB ℤ M.carrier).homologyπ (q + 1))) y
    obtain ⟨hd, hdc⟩ := cycleClass_iCycles (singularChainComplexB ℤ M.carrier) (q + 1) d
    set z := singularChainLinearEquivFinsupp ℤ M.carrier (q + 1)
      (((singularChainComplexB ℤ M.carrier).iCycles (q + 1)).hom d) with hzdef
    have hz : singularChainBoundary M.carrier (q + 1) z = 0 :=
      singularChainBoundary_eq_zero_of_isCycle _ hd
    obtain ⟨α, hα, a, ha⟩ := hμ.exists_capChain_sub_eq_boundary (p := p) rfl hz
    refine ⟨Submodule.Quotient.mk ⟨α, hα⟩, (hval ⟨α, hα⟩).trans ?_⟩
    rw [(cycleClass_symm_eq_iff _ z (hcyc ⟨α, hα⟩) hz).2 ⟨a, ha⟩, hzdef,
      LinearEquiv.symm_apply_apply, hdc]

/-- The integral cohomology of positive degree below the dimension of a closed oriented manifold
is finitely generated. -/
theorem finite_singularCohomologyB_of_pos {q p : ℕ}
    (M : ClosedOrientedManifold (q + 1 + (p + 1))) :
    Module.Finite ℤ (singularCohomologyB ℤ M.carrier ℤ (p + 1)) := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (q + 1 + (p + 1))) M.carrier
  have := hn.1 (q + 1)
  exact Module.Finite.of_injective _ M.bijective_poincareDualMap.1

end BordismB.ClosedOrientedManifold

end
