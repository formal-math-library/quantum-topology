import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology

/-!
# Continuous families of linear isometries

A family of linear isometries `U → U'` is continuous exactly when its values on every
finite-dimensional subspace depend continuously on the parameter and the vector together.

## Main results

* `ComplementaryLemmas.continuous_isometries_iff`
-/

universe u v w

open CoordinateFree FoundationalLemmas Topology

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type v} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] {P : Type w} [TopologicalSpace P]

/-- A family of linear isometries is continuous if and only if it is jointly continuous on every
finite-dimensional subspace. -/
theorem continuous_isometries_iff {ξ : P → LinearIsometrySpace U U'} :
    Continuous ξ ↔ ∀ (V : Submodule ℝ U) [FiniteDimensional ℝ V],
      @Continuous (P × V) U' _ (colimitTopology U') fun p => ξ p.1 (p.2 : U) := by
  refine ⟨fun h V _ => @Continuous.comp _ _ U' _ _ (colimitTopology U') _ _
    (continuous_linearIsometrySpace_apply V) (h.prodMap continuous_id), fun h => ?_⟩
  refine continuous_induced_rng.2 ((@ContinuousMap.continuous_compactOpen _ U U' _
    (colimitTopology U) (colimitTopology U') _).2 fun C hC O hO => ?_)
  let S : Submodule ℝ U := Submodule.span ℝ C
  have hS : FiniteDimensional ℝ S := finiteDimensional_span_of_isCompact hC
  have hCn : IsCompact C := by
    have := @IsCompact.image U U (colimitTopology U) _ C id hC continuous_id_colimitTopology
    rwa [Set.image_id] at this
  have hC' : IsCompact ((Subtype.val : S → U) ⁻¹' C) :=
    S.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hCn
  have hopen : IsOpen ((fun p : P × S => ξ p.1 (p.2 : U)) ⁻¹' O) :=
    (@continuous_def _ _ _ (colimitTopology U') _).1 (h S) O hO
  refine isOpen_iff_mem_nhds.2 fun p hp => Filter.mem_of_superset
    (hC'.eventually_forall_of_forall_eventually (x₀ := p) (P := fun q r => ξ q (r : U) ∈ O)
      fun r hr => hopen.mem_nhds (x := (p, r)) (hp hr)) ?_
  intro q hq x hx
  exact hq ⟨x, Submodule.subset_span hx⟩ hx

end ComplementaryLemmas
