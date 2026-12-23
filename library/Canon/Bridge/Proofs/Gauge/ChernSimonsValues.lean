/-
The values of the Chern–Simons functional on flat `SU(n)`-connections in the two parts of the library.
-/
import Canon.Bridge.Proofs.Gauge.ChernSimons
import Canon.Lemmas.Gauge.SpecialUnitarySimple

/-!
# The values on flat connections in the two parts of the library

The Dynkin index of `SU(n)` is one, so the values of the basic functional on flat connections are
those of the other part of the library's functional.

## Main results

* `Gauge.flatChernSimonsValues_eq_other`: the two sets of values on flat connections agree.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open MeasureTheory Set Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The Dynkin index of `SU(n)`, `n ≥ 2`, is one. -/
theorem dynkinIndex_specialUnitaryGroup_of_two_le (hn : 2 ≤ n) :
    dynkinIndex (Matrix.specialUnitaryGroup (Fin n) ℂ) = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  show sInf {r : ℝ | 2 * r ∈ sl2Traces (Submodule.span ℂ
    (lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ)) : Set (Matrix (Fin n) (Fin n) ℂ))} = 1
  rw [sInf_setOf_mul_mem _ two_pos, (isLeast_sl2Traces_span_lieAlgebra le_rfl).csInf_eq,
    div_self two_ne_zero]

/-- **The two sets of values on flat connections agree.** -/
theorem flatChernSimonsValues_eq_other (hn : 2 ≤ n) {o : Manifold.Orientation (𝓡 3) M}
    {oN : Canon.ManifoldOrientation (𝓡 3) N} (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hΨ : o.Preserves (Manifold.Orientation.ofOther oN) Ψ) :
    flatChernSimonsValues o (Matrix.specialUnitaryGroup (Fin n) ℂ) =
      {c | ∃ (A : Canon.MatrixOneForm (𝓡 3) N n) (s : ℝ), Canon.IsSUConnection A ∧
        Canon.IsFlatConnection A ∧ Canon.IsChernSimonsInvariant oN A s ∧
          (s : AddCircle (1 : ℝ)) = c} := by
  have : T2Space N := Ψ.toHomeomorph.t2Space
  have : CompactSpace N := Ψ.toHomeomorph.compactSpace
  have hbasic : ∀ B : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ),
      flatChernSimonsValues.basic o B = chernSimons o B := fun B => by
    unfold flatChernSimonsValues.basic
    rw [dynkinIndex_specialUnitaryGroup_of_two_le hn, if_neg one_ne_zero, Complex.ofReal_one,
      div_one]
  ext c
  constructor
  · rintro ⟨-, -, B, x, hflat, hx, rfl⟩
    obtain ⟨A, hA, hAB⟩ := exists_other_of_connection Ψ B
    obtain ⟨s, hs⟩ := (Canon.existsUnique_isChernSimonsInvariant oN
      finrank_euclideanSpace_fin hn hA).exists
    rw [hbasic, chernSimons_eq_of_other Ψ hΨ hAB hs, Complex.ofReal_inj] at hx
    exact ⟨A, s, hA, (B.isFlat_iff_other Ψ hA hAB).1 hflat, hs, by rw [hx]⟩
  · rintro ⟨A, s, hA, hflat, hs, rfl⟩
    obtain ⟨B, hAB⟩ := exists_connection_of_other Ψ hA
    exact ⟨isCompactSimplyConnectedSimple_specialUnitaryGroup hn,
      ⟨‹CompactSpace M›, ModelWithCorners.Boundaryless.boundary_eq_empty,
        finrank_euclideanSpace_fin⟩, B, s,
      (B.isFlat_iff_other Ψ hA hAB).2 hflat,
      (hbasic B).trans (chernSimons_eq_of_other Ψ hΨ hAB hs), rfl⟩

end Gauge
