import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Cutting off families smooth along the fibres

A family smooth along the fibres on an open set, mixed with one smooth everywhere by a cut-off
which vanishes outside a closed subset of the open set, is smooth along the fibres everywhere.

## Main results

* `CobordismLow.DimensionTwo.isSmoothAlongFibres_cutoff`: the extension is smooth.
-/

open Set Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]

/-- A family on an open set, continued by another outside a closed subset with a cut-off. -/
theorem isSmoothAlongFibres_cutoff {w F a : E × P → ℝ} {O D : Set (E × P)} (hO : IsOpen O)
    (hD : IsClosed D) (hDO : D ⊆ O) (hw : IsSmoothAlongFibres w univ) (hw₀ : ∀ q ∉ D, w q = 0)
    (ha : IsSmoothAlongFibres a univ) (hF : IsSmoothAlongFibres F O) :
    IsSmoothAlongFibres (fun q ↦ a q + w q * (F q - a q)) univ :=
  IsSmoothAlongFibres.of_local fun q _ ↦ by
    by_cases hq : q ∈ D
    · exact ⟨O, hO, hDO hq, IsSmoothAlongFibres.comp_contDiff
        (f := fun q ↦ (w q, F q, a q)) (g := fun v : ℝ × ℝ × ℝ ↦ v.2.2 + v.1 * (v.2.1 - v.2.2))
        (by fun_prop) ((hw.mono (subset_univ _)).prodMk (hF.prodMk (ha.mono (subset_univ _)))) hO⟩
    · exact ⟨Dᶜ, hD.isOpen_compl, hq, (ha.mono (subset_univ _)).congr hD.isOpen_compl
        fun p hp ↦ by simp [hw₀ p hp]⟩

end CobordismLow.DimensionTwo
