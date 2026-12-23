/-
The realisation of a minimal fibration is a Serre fibration.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.MinimalProd
import Canon.Lemmas.AlgebraicTopology.KanRealization.SerreFibration

/-!
# Realisations of minimal fibrations

A minimal fibration pulls back to a product over every simplex, so its realisation is a Serre
fibration.

## Main results

* `SSet.isSerreFibration_toTop_map`: the Serre fibration.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace SSet

variable {E B : SSet.{u}} {p : E ⟶ B}

/-- The realisation of a minimal fibration is a Serre fibration. -/
theorem isSerreFibration_toTop_map (hp : IsMinimalKanFibration p) :
    DeltaGeneratedQuillen.IsSerreFibration (SSet.toTop.map p).hom := by
  refine isSerreFibration_toTop_map_of_trivial p fun n σ => ?_
  obtain ⟨ρ, hρ, -⟩ := hp.exists_isPullback_prod (yonedaEquiv.symm σ)
  exact ⟨_, (β_ _ Δ[n]).hom ≫ ρ,
    hρ.of_iso (β_ _ Δ[n]).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)⟩

end SSet
