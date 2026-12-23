import Canon.AlgebraicTopology.Quasicategory.CoherentNerve

universe u

namespace SSet

namespace CoherentNerveSanity

open CategoryTheory Simplicial

/-- Every inner horn `Λ[2, 1]` in `S = N_Δ(Kan)` has a filler (composites exist). -/
theorem infinityCategoryOfSpaces_fill_horn_two_one :
    ∀ σ₀ : (Λ[2, 1] : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u},
      ∃ σ : Δ[2] ⟶ infinityCategoryOfSpaces.{u}, σ₀ = Λ[2, 1].ι ≫ σ := fun σ₀ ↦
  (quasicategory_infinityCategoryOfSpaces.{u}).hornFilling' (n := 0) (i := 1) σ₀
    (by decide) (by decide)

/-- Every inner horn `Λ[3, 2]` in `kanComplexNerve` (the same `S`) has a filler. -/
theorem kanComplexNerve_fill_horn_three_two :
    ∀ σ₀ : (Λ[3, 2] : SSet.{u + 1}) ⟶ kanComplexNerve.{u},
      ∃ σ : Δ[3] ⟶ kanComplexNerve.{u}, σ₀ = Λ[3, 2].ι ≫ σ := fun σ₀ ↦
  (kanComplexNerve_isQuasicategory.{u}).hornFilling' (n := 1) (i := 2) σ₀
    (by decide) (by decide)

end CoherentNerveSanity

end SSet
