/-
A hyperbolic structure is complete near a cusp and not near a tube about a geodesic.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CuspEnd
import Canon.Lemmas.DehnSurgeryCompleteness.LiftedHolonomy
import Canon.FurtherNotions.CompleteEnd

/-!
# Completeness near an end in the form of a cusp or of a tube

## Main statements

* `ComparisonTheorems.DehnSurgery.TorusEnd.HasCuspForm.isCompleteNear`
* `ComparisonTheorems.DehnSurgery.TorusEnd.HasTubeForm.not_isCompleteNear`
* `ComparisonTheorems.DehnSurgery.TorusEnd.HasTubeForm.exists_isTubeEnd`
-/

open Hyperbolic

namespace ComparisonTheorems.DehnSurgery.TorusEnd

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {E : TorusEnd S}
  {P : DevelopingPair S.homeomorph}

/-- A hyperbolic structure is complete near an end that has the form of a cusp. -/
theorem HasCuspForm.isCompleteNear (h : E.HasCuspForm P) : E.IsCompleteNear P := by
  obtain ⟨g₁, g₂, N, h2, h1, hm, hl, hN⟩ :=
    CompleteEnd.exists_tendsto_of_isCuspEnd E.isCuspGenerators h
  exact ⟨N, ⟨hm, hl, g₁, g₂, h2, h1⟩, hN⟩

/-- A hyperbolic structure is not complete near an end that has the form of a tube. -/
theorem HasTubeForm.not_isCompleteNear (h : E.HasTubeForm P) : ¬ E.IsCompleteNear P := by
  obtain ⟨-, N, A, r, ⟨hm, hl, g₁, g₂, h2, h1⟩, hA, hAm, hAl, himg, hcov⟩ := h
  rintro ⟨M, ⟨hMm, -, g₃, g₄, hM2, hM1⟩, hM⟩
  obtain ⟨x, hx, hc, hy⟩ := CompleteEnd.exists_cauchy_forall_not_tendsto_of_isCoveringMapOn
    E.isCuspGenerators hm hl h2 h1 hA hAm hAl himg hcov hMm hM2 hM1
  exact (hM x hx hc).elim hy

/-- The generators of the group of an end that has the form of a tube have lifted holonomies. -/
theorem HasTubeForm.exists_isTubeEnd (h : E.HasTubeForm P) : ∃ u v, P.IsTubeEnd E.m E.l u v := by
  obtain ⟨-, N, A, r, ⟨hm, -, g₁, g₂, h2, h1⟩, hA, hAm, hAl, himg, hcov⟩ := h
  exact CompleteEnd.exists_isTubeEnd E.isCuspGenerators hm h2 h1 hA hAm hAl himg hcov

end ComparisonTheorems.DehnSurgery.TorusEnd
