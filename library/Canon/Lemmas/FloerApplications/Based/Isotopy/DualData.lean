/-
The analytic data of the dual based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.ISO.DualPath

/-!
# Analytic data of the dual diagram

The analytic data of a based diagram serve the diagram with interchanged families of circles.

## Main definitions

* `FarFloer.Based.dualData`: the data of the interchanged diagram.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}

/-- The data of a based diagram serve the interchanged one. -/
abbrev dualData (A : AnalyticData D) : AnalyticData D.dual where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := A.exists_isNearlySymmetric.elim fun _ h => (Duality.isNearlySymmetric_swap.2 h).1
  meetsEveryRegion := by
    have h := A.meetsEveryRegion
    unfold MeetsEveryRegion at h ⊢
    simpa only [union_comm ((range ∘ D.dual.lower) _)] using h
  disjoint_closure := union_comm (torus (range ∘ D.lower)) _ ▸ A.disjoint_closure
  w_mem := A.w_mem

/-- Two generic properties hold together. -/
theorem NearlySymmetricData.HoldsForGenericPath.and {A : NearlySymmetricData D}
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hU, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

end FarFloer.Based

end
