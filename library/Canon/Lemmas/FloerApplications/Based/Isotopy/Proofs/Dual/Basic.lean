/-
Two generic properties hold together.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair

/-!
# Two generic properties hold together

## Main results

* `FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and`: two generic properties hold
  together.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}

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
