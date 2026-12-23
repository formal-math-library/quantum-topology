/-
Maps near a splice with the translates of a disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluing

/-!
# Translates of the disc in a splice

Maps that come near a splice with every translate of a disc come near the splice with each disc of
its orbit.

## Main results

* `FarFloer.Signs.eventually_isNearVertex_of_isTranslate`: maps near the splices with translates.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {X : Type*} [MetricSpace X]

/-- Maps near a splice with every translate of a disc are near the splice with each of them. -/
theorem eventually_isNearVertex_of_isTranslate {f₁ : Icc (0 : ℝ) 1 → ℝ → X}
    {w D : C(closedBall (0 : ℂ) 1, X)} (h : IsTranslate w D)
    {F : ℕ → Icc (0 : ℝ) 1 → ℝ → X}
    (hnear : ∀ c : ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      IsNearVertex f₁ (fun s t => w (GLUB.stripPointIn s (t + c))) ε (F n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearVertex f₁ (fun s t => D (GLUB.stripPointIn s t)) ε (F n) := by
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  simpa only [GLUB.translate_stripPointIn] using hnear τ ε hε

end FarFloer.Signs

end
