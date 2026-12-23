import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Derivatives of points with coordinates

Two maps into coordinates with the same points near a place have derivatives with the same points
there, whatever the numbers of coordinates.

## Main results

* `CobordismGeneral.Generation.inclLinear_congr_of_hasFDerivAt`.
-/

open Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n N N' : ℕ}

/-- Maps into coordinates with the same points nearby have derivatives with the same points. -/
theorem inclLinear_congr_of_hasFDerivAt {f : E → (Fin N → ℝ) × (Fin n → ℝ)}
    {g : E → (Fin N' → ℝ) × (Fin n → ℝ)} {A : E →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ)}
    {B : E →L[ℝ] (Fin N' → ℝ) × (Fin n → ℝ)} {x : E} (hf : HasFDerivAt f A x)
    (hg : HasFDerivAt g B x) (h : ∀ᶠ y in 𝓝 x, inclLinear n N (f y) = inclLinear n N' (g y))
    (v : E) : inclLinear n N (A v) = inclLinear n N' (B v) := by
  have key : ∀ L : Ambient n →L[ℝ] ℝ, L (inclLinear n N (A v)) = L (inclLinear n N' (B v)) :=
    fun L ↦ DFunLike.congr_fun (((L.comp (inclLinear n N)).hasFDerivAt.comp x hf).unique
      (((L.comp (inclLinear n N')).hasFDerivAt.comp x hg).congr_of_eventuallyEq
        (h.mono fun y hy ↦ congrArg L hy))) v
  exact Prod.ext
    (funext fun i ↦ key ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))))
    (funext fun i ↦ key ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))))

end CobordismGeneral.Generation
