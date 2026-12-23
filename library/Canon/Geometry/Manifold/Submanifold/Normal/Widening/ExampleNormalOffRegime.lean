import Canon.Geometry.Manifold.Submanifold.Normal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

namespace NormalOffRegime

open Bundle Manifold
open scoped Manifold ContDiff

/-- Off the regime, a model space of any dimension: every real normed space `E`, as a manifold
modelled on itself, is stably tangentially framed (the proof takes `τ_E ⊕ ε⁰ ≅ E × (E × ℝ⁰)`,
stabilising rank `0`); no finite
dimension is asked, so an infinite-dimensional `E` is framed too.
Catalogue: ht-def-stable-framing. -/
theorem nonempty_stableTangentialFraming_modelSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Nonempty (StableTangentialFraming 𝓘(ℝ, E) E) :=
  ⟨Quot.mk _ ⟨0, Quotient.mk _
    ⟨(trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) 0).prod
      (Trivial.trivialization E (Fin 0 → ℝ)),
      by simp only [Trivial.trivialization, Trivialization.prod_baseSet,
        TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, Set.inter_self],
      inferInstance⟩⟩⟩

end NormalOffRegime
