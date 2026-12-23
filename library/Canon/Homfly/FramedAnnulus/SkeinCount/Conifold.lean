/-
The resolved conifold as a symplectic manifold, and the almost complex structures on it.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Geometry.Manifold.Symplectic.Tame
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The resolved conifold as a manifold

The resolved conifold is given in coordinates, as a subset of a vector space.  Here it is taken as a
manifold, with an embedding onto this subset.

## Main definitions

* `SkeinCount.IsResolvedConifold η e σ`: a symplectic manifold is the resolved conifold.
* `SkeinCount.IsConifoldStructure e σ J`: the almost complex structures for which curves in the
  resolved conifold are counted.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

open ConifoldTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The manifold `X` with the symplectic form `σ` is, by the embedding `e`, **the resolved
conifold** with the Kähler form `η`.  Its end is asymptotically conical: near infinity `η` is
asymptotic to the Kähler form of the quadric cone, which is the symplectisation of the cosphere
bundle of the three-sphere.

See more: ekholm-shende-skeins-branes p.4
See more: ekholm-shende-skeins-branes p.44
Convention: the resolved conifold lies in the vector space of its coordinates, and its forms are restrictions of forms there; it is taken as a symplectic manifold, with a Kähler form that makes it an asymptotic symplectic filling of the cosphere bundle of the three-sphere. -/
structure IsResolvedConifold
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (σ : SymplecticForm 𝓘(ℝ, E) X) : Prop where
  isKahlerForm : IsKahlerForm η
  isAsymptoticToConeForm : IsAsymptoticToConeForm η
  isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e
  range_eq : range e = resolvedConifold
  form_apply : ∀ x v w, σ.toFun x ![v, w] =
    η (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x w]

/-- An almost complex structure `J` on the resolved conifold that is **admissible** for counting
curves: it is compatible with the symplectic form `σ`, and outside a compact set the radial flow
preserves it.  The manifold `X` with the form `σ` is the resolved conifold by the embedding `e`; in
particular it is asymptotically convex.

See more: ekholm-shende-skeins-branes p.13
See more: ekholm-shende-skeins-branes p.44
Convention: that the flow preserves `J` near infinity is added, as curves of bounded area could otherwise escape to infinity, and their count would have no meaning; the radial flow is the translation of the symplectisation at the end. -/
structure IsConifoldStructure (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop
    extends IsAlmostComplexStructure J where
  exists_isResolvedConifold : ∃ η, IsResolvedConifold η e σ
  isTamed : σ.IsTamed J
  form_apply : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]
  exists_isCompact : ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ s ≥ 0, ∀ y, e y = conifoldFlow s (e x) → ∀ v w,
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e y w =
        conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v) →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e y (J y w) =
        conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (J x v))

end SkeinCount
