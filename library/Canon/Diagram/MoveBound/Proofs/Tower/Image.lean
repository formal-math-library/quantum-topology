/-
Images of polygons up to reparametrisation.
-/
import Canon.Lemmas.Reidemeister.PolyCurve

/-!
# Images of polygons

Polygons with different numbers of vertices are compared through their curves: one is the image of
the other under a map when their curves agree after an increasing reparametrisation of degree one.

## Main definitions

* `LowDimensionalTopology.Tower.IsImage`: a polygon runs through the image of another one.
-/

open Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- The polygon `v'` is the image of `v` under `f`, its vertices possibly elsewhere: the curve of
each component of `v'` is `f` along the curve of that component of `v`, reparametrised increasingly
with degree one. -/
def IsImage {m' : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (v' : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i, ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, φ (t + m') = φ t + m) ∧
    ∀ t, polyCurve v' i t = f (polyCurve v i (φ t))

/-- Images compose. -/
theorem IsImage.trans {m' m'' : ℕ}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {v' : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {v'' : Fin k × ZMod m'' → EuclideanSpace ℝ (Fin 3)}
    (h : IsImage f v v') (h' : IsImage g v' v'') : IsImage (g ∘ f) v v'' := fun i => by
  obtain ⟨φ, hφc, hφm, hφp, hφ⟩ := h i
  obtain ⟨ψ, hψc, hψm, hψp, hψ⟩ := h' i
  exact ⟨φ ∘ ψ, hφc.comp hψc, hφm.comp hψm, fun t => by
    simp [Function.comp_apply, hψp, hφp], fun t => by simp [hψ, hφ]⟩

end LowDimensionalTopology.Tower
