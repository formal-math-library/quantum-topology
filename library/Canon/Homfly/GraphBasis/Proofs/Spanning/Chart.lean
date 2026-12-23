/-
Embeddings of parts of space.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Charts of parts of space

## Main definitions

* `SkeinStructure.GraphBasis.push`: the image of a decorated point.
* `SkeinStructure.GraphBasis.IsChartInto`: embeddings near a set that keep the orientation.
-/

open RibbonGraphB Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The image of a point with two vectors and a mark under a map and its differential. -/
def push {K : Type*} (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K :=
  (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)

/-- An embedding of a neighbourhood `U` of `s` into `O`, keeping the orientation. -/
def IsChartInto (O s U : Set (ℝ × ℝ × ℝ)) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsOpen U ∧ s ⊆ U ∧ ContDiffOn ℝ ∞ Ψ U ∧ InjOn Ψ U ∧ MapsTo Ψ U O ∧
    ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0)) (fderiv ℝ Ψ p (0, 0, 1))

variable {O s U : Set (ℝ × ℝ × ℝ)} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The differential of a chart is bijective. -/
theorem IsChartInto.bijective_fderiv (h : IsChartInto O s U Ψ) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    Function.Bijective (fderiv ℝ Ψ p) :=
  have hi := injective_of_det3_pos _ (h.2.2.2.2.2 p hp)
  ⟨hi, LinearMap.injective_iff_surjective.1
    (show Function.Injective (fderiv ℝ Ψ p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) from hi)⟩

/-- A chart carries different points with vectors to different ones. -/
theorem IsChartInto.eq_of_push_eq {K : Type*} (h : IsChartInto O s U Ψ)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K} (hz : z.1 ∈ s) (hz' : z'.1 ∈ s)
    (e : push Ψ z = push Ψ z') : z = z' := by
  obtain ⟨p, τ, ν, c⟩ := z
  obtain ⟨p', τ', ν', c'⟩ := z'
  simp only [push, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, rfl⟩ := e
  obtain rfl := h.2.2.2.1 (h.2.1 hz) (h.2.1 hz') e1
  rw [(h.bijective_fderiv (h.2.1 hz)).1 e2, (h.bijective_fderiv (h.2.1 hz)).1 e3]

end SkeinStructure.GraphBasis

end
