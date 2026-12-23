import Canon.Lemmas.Manifold.SignedZeros.RemoveZeros
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Removing the zeros of a map to the quaternions

A map from an oriented four-manifold to the quaternions that is `1` outside a compact set of
interior points, and has zeros in a ball only, can be changed in the ball so as to have none
(`FloerAnalysis.exists_forall_ne_zero_of_ball`).
-/

open Set
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]

/-- **The zeros in a ball can be removed**, if there are no others. -/
theorem exists_forall_ne_zero_of_ball (oX : Manifold.Orientation (𝓡∂ 4) X)
    {e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))} (het : e.target = univ)
    (he : ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ e e.source) (he' : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ e.symm)
    (hei : ∀ x ∈ e.source, (𝓡∂ 4).IsInteriorPoint x) {w : X → ℍ[ℝ]} (hw : Continuous w)
    {K : Set X} (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x)
    (h1 : ∀ x ∉ K, w x = 1) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ x, w x = 0 → x ∈ e.symm '' Metric.ball 0 r) :
    ∃ w' : X → ℍ[ℝ], Continuous w' ∧ (∀ x, w' x ≠ 0) ∧
      ∀ x ∉ e.symm '' Metric.ball 0 r, w' x = w x := by
  let L := Quaternion.linearIsometryEquivTuple
  obtain ⟨f, hf, hf0, hfw⟩ := SignedZeros.exists_forall_ne_zero_of_chart four_ne_zero oX het he he'
    hei (L.continuous.comp hw) hK hKi (v := L 1) (by simp) (fun x hx => congrArg L (h1 x hx)) hr
    fun x hx => h0 x (by simpa using hx)
  exact ⟨L.symm ∘ f, L.symm.continuous.comp hf, fun x hx => hf0 x (by simpa using hx),
    fun x hx => by simp [hfw x hx]⟩

end FloerAnalysis
