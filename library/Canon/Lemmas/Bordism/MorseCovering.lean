import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Adapted Morse functions along a local diffeomorphism of bordisms

Let `π : W' → W` be a local diffeomorphism of two-dimensional bordisms that carries the collar
lines of `W'` to collar lines of `W`, for example a finite covering of `W` with the lifted
structure.  An adapted Morse function `f` of `W` lifts to the adapted Morse function `f ∘ π` of
`W'`, with the same interval of values; its critical points are the points over the critical
points of `f`, and the index at a critical point is the index of `f` at its image
(`BordismB.IsMorseOn.comp_isLocalDiffeomorph`).
-/

open scoped Manifold ContDiff
open Set

namespace BordismB

variable {M N M' N' : ClosedOrientedManifold 1}

/-- **An adapted Morse function lifted along a local diffeomorphism.**  Let `π : W' → W` be a
local diffeomorphism of two-dimensional bordisms carrying collar lines to collar lines, and `f`
an adapted Morse function on `W` with values in `[a, b]`.  Then `f ∘ π` is an adapted Morse
function on `W'` with values in `[a, b]`, its critical set is the preimage of the critical set
of `f`, and the index of `f ∘ π` at a critical point `x` is the index of `f` at `π x`. -/
theorem IsMorseOn.comp_isLocalDiffeomorph {W : BordismB M N} {W' : BordismB M' N'}
    {f : W.carrier → ℝ} {a b : ℝ} (h : IsMorseOn W f a b) {π : W'.carrier → W.carrier}
    (hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ π) {pM : M'.carrier → M.carrier}
    {pN : N'.carrier → N.carrier}
    (hin : ∀ q : EuclideanHalfSpace 1 × M'.carrier, π (W'.inCollar q) = W.inCollar (q.1, pM q.2))
    (hout : ∀ q : EuclideanHalfSpace 1 × N'.carrier,
      π (W'.outCollar q) = W.outCollar (q.1, pN q.2)) :
    IsMorseOn W' (f ∘ π) a b ∧ criticalSet W' (f ∘ π) = π ⁻¹' criticalSet W f ∧
      ∀ x ∈ criticalSet W' (f ∘ π),
        Manifold.morseIndexB (𝓡∂ 2) (f ∘ π) x = Manifold.morseIndexB (𝓡∂ 2) f (π x) := by
  have hdiff : ∀ y, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f y := fun y =>
    (h.contMDiff y).mdifferentiableAt (by simp)
  -- the critical points of `f ∘ π` are the points over the critical points of `f`
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (f ∘ π) x ↔
      Manifold.IsCriticalPoint (𝓡∂ 2) f (π x) := fun x =>
    Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hd x) (hdiff (π x))
  -- `π` preserves interior points
  have hint : ∀ x, (𝓡∂ 2).IsInteriorPoint x ↔ (𝓡∂ 2).IsInteriorPoint (π x) := fun x =>
    (hd x).isInteriorPoint_iff (by simp)
  have hint' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f (π x) →
      (𝓡∂ 2).IsInteriorPoint x ∧ (𝓡∂ 2).IsInteriorPoint (π x) := by
    intro x hx
    have h1 : (𝓡∂ 2).IsInteriorPoint (π x) :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (π x)).2
        (h.not_mem_boundary_of_mem_criticalSet (p := π x) hx)
    exact ⟨(hint x).2 h1, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · refine
      { contMDiff := h.contMDiff.comp hd.contMDiff
        lt := h.lt
        inCollar := ?_
        outCollar := ?_
        mem_Ioo := ?_
        nondegenerate := ?_ }
    · obtain ⟨ε, hε, hf⟩ := h.inCollar
      refine ⟨ε, hε, fun p hp => ?_⟩
      rw [Function.comp_apply, hin p]
      exact hf (p.1, pM p.2) hp
    · obtain ⟨ε, hε, hf⟩ := h.outCollar
      refine ⟨ε, hε, fun p hp => ?_⟩
      rw [Function.comp_apply, hout p]
      exact hf (p.1, pN p.2) hp
    · intro x hx
      refine h.mem_Ioo (π x) fun hx' => hx ?_
      rw [← hd.preimage_boundary (by simp)]
      exact hx'
    · intro x hx
      have hx' := (hcrit x).1 hx
      obtain ⟨hi, hi'⟩ := hint' x hx'
      exact (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hd x)
        (Filter.Eventually.of_forall fun y => h.contMDiff y) hi hi').2 (h.nondegenerate _ hx')
  · ext x
    exact hcrit x
  · intro x hx
    have hx' := (hcrit x).1 hx
    obtain ⟨hi, hi'⟩ := hint' x hx'
    exact Manifold.morseIndex_comp_of_isLocalDiffeomorphAt (hd x) (h.contMDiff (π x)) hx' hi hi'

end BordismB
