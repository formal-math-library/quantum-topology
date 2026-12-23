/-
Arcs in an annulus that a decomposing surface may not have as trace.
-/
import Canon.Sutured.DecomposingSurface

/-!
# An arc that only touches the suture

A decomposing surface meets an annulus of a sutured manifold in arcs from edge to edge.  An arc with
both ends on one edge is not allowed, even if it meets the suture in exactly one point.

## Main results

* `Checks.DecomposingSurface.exists_touching_arc`: an arc that only touches the suture.
-/

noncomputable section

open Set Real Sutured
open scoped Manifold ContDiff

namespace Checks.DecomposingSurface

/-- The arc `x ↦ (exp (i x), σ x ^ 2)`, `-1 ≤ x ≤ 1`, in the product of a circle and a line. -/
def touching (σ : ℤˣ) (s : unitInterval) : Circle × ℝ :=
  (Circle.exp (2 * s - 1), ((σ : ℤ) : ℝ) * (2 * s - 1) ^ 2)

/-- The arc is an embedding of the unit interval. -/
theorem isEmbedding_touching (σ : ℤˣ) : Topology.IsEmbedding (touching σ) := by
  refine (Continuous.isClosedEmbedding (by unfold touching; fun_prop) fun s t h => ?_).isEmbedding
  have h' := congrArg (fun z : Circle × ℝ => Complex.arg (z.1 : ℂ)) h
  have hs := s.2
  have ht := t.2
  have hpi := two_le_pi
  simp only [touching] at h'
  rw [Circle.arg_exp (by linarith [hs.1]) (by linarith [hs.2]),
    Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])] at h'
  exact Subtype.ext (by linarith)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **An arc that only touches the suture.** In every annulus there is an arc with both ends on one
edge, the top edge for `σ = 1` and the bottom edge for `σ = -1`, that meets the suture in exactly
one point.  It is no crossing arc. -/
theorem exists_touching_arc (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (σ : ℤˣ) :
    ∃ C : Set M, (∃ (h : unitInterval ≃ₜ ↥C) (z z' : Circle),
        (h 0 : M) = γ.collar i (z, ((σ : ℤ) : ℝ)) ∧ (h 1 : M) = γ.collar i (z', ((σ : ℤ) : ℝ))) ∧
      (∃! z : Circle, γ.suture i z ∈ C) ∧ ¬ IsCrossingArc γ i C := by
  have he := (γ.collar_isEmbedding i).comp (isEmbedding_touching σ)
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by simp
  refine ⟨range (γ.collar i ∘ touching σ), ⟨he.toHomeomorph, Circle.exp (-1), Circle.exp 1, ?_, ?_⟩,
    ⟨1, ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [touching]
  · norm_num [touching]
  · norm_num [touching, SuturedManifold.suture]
  · rintro z ⟨s, hs⟩
    have h := (γ.collar_isEmbedding i).injective hs
    have h2 : (2 * (s : ℝ) - 1) = 0 := by simpa [touching, hσ] using congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    simpa [touching, h2] using h1.symm
  · rintro ⟨⟨h, z, z', h0, h1⟩, -⟩
    obtain ⟨s, hs⟩ := (h 0).2
    obtain ⟨t, ht⟩ := (h 1).2
    have e0 := congrArg Prod.snd ((γ.collar_isEmbedding i).injective (hs.trans h0))
    have e1 := congrArg Prod.snd ((γ.collar_isEmbedding i).injective (ht.trans h1))
    simp only [touching] at e0 e1
    rcases Int.units_eq_one_or σ with rfl | rfl
    · norm_num at e0
      nlinarith [sq_nonneg (2 * (s : ℝ) - 1)]
    · norm_num at e1
      nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]

end Checks.DecomposingSurface
