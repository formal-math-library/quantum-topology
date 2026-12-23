import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lagrangians and symplectomorphisms that fail by one condition

A compact exact Lagrangian of a Kähler submanifold lies inside it and has half its dimension, so
a point outside a point and a point of the plane are none.  An exact symplectomorphism maps its
submanifold to itself: a translation of a disc fails, although it preserves the symplectic form and
its primitive up to a differential.
-/

open Set EmbeddedKahler
open scoped ContDiff

namespace Checks.KahlerSubmanifoldMaps

/-- A point that does not belong to a zero-dimensional submanifold is no Lagrangian of it. -/
theorem not_isCompactExactLagrangian_outside :
    ¬ IsCompactExactLagrangian ({0} : Set ℂ) {1} := fun h =>
  one_ne_zero (h.subset (mem_singleton (1 : ℂ)))

/-- A point of the plane is a compact submanifold on which the symplectic form vanishes, but it
does not have half the dimension of the plane. -/
theorem not_isCompactExactLagrangian_point :
    ¬ IsCompactExactLagrangian (univ : Set ℂ) {0} := by
  rintro ⟨-, -, -, ⟨d, hd, h⟩, -, -⟩
  have hr := h 0 (mem_singleton 0)
  have hr' : Module.finrank ℝ (tangent (univ : Set ℂ) 0) = 2 := by
    rw [tangent, tangentConeAt_univ, Submodule.span_univ, finrank_top,
      Complex.finrank_real_complex]
  obtain ⟨c, F, -, hF⟩ := hd 0 (mem_singleton 0)
  have h0 : HigherBord.tangentSpace ({0} : Set ℂ) 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => tangentConeAt_subset_zero (𝕜 := ℝ) ?_
      ((HigherBord.coe_tangentSpace_eq_tangentConeAt hF (mem_singleton 0)).subset hv)
    intro hacc
    obtain ⟨z, hz, hne⟩ := accPt_iff_nhds.1 hacc univ Filter.univ_mem
    exact hne hz.2
  have hd' := HigherBord.finrank_tangentSpace hd (mem_singleton (0 : ℂ))
  rw [h0, finrank_bot] at hd'
  omega

/-- A translation is a diffeomorphism that preserves the symplectic form, but it does not map the
unit disc to itself. -/
theorem not_isExactSymplectomorphism_disc :
    ¬ IsExactSymplectomorphism (Metric.ball (0 : ℂ) 1) (· + 1) := fun h => by
  have := h.bijOn.mapsTo (Metric.mem_ball_self one_pos)
  simp at this

end Checks.KahlerSubmanifoldMaps
