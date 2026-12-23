/-
The velocity of a component of a link.
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic

/-!
# The velocity of a component of a link

The velocity of a component of a link depends only on the point of the circle.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- The velocity of a component of a link depends only on the point of the circle. -/
theorem deriv_link_eq_of_sameParam
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    {s t : ℝ} (h : SameParam i j s t) : deriv (L i) s = deriv (L j) t := by
  obtain ⟨rfl, k, hk⟩ := h
  have hs : s = t + k * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hk.le)
      (le_sub_iff_add_le'.1 hk.ge)
  have hfun : (fun x => L i (x + k * (2 * Real.pi))) = L i := by
    funext x
    exact (L.periodic i).int_mul k x
  rw [hs, ← deriv_comp_add_const, hfun]

end Diagram
