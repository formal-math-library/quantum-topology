/-
Gluings of bordisms along the empty manifold.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.ClosedBordism
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Gluings along the empty manifold

When the common boundary `N` of two composable bordisms is empty, a gluing of them is their
disjoint union: each piece is open and closed in it.  So a gluing of two bordisms with points
along the empty manifold is not connected, and two spheres do not glue to a sphere.

* `BordismB.IsGluing.isClopen_range_left`, `BordismB.IsGluing.isClopen_range_right`: the pieces
  are open and closed.
* `BordismB.IsGluing.not_connectedSpace`: the gluing is not connected.
* `BordismB.connectedSpace_sphere_carrier`: the sphere of dimension `m + 1` is connected.
* `BordismB.not_isGluing_sphere`: no sphere is a gluing of two spheres.
-/

open scoped Manifold ContDiff
open Set Function

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

namespace IsGluing

/-- When the common boundary is empty, the second piece of a gluing is the complement of the
first. -/
theorem range_right_eq_compl [IsEmpty N.carrier] (h : IsGluing W₁ W₂ X j₁ j₂) :
    range j₂ = (range j₁)ᶜ := by
  ext x
  constructor
  · rintro ⟨w₂, rfl⟩ ⟨w₁, hw⟩
    obtain ⟨y, -⟩ := (h.eq_iff w₁ w₂).1 hw
    exact isEmptyElim y
  · intro hx
    have hx' : x ∈ range j₁ ∪ range j₂ := by
      rw [h.range_union]
      trivial
    exact hx'.resolve_left hx

/-- When the common boundary is empty, the first piece of a gluing is open and closed in it. -/
theorem isClopen_range_left [IsEmpty N.carrier] (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsClopen (range j₁) := by
  refine ⟨(isCompact_range h.continuous_left).isClosed, ?_⟩
  have h2 : IsClosed (range j₂) := (isCompact_range h.continuous_right).isClosed
  rw [h.range_right_eq_compl] at h2
  exact isClosed_compl_iff.1 h2

/-- When the common boundary is empty, the second piece of a gluing is open and closed in it. -/
theorem isClopen_range_right [IsEmpty N.carrier] (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsClopen (range j₂) := by
  rw [h.range_right_eq_compl]
  exact h.isClopen_range_left.compl

/-- A gluing of two bordisms with points along the empty manifold is not connected. -/
theorem not_connectedSpace [IsEmpty N.carrier] [Nonempty W₁.carrier] [Nonempty W₂.carrier]
    (h : IsGluing W₁ W₂ X j₁ j₂) : ¬ ConnectedSpace X.carrier := by
  intro hconn
  rcases isClopen_iff.1 h.isClopen_range_left with h0 | h1
  · exact (range_nonempty j₁).ne_empty h0
  · have h2 : range j₂ = ∅ := by
      rw [h.range_right_eq_compl, h1, compl_univ]
    exact (range_nonempty j₂).ne_empty h2

end IsGluing

/-- The sphere of dimension `m + 1` is connected. -/
instance connectedSpace_sphere_carrier (m : ℕ) : ConnectedSpace (sphere m).carrier := by
  have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1 + 1)
  exact isConnected_iff_connectedSpace.1 h

/-- Two spheres glued along the empty manifold do not give a sphere: the gluing is not
connected. -/
theorem not_isGluing_sphere (m : ℕ) (j₁ j₂ : (sphere m).carrier → (sphere m).carrier) :
    ¬ IsGluing (sphere m) (sphere m) (sphere m) j₁ j₂ := fun h =>
  h.not_connectedSpace inferInstance

end BordismB
