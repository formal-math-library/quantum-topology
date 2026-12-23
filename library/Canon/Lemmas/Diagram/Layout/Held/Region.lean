/-
The part of the plane outside an open rectangle.
-/
import Canon.Lemmas.Diagram.Layout.SmoothPath

/-!
# The outside of a rectangle

The held arcs of a layout lie outside an open rectangle.  This region is closed, any two of its
points are joined in it by a smooth path, and its complement, the rectangle, is connected.

## Main definitions and results

* `Diagram.Layout.outside`: the region.
* `Diagram.Layout.smoothlyJoinedIn_outside`: its points are joined.
-/

open Set

noncomputable section

namespace Diagram.Layout

/-- The points of the plane outside the open rectangle `(a, b) × (c, d)`. -/
def outside (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∉ Ioo a b ∨ v 1 ∉ Ioo c d}

variable {a b c d : ℝ}

/-- The outside of an open rectangle is closed. -/
theorem isClosed_outside : IsClosed (outside a b c d) := by
  have h (i : Fin 2) : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v i := by fun_prop
  exact (isOpen_Ioo.isClosed_compl.preimage (h 0)).union (isOpen_Ioo.isClosed_compl.preimage (h 1))

/-- The rectangle is connected. -/
theorem isPreconnected_compl_outside : IsPreconnected (outside a b c d)ᶜ := by
  refine Convex.isPreconnected fun u hu v hv s t hs ht hst => ?_
  simp only [outside, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hu hv ⊢
  exact ⟨convex_Ioo a b hu.1 hv.1 hs ht hst, convex_Ioo c d hu.2 hv.2 hs ht hst⟩

/-- Two points in a half-plane that misses the rectangle are joined outside the rectangle. -/
theorem smoothlyJoinedIn_outside_of_convex {C : Set ℝ} (hC : Convex ℝ C) {i : Fin 2}
    (h : ∀ v : EuclideanSpace ℝ (Fin 2), v i ∈ C → v ∈ outside a b c d)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u i ∈ C) (hv : v i ∈ C) :
    SmoothlyJoinedIn (outside a b c d) u v := by
  refine smoothlyJoinedIn_of_segment ?_
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  exact h _ (hC hu hv hs ht hst)

/-- **Any two points outside a rectangle are joined outside it** by a smooth path. -/
theorem smoothlyJoinedIn_outside {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ outside a b c d)
    (hv : v ∈ outside a b c d) : SmoothlyJoinedIn (outside a b c d) u v := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ∈ Iic a → v ∈ outside a b c d := fun v hv =>
    Or.inl fun h => not_lt.2 hv h.1
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ∈ Ici b → v ∈ outside a b c d := fun v hv =>
    Or.inl fun h => not_lt.2 hv h.2
  have h3 : ∀ v : EuclideanSpace ℝ (Fin 2), v 1 ∈ Iic c → v ∈ outside a b c d := fun v hv =>
    Or.inr fun h => not_lt.2 hv h.1
  have h4 : ∀ v : EuclideanSpace ℝ (Fin 2), v 1 ∈ Ici d → v ∈ outside a b c d := fun v hv =>
    Or.inr fun h => not_lt.2 hv h.2
  -- every point is joined to one corner
  have key : ∀ u ∈ outside a b c d, SmoothlyJoinedIn (outside a b c d) u !₂[a, c] := by
    intro u hu
    have hu' : (u 0 ≤ a ∨ b ≤ u 0) ∨ u 1 ≤ c ∨ d ≤ u 1 := by
      refine hu.imp (fun h => ?_) fun h => ?_
      · by_contra h'
        push Not at h'
        exact h h'
      · by_contra h'
        push Not at h'
        exact h h'
    rcases hu' with (h | h) | h | h
    · exact smoothlyJoinedIn_outside_of_convex (convex_Iic a) h1 h (by simp)
    · exact (smoothlyJoinedIn_outside_of_convex (convex_Ici b) h2 (v := !₂[b, c]) h (by simp)).trans
        (smoothlyJoinedIn_outside_of_convex (convex_Iic c) h3 (by simp) (by simp))
    · exact smoothlyJoinedIn_outside_of_convex (convex_Iic c) h3 h (by simp)
    · exact (smoothlyJoinedIn_outside_of_convex (convex_Ici d) h4 (v := !₂[a, d]) h (by simp)).trans
        (smoothlyJoinedIn_outside_of_convex (convex_Iic a) h1 (by simp) (by simp))
  exact (key u hu).trans (key v hv).symm

end Diagram.Layout
