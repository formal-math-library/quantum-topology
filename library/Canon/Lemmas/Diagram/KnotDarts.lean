/-
The darts of a diagram of a knot.
-/
import Canon.Lemmas.Diagram.MoveSigns

/-!
# The darts of a diagram of a knot

A knot runs through all arcs and all crossings of its diagram.

## Main result

* `Diagram.PD.eq_univ_of_numComponents_eq_one`: a set of darts that is not empty and contains with
  a dart the other end of its arc and the opposite dart contains all darts.
-/

namespace Diagram.PD

/-- **A closed curve in a diagram of a knot** runs through all darts. -/
theorem eq_univ_of_numComponents_eq_one {D : PD} (hD : D.numComponentsB = 1) {S : Set D.Dart}
    (hS : S.Nonempty) (hedge : ∀ d ∈ S, D.edge d ∈ S) (hopp : ∀ d ∈ S, D.opp d ∈ S) :
    S = Set.univ := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  have h1 : ∀ d, D.edge d ∈ S ↔ d ∈ S := fun d => ⟨fun h => D.edge_edge d ▸ hedge _ h, hedge d⟩
  have h2 : ∀ d, D.opp d ∈ S ↔ d ∈ S := fun d => ⟨fun h => D.opp_opp d ▸ hopp _ h, hopp d⟩
  -- the orientation is reversed along the curve
  let o' : D.Orientation :=
    { o with
      out := fun d => o.out d ^^ decide (d ∈ S)
      out_edge := fun d => by simp [h1, o.out_edge]
      out_opp := fun d => by simp [h2, o.out_opp] }
  obtain ⟨a, ha⟩ := hS
  rcases D.out_eq_or_ne_of_numComponents_eq_one hD o o' with h | h
  · have h3 := h a
    simp [o', ha] at h3
  · exact Set.eq_univ_of_forall fun d => by_contra fun hd => h d (by simp [o', hd])

end Diagram.PD
