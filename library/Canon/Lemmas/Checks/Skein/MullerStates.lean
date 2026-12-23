/-
The diagrams of Müller's basis as simple diagrams with a state.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.TangleStates
import Canon.Skein.MullerBasis

/-!
# States of the diagrams of Müller's basis

A stated diagram is a diagram `D` of the surface with a sign at each of its end points.  The stated
tangles of Müller's basis are those that stand vertically, in the positive order, over a stated
diagram with three properties: it is simple, an arc that is not a corner arc has the sign `+` at
both ends, and all the corner arcs at one boundary puncture have the same sign at all their ends.

## Main definitions

* `Checks.MullerStates.IsMullerState I D s`: the three properties of the diagram `D` with the
  state `s`.

## Main results

* `Checks.MullerStates.isMullerDiagram_iff`: the tangles of Müller's basis and their states.
-/

open scoped Manifold ContDiff Topology
open Set Skein

namespace Checks.MullerStates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (I) in
/-- The diagram `D` of the surface `S` with the state `s`, a sign at each end point, is simple, its
arcs that are no corner arcs have the state `+` at their ends, and for each boundary puncture there
is a sign which is the state of all the ends of the corner arcs there. -/
def IsMullerState (D : Set S) (s : ↥(D ∩ I.boundary S) → ℤˣ) : Prop :=
  IsSimpleDiagram I D ∧
  (∀ x ∈ D, (¬ ∃ ψ, IsCornerCurveAt I ψ (connectedComponentIn D x)) →
    ∀ y, y.1 ∈ connectedComponentIn D x → s y = 1) ∧
  ∀ ψ, IsCornerChart I ψ → ∃ ε : ℤˣ, ∀ x ∈ D,
    IsCornerCurveAt I ψ (connectedComponentIn D x) →
      ∀ y, y.1 ∈ connectedComponentIn D x → s y = ε

variable [IsManifold I ∞ S]

/-- Every end point of the diagram of a stated tangle lies under an end of the tangle. -/
theorem exists_mem_ends (T : StatedSurfaceTangle I S)
    (y : ↥(Prod.fst '' T.1.1 ∩ I.boundary S)) : ∃ l, ∃ p ∈ T.1.2 l, p.1 = y := by
  obtain ⟨⟨p, hp, hpy⟩, hy⟩ := y.2
  have h : p ∈ {p | ∃ l, p ∈ T.1.2 l} := by
    rw [T.iUnion_ends_eq_inter_boundary, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨hp, hpy ▸ hy, mem_univ _⟩
  obtain ⟨l, hl⟩ := h
  exact ⟨l, p, hl, hpy⟩

/-- **The tangles of Müller's basis** are the stated tangles that stand vertically, in the positive
order, over a diagram with a state as in the source; the state is determined by the tangle. -/
theorem isMullerDiagram_iff (o : Manifold.Orientation I S) (T : StatedSurfaceTangle I S) :
    T.IsMullerDiagram o ↔
      (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧ T.IsPositivelyOrdered o ∧
        ∃! s : ↥(Prod.fst '' T.1.1 ∩ I.boundary S) → ℤˣ,
          (∀ l, ∀ p ∈ T.1.2 l, ∀ y, y.1 = p.1 → s y = l) ∧
            IsMullerState I (Prod.fst '' T.1.1) s := by
  set D := Prod.fst '' T.1.1 with hD
  constructor
  · rintro ⟨hsimple, hvert, hpos, hplus, hcorner⟩
    choose s p hp hps using exists_mem_ends T
    have hmem : ∀ l, ∀ q ∈ T.1.2 l, q.1 ∈ connectedComponentIn D q.1 := fun l q hq =>
      mem_connectedComponentIn (mem_image_of_mem _ (T.ends_subset_inter_boundary l hq).1)
    have hs : ∀ l, ∀ q ∈ T.1.2 l, ∀ y, y.1 = q.1 → s y = l := by
      intro l q hq y hy
      have hpq : (p y).1 ∈ connectedComponentIn D q.1 := by
        rw [hps y, hy]
        exact hmem l q hq
      by_cases hc : ∃ ψ, IsCornerCurveAt I ψ (connectedComponentIn D q.1)
      · obtain ⟨-, ψ, hψ, -, himg⟩ := hc
        obtain ⟨ε, hε⟩ := hcorner ψ hψ
        have hat : IsCornerCurveAt I ψ (connectedComponentIn D q.1) := by
          refine ⟨ψ, hψ, ?_, himg⟩
          filter_upwards [nhdsWithin_le_nhds HalfPlaneBoundary.standardHalfDisc_mem_nhds_zero,
            self_mem_nhdsWithin] with x hx hx0
          exact mem_image_of_mem ψ ⟨hx, hx0⟩
        exact (hε _ hat _ _ (hp y) hpq).trans (hε _ hat _ _ hq (hmem l q hq)).symm
      · exact (hplus _ hc _ _ (hp y) hpq).trans (hplus _ hc _ _ hq (hmem l q hq)).symm
    refine ⟨hvert, hpos, s, ⟨hs, hsimple, fun x _ hc y hy => ?_, fun ψ hψ => ?_⟩, fun s' hs' => ?_⟩
    · exact hplus x hc _ _ (hp y) (hps y ▸ hy)
    · obtain ⟨ε, hε⟩ := hcorner ψ hψ
      exact ⟨ε, fun x _ hat y hy => hε x hat _ _ (hp y) (hps y ▸ hy)⟩
    · exact funext fun y => hs'.1 _ _ (hp y) y (hps y).symm
  · rintro ⟨hvert, hpos, s, ⟨hs, hsimple, hplus, hcorner⟩, -⟩
    have hend : ∀ l, ∀ q ∈ T.1.2 l, q.1 ∈ D ∩ I.boundary S := by
      intro l q hq
      obtain ⟨h1, h2⟩ := T.ends_subset_inter_boundary l hq
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h2
      exact ⟨mem_image_of_mem _ h1, h2.1⟩
    have hx : ∀ {x y : S}, y ∈ connectedComponentIn D x → x ∈ D := fun {x y} hy => by
      by_contra h
      rw [connectedComponentIn_eq_empty h] at hy
      exact hy
    refine ⟨hsimple, hvert, hpos, fun x hc l q hq hqx => ?_, fun ψ hψ => ?_⟩
    · exact (hs l q hq ⟨q.1, hend l q hq⟩ rfl).symm.trans (hplus x (hx hqx) hc _ hqx)
    · obtain ⟨ε, hε⟩ := hcorner ψ hψ
      exact ⟨ε, fun x hat l q hq hqx =>
        (hs l q hq ⟨q.1, hend l q hq⟩ rfl).symm.trans (hε x (hx hqx) hat _ hqx)⟩

end Checks.MullerStates
