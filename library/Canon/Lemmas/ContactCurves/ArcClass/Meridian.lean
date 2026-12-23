/-
An arc of a disc on a conormal torus whose class is a power of the meridian.
-/
import Canon.Lemmas.KnotContact.MixedStripWord

/-!
# Meridian classes of arcs

The arc of the strip with two positive ends at the vertex of the ellipse turns by half a turn in
the positive sense about the knot.  Against capping paths that make `k` turns about the knot at
the end of the arc its class is the meridian to the power `-k`.

* `ContactCurves.ArcClass.isEndCoordinates_meridianPoint`: these are capping paths.
* `ContactCurves.ArcClass.hasArcClass_meridian`: the class.
-/

noncomputable section

namespace ContactCurves.ArcClass

open KnotContact
open scoped Topology
open Filter

open Classical in
/-- Coordinates of the points of the torus of the ellipse: those without turns, but at the
covector `vertex` over the vertex moved by `k` turns about the knot. -/
def meridianPoint (k : ℤ) (x : Phase) : ℝ × ℝ :=
  vertexPoint 0 x + if x = (vertex, vertex) then (0, k * (2 * Real.pi)) else 0

theorem torusPoint_add_turns (K : SpaceKnot) (N : ℝ → Space) (s θ : ℝ) (k : ℤ) :
    torusPoint K N s (θ + k * (2 * Real.pi)) = torusPoint K N s θ := by
  simp only [torusPoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- They are capping paths. -/
theorem isEndCoordinates_meridianPoint (k : ℤ) :
    IsEndCoordinates ellipse vertexNormal axisPoint fun c b => meridianPoint k (c.endAt b) := by
  refine ⟨isSeifertNormal_vertexNormal, fun c b hb => ?_⟩
  have h := torusPoint_vertexPoint 0 hb
  simp only [meridianPoint]
  split_ifs with he
  · rw [Prod.fst_add, Prod.snd_add, add_zero, torusPoint_add_turns]
    exact h
  · rwa [add_zero]

theorem meridianPoint_apply (k : ℤ) :
    meridianPoint k toVertex.finish = (Real.pi / 2, -(Real.pi / 2)) ∧
      meridianPoint k fromVertex.start = (Real.pi / 2, Real.pi / 2 + k * (2 * Real.pi)) := by
  obtain ⟨h1, h2⟩ := vertexPoint_apply 0
  constructor
  · have e : toVertex.finish ≠ (vertex, vertex) := fun h => by
      have := congrArg (fun x : Phase => x.2 1) h
      norm_num [LinkChord.finish, reebFlow, toVertex, vertex] at this
    rw [meridianPoint, if_neg e, add_zero, h1]
  · rw [meridianPoint, if_pos (show fromVertex.start = (vertex, vertex) from rfl), h2]
    simp

/-- Against these capping paths the arc on the torus has the class `m ^ (-k)`. -/
theorem hasArcClass_meridian (k : ℤ) :
    mixedStrip.HasArcClass vertexNormal (fun c b => meridianPoint k (c.endAt b))
      ⟨0, Nat.succ_pos _⟩ (Multiplicative.ofAdd (0, -k)) := by
  refine ⟨isSeifertNormal_vertexNormal, isEndCoordinates_meridianPoint k, mixedLift, ?_, ?_, ?_,
    ?_⟩
  · rw [arc_zero_mixedStrip _ rfl]
    exact continuousOn_mixedLift
  · rw [arc_zero_mixedStrip _ rfl]
    exact fun s hs => mixedLift_spec hs
  · simp only [LinkDisc.arcBegin, LinkDisc.arcSource, lt_irrefl, dite_false]
    simpa [LinkChord.endAt, show mixedStrip.top = toVertex from rfl,
      (meridianPoint_apply k).1] using tendsto_mixedLift_atBot
  · simp only [LinkDisc.arcEnd, LinkDisc.arcTarget,
      show 0 < mixedStrip.arity from Nat.one_pos, dite_true]
    have e : Real.pi / 2 + k * (2 * Real.pi) + -(2 * Real.pi * k) = Real.pi / 2 := by ring
    simpa [mixedStrip, LinkChord.endAt, (meridianPoint_apply k).2, e]
      using tendsto_mixedLift_zero

end ContactCurves.ArcClass

end
