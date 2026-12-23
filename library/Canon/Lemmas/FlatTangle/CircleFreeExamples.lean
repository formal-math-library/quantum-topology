/-
Flat tangles with and without circles: the empty tangle, a round circle, two bumped strands.
-/
import Canon.Lemmas.FlatTangle.ArcPart
import Canon.Lemmas.FlatTangle.RoundCircle
import Canon.Lemmas.FlatTangle.BumpIsotopy

/-!
# Examples of flat tangles with and without circles

A flat tangle has no circles when each of its connected components reaches the bottom or the top
line of the strip.  This file decides this for three kinds of flat tangles: the empty tangle and
the tangles of two bumped strands have no circles, the round circle is a circle.  It also shows
that a flat tangle without end points and without circles is empty, and that the round circle is
not in the connected component of the empty tangle in the space of flat tangles.
-/

open Set Topology

namespace FlatTangle

/-- A flat tangle without end points in which every connected component reaches a boundary line
is empty: it has no arc, and what reaches a boundary line lies on an arc. -/
theorem carrier_eq_empty_of_sep_boundary_eq {T : FlatTangle 0 0}
    (h : {x ∈ T.carrier | ∃ y ∈ connectedComponentIn T.carrier x, y.2 = 0 ∨ y.2 = 1} =
      T.carrier) : T.carrier = ∅ := by
  obtain ⟨p, hp⟩ := T.isFlatTangle
  rw [← hp] at h ⊢
  rw [p.sep_image_eq_iUnion_arc] at h
  rw [← h]
  exact iUnion_eq_empty.2 fun i => absurd (lt_of_lt_of_eq i.2 p.nA_eq_zero) (Nat.not_lt_zero _)

/-- No connected component of the round circle reaches a boundary line: the round circle is a
circle, and nothing of it is left when circles are discarded. -/
theorem sep_boundary_carrier_roundCircle :
    {x ∈ roundCircle.carrier | ∃ y ∈ connectedComponentIn roundCircle.carrier x,
      y.2 = 0 ∨ y.2 = 1} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨-, y, hy, hy01⟩ := hx
  have h := snd_mem_Ioo_of_mem_roundCircle (connectedComponentIn_subset _ _ hy)
  rcases hy01 with h' | h' <;> rw [h'] at h <;> simp at h

/-- The round circle has a point, so it is not the empty tangle. -/
theorem roundCircle_ne_emptyTangle : roundCircle ≠ emptyTangle := fun h => by
  have hx : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ roundCircle.carrier :=
    (mem_carrier_roundCircle _).2 (by norm_num)
  rw [h, carrier_emptyTangle] at hx
  exact hx

/-- Every connected component of the tangle of two bumped strands reaches a boundary line: it
has no circles. -/
theorem sep_boundary_carrier_bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) :
    {x ∈ (bumpedStrands lam hlam).carrier |
      ∃ y ∈ connectedComponentIn (bumpedStrands lam hlam).carrier x, y.2 = 0 ∨ y.2 = 1} =
        (bumpedStrands lam hlam).carrier :=
  (bumpedStrandsEmbedding lam hlam).sep_image_eq_image_iff.2 (bumpedStrandsEmbedding_nL lam hlam)

/-- The round circle does not lie in the connected component of the empty tangle in the space of
flat tangles without end points: the tangles without circles form an open and closed set, which
holds the empty tangle and not the round circle. -/
theorem roundCircle_notMem_connectedComponent_emptyTangle :
    roundCircle ∉ connectedComponent emptyTangle := fun h => by
  have h0 : emptyTangle ∈ {T : FlatTangle 0 0 |
      {x ∈ T.carrier | ∃ y ∈ connectedComponentIn T.carrier x, y.2 = 0 ∨ y.2 = 1} =
        T.carrier} := by
    show {x ∈ emptyTangle.carrier | _} = emptyTangle.carrier
    rw [carrier_emptyTangle]
    exact eq_empty_of_forall_notMem fun x hx => hx.1
  have h1 := (isClopen_setOf_sep_boundary_eq 0 0).connectedComponent_subset h0 h
  have h2 : roundCircle.carrier = ∅ := by
    rw [← sep_boundary_carrier_roundCircle]
    exact h1.symm
  have hx : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ roundCircle.carrier :=
    (mem_carrier_roundCircle _).2 (by norm_num)
  rw [h2] at hx
  exact hx

end FlatTangle
