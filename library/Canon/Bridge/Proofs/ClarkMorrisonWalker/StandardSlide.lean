/-
The sides and the slide of a third move in standard position, read on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleLinks
import Canon.Bridge.Proofs.BarNatan.TriangleMirrorLinks
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# The slide of a third move in standard position

The triangle of a third move in standard position has as its outer points the points off the
sides of the slid triangle, and slides each point as the codes do, in either configuration.

## Main results

* `Canon.LinkDiagram.SlidTriangle.isOuterPoint_three`, `isOuterPoint_mirrorThree`;
* `Canon.LinkDiagram.SlidTriangle.slide_three`, `slide_mirrorThree`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkDiagram.SlidTriangle

open LinkHomology
open Canon.ClarkMorrisonWalker (IsOuterPoint IsSideSlot)

variable {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  (T : D.SlidTriangle (D.edgeAlong e)) (π : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)
  (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
  (σ : Equiv.Perm (Fin D.numCrossings)) (h3 : 3 ≤ D.numCrossings)
  (hσ : ∀ i, σ (T.corner i) = lastThreeCrossing h3 i)

/-- The point lies on no side of the triangle. -/
def IsOffSides : MarkedPoint D.toUnorientedDiagram → Prop
  | .inl x => ¬T.IsSide x
  | .inr _ => True

/-- Three slots named by a renumbering mark the sides of the renumbered triangle. -/
theorem isSideSlot_renumber_iff {l : List (Fin (D.renumber σ).numCrossings × Fin 4)}
    (hl : l = [Prod.map σ id (T.leave 0), Prod.map σ id (T.leave 1), Prod.map σ id (T.leave 2)])
    (x : Fin D.numCrossings × Fin 4) :
    IsSideSlot l ((D.renumberRelabelling σ).crossing x.1, x.2) ↔ T.IsSide x := by
  have he : (D.renumber σ).edge (Prod.map σ id x) = Prod.map σ id (D.edge x) :=
    ((D.renumberRelabelling σ).edge_eq x).symm
  have hi : ∀ y z : Fin D.numCrossings × Fin 4,
      Prod.map σ (id : Fin 4 → Fin 4) y = Prod.map σ id z ↔ y = z :=
    fun y z => (σ.injective.prodMap Function.injective_id).eq_iff
  subst hl
  show Prod.map σ id x ∈ _ ∨ (D.renumber σ).edge (Prod.map σ id x) ∈ _ ↔ _
  simp only [he, List.mem_cons, List.not_mem_nil, or_false, hi]
  constructor
  · rintro ((h | h | h) | (h | h | h))
    exacts [⟨0, .inl h⟩, ⟨1, .inl h⟩, ⟨2, .inl h⟩, ⟨0, .inr (by rw [← h, D.edge_edge])⟩,
      ⟨1, .inr (by rw [← h, D.edge_edge])⟩, ⟨2, .inr (by rw [← h, D.edge_edge])⟩]
  · rintro ⟨i, rfl | rfl⟩
    · exact .inl (by fin_cases i <;> simp)
    · exact .inr (by rw [D.edge_edge]; fin_cases i <;> simp)

section Three

variable (hover : T.StartsStandard)

/-- **The outer points of the first configuration** are those off the sides. -/
theorem isOuterPoint_three (p : MarkedPoint D.toUnorientedDiagram) :
    IsOuterPoint (ClarkMorrisonWalker.Triangle.ofThree
        (T.renumberedData π hsign σ h3 hσ hover)).sides ((D.renumberRelabelling σ).point p) ↔
      T.IsOffSides p := by
  rcases p with x | k
  · obtain ⟨e0, -, e1', -, e2', -⟩ := T.map_renumber_sides π hsign σ h3 hσ hover
    refine not_congr (T.isSideSlot_renumber_iff σ ?_ x)
    show [_, _, _] = _
    rw [← e0, ← e1', ← e2']
  · exact Iff.rfl

/-- **The slide of the first configuration**, on the codes. -/
theorem slide_three
    (p : MarkedPoint D.toUnorientedDiagram) :
    (slidPost π σ h3).point ((ClarkMorrisonWalker.Triangle.ofThree
        (T.renumberedData π hsign σ h3 hσ hover)).slide ((D.renumberRelabelling σ).point p)) =
      Sum.map (fun x => Prod.map e id (D.slideMove T.leave x)) π p := by
  rcases p with x | k
  · exact T.point_slidPost_slidPoint π hsign σ h3 hσ hover x
  · exact congrArg (fun z => Sum.inr (π z)) (Fin.ext rfl)

end Three

section MirrorThree

variable (hmirror : (T.mirrorTriangle hsign).StartsStandard)

/-- **The outer points of the second configuration** are those off the sides. -/
theorem isOuterPoint_mirrorThree (p : MarkedPoint D.toUnorientedDiagram) :
    IsOuterPoint (ClarkMorrisonWalker.Triangle.ofMirrorThree
        (T.mirrorThreeData π hsign σ h3 hσ hmirror)).sides ((D.renumberRelabelling σ).point p) ↔
      T.IsOffSides p := by
  rcases p with x | k
  · obtain ⟨h0, -, h1, -, h2, -, -⟩ := (T.mirrorTriangle hsign).named_standardData hmirror
      (D.renumberRelabelling σ).mirror (slidRenumber π σ h3).mirror rfl h3 hσ
      (slidNumbering_apply σ h3) π (fun c => congrArg (! ·) (hsign c))
    have key : ∀ i, (D.renumber σ).rotateSlots
        (fun c => if (D.renumber σ).isPositive c then 3 else 1)
        (Prod.map σ id ((T.mirrorTriangle hsign).leave i)) = Prod.map σ id (T.leave i) := by
      intro i
      refine Prod.ext rfl ?_
      show (T.leave i).2 + -D.mirrorShift (T.leave i).1 +
        (D.renumber σ).mirrorShift (σ (T.leave i).1) = (T.leave i).2
      rw [show (D.renumber σ).mirrorShift (σ (T.leave i).1) = D.mirrorShift (T.leave i).1 from
        congrArg (fun b : Bool => if b = true then (3 : Fin 4) else 1)
          ((D.renumberRelabelling σ).isPositive_eq _)]
      exact neg_add_cancel_right _ _
    refine not_congr (T.isSideSlot_renumber_iff σ ?_ x)
    show [_, _, _] = _
    rw [← key 0, ← key 1, ← key 2]
    exact congrArg₂ List.cons (congrArg _ h0) (congrArg₂ List.cons (congrArg _ h1)
      (congrArg₂ List.cons (congrArg _ h2) rfl))
  · exact Iff.rfl

/-- **The slide of the second configuration**, on the codes. -/
theorem slide_mirrorThree (p : MarkedPoint D.toUnorientedDiagram) :
    (slidPost π σ h3).point ((ClarkMorrisonWalker.Triangle.ofMirrorThree
        (T.mirrorThreeData π hsign σ h3 hσ hmirror)).slide ((D.renumberRelabelling σ).point p)) =
      Sum.map (fun x => Prod.map e id (D.slideMove T.leave x)) π p := by
  obtain ⟨q, rfl⟩ : ∃ q, mirrorPoint D q = p :=
    ⟨_, ((Equiv.sumCongr (D.rotateSlots fun c => if D.isPositive c then 3 else 1)
      (Equiv.refl _)).apply_symm_apply p)⟩
  rw [← mirrorPoint_point (D.renumberRelabelling σ) q]
  have hback : Sum.map ((D.renumber σ).rotateSlots
      fun c => if (D.renumber σ).isPositive c then 3 else 1).symm id
      (mirrorPoint (D.renumber σ) ((D.renumberRelabelling σ).mirror.point q)) =
        (D.renumberRelabelling σ).mirror.point q :=
    (Equiv.sumCongr _ (Equiv.refl _)).symm_apply_apply _
  show (slidPost π σ h3).point (mirrorPoint _
    ((T.mirrorThreeData π hsign σ h3 hσ hmirror).slidPoint (Sum.map _ id _))) = _
  rw [hback]
  have hslid : (T.mirrorThreeData π hsign σ h3 hσ hmirror).slidPoint
      ((D.renumberRelabelling σ).mirror.point q) = (slidRenumber π σ h3).mirror.point
        (Sum.map (fun z => Prod.map e id (D.mirror.slideMove (T.mirrorTriangle hsign).leave z)) π
          q) := by
    rcases q with x | k
    · exact (T.mirrorTriangle hsign).slidPoint_standardData hmirror
        (D.renumberRelabelling σ).mirror (slidRenumber π σ h3).mirror rfl h3 hσ
        (slidNumbering_apply σ h3) π (fun c => congrArg (! ·) (hsign c)) x
    · exact congrArg Sum.inr ((congrArg _ (π.symm_apply_apply k).symm).trans rfl)
  rw [hslid]
  refine (point_slidPost_mirror π σ h3 _).trans
    (mirrorPoint_slide (f := D.slideMove T.leave)
      (g := D.mirror.slideMove (T.mirrorTriangle hsign).leave) π hsign (fun y => ?_) q)
  exact T.slideMove_turnSlot (X := D.mirror) (Equiv.refl _)
    (fun c => -D.mirrorShift c) edge_turn y

end MirrorThree

end Canon.LinkDiagram.SlidTriangle
