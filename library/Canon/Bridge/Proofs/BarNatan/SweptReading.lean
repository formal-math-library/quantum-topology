/-
The reading of a Reidemeister step that sweeps its cobordism out.
-/
import Canon.Bridge.Proofs.BarNatan.BigonPartner
import Canon.Bridge.Proofs.Knot.Movie.ReidemeisterTracks

/-!
# Reidemeister steps of frames and their swept readings

The cobordism of a Reidemeister step between frames is swept out by a dressed move which has the
relations of the step except, perhaps, at the triangle of a third move.  If the step has any
reading, that reading relates every crossing: there are as many crossings before as after when
there is a triangle.  So the dressed move is a reading as well, and the step has its twisted value.

## Main results

* `Canon.LinkHomology.DressedStep.exists_stepRel_crossing_of_isTriangleCrossing`;
* `Knot.IsReidemeisterStep.exists_sweptReading`;
* `Knot.IsReidemeisterStep.hasTwistedValue`.
-/

noncomputable section

open scoped Manifold

namespace Canon.LinkHomology

variable {D D' X Y : LinkDiagram}

/-- A move with a triangle keeps the number of crossings. -/
theorem ReidemeisterMove.numCrossings_eq_of_mem_triangle {m : ReidemeisterMove D D'}
    {c : Fin D.numCrossings} (hc : c ∈ m.triangle) : D.numCrossings = D'.numCrossings := by
  cases m with
  | one M => exact absurd hc (Finset.notMem_empty c)
  | two M => exact absurd hc (Finset.notMem_empty c)
  | three M => exact (ReidemeisterMove.three M).numCrossings_add
  | mirrorThree M => exact (ReidemeisterMove.mirrorThree M).numCrossings_add

/-- Two crossings that a move relates to one crossing are equal. -/
theorem ReidemeisterMove.stepRel_crossing_injective {m : ReidemeisterMove D D'}
    {a b : Fin D.numCrossings} {d : Fin D'.numCrossings} (ha : m.stepRel.crossing a d)
    (hb : m.stepRel.crossing b d) : a = b := by
  cases m with
  | one M => exact Fin.castSucc_injective _ (Fin.cast_injective M.numCrossings_eq
      (ha.symm.trans hb))
  | two M => exact M.old_injective (ha.symm.trans hb)
  | three M => exact (Equiv.swap _ _).injective (M.samePlace_injective (ha.symm.trans hb))
  | mirrorThree M =>
    exact (Equiv.swap (α := Fin D.mirror.numCrossings) _ _).injective
      (M.samePlace_injective (ha.symm.trans hb))

/-- When one dressed step has a triangle, another one of the kind of a Reidemeister move between
the same codes relates every crossing. -/
theorem DressedStep.exists_stepRel_crossing_of_isTriangleCrossing {ν μ : DressedStep X Y}
    {a : Fin ν.source.numCrossings} (ha : ν.step.IsTriangleCrossing a)
    (hμ : μ.step.codeKind = Knot.MoveKind.reidemeister) (c : Fin X.numCrossings) :
    ∃ d, μ.stepRel.crossing c d := by
  have hXY : X.numCrossings = Y.numCrossings := by
    obtain ⟨S, S', pre, step, post⟩ := ν
    refine (Fin.equiv_iff_eq.1 ⟨pre.crossing⟩).trans
      (Eq.trans ?_ (Fin.equiv_iff_eq.1 ⟨post.crossing⟩))
    cases step with
    | move m => exact ReidemeisterMove.numCrossings_eq_of_mem_triangle ha
    | unmove m =>
      obtain ⟨b, hb, -⟩ := ha
      exact (ReidemeisterMove.numCrossings_eq_of_mem_triangle hb).symm
    | relabel M => exact ha.elim
    | birth => exact ha.elim
    | death => exact ha.elim
    | saddle b hb => exact ha.elim
  obtain ⟨S, S', pre, step, post⟩ := μ
  simp only [DressedStep.stepRel_crossing_iff_symm]
  suffices h : ∃ d, step.stepRel.crossing (pre.crossing c) d by
    obtain ⟨d, hd⟩ := h
    exact ⟨post.crossing d, by rwa [Equiv.symm_apply_apply]⟩
  cases step with
  | move m => exact (m.existsUnique_stepRel_crossing _).exists
  | unmove m =>
    choose f hf using fun e => (m.existsUnique_stepRel_crossing e).exists
    have hinj : Function.Injective f := fun e e' h =>
      ReidemeisterMove.stepRel_crossing_injective (hf e) (h ▸ hf e')
    have hcard : S'.numCrossings = S.numCrossings :=
      ((Fin.equiv_iff_eq.1 ⟨post.crossing⟩).trans hXY.symm).trans
        (Fin.equiv_iff_eq.1 ⟨pre.crossing⟩)
    obtain ⟨e, he⟩ := ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simpa using hcard⟩).2 (pre.crossing c)
    exact ⟨e, he ▸ hf e⟩
  | relabel M => exact Knot.MoveKind.noConfusion hμ
  | birth => exact Knot.MoveKind.noConfusion hμ
  | death => exact Knot.MoveKind.noConfusion hμ
  | saddle b hb => exact Knot.MoveKind.noConfusion hμ

end Canon.LinkHomology

namespace Knot.IsReidemeisterStep

open Canon.LinkHomology

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- If a Reidemeister step between frames has a reading, it has one that sweeps its cobordism
out. -/
theorem exists_sweptReading (h : IsReidemeisterStep F G E s) (hk : s.kind = .reidemeister)
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s) :
    ∃ (ν : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
      (V : ν.source.Drawing F.link.toPeriodOne) (V' : ν.target.Drawing G.link.toPeriodOne),
      ν.Underlies s ∧ F.toDrawing.IsMatched V ν.pre.crossing ν.pre.circle ∧
        V'.IsMatched G.toDrawing ν.post.crossing ν.post.circle ∧
        ν.step.IsSweptOut E.toSlab 0 1 V V' := by
  obtain ⟨ν, V, V', h₀, h₁, hw, hν⟩ := h.exists_dressedStep hk
  refine ⟨ν, V, V', hν.underlies fun x hx => ?_, h₀, h₁, hw⟩
  obtain ⟨d, hd⟩ :=
    DressedStep.exists_stepRel_crossing_of_isTriangleCrossing hx (hμ.1.trans hk) x.1
  exact ⟨_, (hμ.2.1 x (d, x.2)).2 ⟨hd, rfl⟩⟩

/-- A Reidemeister step between frames has its twisted value. -/
theorem hasTwistedValue (h : IsReidemeisterStep F G E s) (hk : s.kind = .reidemeister) :
    s.HasTwistedValue F G E := by
  intro μ g c c' hc hc' hμ ho hcc hg
  obtain ⟨ν, V, V', hν, h₀, h₁, hw⟩ := h.exists_sweptReading hk hμ
  exact Knot.MovieStep.hasTwistedValue_of_isSweptOut (.refl _) hk ν hν V V' h₀ h₁ hw
    μ g c c' hc hc' hμ ho hcc hg

end Knot.IsReidemeisterStep

end
