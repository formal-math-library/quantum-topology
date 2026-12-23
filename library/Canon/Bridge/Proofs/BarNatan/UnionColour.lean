/-
The colours and the phase of a union of two records.
-/
import Canon.Bridge.Proofs.BarNatan.FrameColour
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Agreement
import Canon.Bridge.Proofs.Export.LinkHom.ColourValuePairing
import Canon.Export.LinkHom.LiftOfValueOne
import Canon.Lemmas.BarNatan.Union.Smoothing

/-!
# The colours of a union of two records

The checkerboard colours of a union of two records are those of the parts, as the two outer
regions are one.  So its oriented state, the colours on the left of its strands and the colours of
the loops of its oriented resolution are those of the parts, and the phase of a frame that shows
it is the product of the phases of frames that show the parts.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.regionColour_regionLeft`;
* `BarNatan.OrientedTangleDiagram.Union.orientedState_eq`;
* `BarNatan.OrientedTangleDiagram.Union.loopColour_comp_loopEquiv`;
* `BarNatan.OrientedTangleDiagram.Union.recordPhase_eq`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open ClarkMorrisonWalker (CodePoint codePoint recordPhase)
open Export (loopColour loopThrough)

namespace BarNatan.OrientedTangleDiagram

/-- The colour on the left at each point of the code of a record. -/
def codeColour (X : OrientedTangleDiagram []) : CodePoint X.toCode → Bool :=
  X.leftColour ∘ (codePoint X).symm

/-- At a dart it is the colour on the left of the strand there. -/
theorem codeColour_inl (X : OrientedTangleDiagram []) (d : X.toCode.1.Dart) :
    X.codeColour (Sum.inl d) = X.pointLeftColour (Sum.inr ⟨d.1, d.2⟩) := by
  show X.leftColour (Sum.inl (((toPD X).slotDart (toOrientation X)).symm d)) = _
  erw [leftColour_inl, Equiv.apply_symm_apply]

/-- At a closed curve without crossings it is the colour of its left region. -/
theorem codeColour_inr (X : OrientedTangleDiagram []) (l : Fin X.arcs.loops) :
    X.codeColour (Sum.inr l) = X.regionColour (X.left l) := rfl

/-- **The phase of a record that shows a frame** counts the loops of its oriented resolution
with the colour `true`. -/
theorem IsPlaneRecord.recordPhase_eq {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}
    (h : X.IsPlaneRecord F) :
    recordPhase X F = Canon.BarNatan.gaussianI ^ (Finset.univ.filter fun l =>
      loopColour X (X.toCode.1.orientedState X.toCode.2) X.codeColour l = true).card := by
  classical
  have hk : (fun p => X.codeColour (codePoint X p)) =
      Canon.LinkHomology.windingColour F.drawnDiagram := by
    funext p
    exact (congrArg X.leftColour ((codePoint X).symm_apply_apply p)).trans
      (congrFun h.leftColour_eq p)
  have hcan := Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram
  rw [← hk] at hcan
  have hD := F.toDrawing.isPlanar_ofLinkDiagram
  show Canon.BarNatan.gaussianI ^ (Finset.univ.filter fun C =>
    Canon.LinkHomology.circleValue hD
      (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1
      (Canon.LinkHomology.windingColour F.drawnDiagram) C = true).card = _
  rw [← hk]
  congr 1
  have key : ∀ B : Finset (Fin X.numCrossings),
      X.stateSet (X.toCode.1.orientedState X.toCode.2) = B →
      Canon.LinkHomology.IsColoured X.linkCode B (fun p => X.codeColour (codePoint X p)) →
      (Finset.univ.filter fun C => Canon.LinkHomology.circleValue hD B
          (fun p => X.codeColour (codePoint X p)) C = true).card =
        (Finset.univ.filter fun l =>
          loopColour X (X.toCode.1.orientedState X.toCode.2) X.codeColour l = true).card := by
    rintro _ rfl hB
    refine (Finset.card_equiv (X.loopCircleEquiv hD (X.toCode.1.orientedState X.toCode.2))
      fun l => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Export.loopColour_eq_circleValue hD _ X.codeColour hB, Function.comp_apply]
    exact Iff.rfl
  exact key _ Export.stateSet_orientedState_eq hcan.toIsColoured

namespace Union

variable {X Y Z : OrientedTangleDiagram []} (u : Union X Y Z)

/-- **The colours of the regions of the first part** are those in the union. -/
theorem regionColour_regionLeft (a : Fin X.regions) :
    Z.regionColour (u.regionLeft a) = X.regionColour a := by
  refine congrFun (X.eq_regionColour (f := Z.regionColour ∘ u.regionLeft) ?_ (fun x => ?_)
    fun l => ?_) a
  · rw [Function.comp_apply, ← u.base_eq, regionColour_base]
  · rw [Function.comp_apply, Function.comp_apply, ← u.region_left, ← u.region_left, ← u.pair_left,
      regionColour_pair]
  · rw [← Sym2.map_map, ← u.sides_left]
    exact Z.not_isDiag_regionColour_sides _

/-- **The colours of the regions of the second part** are those in the union. -/
theorem regionColour_regionRight (b : Fin Y.regions) :
    Z.regionColour (u.regionRight b) = Y.regionColour b :=
  u.swap.regionColour_regionLeft b

/-- A point of the code of the first part, in the union. -/
def codePointLeft : CodePoint X.toCode → CodePoint Z.toCode :=
  Sum.map (fun d => (u.crossing (Sum.inl d.1), d.2)) fun l => u.loop (Sum.inl l)

/-- A point of the code of the second part, in the union. -/
def codePointRight : CodePoint Y.toCode → CodePoint Z.toCode :=
  Sum.map (fun d => (u.crossing (Sum.inr d.1), d.2)) fun l => u.loop (Sum.inr l)

theorem exists_codePointLeft_or_codePointRight (p : CodePoint Z.toCode) :
    (∃ q, p = u.codePointLeft q) ∨ ∃ q, p = u.codePointRight q := by
  rcases p with ⟨c, i⟩ | l
  · obtain ⟨a | b, rfl⟩ := u.crossing.surjective c
    exacts [.inl ⟨Sum.inl (a, i), rfl⟩, .inr ⟨Sum.inl (b, i), rfl⟩]
  · obtain ⟨a | b, rfl⟩ := u.loop.surjective l
    exacts [.inl ⟨Sum.inr a, rfl⟩, .inr ⟨Sum.inr b, rfl⟩]

/-- **The colours on the left in the first part** are those in the union. -/
theorem codeColour_codePointLeft (p : CodePoint X.toCode) :
    Z.codeColour (u.codePointLeft p) = X.codeColour p := by
  rcases p with ⟨c, i⟩ | l
  · show Z.codeColour (Sum.inl (u.crossing (Sum.inl c), i)) = _
    rw [codeColour_inl, codeColour_inl, pointLeftColour, pointLeftColour]
    exact congrArg₂ (fun a b => Bool.xor a b)
      ((congrArg Z.regionColour (u.region_left (Sum.inr ⟨c, i⟩))).trans
        (u.regionColour_regionLeft _)) (u.start_left (Sum.inr ⟨c, i⟩))
  · show Z.codeColour (Sum.inr (u.loop (Sum.inl l))) = _
    rw [codeColour_inr, codeColour_inr, u.left_left, u.regionColour_regionLeft]

/-- **The colours on the left in the second part** are those in the union. -/
theorem codeColour_codePointRight (p : CodePoint Y.toCode) :
    Z.codeColour (u.codePointRight p) = Y.codeColour p :=
  u.swap.codeColour_codePointLeft p

/-- **The oriented state of a union** is that of the oriented states of the parts. -/
theorem orientedState_eq :
    Z.toCode.1.orientedState Z.toCode.2 =
      u.state (X.toCode.1.orientedState X.toCode.2) (Y.toCode.1.orientedState Y.toCode.2) := by
  funext c
  obtain ⟨a | b, rfl⟩ := u.crossing.surjective c
  · rw [u.state_left, Diagram.PD.orientedState_apply, Diagram.PD.orientedState_apply]
    exact congrArg₂ (· == ·) (congrArg₂ (· == ·) (u.start_left (Sum.inr ⟨a, 0⟩))
      (u.start_left (Sum.inr ⟨a, 1⟩))) (u.toCodeUnion.isOver_inl a 1)
  · rw [u.state_right, Diagram.PD.orientedState_apply, Diagram.PD.orientedState_apply]
    exact congrArg₂ (· == ·) (congrArg₂ (· == ·) (u.start_right (Sum.inr ⟨b, 0⟩))
      (u.start_right (Sum.inr ⟨b, 1⟩))) (u.toCodeUnion.isOver_inr b 1)

/-- The loop through a point of the first part. -/
theorem loopThrough_codePointLeft (s : X.State) (t : Y.State) (p : CodePoint X.toCode) :
    loopThrough Z (u.state s t) (u.codePointLeft p) =
      u.loopEquiv s t (Sum.inl (loopThrough X s p)) := by
  rcases p with ⟨c, i⟩ | l
  · refine congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext ?_)
    exact (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl (Sum.inl (Sum.inr ⟨c, i⟩)))
      (Sum.inl _)).2 (Sum.LiftRel.inl rfl)
  · rfl

/-- The loop through a point of the second part. -/
theorem loopThrough_codePointRight (s : X.State) (t : Y.State) (p : CodePoint Y.toCode) :
    loopThrough Z (u.state s t) (u.codePointRight p) =
      u.loopEquiv s t (Sum.inr (loopThrough Y t p)) := by
  rcases p with ⟨c, i⟩ | l
  · refine congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext ?_)
    exact (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr (Sum.inl (Sum.inr ⟨c, i⟩)))
      (Sum.inr _)).2 (Sum.LiftRel.inr rfl)
  · rfl

/-- **The colours of the loops of a union** by colours of its points are those of the loops of the
parts by the colours of theirs. -/
theorem loopColour_comp_loopEquiv (s : X.State) (t : Y.State) (k : CodePoint Z.toCode → Bool) :
    loopColour Z (u.state s t) k ∘ u.loopEquiv s t =
      Sum.elim (loopColour X s (k ∘ u.codePointLeft)) (loopColour Y t (k ∘ u.codePointRight)) := by
  funext x
  rcases x with l | l <;>
    simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, loopColour,
      decide_eq_decide] <;>
    constructor <;> intro h p hp
  · exact h _ (by rw [u.loopThrough_codePointLeft, hp])
  · rcases u.exists_codePointLeft_or_codePointRight p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [u.loopThrough_codePointLeft, Equiv.apply_eq_iff_eq] at hp
      exact h q (Sum.inl_injective hp)
    · rw [u.loopThrough_codePointRight, Equiv.apply_eq_iff_eq] at hp
      exact nomatch hp
  · exact h _ (by rw [u.loopThrough_codePointRight, hp])
  · rcases u.exists_codePointLeft_or_codePointRight p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [u.loopThrough_codePointLeft, Equiv.apply_eq_iff_eq] at hp
      exact nomatch hp
    · rw [u.loopThrough_codePointRight, Equiv.apply_eq_iff_eq] at hp
      exact h q (Sum.inr_injective hp)

/-- **The loops of a union coloured on the left** are those of the parts so coloured. -/
theorem loopColour_codeColour (s : X.State) (t : Y.State) :
    loopColour Z (u.state s t) Z.codeColour ∘ u.loopEquiv s t =
      Sum.elim (loopColour X s X.codeColour) (loopColour Y t Y.codeColour) := by
  rw [u.loopColour_comp_loopEquiv, show Z.codeColour ∘ u.codePointLeft = X.codeColour from
      funext u.codeColour_codePointLeft,
    show Z.codeColour ∘ u.codePointRight = Y.codeColour from funext u.codeColour_codePointRight]

/-- **The phase of a union** is the product of the phases of the parts. -/
theorem recordPhase_eq (u : Union X Y Z) {F : Knot.Frame X.toCode} {W : Knot.Frame Y.toCode}
    {FZ : Knot.Frame Z.toCode} (hX : X.IsPlaneRecord F) (hY : Y.IsPlaneRecord W)
    (hZ : Z.IsPlaneRecord FZ) :
    recordPhase Z FZ = recordPhase X F * recordPhase Y W := by
  classical
  rw [hX.recordPhase_eq, hY.recordPhase_eq, hZ.recordPhase_eq, ← pow_add, u.orientedState_eq]
  congr 1
  simp only [Finset.card_filter]
  rw [← (u.loopEquiv _ _).sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) (Finset.sum_congr rfl fun l _ => ?_)
  · rw [show loopColour Z _ Z.codeColour (u.loopEquiv _ _ (Sum.inl l)) = _ from
      congrFun (u.loopColour_codeColour _ _) (Sum.inl l), Sum.elim_inl]
  · rw [show loopColour Z _ Z.codeColour (u.loopEquiv _ _ (Sum.inr l)) = _ from
      congrFun (u.loopColour_codeColour _ _) (Sum.inr l), Sum.elim_inr]

end Union

end BarNatan.OrientedTangleDiagram
