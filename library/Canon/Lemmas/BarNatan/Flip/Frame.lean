/-
Frames of records with flipped components.
-/
import Canon.Lemmas.BarNatan.Flip.Record
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlanePictures
import Canon.Lemmas.Diagram.PresentsReorient

/-!
# Frames of records with flipped components

A choice of components of the link of a frame is a choice of components of the record, and the
link with these components reversed, over the same points, is the link of a frame of the record
with them run backwards.  The new frame has the same dart points, directions and strands, and if
the record shows the plane diagram, so does the flipped record.

## Main definitions and results

* `Knot.Frame.flipFrame`: the frame of the flipped record.
* `Knot.Frame.exists_flip`: a choice of components of the link gives one of the record.
* `BarNatan.OrientedTangleDiagram.IsPlaneRecord.flip`: the flipped record shows the diagram.
-/

open Set Filter Diagram Diagram.PlaneDiagram
open scoped Topology

noncomputable section

namespace Knot.Frame

open BarNatan

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode) (f : X.Flip) (a : Fin F.n → Bool)

/-- A choice of components of the link of a frame gives a choice of components of the record. -/
theorem exists_flip : ∃ g : X.Flip, (∀ d : X.toCode.1.Dart,
    g.point (Sum.inr ⟨d.1, d.2⟩) = a (F.comp d)) ∧ ∀ l, g.loop l = a (F.loop l).1 := by
  refine ⟨⟨fun x => a (F.comp (OrientedTangleDiagram.dartOf x)), fun l => a (F.loop l).1,
    fun x => ?_, fun c p => congrArg a (F.isMarking.comp_opp (c, p))⟩, fun d => rfl,
    fun l => rfl⟩
  refine congrArg a (Eq.trans (congrArg F.comp ?_)
    (F.isMarking.comp_edge (OrientedTangleDiagram.dartOf x)))
  exact congrArg (fun y => OrientedTangleDiagram.dartOf (X.arcs.pair y))
    (OrientedTangleDiagram.inr_dartOf x).symm

variable (hd : ∀ d : X.toCode.1.Dart, f.point (Sum.inr ⟨d.1, d.2⟩) = a (F.comp d))

include hd in
/-- The flipped record leaves a crossing along a dart as the record does, unless its component is
chosen. -/
theorem flip_out (d : X.toCode.1.Dart) :
    (X.flip f).toCode.2.out d = (X.toCode.2.out d != a (F.comp d)) := by
  rw [← hd d]
  rfl

/-- **The frame of the flipped record**: the link of the frame with the chosen components
reversed, with the same darts on the same components. -/
def flipFrame : Frame (X.flip f).toCode where
  n := F.n
  link := F.link.reorient a
  diagram := F.diagram.reorient a
  isProjectionOf := F.isProjectionOf.reorient a
  comp := F.comp
  par d := flipParam (a (F.comp d)) (F.par d)
  isMarking := F.isMarking.reorient a (F.flip_out f a hd)
  loop := F.loop.trans (Equiv.subtypeEquivRight fun i => by
    rw [crossings_reorient]
    exact ⟨fun h t => h _, fun h t => by
      simpa only [reorient_apply, flipParam_flipParam] using h (flipParam (a i) t)⟩)

/-- The flipped frame has the same components at the darts. -/
theorem flipFrame_comp (d : X.toCode.1.Dart) : (F.flipFrame f a hd).comp d = F.comp d := rfl

/-- The flipped frame has the same components without crossings. -/
theorem flipFrame_loop (l : Fin X.arcs.loops) :
    ((F.flipFrame f a hd).loop l).1 = (F.loop l).1 := rfl

/-- The flipped frame has the same curves. -/
theorem range_flipFrame_diagram (i : Fin F.n) :
    range ((F.flipFrame f a hd).diagram i) = range (F.diagram i) :=
  range_reorient_apply F.diagram a i

/-- The parameter of a dart of the flipped frame, moved along the dart, is that of the dart. -/
theorem flipParam_dart (d : X.toCode.1.Dart) (θ : ℝ) :
    flipParam (a (F.comp d)) ((F.flipFrame f a hd).par d +
        if (X.flip f).toCode.2.out d = true then θ else -θ) =
      F.par d + if X.toCode.2.out d = true then θ else -θ := by
  rw [show (F.flipFrame f a hd).par d = flipParam (a (F.comp d)) (F.par d) from rfl,
    F.flip_out f a hd d]
  cases a (F.comp d) <;> cases X.toCode.2.out d <;> simp [flipParam, add_comm]

/-- The curves of the flipped frame along a dart. -/
theorem flipFrame_diagram_dart (d : X.toCode.1.Dart) (θ : ℝ) :
    (F.flipFrame f a hd).diagram (F.comp d) ((F.flipFrame f a hd).par d +
        if (X.flip f).toCode.2.out d = true then θ else -θ) =
      F.diagram (F.comp d) (F.par d + if X.toCode.2.out d = true then θ else -θ) := by
  show F.diagram.reorient a (F.comp d) _ = _
  rw [reorient_apply, F.flipParam_dart f a hd d θ]

/-- The darts of the flipped frame are at the same points. -/
theorem dartPoint_flipFrame (d : X.toCode.1.Dart) :
    (F.flipFrame f a hd).dartPoint d = F.dartPoint d := by
  show F.diagram.reorient a (F.comp d) (flipParam (a (F.comp d)) (F.par d)) = _
  rw [reorient_apply, flipParam_flipParam]
  rfl

/-- The velocities of the flipped frame along a dart, taken in its direction. -/
theorem deriv_flipFrame_dart (d : X.toCode.1.Dart) (θ : ℝ) :
    (if (X.flip f).toCode.2.out d = true then (1 : ℝ) else -1) •
        deriv ((F.flipFrame f a hd).diagram (F.comp d)) ((F.flipFrame f a hd).par d +
          if (X.flip f).toCode.2.out d = true then θ else -θ) =
      (if X.toCode.2.out d = true then (1 : ℝ) else -1) •
        deriv (F.diagram (F.comp d)) (F.par d + if X.toCode.2.out d = true then θ else -θ) := by
  show _ • deriv (fun t => F.diagram (F.comp d) (flipParam (a (F.comp d)) t)) _ = _
  rw [deriv_comp_flipParam, F.flipParam_dart f a hd d θ, F.flip_out f a hd d, smul_smul]
  congr 1
  cases a (F.comp d) <;> cases X.toCode.2.out d <;> simp

/-- The darts of the flipped frame leave in the same directions. -/
theorem dartDir_flipFrame (d : X.toCode.1.Dart) :
    (F.flipFrame f a hd).dartDir d = F.dartDir d := by
  have h := F.deriv_flipFrame_dart f a hd d 0
  simp only [neg_zero, ite_self, add_zero, ite_smul, one_smul, neg_smul] at h
  exact h

/-- The strands of the flipped frame are the strands of the frame. -/
theorem strand_flipFrame (d : X.toCode.1.Dart) :
    (F.flipFrame f a hd).strand d = F.strand d := by
  have hc : (F.flipFrame f a hd).diagram.crossings = F.diagram.crossings :=
    crossings_reorient F.diagram a
  refine Set.ext fun x => exists_congr fun θ => ?_
  simp only [F.flipFrame_comp f a hd d, hc, F.flipFrame_diagram_dart f a hd d]

/-- The vector to the left of the opposite vector is opposite. -/
theorem leftOf_neg (v : EuclideanSpace ℝ (Fin 2)) : leftOf (-v) = -leftOf v := by
  ext i
  fin_cases i <;> simp [leftOf]

end Knot.Frame

namespace BarNatan.OrientedTangleDiagram

open Knot.Frame

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

/-- **The flipped record shows the plane diagram of the flipped frame.** -/
theorem IsPlaneRecord.flip (hX : X.IsPlaneRecord F) {f : X.Flip} {a : Fin F.n → Bool}
    (hd : ∀ d : X.toCode.1.Dart, f.point (Sum.inr ⟨d.1, d.2⟩) = a (F.comp d))
    (hl : ∀ l, f.loop l = a (F.loop l).1) :
    (X.flip f).IsPlaneRecord (F.flipFrame f a hd) := by
  obtain ⟨C, hinj, hcomp, hcov, hbase, hside, hloop⟩ := hX
  have hU : (⋃ i, range ((F.flipFrame f a hd).diagram i)) = ⋃ i, range (F.diagram i) :=
    iUnion_congr fun i => F.range_flipFrame_diagram f a hd i
  refine ⟨C, hinj, by rw [hU]; exact hcomp, by rw [hU]; exact hcov, hbase, fun c p => ?_,
    fun l t => ?_⟩
  · filter_upwards [hside c p] with θ hθ
    filter_upwards [hθ] with ε hε
    have e : ∀ (b : Bool) (θ : ℝ), (if b = true then (1 : ℝ) else -1) * θ =
        if b = true then θ else -θ := fun b θ => by cases b <;> simp
    simp only [e] at hε ⊢
    refine (congrArg₂ (fun y v => y - ε • leftOf v) ?_ ?_).symm ▸ hε
    · exact F.flipFrame_diagram_dart f a hd (c, p) θ
    · exact F.deriv_flipFrame_dart f a hd (c, p) θ
  set i := (F.loop l).1
  obtain ⟨hleft, r, hr, hs, hcl⟩ := hloop l (flipParam (a i) t)
  have hpt : (F.flipFrame f a hd).diagram ((F.flipFrame f a hd).loop l).1 t =
      F.diagram i (flipParam (a i) t) := rfl
  have hv : deriv ((F.flipFrame f a hd).diagram ((F.flipFrame f a hd).loop l).1) t =
      (bif a i then (-1 : ℝ) else 1) • deriv (F.diagram i) (flipParam (a i) t) :=
    deriv_comp_flipParam (F.diagram i) (a i) t
  rw [hpt, hv]
  cases ha : a i
  · have hfalse : ¬ f.loop l = true := by
      rw [hl l]
      exact fun h => Bool.false_ne_true (ha.symm.trans h)
    have hfl : (X.flip f).left l = X.left l := if_neg hfalse
    rw [hfl]
    rw [ha] at hleft hcl
    exact ⟨by simpa [flipParam] using hleft, r, hr, hs, hcl⟩
  · have hoth : Sym2.Mem.other' (X.left_mem l) = r :=
      Sym2.congr_right.1 ((Sym2.other_spec' (X.left_mem l)).trans hs)
    have hfl : (X.flip f).left l = r := (if_pos (by rw [hl l]; exact ha)).trans hoth
    rw [hfl]
    rw [ha] at hleft hcl
    refine ⟨?_, X.left l, hr.symm, hs.trans Sym2.eq_swap, ?_⟩
    · filter_upwards [eventually_rightPoint_loop X F hinj hcomp l hr hleft hcl] with ε hε
      simpa [leftOf_neg, sub_eq_add_neg] using hε
    · refine mem_closure_of_tendsto ?_ hleft
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ ?_)
      · fun_prop
      · simp [i]

end BarNatan.OrientedTangleDiagram

end
