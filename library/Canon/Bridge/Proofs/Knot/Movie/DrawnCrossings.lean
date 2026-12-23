import Canon.Bridge.Proofs.Knot.Movie.Frame
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Transport
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece

/-!
# The crossings of a drawing

A drawing puts different crossings at different points, and every meeting of two parameters over
one point is one of them, the higher parameter on its upper strand. For the drawing of a frame the
parameters are those of the darts, read with period one, and the upper strand is that of the darts
that are over.

## Main results

* `Canon.LinkDiagram.Drawing.sameParam_strand`.
* `Knot.Frame.dartParam`, `Knot.Frame.sameParam_dartParam`, `Knot.Frame.height_dartParam_lt_iff`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Canon.LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- The crossing of a meeting of two parameters. -/
theorem exists_crossingPoint_of_meet {a b : Fin L.numComponents × ℝ} (hne : ¬ Canon.SameParam a b)
    (h : L.shadow a.1 a.2 = L.shadow b.1 b.2) : ∃ c, V.crossingPoint c = L.shadow a.1 a.2 := by
  rcases lt_or_gt_of_ne (Link.height_ne h hne) with hz | hz
  · obtain ⟨c, hc, -⟩ := V.isCrossingList.exists_of_meet b a h.symm hz
    exact ⟨c, (L.shadow_eq_of_sameParam hc).symm.trans h.symm⟩
  · obtain ⟨c, hc, -⟩ := V.isCrossingList.exists_of_meet a b h hz
    exact ⟨c, (L.shadow_eq_of_sameParam hc).symm⟩

/-- Two parameters over the point of a crossing lie on its strands, the higher on the upper
one. -/
theorem sameParam_strand {c : Fin D.numCrossings} {a b : Fin L.numComponents × ℝ}
    (ha : L.shadow a.1 a.2 = V.crossingPoint c) (hb : L.shadow b.1 b.2 = V.crossingPoint c)
    (hlt : L.curve b.1 b.2 2 < L.curve a.1 a.2 2) :
    Canon.SameParam (V.strand (c, true)) a ∧ Canon.SameParam (V.strand (c, false)) b := by
  obtain ⟨c', h₁, h₂⟩ := V.isCrossingList.exists_of_meet a b (ha.trans hb.symm) hlt
  obtain rfl : c' = c :=
    V.crossingPoint_injective ((L.shadow_eq_of_sameParam h₁).symm.trans ha)
  exact ⟨h₁, h₂⟩

end Canon.LinkDiagram.Drawing

namespace Knot.Frame

open Diagram

variable {X : Σ P : PD, P.Orientation} (F : Frame X)

/-- The component and the parameter of period one of a dart. -/
def dartParam (d : X.1.Dart) : Fin F.n × ℝ := (F.comp d, F.par d / (2 * π))

/-- A dart lies on its side of the crossing in the drawing. -/
theorem sameParam_dartParam (d : X.1.Dart) :
    Canon.SameParam (F.toDrawing.strand (d.1, X.1.isOver d)) (F.dartParam d) := by
  obtain ⟨h₁, k, hk⟩ := F.sameParam_strand d
  refine ⟨h₁, -k, ?_⟩
  show F.par d / (2 * π) = (F.toDrawing.strand (d.1, X.1.isOver d)).2 + ((-k : ℤ) : ℝ)
  rw [div_eq_iff (by positivity)]
  push_cast
  linear_combination -hk

/-- A dart lies over the point of its crossing. -/
theorem shadow_dartParam (d : X.1.Dart) :
    F.link.toPeriodOne.shadow (F.dartParam d).1 (F.dartParam d).2 = coordPairL (F.dartPoint d) := by
  rw [F.shadow_eq, dartParam, mul_div_cancel₀ _ (by positivity)]
  rfl

/-- The next dart at the crossing is over exactly when the dart is not. -/
theorem isOver_rot_eq (d : X.1.Dart) : X.1.isOver (X.1.rot d) = !X.1.isOver d :=
  X.1.isOver_rot d.1 d.2

/-- The dart that is over is the higher of a dart and the next one. -/
theorem height_dartParam_lt_iff (d : X.1.Dart) :
    F.link.toPeriodOne.curve (F.dartParam (X.1.rot d)).1 (F.dartParam (X.1.rot d)).2 2 <
      F.link.toPeriodOne.curve (F.dartParam d).1 (F.dartParam d).2 2 ↔ X.1.isOver d = true := by
  have h₁ := F.link.toPeriodOne.curve_eq_of_sameParam (F.sameParam_dartParam d)
  have h₂ := F.link.toPeriodOne.curve_eq_of_sameParam (F.sameParam_dartParam (X.1.rot d))
  rw [isOver_rot_eq] at h₂
  rw [h₁, h₂]
  have h := F.toDrawing.higher d.1
  change F.link.toPeriodOne.curve (F.toDrawing.strand (d.1, !X.1.isOver d)).1
    (F.toDrawing.strand (d.1, !X.1.isOver d)).2 2 < _ ↔ _
  cases ho : X.1.isOver d
  · exact ⟨fun hc => absurd hc (not_lt.2 h.le), fun hc => absurd hc Bool.false_ne_true⟩
  · exact ⟨fun _ => rfl, fun _ => h⟩

/-- A parameter of period one at a dart gives its component and, as an angle, its parameter. -/
theorem comp_eq_and_angle_eq {d : X.1.Dart} {i : Fin F.n} {a : ℝ}
    (hs : Canon.SameParam (F.dartParam d) (i, a)) :
    F.comp d = i ∧ ((2 * π * a : ℝ) : Real.Angle) = (F.par d : ℝ) := by
  obtain ⟨hc, m, hm⟩ := hs
  refine ⟨hc, Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, ?_⟩⟩
  have hp : (2 * π) ≠ 0 := by positivity
  simp only [dartParam] at hm
  rw [hm, mul_add, mul_div_cancel₀ _ hp]
  exact add_sub_cancel_left _ _

/-- A dart and the next one are placed at different parameters. -/
theorem not_sameParam_dartParam (d : X.1.Dart) :
    ¬ Canon.SameParam (F.dartParam d) (F.dartParam (X.1.rot d)) := fun hs => by
  have h := F.toDrawing.isCrossingList.eq_of_sameParam _ _
    ((F.sameParam_dartParam d).trans (hs.trans (F.sameParam_dartParam (X.1.rot d)).symm))
  have := congrArg Prod.snd h
  rw [isOver_rot_eq] at this
  exact (Bool.not_ne_self _) this.symm

end Knot.Frame
