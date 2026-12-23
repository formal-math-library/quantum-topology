/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.RimHomeomorph
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Family
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Natural

/-!
# The outer ends of the collars on the triangles of the rim

Once the exterior is moved so that the collars end on the rim, a triangle at the outer end of the
collar of a coupon is a triangle of the rim, on the sheet of the inputs for the copy at the start
of the book and on that of the outputs for the copy at its end.  So the middles of the sides and of
the triangles of the rim are middles on the outer ends.

## Main definitions

* `FieldTheoryResults.CutExterior.outerTriangle`: a triangle at an outer end, by a triangle of the rim.

## Main results

* `FieldTheoryResults.CutExterior.place_outerTriangle`: it is that triangle of the rim.
* `FieldTheoryResults.CutExterior.exists_outerTriangle_eq`: there are no others.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook cutQuot page)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The collar of a coupon of a presentation in the cut book. -/
abbrev couponCollar (c : Fin P.graph.coupons) :
    C(((Q.layout.segment c).doublePattern Q.word).Space, CutBook Q.word Q.layout.rects) :=
  (Q.layout.segment c).collarMap Q.word fun y hy => (Q.layout.mem_rects_iff c y hy).1

/-- The cell of the double over a triangle of the rim: the copy at the start of the book is over
the sheet of the inputs. -/
abbrev rimCell (i : RimIndex P.graph) : (Q.layout.segment i.1).Cell × Bool :=
  ((i.2.2.1, sideCell i.2.2.2), !i.2.1)

/-- **The triangle at the outer end over a triangle of the rim**, in the collar. -/
def outerTriangle (i : RimIndex P.graph) :
    C(stdSimplex ℝ (Fin 3), ((Q.layout.segment i.1).doublePattern Q.word).Space) :=
  ((Q.layout.segment i.1).doublePattern Q.word).outer.comp
    ((Q.layout.segment i.1).doubleTri Q.word (rimCell Q i))

/-- **The outer ends go to the triangles of the rim** along a motion that takes them there. -/
theorem place_outerTriangle (D : ExteriorData P) (h : D.cob.W ≃ₜ D.cob.W)
    (hh : ∀ (c : Fin P.graph.coupons) (s : Segment Q.slots)
      (_ : s.first = P.firstSlot Q.segments c)
      (hs : P.graph.size c = s.size) (e : Bool) (j : Fin (P.graph.size c)) (m : Fin 4)
      (q : stdSimplex ℝ (Fin 3)) (hq : s.gauge (s.coord ((turnedLayering Q.word).tri 0
        (number _ (s.index (Fin.cast hs j, sideCell m))) q)) ≤ 1),
      D.place (h (exteriorBook Q D (cutQuot Q.word Q.layout.rects
          (bif e then (s.movedPoint (⟨_, hq⟩, 1), 0)
            else ((DefectTQFT.SurgeryHQFT.OpenBook.pageMonodromyHomeo Q.word).symm
              (s.movedPoint (⟨_, hq⟩, 1)), 1))))) =
        rimSheet P.graph c (!e) (stdFace (P.graph.size_pos c) (cellTriangle j m) q))
    (i : RimIndex P.graph) (q : stdSimplex ℝ (Fin 3)) :
    D.place (h (exteriorBook Q D (couponCollar Q i.1 (outerTriangle Q i q)))) =
      rimFace P.graph i q := by
  obtain ⟨c, b, j, m⟩ := i
  refine (congrArg (fun p => D.place (h (exteriorBook Q D p)))
    ((Q.layout.segment c).collarMap_outer Q.word _ (!b) _)).trans ?_
  refine (hh c (Q.layout.segment c) rfl rfl (!b) j m q
    (((Q.layout.segment c).gauge_coord_tri Q.word _ q).1
      ((Q.layout.segment c).index_mem _))).trans ?_
  rw [Bool.not_not]
  rfl

/-- **Every triangle at an outer end is over one of the rim.** -/
theorem exists_outerTriangle_eq (c : Fin P.graph.coupons)
    (d : (Q.layout.segment c).Cell × Bool) :
    ∃ i : RimIndex P.graph, i.1 = c ∧ ∀ q, couponCollar Q i.1 (outerTriangle Q i q) =
      couponCollar Q c (((Q.layout.segment c).doublePattern Q.word).outer
        ((Q.layout.segment c).doubleTri Q.word d q)) := by
  obtain ⟨⟨j, a⟩, e⟩ := d
  obtain ⟨m, rfl⟩ : ∃ m, sideCell m = a := by
    rcases a with (_ | _) | (_ | _)
    exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩]
  refine ⟨⟨c, !e, j, m⟩, rfl, fun q => ?_⟩
  simp only [outerTriangle, rimCell, ContinuousMap.comp_apply, Bool.not_not]

end FieldTheoryResults.CutExterior

end
