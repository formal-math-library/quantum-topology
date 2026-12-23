/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.ExteriorBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.FreeSide
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Realisation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimCover
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces

/-!
# The outer ends of the collars on the rim

An outer end of the collar of a coupon in the exterior is a sheet of the coupon at a moved triangle.
When an isotopy of the frontier carries the standard triangles of the coupons to these, undoing it
brings the outer ends onto the triangles of the rim.

## Main results

* `FieldTheoryResults.CutExterior.place_exteriorBook_outer`: an outer end on a sheet.
* `FieldTheoryResults.CutExterior.exists_inverse_isotopy`: an isotopy can be undone.
* `FieldTheoryResults.CutExterior.place_eq_rimPoint_stdFace`: an outer end moved back onto the rim.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook cutQuot page pageMonodromy pageMonodromyHomeo)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- **An isotopy of a compact space can be undone.** -/
theorem exists_inverse_isotopy {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (K : C(I × Y, Y)) (hK : ∀ t, Bijective fun y => K (t, y)) :
    ∃ K' : C(I × Y, Y), (∀ t, Bijective fun y => K' (t, y)) ∧ (∀ t y, K' (t, K (t, y)) = y) ∧
      ∀ t, (∀ y, K (t, y) = y) → ∀ y, K' (t, y) = y := by
  have hb : Bijective fun p : I × Y => (p.1, K p) := by
    refine ⟨fun p p' h => ?_, fun p => ?_⟩
    · obtain ⟨t, y⟩ := p
      obtain ⟨t', y'⟩ := p'
      obtain ⟨rfl, e⟩ := Prod.mk.inj h
      exact congrArg (Prod.mk t) ((hK t).1 e)
    · obtain ⟨y, e⟩ := (hK p.1).2 p.2
      exact ⟨(p.1, y), Prod.ext rfl e⟩
  let Φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
    (continuous_fst.prodMk K.continuous)
  have hfst : ∀ p, (Φ.symm p).1 = p.1 := fun p => (congrArg Prod.fst (Φ.apply_symm_apply p) :)
  have hleft : ∀ t y, (Φ.symm (t, K (t, y))).2 = y := fun t y =>
    congrArg Prod.snd (Φ.symm_apply_apply (t, y))
  refine ⟨⟨fun p => (Φ.symm p).2, continuous_snd.comp Φ.symm.continuous⟩, fun t => ⟨?_, ?_⟩,
    hleft, fun t h y => ?_⟩
  · intro y y' e
    have h : Φ.symm (t, y) = Φ.symm (t, y') := Prod.ext ((hfst (t, y)).trans (hfst (t, y')).symm) e
    exact congrArg Prod.snd (Φ.symm.injective h)
  · exact fun y => ⟨K (t, y), hleft t y⟩
  · conv_lhs => rw [← h y]
    exact hleft t y

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (D : ExteriorData P)

/-- The triangle of the double over each of the four triangles of a slot. -/
def sideCell : Fin 4 → Bool ⊕ Bool :=
  ![.inr false, .inl true, .inl false, .inr true]

/-- **An outer end of the collar of a coupon is on a sheet.** -/
theorem place_exteriorBook_outer {c : Fin P.graph.coupons} (s : Segment Q.slots)
    (hf : s.first = P.firstSlot Q.segments c) (e : Bool)
    (a : {y : page Q.slots // s.gauge (s.coord y) ≤ 1} × I) {z : ℂ}
    (hz : z ∈ couponPage (P.graph.size c)) (he : (s.movedPoint a : ℂ) = (s.first : ℂ) + z) :
    D.place (exteriorBook Q D (cutQuot Q.word Q.layout.rects
        (bif e then (s.movedPoint a, 0)
          else ((pageMonodromyHomeo Q.word).symm (s.movedPoint a), 1)))) =
      rimPoint P.graph c (!e) z := by
  rw [place_exteriorBook, hf] at *
  cases e
  · refine bookPlace_sheet Q c true (by simp [sheetTime]) hz ?_
    show ((pageMonodromy Q.word ((pageMonodromyHomeo Q.word).symm (s.movedPoint a)) : page _) : ℂ)
      = _
    rw [← he]
    exact congrArg Subtype.val ((pageMonodromyHomeo Q.word).apply_symm_apply (s.movedPoint a))
  · exact bookPlace_sheet Q c false (by simp [sheetTime]) hz he

/-- **An outer end moved back is a triangle of the rim.** -/
theorem place_eq_rimPoint_stdFace {c : Fin P.graph.coupons} (s : Segment Q.slots)
    (hf : s.first = P.firstSlot Q.segments c) (hs : P.graph.size c = s.size)
    (K' : C(I × frontier (graphBody P.graph), frontier (graphBody P.graph)))
    (H : C(I × couponPage (P.graph.size c), couponPage (P.graph.size c)))
    (hK : ∀ b z (hz : z ∈ couponPage (P.graph.size c)),
      K' (1, ⟨rimPoint P.graph c b (H (1, ⟨z, hz⟩) : ℂ), rimPoint_mem_frontier P.graph c b
        (H (1, ⟨z, hz⟩)).2⟩) =
      ⟨rimPoint P.graph c b z, rimPoint_mem_frontier P.graph c b hz⟩)
    (hH : ∀ (j : Fin (P.graph.size c)) (m : Fin 4) (q : stdSimplex ℝ (Fin 3))
      (hq : s.gauge (s.coord ((turnedLayering Q.word).tri 0
        (number _ (s.index (Fin.cast hs j, sideCell m))) q)) ≤ 1),
      (H (1, stdFace (P.graph.size_pos c) (cellTriangle j m) q) : ℂ) =
        (s.movedPoint (⟨_, hq⟩, 1) : ℂ) - (s.first : ℂ))
    (h : D.cob.W ≃ₜ D.cob.W)
    (hh : ∀ p (hp : D.place p ∈ frontier (graphBody P.graph)),
      D.place (h p) = K' (1, ⟨D.place p, hp⟩))
    (e : Bool) (j : Fin (P.graph.size c)) (m : Fin 4) (q : stdSimplex ℝ (Fin 3))
    (hq : s.gauge (s.coord ((turnedLayering Q.word).tri 0
      (number _ (s.index (Fin.cast hs j, sideCell m))) q)) ≤ 1) :
    D.place (h (exteriorBook Q D (cutQuot Q.word Q.layout.rects
        (bif e then (s.movedPoint (⟨_, hq⟩, 1), 0)
          else ((pageMonodromyHomeo Q.word).symm (s.movedPoint (⟨_, hq⟩, 1)), 1))))) =
      rimSheet P.graph c (!e) (stdFace (P.graph.size_pos c) (cellTriangle j m) q) := by
  set z := stdFace (P.graph.size_pos c) (cellTriangle j m) q with hz
  have hp := place_exteriorBook_outer Q D s hf e (⟨_, hq⟩, 1) (H (1, z)).2
    (by rw [hH j m q hq, add_sub_cancel])
  have hm : D.place (exteriorBook Q D (cutQuot Q.word Q.layout.rects
      (bif e then (s.movedPoint (⟨_, hq⟩, 1), 0)
        else ((pageMonodromyHomeo Q.word).symm (s.movedPoint (⟨_, hq⟩, 1)), 1)))) ∈
      frontier (graphBody P.graph) :=
    hp.symm ▸ rimPoint_mem_frontier P.graph c (!e) (H (1, z)).2
  rw [hh _ hm]
  refine (congrArg (fun y => (K' (1, y) : P.bare.W)) (a₂ := ⟨_, rimPoint_mem_frontier P.graph c
    (!e) (H (1, z)).2⟩) (Subtype.ext hp)).trans ?_
  exact congrArg Subtype.val (hK (!e) z z.2)

end FieldTheoryResults.CutExterior

end
