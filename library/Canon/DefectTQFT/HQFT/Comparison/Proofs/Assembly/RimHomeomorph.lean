/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.FrontierIsotopy
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.ShapeIsotopy
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.RimPlace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.SheetIsotopy

/-!
# The exterior moved so that the collars end on the rim

On the rectangle of each coupon the standard triangles are carried to the moved ones of its segment
by an isotopy.  The copies of these give an isotopy of the frontier of the thickened graph; run
backwards from its end and extended, it moves the exterior by a homeomorphism that is homotopic to
the identity and takes the outer ends of the collars to the triangles of the rim.  The homotopy
fixes the ends of the slits and moves the outer ends of the poles along the long sides.

## Main results

* `FieldTheoryResults.CutExterior.exists_couponIsotopy`: the isotopy on the rectangle of a coupon.
* `FieldTheoryResults.CutExterior.exists_rimHomeomorph`: the homeomorphism of the exterior.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT.OpenBook (cutQuot page pageMonodromyHomeo endOffset norm_endOffset)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.PinchCollar (Segment)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The triangles of a slot of the standard segment are the cells of a segment. -/
theorem localIndex_cellIndex {n : ℕ} (s : Segment n) (j : Fin s.size) (m : Fin 4) :
    s.localIndex (cellIndex j m) = s.index (j, sideCell m) := by
  fin_cases m <;>
    simp [cellIndex, sideCell, Segment.localIndex, Segment.index, Segment.gapOf, Segment.slot,
      Nat.add_assoc]

/-- The edge of the rectangle is where the size of the segment is one. -/
theorem rect_eq_one_iff {n : ℕ} (s : Segment n) {z : ℂ} (hz : z ∈ couponPage s.size) :
    s.rect (z - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid s.size) = 1 ↔
      z.re = -3 / 8 ∨ z.re = s.size - 5 / 8 ∨ |z.im| = 1 / 8 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := hz
  have hs : (1 : ℝ) ≤ s.size := Nat.one_le_cast.2 s.size_pos
  have hw : (0 : ℝ) < s.size / 2 - 1 / 8 := by linarith
  have him : (z - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid s.size).im = z.im := by simp
  have hre : (z - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid s.size).re =
      z.re - ((s.size : ℝ) - 1) / 2 := by simp [DefectTQFT.SurgeryHQFT.OpenBook.Model.mid]
  rw [Segment.rect, hre, him]
  have ha : |z.re - ((s.size : ℝ) - 1) / 2| / ((s.size : ℝ) / 2 - 1 / 8) ≤ 1 :=
    (div_le_one hw).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have hb : |z.im| / (1 / 8) ≤ 1 := (div_le_one (by norm_num)).2 h₃
  rw [← or_assoc]
  constructor
  · intro h
    rcases max_choice (|z.re - ((s.size : ℝ) - 1) / 2| / ((s.size : ℝ) / 2 - 1 / 8))
      (|z.im| / (1 / 8)) with e | e <;> rw [e, div_eq_one_iff_eq (by positivity)] at h
    · refine Or.inl ?_
      rcases (abs_eq hw.le).1 h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exact Or.inr h
  · rintro (h | h)
    · refine le_antisymm (max_le ha hb) (le_max_of_le_left ?_)
      rw [one_le_div hw]
      rcases h with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    · exact le_antisymm (max_le ha hb) (le_max_of_le_right (by rw [h]; norm_num))

/-- **The standard triangles of a coupon go to those of its segment by an isotopy** of the
rectangle less the holes that fixes the circles and keeps the edge. -/
theorem exists_couponIsotopy {n : ℕ} (s : Segment n) (w : List (Fin (n - 1) × Bool)) {r : ℕ}
    (hr : 0 < r) (hs : r = s.size) :
    ∃ H : C(I × couponPage r, couponPage r),
      (∀ l, Bijective fun z => H (l, z)) ∧ (∀ z, H (0, z) = z) ∧
      (∀ l (z : couponPage r) (j : Fin r), ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 → H (l, z) = z) ∧
      (∀ l (z : couponPage r),
        ((z : ℂ).re = -3 / 8 ∨ (z : ℂ).re = r - 5 / 8 ∨ |(z : ℂ).im| = 1 / 8) ↔
          ((H (l, z) : ℂ).re = -3 / 8 ∨ (H (l, z) : ℂ).re = r - 5 / 8 ∨
            |(H (l, z) : ℂ).im| = 1 / 8)) ∧
      (∀ l (z : couponPage r), (z : ℂ).re = ((r : ℝ) - 1) / 2 → |(z : ℂ).im| = 1 / 8 →
        |(H (l, z) : ℂ).re - ((r : ℝ) - 1) / 2| ≤ 1 / 8 ∧ (H (l, z) : ℂ).im = (z : ℂ).im) ∧
      ∀ (j : Fin r) (m : Fin 4) (q : stdSimplex ℝ (Fin 3))
        (hq : s.gauge (s.coord ((turnedLayering w).tri 0
          (number n (s.index (Fin.cast hs j, sideCell m))) q)) ≤ 1),
        (H (1, stdFace hr (cellTriangle j m) q) : ℂ) =
          (s.movedPoint (⟨_, hq⟩, 1) : ℂ) - (s.first : ℂ) := by
  subst hs
  obtain ⟨H, hb, h₀, hc, he, hp, h₁⟩ := s.exists_shapeIsotopy w
  refine ⟨H, hb, h₀, hc, fun l z => ?_, hp, fun j m q hq => h₁ (cellTriangle j m) q ⟨_, hq⟩ ?_⟩
  · rw [← rect_eq_one_iff s z.2, ← rect_eq_one_iff s (H (l, z)).2]
    exact (he l z).symm
  · simp only [cellTriangle, Equiv.symm_apply_apply, localIndex_cellIndex, Fin.cast_refl, id_eq]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (D : ExteriorData P)

/-- **The exterior moved so that the collars end on the rim**, by a homotopy that fixes the ends of
the slits and moves what ends at a pole along a line of a face of the box of the coupon. -/
theorem exists_rimHomeomorph :
    ∃ (h : D.cob.W ≃ₜ D.cob.W)
      (_ : h '' (𝓡∂ (2 + 1)).boundary D.cob.W = (𝓡∂ (2 + 1)).boundary D.cob.W)
      (F : ContinuousMap.Homotopy (ContinuousMap.id D.cob.W) (h : C(D.cob.W, D.cob.W))),
      (∀ t, ∀ p ∈ (𝓡∂ (2 + 1)).boundary D.cob.W, F (t, p) ∈ (𝓡∂ (2 + 1)).boundary D.cob.W) ∧
      (∀ t (a : P.graph.Arc) (b : Bool) p, D.place p = rimVertex P.graph (.inr (a, b)) →
        F (t, p) = p) ∧
      (∀ (c : Fin P.graph.coupons) (d : Bool) p,
        D.place (h p) = rimVertex P.graph (.inl (c, d)) →
          ∀ t, ∃ u ∈ Ioo (0 : ℝ) 1,
            D.place (F (t, p)) = P.graph.coupon c (u, (poleBox d).2)) ∧
      ∀ (c : Fin P.graph.coupons) (s : Segment Q.slots) (_ : s.first = P.firstSlot Q.segments c)
        (hs : P.graph.size c = s.size) (e : Bool) (j : Fin (P.graph.size c)) (m : Fin 4)
        (q : stdSimplex ℝ (Fin 3)) (hq : s.gauge (s.coord ((turnedLayering Q.word).tri 0
          (number _ (s.index (Fin.cast hs j, sideCell m))) q)) ≤ 1),
        D.place (h (exteriorBook Q D (cutQuot Q.word Q.layout.rects
            (bif e then (s.movedPoint (⟨_, hq⟩, 1), 0)
              else ((pageMonodromyHomeo Q.word).symm (s.movedPoint (⟨_, hq⟩, 1)), 1))))) =
          rimSheet P.graph c (!e) (stdFace (P.graph.size_pos c) (cellTriangle j m) q) := by
  have hH : ∀ c, ∃ H : C(I × couponPage (P.graph.size c), couponPage (P.graph.size c)),
      (∀ l, Bijective fun z => H (l, z)) ∧ (∀ z, H (0, z) = z) ∧
      (∀ l (z : couponPage (P.graph.size c)) (j : Fin (P.graph.size c)),
        ‖(z : ℂ) - (j : ℕ)‖ = 1 / 20 → H (l, z) = z) ∧
      (∀ l (z : couponPage (P.graph.size c)),
        ((z : ℂ).re = -3 / 8 ∨ (z : ℂ).re = P.graph.size c - 5 / 8 ∨ |(z : ℂ).im| = 1 / 8) ↔
          ((H (l, z) : ℂ).re = -3 / 8 ∨ (H (l, z) : ℂ).re = P.graph.size c - 5 / 8 ∨
            |(H (l, z) : ℂ).im| = 1 / 8)) ∧
      (∀ l (z : couponPage (P.graph.size c)),
        (z : ℂ).re = ((P.graph.size c : ℝ) - 1) / 2 → |(z : ℂ).im| = 1 / 8 →
          |(H (l, z) : ℂ).re - ((P.graph.size c : ℝ) - 1) / 2| ≤ 1 / 8 ∧
            (H (l, z) : ℂ).im = (z : ℂ).im) ∧
      ∀ (s : Segment Q.slots) (_ : s.first = P.firstSlot Q.segments c)
        (hs : P.graph.size c = s.size) (j : Fin (P.graph.size c)) (m : Fin 4)
        (q : stdSimplex ℝ (Fin 3)) (hq : s.gauge (s.coord ((turnedLayering Q.word).tri 0
          (number _ (s.index (Fin.cast hs j, sideCell m))) q)) ≤ 1),
        (H (1, stdFace (P.graph.size_pos c) (cellTriangle j m) q) : ℂ) =
          (s.movedPoint (⟨_, hq⟩, 1) : ℂ) - (s.first : ℂ) := fun c => by
    by_cases hex : ∃ s : Segment Q.slots,
        s.first = P.firstSlot Q.segments c ∧ P.graph.size c = s.size
    · obtain ⟨s, hf, hs⟩ := hex
      obtain ⟨H, hb, h₀, hc, he, hp, h₁⟩ := exists_couponIsotopy s Q.word (P.graph.size_pos c) hs
      refine ⟨H, hb, h₀, hc, he, hp, fun s' hf' hs' => ?_⟩
      -- a segment is given by its first slot and its size
      obtain rfl : s' = s := by
        obtain ⟨a, b, _, _⟩ := s'
        obtain ⟨a', b', _, _⟩ := s
        obtain rfl : a = a' := hf'.trans hf.symm
        obtain rfl : b = b' := hs'.symm.trans hs
        rfl
      exact h₁
    · refine ⟨⟨Prod.snd, continuous_snd⟩, fun _ => bijective_id, fun _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ => Iff.rfl, fun _ z hre _ => ⟨?_, rfl⟩,
        fun s hf hs => absurd ⟨s, hf, hs⟩ hex⟩
      show |(z : ℂ).re - _| ≤ _
      rw [hre, sub_self, abs_zero]
      norm_num
  choose H hbij h₀ hcircle hedge hpole hend using hH
  obtain ⟨K, hKb, hK₀, hK⟩ := exists_sheetIsotopy P.graph H hbij h₀ hcircle hedge
  have : CompactSpace (frontier (graphBody P.graph)) :=
    isCompact_iff_compactSpace.1 isClosed_frontier.isCompact
  obtain ⟨K', hKb', hKinv, -⟩ := exists_inverse_isotopy K hKb
  -- backwards from the end
  let L : C(I × frontier (graphBody P.graph), frontier (graphBody P.graph)) :=
    ⟨fun y => K (unitInterval.symm y.1, K' (1, y.2)), K.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (K'.continuous.comp (continuous_const.prodMk continuous_snd)))⟩
  have hL : ∀ l c b (z : couponPage (P.graph.size c)),
      (L (l, ⟨rimSheet P.graph c b (H c (1, z)),
        rimPoint_mem_frontier P.graph c b (H c (1, z)).2⟩) : P.bare.W) =
        rimSheet P.graph c b (H c (unitInterval.symm l, z)) := fun l c b z => by
    have e := hKinv 1 ⟨_, rimPoint_mem_frontier P.graph c b z.2⟩
    rw [show K (1, ⟨_, rimPoint_mem_frontier P.graph c b z.2⟩) = ⟨rimSheet P.graph c b (H c (1, z)),
      rimPoint_mem_frontier P.graph c b (H c (1, z)).2⟩ from Subtype.ext (hK 1 c b z _)] at e
    show (K (_, K' (1, _)) : P.bare.W) = _
    rw [e]
    exact hK _ c b z _
  have hL₁ : ∀ y, L (1, y) = K' (1, y) := fun y => by
    show K (unitInterval.symm 1, _) = _
    rw [unitInterval.symm_one, hK₀]
  have hL₀ : ∀ y, L (0, y) = y := fun y => by
    show K (unitInterval.symm 0, _) = _
    rw [unitInterval.symm_zero]
    obtain ⟨y, rfl⟩ := (hKb 1).2 y
    exact congrArg (fun v => K (1, v)) (hKinv 1 y)
  obtain ⟨h, hh, F, hF, -, hF'⟩ :=
    D.exists_isotopy_extension L (fun l => (hKb (unitInterval.symm l)).comp (hKb' 1)) hL₀
  have hh₁ : ∀ p (hp : D.place p ∈ frontier (graphBody P.graph)),
      D.place (h p) = K' (1, ⟨D.place p, hp⟩) := fun p hp => by
    rw [← hL₁, ← hF 1 p hp, F.apply_one]
    rfl
  -- the track of a point of a sheet
  have htrack : ∀ c b (z : couponPage (P.graph.size c)) p,
      D.place p = rimSheet P.graph c b (H c (1, z)) →
        ∀ t, D.place (F (t, p)) = rimSheet P.graph c b (H c (unitInterval.symm t, z)) := by
    intro c b z p hp t
    rw [hF t p (hp ▸ rimPoint_mem_frontier P.graph c b (H c (1, z)).2), ← hL t c b z]
    exact congrArg (fun y => (L (t, y) : P.bare.W)) (Subtype.ext hp)
  refine ⟨h, hh, F, hF', fun t a b p hp => ?_, fun c d p hp t => ?_, fun c s hf hs e j m q hq =>
    place_eq_rimPoint_stdFace Q D s hf hs K' (H c) (fun b z hz => ?_) (hend c s hf hs) h
      hh₁ e j m q hq⟩
  · -- the end of a slit is on a circle
    obtain ⟨c, k⟩ := a
    obtain ⟨m, l, hv, hz⟩ : ∃ m l, cellVertex P.graph c false k m l = .inr (⟨c, k⟩, b) ∧
        cornerPlace (P.graph.size c) k (cellCorner m l) = (k : ℕ) + endOffset b := by
      cases b
      · exact ⟨0, 1, rfl, rfl⟩
      · exact ⟨3, 1, rfl, rfl⟩
    set z := stdFace (P.graph.size_pos c) (cellTriangle k m) (stdSimplex.vertex l) with hzdef
    rw [← hv, ← rimSheet_stdFace_vertex, ← hzdef] at hp
    have hfix : ∀ l', H c (l', z) = z := fun l' => hcircle c l' z k (by
      rw [hzdef, coe_stdFace_vertex, hz, add_sub_cancel_left, norm_endOffset])
    refine D.isClosedEmbedding.injective ((htrack c false z p ?_ t).trans ?_)
    · rw [hfix, hp]
    · rw [hfix, hp]
  · -- the middle of a long side
    have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
    have k : Fin (P.graph.size c) := ⟨0, P.graph.size_pos c⟩
    obtain ⟨l, hv, hz⟩ : ∃ l, cellVertex P.graph c false k 0 l = .inl (c, d) ∧
        cornerPlace (P.graph.size c) k (cellCorner 0 l) =
          ⟨((P.graph.size c : ℝ) - 1) / 2, cond d (1 / 8) (-(1 / 8))⟩ := by
      cases d
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨2, rfl, rfl⟩
    set z := stdFace (P.graph.size_pos c) (cellTriangle k 0) (stdSimplex.vertex l) with hzdef
    have hzc : (z : ℂ) = ⟨((P.graph.size c : ℝ) - 1) / 2, cond d (1 / 8) (-(1 / 8))⟩ := by
      rw [hzdef, coe_stdFace_vertex, hz]
    rw [← hv, ← rimSheet_stdFace_vertex, ← hzdef] at hp
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ : rimSheet P.graph c false (H c (1, z)) ∈
        D.place '' range D.cob.incl₀ :=
      D.image_incl₀.symm ▸ rimPoint_mem_frontier P.graph c false (H c (1, z)).2
    obtain rfl : D.cob.incl₀ m = p := by
      refine h.injective (D.isClosedEmbedding.injective ?_)
      have e := htrack c false z _ hm 1
      rw [F.apply_one, unitInterval.symm_one, h₀] at e
      exact e.trans hp.symm
    obtain ⟨hu, hv⟩ := hpole c (unitInterval.symm t) z (by rw [hzc])
      (by rw [hzc]; cases d <;> norm_num)
    obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
    refine ⟨((H c (unitInterval.symm t, z) : ℂ).re + 3 / 8) / ((P.graph.size c : ℝ) - 1 / 4),
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [htrack c false z _ hm t]
    show rimPoint P.graph c false (H c (unitInterval.symm t, z) : ℂ) = _
    conv_lhs => rw [← Complex.eta (H c (unitInterval.symm t, z) : ℂ)]
    rw [rimPoint_edge _ _ _ (by linarith) (by linarith) (by rw [hv, hzc]; cases d <;> norm_num),
      hv, hzc]
    cases d <;> norm_num [poleBox]
  · refine (congrArg (fun y => K' (1, y)) (Subtype.ext ?_)).trans
      (hKinv 1 ⟨_, rimPoint_mem_frontier P.graph c b hz⟩)
    exact (hK 1 c b ⟨z, hz⟩ (rimPoint_mem_frontier P.graph c b hz)).symm

end FieldTheoryResults.CutExterior

end
