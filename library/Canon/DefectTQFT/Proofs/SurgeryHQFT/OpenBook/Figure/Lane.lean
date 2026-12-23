/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Fibres
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face

/-!
# The strand of a triangle in straight coordinates

Coordinates about the strand of a triangle are the weights from those of the barycentre and the
time; in them the strand is the last axis, framed by the first.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.laneMap`: the coordinates.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.axisFigure`: a stretch of the last axis.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.lane_eq_map`: the strand in these coordinates.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.spider_inward`: a spider next to a face.
-/

open Set Filter CategoryTheory RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ}

/-- **The coordinates about the strand** of the triangle with the corners `t` while the centres
move by the path `c`. -/
def laneMap (c : ℝ → Fin n → ℂ) (t : Fin 3 → Vertex n) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toSpace (∑ m, TetraSystem.faceWeights p.1 p.2.1 m • position (c p.2.2) (t m)) p.2.2

variable {C : Type u} [Category.{v} C]

/-- The stretch over `I` of the last axis, directed by `σ` and framed by the first axis. -/
def axisFigure (I : Set ℝ) (σ : ℝ) (X : C) : Figure C :=
  curveFigureOn I (fun s => (0, 0, s)) (fun _ => (1, 0, 0)) σ X

/-- The corners of a face of the tetrahedron of a flip, increasing. -/
def faceCorners (f : Flip (Vertex n) N) (j : Fin 4) : Fin 3 → Vertex n :=
  f.vertex ∘ j.succAbove

/-- The sense in time of the inward direction at a face: forwards at the lower ones. -/
def sense (f : Flip (Vertex n) N) (j : Fin 4) : ℝ :=
  outward (!DualModel.isUpper (f.order.symm j))

theorem contDiff_position {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ ∞ c) (v : Vertex n) :
    ContDiff ℝ ∞ fun s => position (c s) v := by
  have h := fun k => (contDiff_pi.1 hc k)
  cases v <;> simp only [position] <;> fun_prop

theorem contDiff_laneMap {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ ∞ c) (t : Fin 3 → Vertex n) :
    ContDiff ℝ ∞ (laneMap c t) := by
  have hw : ∀ m, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => TetraSystem.faceWeights p.1 p.2.1 m := fun m => by
    fin_cases m <;> simp [TetraSystem.faceWeights] <;> fun_prop
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      ∑ m, TetraSystem.faceWeights p.1 p.2.1 m • position (c p.2.2) (t m) :=
    ContDiff.sum fun m _ => (hw m).smul ((contDiff_position hc (t m)).comp (by fun_prop))
  exact (Complex.reCLM.contDiff.comp hz).prodMk
    ((Complex.imCLM.contDiff.comp hz).prodMk (by fun_prop))

theorem laneMap_axis (c : ℝ → Fin n → ℂ) (t : Ordered (Vertex n)) (s : ℝ) :
    laneMap c t.1 (0, 0, s) = toSpace (centroid (c s) t) s := by
  simp [laneMap, centroid, TetraSystem.faceWeights, Fin.sum_univ_three]

/-- The derivative of the coordinates along the first axis is the framing of the strand. -/
theorem fderiv_laneMap_fst {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ ∞ c) (t : Ordered (Vertex n))
    (s : ℝ) :
    fderiv ℝ (laneMap c t.1) (0, 0, s) (1, 0, 0) = toSpace (laneFraming (c s) t) 0 := by
  have hF := ((contDiff_laneMap hc t.1).differentiable (by simp) (0, 0, s)).hasFDerivAt
  refine (hF.comp_hasDerivAt_of_eq (f := fun x : ℝ => (x, (0 : ℝ), s)) 0
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)) rfl).unique ?_
  have h : HasDerivAt (fun x : ℝ => centroid (c s) t + x • laneFraming (c s) t)
      (laneFraming (c s) t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (laneFraming (c s) t)).const_add
      (centroid (c s) t)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall fun x => ?_)
    (f := fun x => toSpace (centroid (c s) t + x • laneFraming (c s) t) s)
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h).prodMk
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h).prodMk (hasDerivAt_const 0 s))
  · show laneMap c t.1 (x, 0, s) = toSpace _ s
    unfold laneMap
    congr 1
    simp [centroid, laneFraming, TetraSystem.faceWeights, Fin.sum_univ_three, Complex.real_smul]
    ring

/-- **The strand of a triangle** is the last axis of its coordinates. -/
theorem lane_eq_map {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ ∞ c) (t : Ordered (Vertex n))
    (I : Set ℝ) (X : C) :
    lane c t I X = Figure.map (laneMap c t.1) (axisFigure I (outward t.2) X) := by
  have hd : ∀ s, HasDerivAt (fun s => toSpace (centroid (c s) t) s)
      (fderiv ℝ (laneMap c t.1) (0, 0, s) (0, 0, 1)) s := fun s => by
    have hF := ((contDiff_laneMap hc t.1).differentiable (by simp) (0, 0, s)).hasFDerivAt
    have h := hF.comp_hasDerivAt_of_eq (f := fun x : ℝ => ((0 : ℝ), (0 : ℝ), x)) s
      ((hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)))
      rfl
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (laneMap_axis c t x).symm)
  have he : deriv (fun x : ℝ => ((0 : ℝ), (0 : ℝ), x)) = fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    funext fun x => ((hasDerivAt_const x (0 : ℝ)).prodMk
      ((hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id x))).deriv
  refine Prod.ext (Set.ext fun z => ?_) (by simp [lane, axisFigure, Figure.map, curveFigureOn])
  simp only [lane, axisFigure, Figure.map, curveFigureOn, he, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    refine ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, ?_⟩
    rw [(hd s).deriv]
    simp only [map_smul, map_add, laneMap_axis, fderiv_laneMap_fst hc]
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
    rw [(hd s).deriv]
    simp only [map_smul, map_add, laneMap_axis, fderiv_laneMap_fst hc]

/-- **Next to a face a spider** is in the coordinates about the strand of the face, at the time
of its window. -/
theorem spider_inward {c : Fin n → ℂ} {f : Flip (Vertex n) N} {r : Ratios}
    (hr : IsCut r (flipCorner c f)) {δ : ℝ} {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hS : IsStraightening (slope r) δ S) (F k : ℕ) (j : Fin 4) {u v s : ℝ}
    (huv : |u| + |v| ≤ δ) (hs : s ∈ Icc 0 δ) :
    spider c f S F k (TetraSystem.inward j u v s) = laneMap (fun _ => c) (faceCorners f j)
      (u, v, windowTime F k (S (slot f.order (TetraSystem.inward j u v s)))) := by
  obtain ⟨u', v', hu, hv, he⟩ := exists_slot_inward f.order j u v
  have hplace : place (flipCorner c f) (S (slot f.order (TetraSystem.inward j u v s))) =
      ∑ m, TetraSystem.faceWeights u v m • position c (faceCorners f j m) := by
    rw [he, hS.ray _ u' v' s (hu.trans huv) (hv.trans huv) hs.1 hs.2, place_add_smul_slope hr,
      ← he 0]
    simp only [place, bary_slot, flipCorner]
    rw [Equiv.sum_comp f.order fun b => DualModel.bary (TetraSystem.inward j u v 0) b •
      position c (f.vertex b), TetraSystem.bary_inward_face, Fin.sum_univ_succAbove _ j,
      Fin.insertNth_apply_same, zero_smul, zero_add]
    simp [faceCorners]
  show toSpace _ _ = toSpace _ _
  rw [hplace]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
