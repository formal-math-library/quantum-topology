import Canon.Bridge.Proofs.CGP.SlicedDraws
import Canon.Lemmas.RibbonGraph.StrandIsotopy
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.BalancePaths
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The maps that undo the kink of a cup

The cup of an upward colour followed by a crossing and a full twist is a plain arc with a curl.
This file gives the maps of space that carry the plain arc to that curl: a shear off the plane of
the arc that turns the framing about the arc, and a rotation of the square that depends on the
height and is cut off near the boundary.  It also bends the crossing of two single ribbons into
two half circles.

## Main definitions and results

* `RibbonGraphB.Kink.turnMap`, `RibbonGraphB.Kink.rollMap`, `RibbonGraphB.Kink.kinkMap`: the maps.
* `RibbonGraphB.Kink.isPlane_map`: a plane curve keeps independent tangent and framing vectors.
* `RibbonGraphB.Kink.exists_roundCrossing`: the crossing along half circles.
-/

universe v u

open CategoryTheory Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- Framing vectors changed by positive multiples and multiples of the velocity give the same
figure of a curve. -/
theorem curveFigureOn_reframe [Category.{v} C] (I : Set ℝ) (γ : ℝ → ℝ × ℝ × ℝ)
    {ν ν' : ℝ → ℝ × ℝ × ℝ} (σ : ℝ) (X : C)
    (h : ∀ s ∈ I, ∃ b > (0 : ℝ), ∃ e : ℝ, ν' s = b • ν s + e • deriv γ s) :
    curveFigureOn I γ ν σ X = curveFigureOn I γ ν' σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    obtain ⟨b, hb, e, he⟩ := h s hs
    refine ⟨s, hs, x, hx, y / b, div_pos hy hb, w - y / b * e, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show y • ν s + w • deriv γ s = (y / b) • ν' s + (w - y / b * e) • deriv γ s
    rw [he, smul_add, smul_smul, smul_smul, div_mul_cancel₀ y hb.ne']
    module
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    obtain ⟨b, hb, e, he⟩ := h s hs
    refine ⟨s, hs, x, hx, y * b, mul_pos hy hb, y * e + w, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show y • ν' s + w • deriv γ s = (y * b) • ν s + (y * e + w) • deriv γ s
    rw [he]
    module

/-- Curves that agree on the unit interval, with framings that agree there up to positive
multiples and multiples of the velocity, have one figure. -/
theorem curveFigure_congr_frame [Category.{v} C] {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (hγ' : Differentiable ℝ γ') (h : EqOn γ γ' (Icc 0 1)) (σ : ℝ)
    (X : C) (hν : ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ e : ℝ, ν' s = b • ν s + e • deriv γ s) :
    curveFigure γ ν σ X = curveFigure γ' ν' σ X :=
  (curveFigureOn_reframe _ γ σ X hν).trans
    (curveFigureOn_congr zero_lt_one hγ hγ' h (fun _ _ => rfl) σ X)

/-- The derivative of a map in a direction, from the derivative along the line. -/
theorem fderiv_eq_of_line {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p v w : ℝ × ℝ × ℝ}
    (hH : DifferentiableAt ℝ H p) (h : HasDerivAt (fun t : ℝ => H (p + t • v)) w 0) :
    fderiv ℝ H p v = w :=
  (hH.hasFDerivAt.hasLineDerivAt v).unique h

namespace Kink

open Real

/-- A cut-off that is `1` from the height `1 / 8` on and `0` up to `1 / 16`. -/
def bandCut (z : ℝ) : ℝ := smoothStep (1 / 16) (1 / 8) z

/-- The progress of the crossing, in the heights from `1 / 2` to `3 / 4`. -/
def crossTime (z : ℝ) : ℝ := smoothStep (4 / 9) (5 / 9) (4 * z - 2)

/-- The progress of the twist, in the heights from `3 / 4` to `1`. -/
def twistTime (z : ℝ) : ℝ := smoothStep (4 / 9) (5 / 9) (4 * z - 3)

/-- The angle of the rotation of the square at a height. -/
def rollAngle (z : ℝ) : ℝ := bandCut z * (π * (crossTime z - 1))

/-- The angle by which the framing turns about the arc at a point of its plane. -/
def tiltAngle (y z : ℝ) : ℝ :=
  bandCut z * (π * (crossTime z - 1) +
    smoothStep (2 / 5) (3 / 5) y * (2 * π * (twistTime z - 1) - 2 * π * (crossTime z - 1)))

/-- A cut-off that is `1` on the middle of the unit interval and `0` outside it. -/
def plateau (t : ℝ) : ℝ := smoothStep (1 / 16) (1 / 8) t * (1 - smoothStep (7 / 8) (15 / 16) t)

/-- A cut-off that is `1` near the centre of the square and `0` near its boundary. -/
def discCut (x y : ℝ) : ℝ :=
  1 - smoothStep (1 / 9) (1 / 5) ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2)

/-- The shift per unit of distance from the plane of the arc. -/
def tiltShift (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (plateau q.1 * plateau q.2.1) •
    (cos (u * tiltAngle q.2.1 q.2.2) - 1, sin (u * tiltAngle q.2.1 q.2.2) * (2 * q.2.1 - 1),
      -sin (u * tiltAngle q.2.1 q.2.2))

/-- The shear that turns the framing of the arc. -/
def turnMap (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := q + (q.1 - 1 / 2) • tiltShift u q

/-- The rotation of the square about its centre by an angle that depends on the height. -/
def rollMap (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ((q.1 - 1 / 2) * cos (u * rollAngle q.2.2 * discCut q.1 q.2.1) -
      (q.2.1 - 1 / 2) * sin (u * rollAngle q.2.2 * discCut q.1 q.2.1)),
    1 / 2 + ((q.1 - 1 / 2) * sin (u * rollAngle q.2.2 * discCut q.1 q.2.1) +
      (q.2.1 - 1 / 2) * cos (u * rollAngle q.2.2 * discCut q.1 q.2.1)), q.2.2)

/-- The shear followed by the rotation. -/
def kinkMap (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := rollMap u (turnMap u q)

theorem contDiff_rollAngle : ContDiff ℝ ∞ rollAngle :=
  (contDiff_smoothStep _ _).mul (contDiff_const.mul
    (((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
      contDiff_const))

theorem contDiff_tiltAngle : ContDiff ℝ ∞ fun p : ℝ × ℝ => tiltAngle p.1 p.2 := by
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandCut p.2 :=
    (contDiff_smoothStep _ _).comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => crossTime p.2 :=
    (contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => twistTime p.2 :=
    (contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  exact hb.mul ((contDiff_const.mul (hc.sub contDiff_const)).add
    (((contDiff_smoothStep _ _).comp contDiff_fst).mul
      ((contDiff_const.mul (ht.sub contDiff_const)).sub
        (contDiff_const.mul (hc.sub contDiff_const)))))

theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

theorem contDiff_tiltShift : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => tiltShift z.1 z.2 := by
  have hangle : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.1 * tiltAngle z.2.2.1 z.2.2.2 :=
    contDiff_fst.mul (contDiff_tiltAngle.comp
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  exact ((contDiff_plateau.comp (contDiff_fst.comp contDiff_snd)).mul
      (contDiff_plateau.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).smul
    ((hangle.cos.sub contDiff_const).prodMk ((hangle.sin.mul
      ((contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).sub
        contDiff_const)).prodMk hangle.sin.neg))

theorem contDiff_turnMap : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => turnMap z.1 z.2 :=
  contDiff_snd.add ((((contDiff_fst.comp contDiff_snd)).sub contDiff_const).smul
    contDiff_tiltShift)

theorem contDiff_rollMap : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => rollMap z.1 z.2 := by
  have hx : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.1 - 1 / 2 :=
    (contDiff_fst.comp contDiff_snd).sub contDiff_const
  have hy : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1 - 1 / 2 :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub contDiff_const
  have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have ha : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
      z.1 * rollAngle z.2.2.2 * discCut z.2.1 z.2.2.1 :=
    (contDiff_fst.mul (contDiff_rollAngle.comp hz)).mul
      (contDiff_const.sub ((contDiff_smoothStep _ _).comp ((hx.pow 2).add (hy.pow 2))))
  exact (contDiff_const.add ((hx.mul ha.cos).sub (hy.mul ha.sin))).prodMk
    ((contDiff_const.add ((hx.mul ha.sin).add (hy.mul ha.cos))).prodMk hz)

theorem contDiff_kinkMap : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => kinkMap z.1 z.2 :=
  contDiff_rollMap.comp (contDiff_fst.prodMk contDiff_turnMap)

theorem differentiable_turnMap (u : ℝ) : Differentiable ℝ (turnMap u) :=
  (contDiff_turnMap.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem differentiable_rollMap (u : ℝ) : Differentiable ℝ (rollMap u) :=
  (contDiff_rollMap.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem differentiable_kinkMap (u : ℝ) : Differentiable ℝ (kinkMap u) :=
  (differentiable_rollMap u).comp (differentiable_turnMap u)

theorem bandCut_of_le {z : ℝ} (h : z ≤ 1 / 16) : bandCut z = 0 :=
  smoothStep_of_le (by norm_num) h

theorem bandCut_of_ge {z : ℝ} (h : 1 / 8 ≤ z) : bandCut z = 1 :=
  smoothStep_of_ge (by norm_num) h

theorem crossTime_of_le {z : ℝ} (h : z ≤ 1 / 2) : crossTime z = 0 :=
  smoothStep_of_le (by norm_num) (by linarith)

theorem crossTime_of_ge {z : ℝ} (h : 3 / 4 ≤ z) : crossTime z = 1 :=
  smoothStep_of_ge (by norm_num) (by linarith)

theorem twistTime_of_le {z : ℝ} (h : z ≤ 3 / 4) : twistTime z = 0 :=
  smoothStep_of_le (by norm_num) (by linarith)

theorem twistTime_of_ge {z : ℝ} (h : 15 / 16 ≤ z) : twistTime z = 1 :=
  smoothStep_of_ge (by norm_num) (by linarith)

/-- Near the faces and beyond them both angles vanish. -/
theorem angles_eq_zero {z : ℝ} (h : z ≤ 1 / 16 ∨ 15 / 16 ≤ z) (y : ℝ) :
    rollAngle z = 0 ∧ tiltAngle y z = 0 := by
  rcases h with h | h
  · simp [rollAngle, tiltAngle, bandCut_of_le h]
  · simp [rollAngle, tiltAngle, crossTime_of_ge (by linarith : 3 / 4 ≤ z), twistTime_of_ge h]

theorem rollMap_eq_self {u : ℝ} {q : ℝ × ℝ × ℝ}
    (h : u * rollAngle q.2.2 * discCut q.1 q.2.1 = 0) : rollMap u q = q := by
  obtain ⟨x, y, z⟩ := q
  simp only [rollMap] at h ⊢
  rw [h]
  simp

theorem turnMap_of_plane (u : ℝ) {q : ℝ × ℝ × ℝ} (h : q.1 = 1 / 2) : turnMap u q = q := by
  simp [turnMap, h]

theorem kinkMap_of_plane (u : ℝ) {q : ℝ × ℝ × ℝ} (h : q.1 = 1 / 2) :
    kinkMap u q = rollMap u q := by
  rw [kinkMap, turnMap_of_plane u h]

theorem kinkMap_zero (q : ℝ × ℝ × ℝ) : kinkMap 0 q = q := by
  have h : turnMap 0 q = q := by simp [turnMap, tiltShift]
  rw [kinkMap, h, rollMap_eq_self (by simp)]

theorem kinkMap_of_height (u : ℝ) {q : ℝ × ℝ × ℝ} (h : q.2.2 ≤ 1 / 16 ∨ 15 / 16 ≤ q.2.2) :
    kinkMap u q = q := by
  have h1 : turnMap u q = q := by simp [turnMap, tiltShift, (angles_eq_zero h q.2.1).2]
  rw [kinkMap, h1, rollMap_eq_self (by simp [(angles_eq_zero h q.2.1).1])]

theorem kinkMap_of_notMem (u : ℝ) {q : ℝ × ℝ × ℝ} (h : q ∉ openCube) : kinkMap u q = q := by
  obtain ⟨x, y, z⟩ := q
  simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, not_and_or, not_lt] at h
  by_cases hz : z ≤ 1 / 16 ∨ 15 / 16 ≤ z
  · exact kinkMap_of_height u hz
  · rw [not_or, not_le, not_le] at hz
    have hxy : (x ≤ 0 ∨ 1 ≤ x) ∨ (y ≤ 0 ∨ 1 ≤ y) := by
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · rcases h with h | h <;> linarith
    have hp : plateau x * plateau y = 0 := by
      have key : ∀ t : ℝ, t ≤ 0 ∨ 1 ≤ t → plateau t = 0 := by
        rintro t (ht | ht)
        · rw [plateau, smoothStep_of_le (by norm_num : (1 / 16 : ℝ) < 1 / 8) (by linarith), zero_mul]
        · rw [plateau, smoothStep_of_ge (by norm_num : (7 / 8 : ℝ) < 15 / 16) (by linarith),
            sub_self, mul_zero]
      rcases hxy with h | h <;> simp [key _ h]
    have hd : discCut x y = 0 := by
      have : 1 / 5 ≤ (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 := by
        rcases hxy with (h | h) | (h | h) <;>
          nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
      rw [discCut, smoothStep_of_ge (by norm_num : (1 / 9 : ℝ) < 1 / 5) this, sub_self]
    have h1 : turnMap u (x, y, z) = (x, y, z) := by
      show (x, y, z) + (x - 1 / 2) • ((plateau x * plateau y) • _) = _
      simp [hp]
    rw [kinkMap, h1, rollMap_eq_self (by simp [hd])]

theorem rollMap_radius (u : ℝ) (q : ℝ × ℝ × ℝ) :
    ((rollMap u q).1 - 1 / 2) ^ 2 + ((rollMap u q).2.1 - 1 / 2) ^ 2 =
      (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2 := by
  simp only [rollMap]
  linear_combination ((q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2) *
    sin_sq_add_cos_sq (u * rollAngle q.2.2 * discCut q.1 q.2.1)

theorem rollMap_neg_rollMap (u : ℝ) (q : ℝ × ℝ × ℝ) : rollMap (-u) (rollMap u q) = q := by
  have hd : discCut (rollMap u q).1 (rollMap u q).2.1 = discCut q.1 q.2.1 := by
    rw [discCut, discCut, rollMap_radius]
  set a := u * rollAngle q.2.2 * discCut q.1 q.2.1 with ha
  have e : -u * rollAngle (rollMap u q).2.2 *
      discCut (rollMap u q).1 (rollMap u q).2.1 = -a := by
    rw [hd, show (rollMap u q).2.2 = q.2.2 from rfl, ha]
    ring
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show 1 / 2 + (((rollMap u q).1 - 1 / 2) * cos (-u * rollAngle (rollMap u q).2.2 *
      discCut (rollMap u q).1 (rollMap u q).2.1) - ((rollMap u q).2.1 - 1 / 2) * sin (-u *
      rollAngle (rollMap u q).2.2 * discCut (rollMap u q).1 (rollMap u q).2.1)) = q.1
    rw [e, cos_neg, sin_neg]
    simp only [rollMap, ← ha]
    linear_combination (q.1 - 1 / 2) * sin_sq_add_cos_sq a
  · show 1 / 2 + (((rollMap u q).1 - 1 / 2) * sin (-u * rollAngle (rollMap u q).2.2 *
      discCut (rollMap u q).1 (rollMap u q).2.1) + ((rollMap u q).2.1 - 1 / 2) * cos (-u *
      rollAngle (rollMap u q).2.2 * discCut (rollMap u q).1 (rollMap u q).2.1)) = q.2.1
    rw [e, cos_neg, sin_neg]
    simp only [rollMap, ← ha]
    linear_combination (q.2.1 - 1 / 2) * sin_sq_add_cos_sq a

theorem injective_fderiv_rollMap (u : ℝ) (q : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (rollMap u) q) := by
  have e : rollMap (-u) ∘ rollMap u = id := funext (rollMap_neg_rollMap u)
  have h := fderiv_comp q (differentiable_rollMap (-u) _) (differentiable_rollMap u q)
  rw [e, fderiv_id] at h
  intro v w hvw
  have := congrArg (fderiv ℝ (rollMap (-u)) (rollMap u q)) hvw
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h] at this

theorem rollMap_mem_openCube (u : ℝ) {q : ℝ × ℝ × ℝ}
    (hr : (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2 < 1 / 4) (hz : q.2.2 ∈ Ioo (0 : ℝ) 1) :
    rollMap u q ∈ openCube := by
  have h := rollMap_radius u q
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hz⟩ <;>
    nlinarith [sq_nonneg ((rollMap u q).1 - 1 / 2), sq_nonneg ((rollMap u q).2.1 - 1 / 2)]

/-- The middle band of the plane of the arc. -/
def IsMiddle (q : ℝ × ℝ × ℝ) : Prop := q.1 = 1 / 2 ∧ q.2.1 ∈ Icc (1 / 4 : ℝ) (3 / 4)

theorem IsMiddle.radius {q : ℝ × ℝ × ℝ} (h : IsMiddle q) :
    (q.1 - 1 / 2) ^ 2 + (q.2.1 - 1 / 2) ^ 2 ≤ 1 / 16 := by
  rw [h.1]
  nlinarith [h.2.1, h.2.2]

theorem fderiv_turnMap {q : ℝ × ℝ × ℝ} (u : ℝ) (h : IsMiddle q) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (turnMap u) q v = v + v.1 •
      (cos (u * tiltAngle q.2.1 q.2.2) - 1, sin (u * tiltAngle q.2.1 q.2.2) * (2 * q.2.1 - 1),
        -sin (u * tiltAngle q.2.1 q.2.2)) := by
  refine fderiv_eq_of_line (differentiable_turnMap u q) ?_
  have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hc : HasDerivAt (fun t : ℝ => (q + t • v).1 - 1 / 2) v.1 0 := by
    simpa [h.1] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add (q.1 - 1 / 2)
  have hS : DifferentiableAt ℝ (fun t : ℝ => tiltShift u (q + t • v)) 0 :=
    ((contDiff_tiltShift.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      _).comp (0 : ℝ) hl.differentiableAt
  have hp : ∀ t : ℝ, t ∈ Icc (1 / 4 : ℝ) (3 / 4) → plateau t = 1 := by
    intro t ht
    rw [plateau, smoothStep_of_ge (by norm_num : (1 / 16 : ℝ) < 1 / 8) (by linarith [ht.1]),
      smoothStep_of_le (by norm_num : (7 / 8 : ℝ) < 15 / 16) (by linarith [ht.2]), sub_zero,
      one_mul]
  refine (hl.add (hc.smul hS.hasDerivAt)).congr_deriv ?_
  have e : tiltShift u q = (cos (u * tiltAngle q.2.1 q.2.2) - 1,
      sin (u * tiltAngle q.2.1 q.2.2) * (2 * q.2.1 - 1),
      -sin (u * tiltAngle q.2.1 q.2.2)) := by
    rw [tiltShift, hp _ h.2, h.1, hp _ ⟨by norm_num, by norm_num⟩, one_mul, one_smul]
  simp [h.1, e]

/-- The derivative of the rotation in horizontal directions. -/
theorem fderiv_rollMap_horizontal {q : ℝ × ℝ × ℝ} (u : ℝ) (h : IsMiddle q) (a b : ℝ) :
    fderiv ℝ (rollMap u) q (a, b, 0) =
      (a * cos (u * rollAngle q.2.2) - b * sin (u * rollAngle q.2.2),
        a * sin (u * rollAngle q.2.2) + b * cos (u * rollAngle q.2.2), 0) := by
  refine fderiv_eq_of_line (differentiable_rollMap u q) ?_
  have hcont : Continuous fun t : ℝ =>
      (q.1 + t * a - 1 / 2) ^ 2 + (q.2.1 + t * b - 1 / 2) ^ 2 := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (q.1 + t * a - 1 / 2) ^ 2 + (q.2.1 + t * b - 1 / 2) ^ 2 < 1 / 9 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa using h.radius.trans_lt (by norm_num)))
  set c := cos (u * rollAngle q.2.2)
  set s := sin (u * rollAngle q.2.2)
  have hlin : HasDerivAt (fun t : ℝ =>
      ((1 / 2 + ((q.1 + t * a - 1 / 2) * c - (q.2.1 + t * b - 1 / 2) * s),
        1 / 2 + ((q.1 + t * a - 1 / 2) * s + (q.2.1 + t * b - 1 / 2) * c), q.2.2) : ℝ × ℝ × ℝ))
      (a * c - b * s, a * s + b * c, 0) 0 := by
    have hx : HasDerivAt (fun t : ℝ => q.1 + t * a - 1 / 2) a 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add q.1).sub_const (1 / 2)
    have hy : HasDerivAt (fun t : ℝ => q.2.1 + t * b - 1 / 2) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add q.2.1).sub_const (1 / 2)
    exact (((hx.mul_const c).sub (hy.mul_const s)).const_add _).prodMk
      ((((hx.mul_const s).add (hy.mul_const c)).const_add _).prodMk (hasDerivAt_const _ _))
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  have hd : discCut (q.1 + t * a) (q.2.1 + t * b) = 1 := by
    rw [discCut, smoothStep_of_le (by norm_num) ht.le, sub_zero]
  simp [rollMap, hd, c, s]

/-- The image of the unit normal of the plane: a rotated horizontal vector and a multiple of the
image of the vertical. -/
theorem fderiv_kinkMap_normal {q : ℝ × ℝ × ℝ} (u : ℝ) (h : IsMiddle q) :
    fderiv ℝ (kinkMap u) q (1, 0, 0) =
      fderiv ℝ (rollMap u) q (cos (u * tiltAngle q.2.1 q.2.2),
        sin (u * tiltAngle q.2.1 q.2.2) * (2 * q.2.1 - 1), 0) +
      (-sin (u * tiltAngle q.2.1 q.2.2)) • fderiv ℝ (rollMap u) q (0, 0, 1) := by
  show fderiv ℝ (rollMap u ∘ turnMap u) q (1, 0, 0) = _
  rw [fderiv_comp q (differentiable_rollMap u _) (differentiable_turnMap u q),
    ContinuousLinearMap.comp_apply, turnMap_of_plane u h.1, fderiv_turnMap u h, ← map_smul,
    ← map_add]
  simp

/-- A point of a strand in the middle band: the tangent lies in the plane and is transversal to
the direction of the tilt, the framing points to the front. -/
def IsPlane (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) : Prop :=
  IsMiddle z.1 ∧ ∃ T : ℝ × ℝ × ℝ, T.1 = 0 ∧ T.2.1 + T.2.2 * (2 * z.1.2.1 - 1) ≠ 0 ∧
    (∃ a : ℝ, a ≠ 0 ∧ z.2.1 = a • T) ∧
      ∃ b > (0 : ℝ), ∃ e : ℝ, z.2.2.1 = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • T

/-- The maps keep the tangent and framing vectors of such a point independent. -/
theorem isPlane_map {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : IsPlane z)
    (u : ℝ) : LinearIndependent ℝ
      ![fderiv ℝ (kinkMap u) z.1 z.2.1, fderiv ℝ (kinkMap u) z.1 z.2.2.1] := by
  obtain ⟨hm, T, hT1, hT, ⟨a, ha, hz1⟩, b, hb, e, hz2⟩ := h
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have hsum : fderiv ℝ (kinkMap u) z.1 (x • z.2.1 + y • z.2.2.1) = 0 := by
    rw [map_add, map_smul, map_smul, hxy]
  rw [show kinkMap u = rollMap u ∘ turnMap u from rfl,
    fderiv_comp z.1 (differentiable_rollMap u _) (differentiable_turnMap u _),
    ContinuousLinearMap.comp_apply] at hsum
  have h0 : fderiv ℝ (turnMap u) z.1 (x • z.2.1 + y • z.2.2.1) = 0 :=
    injective_fderiv_rollMap u _ (hsum.trans (map_zero _).symm)
  rw [fderiv_turnMap u hm, hz1, hz2] at h0
  set θ := u * tiltAngle z.1.2.1 z.1.2.2
  have e1 := congrArg Prod.fst h0
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hT1,
    mul_zero, add_zero, mul_one, zero_add, Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
  have hcos : y * b * cos θ = 0 := by linarith
  have hsin : y * b * sin θ * (T.2.1 + T.2.2 * (2 * z.1.2.1 - 1)) = 0 := by
    linear_combination T.2.2 * e2 - T.2.1 * e3
  have hyb : y * b = 0 := by
    have hs : y * b * sin θ = 0 := (mul_eq_zero.1 hsin).resolve_right hT
    linear_combination cos θ * hcos + sin θ * hs - y * b * sin_sq_add_cos_sq θ
  have hy : y = 0 := (mul_eq_zero.1 hyb).resolve_right hb.ne'
  subst hy
  refine ⟨?_, rfl⟩
  by_contra hx
  refine hT ?_
  have hxa : x * a ≠ 0 := mul_ne_zero hx ha
  have d2 : T.2.1 = 0 := by
    rcases mul_eq_zero.1 (show x * a * T.2.1 = 0 by linarith) with h' | h'
    · exact absurd h' hxa
    · exact h'
  have d3 : T.2.2 = 0 := by
    rcases mul_eq_zero.1 (show x * a * T.2.2 = 0 by linarith) with h' | h'
    · exact absurd h' hxa
    · exact h'
  simp [d2, d3]

/-- The maps are injective on the middle band. -/
theorem injOn_kinkMap (u : ℝ) : InjOn (kinkMap u) {q | IsMiddle q} := by
  intro p hp q hq h
  rw [kinkMap_of_plane u hp.1, kinkMap_of_plane u hq.1] at h
  rw [← rollMap_neg_rollMap u p, h, rollMap_neg_rollMap]

/-! ### The crossing along half circles -/

/-- The angle of the half circles. -/
def arcAngle (τ : ℝ) : ℝ := π * (smoothStep (4 / 9) (5 / 9) τ - 1)

/-- The two half circles, the upward and the downward strand. -/
def roundStrand (b : Bool) (τ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - outward b * sin (arcAngle τ) / 4, 1 / 2 + outward b * cos (arcAngle τ) / 4, τ)

/-- Their framing. -/
def roundFraming (τ : ℝ) : ℝ × ℝ × ℝ :=
  (cos (arcAngle τ) ^ 2 + sin (arcAngle τ) ^ 2 / 2, sin (arcAngle τ) * cos (arcAngle τ) / 2, 0)

/-- The strands of the elementary crossing. -/
def straightStrand (b : Bool) (τ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + outward b * (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ) / 4,
    1 / 2 + outward b * (smoothStep (4 / 9) (5 / 9) τ / 2 - 1 / 4), τ)

theorem contDiff_arcAngle : ContDiff ℝ ∞ arcAngle :=
  contDiff_const.mul ((contDiff_smoothStep _ _).sub contDiff_const)

theorem contDiff_roundStrand (b : Bool) : ContDiff ℝ ∞ (roundStrand b) :=
  (contDiff_const.sub ((contDiff_const.mul contDiff_arcAngle.sin).div_const _)).prodMk
    ((contDiff_const.add ((contDiff_const.mul contDiff_arcAngle.cos).div_const _)).prodMk
      contDiff_id)

theorem contDiff_roundFraming : ContDiff ℝ ∞ roundFraming :=
  ((contDiff_arcAngle.cos.pow 2).add ((contDiff_arcAngle.sin.pow 2).div_const _)).prodMk
    (((contDiff_arcAngle.sin.mul contDiff_arcAngle.cos).div_const _).prodMk contDiff_const)

theorem contDiff_straightStrand (b : Bool) : ContDiff ℝ ∞ (straightStrand b) :=
  (contDiff_const.add ((contDiff_const.mul ((contDiff_smoothStep _ _).sub
    (contDiff_smoothStep _ _))).div_const _)).prodMk
    ((contDiff_const.add (contDiff_const.mul (((contDiff_smoothStep _ _).div_const _).sub
      contDiff_const))).prodMk contDiff_id)

variable [Category.{v} C]

open RibbonDiagramB in
/-- The figure of the elementary crossing of two single ribbons. -/
theorem braidFigure_eq (V : C) :
    (point (V, true)).braidFigure (point (V, false)) =
      ⨆ b : Bool, curveFigure (straightStrand b) (fun _ => (1, 0, 0)) (outward b) V := by
  have hc : ∀ h m m' : Block, ContDiff ℝ ∞ (Block.cross h m m') := fun h m m' => by
    unfold Block.cross Block.slide3
    exact ((contDiff_const.add ((contDiff_smoothStep _ _).smul contDiff_const)).add
      ((contDiff_smoothStep _ _).smul contDiff_const)).add
      ((contDiff_smoothStep _ _).smul contDiff_const)
  have key : ∀ (h m m' : Block) (b : Bool),
      (∀ τ, (Block.cross h m m' τ).app (1 / 2, 1 / 2) =
        ((straightStrand b τ).1, (straightStrand b τ).2.1)) →
      (∀ τ, ∃ w > (0 : ℝ), (Block.cross h m m' τ).lin (1, 0) = (w, 0)) →
      (point (V, b)).tubeFigure (Block.cross h m m') =
        curveFigure (straightStrand b) (fun _ => (1, 0, 0)) (outward b) V := by
    intro h m m' b happ hlin
    rw [Boundary.tubeFigure_eq_iSup_curveFigure _ (hc h m m')]
    simp only [point, iSup_singleton]
    have ec : (fun τ => (((Block.cross h m m' τ).app (1 / 2, 1 / 2)).1,
        ((Block.cross h m m' τ).app (1 / 2, 1 / 2)).2, τ)) = straightStrand b := by
      funext τ
      rw [happ]
      rfl
    rw [ec]
    refine curveFigureOn_reframe _ _ _ _ fun τ _ => ?_
    obtain ⟨w, hw, e⟩ := hlin τ
    exact ⟨w⁻¹, inv_pos.2 hw, 0, by simp [e, hw.ne']⟩
  rw [iSup_bool_eq]
  refine congrArg₂ (· ⊔ ·) (key _ _ _ true ?_ ?_) (key _ _ _ false ?_ ?_)
  all_goals intro τ
  all_goals
    simp only [Block.cross, Block.slide3, Block.comp, Block.front, Block.back, Block.lHalf,
      Block.rHalf, Block.rect, Block.app, Block.lin, straightStrand, outward, Prod.smul_mk,
      Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul, Bool.false_eq_true, if_true, if_false]
  · refine Prod.ext ?_ ?_ <;> ring
  · refine ⟨1 - (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ) / 2, ?_,
      Prod.ext ?_ ?_⟩
    · linarith [smoothStep_le_one (1 / 9) (2 / 9) τ, smoothStep_nonneg (7 / 9) (8 / 9) τ]
    · ring
    · ring
  · refine Prod.ext ?_ ?_ <;> ring
  · refine ⟨1 - (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ) / 2, ?_,
      Prod.ext ?_ ?_⟩
    · linarith [smoothStep_le_one (1 / 9) (2 / 9) τ, smoothStep_nonneg (7 / 9) (8 / 9) τ]
    · ring
    · ring

variable [MonoidalCategory C] [RightRigidCategory C]

open RibbonDiagramB in
/-- The crossing of two single ribbons is isotopic to the two half circles. -/
theorem exists_roundCrossing (V : C) {A B : Boundary C} (D : Diagram A B)
    (hD : D.figure = (point (V, true)).braidFigure (point (V, false))) :
    ∃ E : Diagram A B, E.figure =
      (⨆ b : Bool, curveFigure (roundStrand b) roundFraming (outward b) V) ∧ D.IsotopicB E := by
  have ho : ∀ b : Bool, outward b ^ 2 = 1 := fun b => by cases b <;> norm_num [outward]
  let Γ : Bool → ℝ → ℝ → ℝ × ℝ × ℝ := fun b u τ =>
    straightStrand b τ + u • (roundStrand b τ - straightStrand b τ)
  let N : Bool → ℝ → ℝ → ℝ × ℝ × ℝ := fun _ u τ =>
    ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + u • (roundFraming τ - (1, 0, 0))
  have hz : ∀ b u τ, (Γ b u τ).2.2 = τ := fun b u τ => by
    simp [Γ, straightStrand, roundStrand]
  have hd : ∀ b u τ, (deriv (Γ b u) τ).2.2 = 1 := by
    intro b u τ
    have hg : DifferentiableAt ℝ (Γ b u) τ :=
      ((((contDiff_straightStrand b).differentiable (by simp)).add
        (((contDiff_roundStrand b).differentiable (by simp)).sub
          ((contDiff_straightStrand b).differentiable (by simp)) |>.const_smul u)) τ)
    have h1 : HasDerivAt (fun s => (Γ b u s).2.2) (deriv (Γ b u) τ).2.2 τ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
        τ hg.hasDerivAt
    exact h1.unique (by rw [funext (hz b u)]; exact hasDerivAt_id' τ)
  -- the first two coordinates, centred
  have hx : ∀ b u τ, (Γ b u τ).1 = 1 / 2 + outward b *
      ((1 - u) * (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ) +
        u * -sin (arcAngle τ)) / 4 := fun b u τ => by
    simp [Γ, straightStrand, roundStrand]
    ring
  have hy : ∀ b u τ, (Γ b u τ).2.1 = 1 / 2 + outward b *
      ((1 - u) * (2 * smoothStep (4 / 9) (5 / 9) τ - 1) + u * cos (arcAngle τ)) / 4 :=
    fun b u τ => by
      simp [Γ, straightStrand, roundStrand]
      ring
  have hsin : ∀ τ, 0 ≤ -sin (arcAngle τ) := fun τ => by
    have e : -sin (arcAngle τ) = sin (π * smoothStep (4 / 9) (5 / 9) τ) := by
      rw [arcAngle, mul_sub, mul_one, sin_sub_pi, neg_neg]
    rw [e]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (smoothStep_nonneg _ _ _))
      (mul_le_of_le_one_right pi_pos.le (smoothStep_le_one _ _ _))
  have hgap : ∀ τ, 0 ≤ smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ := by
    intro τ
    rcases le_total τ (7 / 9) with h | h
    · rw [smoothStep_of_le (a := 7 / 9) (by norm_num) h, sub_zero]
      exact smoothStep_nonneg _ _ _
    · rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith), sub_nonneg]
      exact smoothStep_le_one _ _ _
  have hend : ∀ τ, τ ≤ 1 / 9 ∨ 8 / 9 ≤ τ →
      smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ = 0 ∧
        sin (arcAngle τ) = 0 ∧ cos (arcAngle τ) = 2 * smoothStep (4 / 9) (5 / 9) τ - 1 := by
    rintro τ (h | h)
    · rw [smoothStep_of_le (a := 1 / 9) (by norm_num) h,
        smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith), arcAngle,
        smoothStep_of_le (a := 4 / 9) (by norm_num) (by linarith)]
      simp
    · rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith),
        smoothStep_of_ge (b := 8 / 9) (by norm_num) h, arcAngle,
        smoothStep_of_ge (b := 5 / 9) (by norm_num) (by linarith)]
      norm_num
  have hcentre : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ,
      (1 - u) * (smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ) +
          u * -sin (arcAngle τ) ≠ 0 ∨
        (1 - u) * (2 * smoothStep (4 / 9) (5 / 9) τ - 1) + u * cos (arcAngle τ) ≠ 0 := by
    intro u hu τ
    by_cases hout : τ ≤ 4 / 9 ∨ 5 / 9 ≤ τ
    · right
      rcases hout with h | h
      · rw [arcAngle, smoothStep_of_le (a := 4 / 9) (by norm_num) h]
        simp
        ring_nf
        norm_num
      · rw [arcAngle, smoothStep_of_ge (b := 5 / 9) (by norm_num) h]
        norm_num
    · rw [not_or, not_le, not_le] at hout
      rw [smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith),
        smoothStep_of_le (a := 7 / 9) (by norm_num) (by linarith), sub_zero, mul_one]
      by_cases h : (1 - u) + u * -sin (arcAngle τ) = 0
      · right
        have h1 : u = 1 := by nlinarith [hsin τ, hu.1, hu.2]
        subst h1
        have h2 : sin (arcAngle τ) = 0 := by linarith
        intro h3
        have h4 : cos (arcAngle τ) = 0 := by linarith
        have := sin_sq_add_cos_sq (arcAngle τ)
        rw [h2, h4] at this
        norm_num at this
      · exact Or.inl h
  obtain ⟨E, hE, hiso⟩ := Diagram.exists_isotopic_of_curves (ι := Bool) D outward
    (fun b => outward_ne_zero b) (fun _ => V) Γ N
    (fun b => ((contDiff_straightStrand b).comp contDiff_snd).add (contDiff_fst.smul
      (((contDiff_roundStrand b).comp contDiff_snd).sub
        ((contDiff_straightStrand b).comp contDiff_snd))))
    (fun b => contDiff_const.add (contDiff_fst.smul
      ((contDiff_roundFraming.comp contDiff_snd).sub contDiff_const)))
    (by
      rw [hD, braidFigure_eq]
      refine iSup_congr fun b => ?_
      congr 1 <;> funext τ <;> simp [Γ, N])
    (fun b τ => hz b 0 τ) (fun _ => (1, 0, 0)) (fun _ => rfl) (fun b τ => by simp [N])
    ⟨1 / 9, by norm_num, fun b u τ h => by
      obtain ⟨h1, h2, h3⟩ := hend τ (h.imp_right fun h => by linarith)
      constructor
      · refine Prod.ext ?_ (Prod.ext ?_ ((hz b u τ).trans (hz b 0 τ).symm))
        · rw [hx, hx, h1, h2]
          ring
        · rw [hy, hy, h3]
          ring
      · have hf : roundFraming τ = (1, 0, 0) := by
          have := sin_sq_add_cos_sq (arcAngle τ)
          simp only [roundFraming, h2] at this ⊢
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · linear_combination this
          · ring
        simp [N, hf]⟩
    (fun u hu i j τ _ τ' _ h => by
      have hτ : τ = τ' := by rw [← hz i u τ, h, hz]
      subst hτ
      refine ⟨?_, rfl⟩
      by_contra hij
      have ho' : outward j = -outward i := by
        cases i <;> cases j <;> first | exact absurd rfl hij | norm_num [outward]
      have e1 := congrArg Prod.fst h
      have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
      simp only [hx, hy, ho'] at e1 e2
      rcases hcentre u hu τ with hc | hc
      · exact hc ((mul_eq_zero.1 (by linarith :
          outward i * _ = 0)).resolve_left (outward_ne_zero i))
      · exact hc ((mul_eq_zero.1 (by linarith :
          outward i * _ = 0)).resolve_left (outward_ne_zero i)))
    (fun u hu i τ _ => by
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hxy
      simp [N, hd, roundFraming] at e3
      subst e3
      refine ⟨rfl, ?_⟩
      have e1 := congrArg Prod.fst hxy
      simp [N, roundFraming] at e1
      refine e1.resolve_right (ne_of_gt ?_)
      have := sin_sq_add_cos_sq (arcAngle τ)
      nlinarith [hu.1, hu.2, sq_nonneg (sin (arcAngle τ)), sq_nonneg (cos (arcAngle τ))])
    (fun u hu i τ hτ => by
      refine ⟨?_, by rw [hz]; exact hτ⟩
      simp only [openSquare, mem_prod, mem_Ioo, hx, hy]
      have h1 := hgap τ
      have h2 : smoothStep (1 / 9) (2 / 9) τ - smoothStep (7 / 9) (8 / 9) τ ≤ 1 := by
        linarith [smoothStep_le_one (1 / 9) (2 / 9) τ, smoothStep_nonneg (7 / 9) (8 / 9) τ]
      have h3 := hsin τ
      have h4 := neg_one_le_sin (arcAngle τ)
      have h5 := neg_one_le_cos (arcAngle τ)
      have h6 := cos_le_one (arcAngle τ)
      have h7 := smoothStep_nonneg (4 / 9) (5 / 9) τ
      have h8 := smoothStep_le_one (4 / 9) (5 / 9) τ
      cases i <;> simp only [outward, Bool.false_eq_true, if_true, if_false] <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hu.1, hu.2])
  refine ⟨E, hE.trans (iSup_congr fun b => ?_), .inl hiso⟩
  congr 1 <;> funext τ <;> simp [Γ, N]

end Kink

end RibbonGraphB

end
