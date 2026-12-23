/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnStrands
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Basic
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension

/-!
# The drawing of a system read from the front

When a reading shows every coupon of a system as an upright rectangle in the plane of the
centres, the framings nowhere away from the viewer where they have no sideways part, and the legs
to free faces vertical at their cuts on the two faces of the cube, the dual graph is a front
picture in the cube.

## Main definitions

* `DefectTQFT.TetraSystem.IsDrawnBy`: the conditions on a reading.
* `DefectTQFT.TetraSystem.IsDrawnBy.drawing`: the diagram.

## Main results

* `DefectTQFT.TetraSystem.IsDrawnBy.isFrontPicture_drawing`: it is a front picture.
* `DefectTQFT.TetraSystem.IsDrawnBy.framing_depth`: its framings turn towards the viewer.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open RibbonGraphB
open DefectTQFT.FRS (depthCoord re_depthCoord im_depthCoord)
open LatticeConjectures.Skein (IsPositiveMap)

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {K : Set (ℝ × ℝ × ℝ)} (T : TetraSystem K (Subtype.val ⁻¹' frontier K))
  (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (cut : Fin T.card × Fin 4 → ℝ)

/-- The square of a tetrahedron, read, with the incoming faces below. -/
def readSquare (t : Fin T.card) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  f (T.spaceChart t (DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2)))

/-- The rectangle with the corners of a read square. -/
def drawnPlaque (t : Fin T.card) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2,
    (T.readSquare f t (0, 0)).2.1 +
      ((T.readSquare f t (1, 1)).2.1 - (T.readSquare f t (0, 0)).2.1) * q.1,
    (T.readSquare f t (0, 0)).2.2 +
      ((T.readSquare f t (1, 1)).2.2 - (T.readSquare f t (0, 0)).2.2) * q.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A reading draws a system from the front** between two boundaries. -/
structure IsDrawnBy (d : T.DualData C) (A B : Boundary C) : Prop where
  regular : T.IsInnerRegular
  positive_map : IsPositiveMap f univ
  cut_mem : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1
  leg_mem : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, (T.mate c = none → u < cut c) →
    f (T.spaceChart c.1 (DualModel.leg c.2 u)) ∈ openCube
  upright : ∀ t, (T.readSquare f t (0, 0)).2.1 < (T.readSquare f t (1, 1)).2.1 ∧
    (T.readSquare f t (0, 0)).2.2 < (T.readSquare f t (1, 1)).2.2 ∧
    ∀ q ∈ unitSquare, T.readSquare f t q = T.drawnPlaque f t q
  plaque_mem : ∀ t, ∀ q ∈ unitSquare, T.readSquare f t q ∈ openCube
  avoids : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, (T.mate c = none → u ≤ cut c) →
    ∀ t, ∀ q ∈ unitSquare, (f (T.spaceChart c.1 (DualModel.leg c.2 u))).2 =
      (T.readSquare f t q).2 → c.1 = t ∧ u = 0
  front : ∀ a : T.Arc, ∀ s ∈ Icc (0 : ℝ) 1,
    (depthCoord (derivWithin (T.readStrand f cut a.1) (Icc 0 1) s)
        (T.readFraming f cut a.1 s)).im = 0 →
      0 < (depthCoord (derivWithin (T.readStrand f cut a.1) (Icc 0 1) s)
        (T.readFraming f cut a.1 s)).re
  free_end : ∀ a, T.mate a = none → ∃ top, ∃ p ∈ (if top then B else A).pts,
    p.2.2.1 = d.obj a ∧ p.2.2.2 = (T.outgoing a == top) ∧
    f (T.spaceChart a.1 (DualModel.leg a.2 (cut a))) = (p.1.1, p.1.2, level top) ∧
    p.2.1 = (1, 0) ∧
    ∃ x₀ > (0 : ℝ), ∀ᶠ u in 𝓝 (cut a), (f (T.spaceChart a.1 (DualModel.leg a.2 u))).1 = p.1.1 ∧
      (f (T.spaceChart a.1 (DualModel.leg a.2 u))).2.1 = p.1.2 ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (DualModel.legFraming a.2 u)).1 = x₀ ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (DualModel.legFraming a.2 u)).2.1 = 0
  covered : ∀ top, ∀ p ∈ (if top then B else A).pts, ∃ a, T.mate a = none ∧
    f (T.spaceChart a.1 (DualModel.leg a.2 (cut a))) = (p.1.1, p.1.2, level top)

namespace IsDrawnBy

variable {T f cut} {d : T.DualData C} {A B : Boundary C} (h : T.IsDrawnBy f cut d A B)
include h

theorem exists_curves (a : T.Arc) : ∃ γ ν : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ν ∧
    ∀ s ∈ Icc (0 : ℝ) 1, γ s = T.readStrand f cut a.1 s ∧ ν s = T.readFraming f cut a.1 s ∧
      deriv γ s = derivWithin (T.readStrand f cut a.1) (Icc 0 1) s := by
  have hsm := fun s hs => readStrand_smooth h.regular h.positive_map h.cut_mem a.1 (s := s) hs
  obtain ⟨γ, hγ, hγe⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one
    (u := T.readStrand f cut a.1) fun s hs => (hsm s hs).1
  obtain ⟨ν, hν, hνe⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one
    (u := T.readFraming f cut a.1) fun s hs => (hsm s hs).2.1
  refine ⟨γ, ν, hγ, hν, fun s hs => ⟨hγe hs, hνe hs, ?_⟩⟩
  rw [← (hγ.differentiable (by simp) s).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs),
    derivWithin_congr hγe (hγe hs)]

/-- The curve of a ribbon of the drawing. -/
def strand (r : Fin T.dualGraph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_curves (T.arcEquiv.symm r)).choose

/-- The read framing of a ribbon, continued to the line. -/
def readNormal (r : Fin T.dualGraph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_curves (T.arcEquiv.symm r)).choose_spec.choose

omit h in
/-- The factor of the framing of a ribbon: it makes the framing at a free end the direction of
the viewer. -/
def endScale (r : Fin T.dualGraph.ribbons) : ℝ :=
  (T.mate (T.arcEquiv.symm r).1).elim (fderiv ℝ (f ∘ T.spaceChart (T.arcEquiv.symm r).1.1)
    (DualModel.leg (T.arcEquiv.symm r).1.2 (cut (T.arcEquiv.symm r).1))
    (DualModel.legFraming (T.arcEquiv.symm r).1.2 (cut (T.arcEquiv.symm r).1))).1⁻¹ fun _ => 1

theorem contDiff_strand (r : Fin T.dualGraph.ribbons) : ContDiff ℝ ∞ (h.strand r) :=
  (h.exists_curves (T.arcEquiv.symm r)).choose_spec.choose_spec.1

theorem strand_eq (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h.strand r s = T.readStrand f cut (T.arcEquiv.symm r).1 s :=
  ((h.exists_curves (T.arcEquiv.symm r)).choose_spec.choose_spec.2.2 s hs).1

theorem readNormal_eq (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h.readNormal r s = T.readFraming f cut (T.arcEquiv.symm r).1 s :=
  ((h.exists_curves (T.arcEquiv.symm r)).choose_spec.choose_spec.2.2 s hs).2.1

theorem deriv_strand (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (h.strand r) s =
      derivWithin (T.readStrand f cut (T.arcEquiv.symm r).1) (Icc 0 1) s :=
  ((h.exists_curves (T.arcEquiv.symm r)).choose_spec.choose_spec.2.2 s hs).2.2

theorem endScale_pos (r : Fin T.dualGraph.ribbons) :
    0 < endScale (T := T) (f := f) (cut := cut) r := by
  cases hm : T.mate (T.arcEquiv.symm r).1 with
  | none =>
    obtain ⟨top, p, -, -, -, -, -, x₀, hx, hev⟩ := h.free_end _ hm
    simp only [endScale, hm, Option.elim, hev.self_of_nhds.2.2.1]
    exact inv_pos.2 hx
  | some b => simp [endScale, hm]

theorem immersed (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (h.strand r) s).2 ≠ 0 := fun e => by
  have hf := h.front (T.arcEquiv.symm r) s hs
  rw [← h.deriv_strand r hs] at hf
  have h₁ : (deriv (h.strand r) s).2.1 = 0 := congrArg Prod.fst e
  have h₂ : (deriv (h.strand r) s).2.2 = 0 := congrArg Prod.snd e
  simp [re_depthCoord, im_depthCoord, h₁, h₂] at hf

omit h in
/-- A framing less a multiple of the velocity, without height part where the velocity is
vertical. -/
def levelled (v n : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  n - (n.2.2 * v.2.2 / (v.2.1 ^ 2 + v.2.2 ^ 2)) • v

omit h in
theorem depthCoord_levelled (v n : ℝ × ℝ × ℝ) : depthCoord v (levelled v n) = depthCoord v n := by
  apply Complex.ext <;>
    simp only [re_depthCoord, im_depthCoord, levelled, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring

theorem exists_framing (r : Fin T.dualGraph.ribbons) : ∃ ν : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ ν ∧
    EqOn ν (fun s => endScale (T := T) (f := f) (cut := cut) r •
      levelled (deriv (h.strand r) s) (h.readNormal r s)) (Icc 0 1) := by
  have hv : ContDiff ℝ ∞ (deriv (h.strand r)) :=
    (contDiff_infty_iff_deriv.1 (h.contDiff_strand r)).2
  have hn : ContDiff ℝ ∞ (h.readNormal r) :=
    (h.exists_curves (T.arcEquiv.symm r)).choose_spec.choose_spec.2.1
  refine Canon.exists_contDiff_eqOn_Icc zero_lt_one fun s hs => ContDiffAt.contDiffWithinAt ?_
  have hne : (deriv (h.strand r) s).2.1 ^ 2 + (deriv (h.strand r) s).2.2 ^ 2 ≠ 0 := fun e =>
    h.immersed r hs (Prod.ext
      (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (deriv (h.strand r) s).2.2]))
      (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (deriv (h.strand r) s).2.1])))
  unfold levelled
  exact (hn.contDiffAt.sub (((hn.snd.snd.contDiffAt.mul hv.snd.snd.contDiffAt).div
    ((hv.snd.fst.contDiffAt.pow 2).add (hv.snd.snd.contDiffAt.pow 2)) hne).smul
      hv.contDiffAt)).const_smul _

/-- The framing of a ribbon of the drawing: the read one, levelled. -/
def framing (r : Fin T.dualGraph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (h.exists_framing r).choose

theorem framing_eq (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h.framing r s = endScale (T := T) (f := f) (cut := cut) r •
      levelled (deriv (h.strand r) s) (h.readNormal r s) :=
  (h.exists_framing r).choose_spec.2 hs

theorem exists_framing_eq (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ μ : ℝ, h.framing r s = endScale (T := T) (f := f) (cut := cut) r • h.readNormal r s +
      μ • deriv (h.strand r) s :=
  ⟨_, (h.framing_eq r hs).trans (by rw [levelled, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul])⟩

theorem contDiff_framing (r : Fin T.dualGraph.ribbons) : ContDiff ℝ ∞ (h.framing r) :=
  (h.exists_framing r).choose_spec.1

/-- Where a framing has no sideways part it is on the side of the viewer. -/
theorem framing_depth (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (him : (depthCoord (deriv (h.strand r) s) (h.framing r s)).im = 0) :
    0 < (depthCoord (deriv (h.strand r) s) (h.framing r s)).re := by
  have hk := h.endScale_pos r
  have hf := h.front (T.arcEquiv.symm r) s hs
  rw [← h.deriv_strand r hs, ← h.readNormal_eq r hs,
    ← depthCoord_levelled (deriv (h.strand r) s) (h.readNormal r s)] at hf
  rw [h.framing_eq r hs] at him ⊢
  simp only [re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at him hf ⊢
  have h₀ := hf (by
    refine (mul_eq_zero.1 (?_ : endScale (T := T) (f := f) (cut := cut) r * _ = 0)).resolve_left
      hk.ne'
    linear_combination him)
  calc (0 : ℝ) < _ := mul_pos hk h₀
    _ = _ := by ring

/-- A point of a ribbon is a point of a leg up to its cut. -/
theorem exists_point (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c u, u ∈ Icc (0 : ℝ) 1 ∧ (T.mate c = none → u ≤ cut c) ∧
      h.strand r s = f (T.spaceChart c.1 (DualModel.leg c.2 u)) ∧
      r = T.arcEquiv (T.arcOf c) ∧ s = T.readParam cut c u := by
  obtain ⟨c, u, hu, hle, he, harc, hsc⟩ :=
    exists_readPoint (f := f) h.cut_mem (T.arcEquiv.symm r).2 hs
  exact ⟨c, u, hu, hle, (h.strand_eq r hs).trans he,
    by rw [harc]; exact (T.arcEquiv.apply_symm_apply r).symm, hsc⟩

/-- A ribbon is seen over a coupon at its legs alone. -/
theorem strand_avoids (r : Fin T.dualGraph.ribbons) (t : Fin T.card) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : (h.strand r s).2 = (T.drawnPlaque f t q).2) :
    ∃ e top, (r, e) ∈ T.dualGraph.legs t top ∧ s = level e ∧ q.2 = level top := by
  obtain ⟨c, u, hu, hle, he, hr, hsc⟩ := h.exists_point r hs
  rw [he, ← (h.upright t).2.2 q hq] at e
  obtain ⟨rfl, rfl⟩ := h.avoids c u hu hle t q hq e
  obtain ⟨i, hi⟩ := T.exists_port c
  refine ⟨!T.outgoing c, T.outgoing c, T.mem_legs_iff.2 ⟨i, Prod.ext ?_ rfl⟩, ?_, ?_⟩
  · show r = T.arcEquiv (T.arcOf (c.1, _))
    rw [hi, Prod.mk.eta, hr]
  · rw [hsc, readParam]
    cases T.mate c <;> cases T.outgoing c <;> simp [level]
  · have hp : (DualModel.port c.2, level (T.outgoing c)) ∈ unitSquare := by
      refine ⟨?_, by cases T.outgoing c <;> simp [level]⟩
      generalize c.2 = j
      fin_cases j <;> norm_num [DualModel.port, DualModel.side]
    have hbase : f (T.spaceChart c.1 (DualModel.leg c.2 0)) =
        T.readSquare f c.1 (DualModel.port c.2, level (T.outgoing c)) := by
      rw [readSquare, DualModel.leg_zero]
      cases hq' : T.positive c.1 <;> cases hu' : DualModel.isUpper c.2 <;>
        simp [outgoing, hq', hu', level]
    rw [hbase, (h.upright c.1).2.2 _ hp, (h.upright c.1).2.2 q hq] at e
    have hne := (sub_pos.2 (h.upright c.1).2.1).ne'
    have e₂ := congrArg Prod.snd e
    simp only [drawnPlaque, add_right_inj, mul_eq_mul_left_iff, hne, or_false] at e₂
    exact e₂.symm

omit h in
theorem contDiff_drawnPlaque (t : Fin T.card) : ContDiff ℝ ∞ (T.drawnPlaque f t) := by
  unfold drawnPlaque
  fun_prop

omit h in
theorem fderiv_drawnPlaque (t : Fin T.card) (q w : ℝ × ℝ) :
    fderiv ℝ (T.drawnPlaque f t) q w =
      (0, ((T.readSquare f t (1, 1)).2.1 - (T.readSquare f t (0, 0)).2.1) * w.1,
        ((T.readSquare f t (1, 1)).2.2 - (T.readSquare f t (0, 0)).2.2) * w.2) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod
    ((((T.readSquare f t (1, 1)).2.1 - (T.readSquare f t (0, 0)).2.1) •
      ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((T.readSquare f t (1, 1)).2.2 - (T.readSquare f t (0, 0)).2.2) •
      ContinuousLinearMap.snd ℝ ℝ ℝ))
  have e : T.drawnPlaque f t = fun p => L p +
      (1 / 2, (T.readSquare f t (0, 0)).2.1, (T.readSquare f t (0, 0)).2.2) := by
    funext p
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [L, drawnPlaque] <;> ring
  have hL : HasFDerivAt (T.drawnPlaque f t) L q := by
    rw [e]
    exact L.hasFDerivAt.add_const _
  rw [hL.fderiv]
  simp [L]

/-- The leg to a face leaves the rectangle across the base at the port. -/
theorem isLegAt (c : Fin T.card × Fin 4) {x : ℝ} {top : Bool} (hx : DualModel.port c.2 = x)
    (htop : T.outgoing c = top) :
    IsLegAt (h.strand (T.arcEquiv (T.arcOf c))) (h.framing (T.arcEquiv (T.arcOf c)))
      (T.drawnPlaque f c.1) (!top) top x := by
  subst hx htop
  set r := T.arcEquiv (T.arcOf c)
  set e := !T.outgoing c with he
  have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hr : T.arcEquiv.symm r = T.arcOf c := T.arcEquiv.symm_apply_apply _
  obtain ⟨m, hm, hpt, hvel, hfr⟩ :=
    exists_read_base h.regular h.positive_map h.cut_mem c
  have hq : (DualModel.port c.2, level (T.outgoing c)) ∈ unitSquare := by
    refine ⟨?_, by cases T.outgoing c <;> simp [level]⟩
    generalize c.2 = j
    fin_cases j <;> norm_num [DualModel.port, DualModel.side]
  set κ := (DualModel.port c.2, level (DualModel.isUpper c.2))
  set ε : ℝ := if T.positive c.1 then 1 else -1 with hε
  have hlevel : (DualModel.port c.2, if T.positive c.1 then level (T.outgoing c)
      else 1 - level (T.outgoing c)) = κ := by
    cases hp : T.positive c.1 <;> cases hu : DualModel.isUpper c.2 <;>
      simp [κ, outgoing, hp, hu, level]
  have hleg : DualModel.leg c.2 0 = DualModel.square κ := DualModel.leg_zero c.2
  set D := fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 0)
  have hK : ∀ a b : ℝ, fderiv ℝ (T.drawnPlaque f c.1)
      (DualModel.port c.2, level (T.outgoing c)) (a, b) =
      D (fderiv ℝ DualModel.square κ (a, ε * b)) := by
    intro a b
    have hu : UniqueDiffWithinAt ℝ unitSquare (DualModel.port c.2, level (T.outgoing c)) :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) _ hq
    set g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, if T.positive c.1 then p.2 else 1 - p.2)
    have hg : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (DualModel.port c.2, level (T.outgoing c)) := by
      refine hasFDerivAt_fst.prodMk ?_
      rw [hε]
      split
      · rw [one_smul]; exact hasFDerivAt_snd
      · exact (hasFDerivAt_snd.const_sub (1 : ℝ)).congr_fderiv (by ext <;> simp)
    have hF : HasFDerivAt (f ∘ T.spaceChart c.1) D
        (DualModel.square (g (DualModel.port c.2, level (T.outgoing c)))) := by
      rw [show g (DualModel.port c.2, level (T.outgoing c)) = κ from hlevel, ← hleg]
      exact ((spaceChart_differentiable h.regular h.positive_map
        (leg_mem_smoothSet c.2 ⟨le_rfl, zero_lt_one⟩)).1.differentiableAt
          (by simp)).hasFDerivAt
    have hS := hF.comp (DualModel.port c.2, level (T.outgoing c))
      (((DualModel.contDiff_square.differentiable (by simp)) _).hasFDerivAt.comp _ hg)
    rw [← ((contDiff_drawnPlaque c.1).differentiable (by simp) _).fderivWithin hu,
      fderivWithin_congr (f := T.readSquare f c.1)
        (fun p hp => ((h.upright c.1).2.2 p hp).symm) ((h.upright c.1).2.2 _ hq).symm]
    rw [(show HasFDerivAt (T.readSquare f c.1) _ _ from hS).hasFDerivWithinAt.fderivWithin hu]
    rw [show g (DualModel.port c.2, level (T.outgoing c)) = κ from hlevel]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h.strand_eq r hs, hr, hpt, ← (h.upright c.1).2.2 _ hq, readSquare, hlevel, hleg]
  · obtain ⟨-, ⟨a, b, hb, hab⟩, -⟩ := DualModel.isLegAt_leg c.2
    rw [show level false = (0 : ℝ) from rfl, show -outward false = (1 : ℝ) by simp [outward],
      one_smul] at hab
    replace hab : deriv (DualModel.leg c.2) 0 = a • fderiv ℝ DualModel.square κ (1, 0) +
      (b * outward (DualModel.isUpper c.2)) • fderiv ℝ DualModel.square κ (0, 1) := hab
    refine ⟨m * a, m * b, mul_pos hm hb, ?_⟩
    rw [h.deriv_strand r hs, hr, hvel, hK, hK, mul_zero, mul_one, ← map_smul D, smul_smul,
      show -outward e * (m * -outward e) = m by
        have : outward e * outward e = 1 := by cases e <;> simp [outward]
        linear_combination m * this, hab,
      show ((0 : ℝ), ε) = ε • ((0 : ℝ), (1 : ℝ)) by simp,
      show outward (DualModel.isUpper c.2) = outward (T.outgoing c) * ε by
        cases hp : T.positive c.1 <;> cases hu : DualModel.isUpper c.2 <;>
          simp [hε, outgoing, hp, hu, outward]]
    simp only [map_smul, map_add, smul_add, smul_smul]
    ring_nf
  · obtain ⟨-, -, hABN⟩ := DualModel.isLegAt_leg c.2
    obtain ⟨μ, hn⟩ : ∃ μ : ℝ, h.framing r (level e) = endScale (T := T) (f := f) (cut := cut) r •
        (D (DualModel.legFraming c.2 0) + μ • D (deriv (DualModel.leg c.2) 0)) := by
      obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, levelled (deriv (h.strand r) (level e)) (h.readNormal r (level e)) =
          h.readNormal r (level e) + μ • deriv (h.strand r) (level e) :=
        ⟨_, by rw [levelled, sub_eq_add_neg, ← neg_smul]⟩
      refine ⟨μ * (m * -outward e), (h.framing_eq r hs).trans ?_⟩
      rw [hμ, h.readNormal_eq r hs, h.deriv_strand r hs, hr, hfr, hvel, map_smul, smul_smul]
    obtain ⟨-, ⟨α, β, -, hab⟩, -⟩ := DualModel.isLegAt_leg c.2
    rw [show level false = (0 : ℝ) from rfl, show -outward false = (1 : ℝ) by simp [outward],
      one_smul] at hab
    replace hab : deriv (DualModel.leg c.2) 0 = α • fderiv ℝ DualModel.square κ (1, 0) +
      (β * outward (DualModel.isUpper c.2)) • fderiv ℝ DualModel.square κ (0, 1) := hab
    rw [hab, map_add, map_smul, map_smul] at hn
    have hdet : det3 (D (fderiv ℝ DualModel.square κ (1, 0)))
        (ε • D (fderiv ℝ DualModel.square κ (0, 1))) (D (DualModel.legFraming c.2 0)) =
        ε * det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) *
          det3 (fderiv ℝ DualModel.square κ (1, 0)) (fderiv ℝ DualModel.square κ (0, 1))
            (DualModel.legFraming c.2 0) := by
      rw [← map_smul D, det3_map]
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hn, hK, hK, mul_zero, mul_one, show ((0 : ℝ), ε) = ε • ((0 : ℝ), (1 : ℝ)) by simp,
      map_smul, map_smul]
    calc (0 : ℝ) < endScale (T := T) (f := f) (cut := cut) r *
          (ε * det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) *
            det3 (fderiv ℝ DualModel.square κ (1, 0)) (fderiv ℝ DualModel.square κ (0, 1))
              (DualModel.legFraming c.2 0)) :=
        mul_pos (h.endScale_pos r) (mul_pos (spaceChart_differentiable h.regular h.positive_map
          (leg_mem_smoothSet c.2 ⟨le_rfl, zero_lt_one⟩)).2 hABN)
      _ = _ := by
        rw [← hdet]
        simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        ring

/-- The beginning of a leg at a free face on its ribbon. -/
theorem strand_free {a : Fin T.card × Fin 4} (hm : T.mate a = none) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    h.strand (T.arcEquiv (T.arcOf a)) s =
        f (T.spaceChart a.1 (DualModel.leg a.2 (T.freeParam cut a s))) ∧
      h.readNormal (T.arcEquiv (T.arcOf a)) s =
        fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 (T.freeParam cut a s))
          (DualModel.legFraming a.2 (T.freeParam cut a s)) := by
  have harc : (T.arcEquiv.symm (T.arcEquiv (T.arcOf a))).1 = a := by
    rw [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr hm)]
  refine ⟨(h.strand_eq _ hs).trans ?_, (h.readNormal_eq _ hs).trans ?_⟩ <;> rw [harc] <;>
    simp [readStrand, readFraming, hm]

omit h in
theorem freeParam_end (a : Fin T.card × Fin 4) :
    T.freeParam cut a (level (T.outgoing a)) = cut a := by
  cases ho : T.outgoing a <;> simp [freeParam, ho, level]

/-- At a free face a ribbon ends vertically, framed towards the viewer. -/
theorem isVerticalEnd {a : Fin T.card × Fin 4} (hm : T.mate a = none) {top : Bool} {p : ℝ × ℝ}
    (hpt : f (T.spaceChart a.1 (DualModel.leg a.2 (cut a))) = (p.1, p.2, level top)) {x₀ : ℝ}
    (hx : 0 < x₀)
    (hev : ∀ᶠ u in 𝓝 (cut a), (f (T.spaceChart a.1 (DualModel.leg a.2 u))).1 = p.1 ∧
      (f (T.spaceChart a.1 (DualModel.leg a.2 u))).2.1 = p.2 ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (DualModel.legFraming a.2 u)).1 = x₀ ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (DualModel.legFraming a.2 u)).2.1 = 0) :
    IsVerticalEnd (h.strand (T.arcEquiv (T.arcOf a))) (h.framing (T.arcEquiv (T.arcOf a)))
      (T.outgoing a) top p (1, 0) := by
  set r := T.arcEquiv (T.arcOf a)
  set l := level (T.outgoing a)
  have hl : l ∈ Icc (0 : ℝ) 1 := by simp [l]; cases T.outgoing a <;> simp [level]
  have hcont : Continuous (T.freeParam cut a) := by
    unfold freeParam
    cases T.outgoing a <;> simp <;> fun_prop
  have hscale : endScale (T := T) (f := f) (cut := cut) r = x₀⁻¹ := by
    have harc : (T.arcEquiv.symm r).1 = a := by
      rw [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr hm)]
    simp only [endScale]
    erw [harc]
    simp [hm, hev.self_of_nhds.2.2.1]
  have key : ∀ᶠ s in 𝓝[Icc 0 1] l, (h.strand r s).1 = p.1 ∧ (h.strand r s).2.1 = p.2 ∧
      h.framing r s = (1, 0, 0) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hcont.tendsto' _ _ (freeParam_end a)).eventually hev.eventually_nhds)] with s hs hnear
    obtain ⟨e₁, e₂⟩ := h.strand_free hm hs
    obtain ⟨hX, hY, hn₁, hn₂⟩ := hnear.self_of_nhds
    refine ⟨by rw [e₁]; exact hX, by rw [e₁]; exact hY, ?_⟩
    have hev' : ∀ᶠ t in 𝓝[Icc 0 1] s, (h.strand r t).1 = p.1 ∧ (h.strand r t).2.1 = p.2 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hcont.continuousAt (x := s)).eventually hnear)] with t ht ht'
      rw [(h.strand_free hm ht).1]
      exact ⟨ht'.1, ht'.2.1⟩
    have hd := ((h.contDiff_strand r).differentiable (by simp) s).hasDerivAt
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
    have hv₁ : (deriv (h.strand r) s).1 = 0 := hu.eq_deriv _
      (hasFDerivAt_fst.comp_hasDerivAt s hd).hasDerivWithinAt
      ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) p.1).congr_of_eventuallyEq
        (hev'.mono fun t ht => ht.1) (hev'.self_of_nhdsWithin hs).1)
    have hv₂ : (deriv (h.strand r) s).2.1 = 0 := hu.eq_deriv _
      (hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s hd)).hasDerivWithinAt
      ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) p.2).congr_of_eventuallyEq
        (hev'.mono fun t ht => ht.2) (hev'.self_of_nhdsWithin hs).2)
    have hv₃ : (deriv (h.strand r) s).2.2 ≠ 0 := fun e =>
      h.immersed r hs (Prod.ext hv₂ e)
    rw [h.framing_eq r hs, hscale, levelled]
    rw [← e₂] at hn₁ hn₂
    change (h.readNormal r s).1 = x₀ at hn₁
    change (h.readNormal r s).2.1 = 0 at hn₂
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hv₁, hv₂,
        hn₁, hn₂] <;> field_simp <;> ring
  obtain ⟨-, -, hn⟩ := key.self_of_nhdsWithin hl
  refine ⟨?_, hn, key.mono fun s hs => ⟨hs.1, hs.2.1, hs.2.2.trans hn.symm⟩⟩
  rw [(h.strand_free hm hl).1, freeParam_end, hpt]

variable [RightRigidCategory C]

/-- **The drawing of the system.** -/
def drawing : Diagram A B where
  graph := T.dualGraph
  colouring := d.colouring
  strand := h.strand
  framing := h.framing
  plaque := T.drawnPlaque f
  boundary_covered top p hp := by
    obtain ⟨a, hm, hpt⟩ := h.covered top p hp
    refine ⟨(T.arcEquiv (T.arcOf a), T.outgoing a), T.isFree_iff.2 ⟨a, hm, rfl⟩, ?_⟩
    rw [(h.strand_free hm (by cases T.outgoing a <;> simp [level])).1, freeParam_end, hpt]
  plaque_upward := fun (t : Fin T.card) q _ => by
    show 0 < (fderiv ℝ (T.drawnPlaque f t) q (0, 1)).2.2
    rw [fderiv_drawnPlaque]
    simpa using (h.upright t).2.1
  strand_contDiff := h.contDiff_strand
  framing_contDiff := h.contDiff_framing
  plaque_contDiff := contDiff_drawnPlaque
  framing_independent r s hs :=
    FRS.linearIndependent_of_depthCoord_ne_zero fun e =>
      (h.framing_depth r hs (by rw [e, Complex.zero_im])).ne' (by rw [e, Complex.zero_re])
  plaque_immersion := fun (t : Fin T.card) q _ w w' e => by
    replace e : fderiv ℝ (T.drawnPlaque f t) q w = fderiv ℝ (T.drawnPlaque f t) q w' := e
    rw [fderiv_drawnPlaque, fderiv_drawnPlaque] at e
    obtain ⟨hl, hb, -⟩ := h.upright t
    refine Prod.ext ?_ ?_
    · exact mul_left_cancel₀ (sub_pos.2 hl).ne' (congrArg (fun z => z.2.1) e)
    · exact mul_left_cancel₀ (sub_pos.2 hb).ne' (congrArg (fun z => z.2.2) e)
  annular_periodic r hr := by simp [dualGraph] at hr
  strand_injective r r' s s' hs hs' e := by
    obtain ⟨c, u, hu, -, he, hr, hsc⟩ := h.exists_point r hs
    obtain ⟨c', u', hu', -, he', hr', hsc'⟩ := h.exists_point r' hs'
    rw [he, he'] at e
    have e' : T.legPoint c u = T.legPoint c' u' :=
      Subtype.ext (h.positive_map.injOn trivial trivial e)
    rcases T.legPoint_eq hu hu' e' with ⟨rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
    · exact ⟨hr.trans hr'.symm, Or.inl (hsc.trans hsc'.symm)⟩
    · refine ⟨hr.trans ((congrArg _ (arcOf_eq_of_mate hm)).trans hr'.symm), Or.inl ?_⟩
      rw [hsc, hsc']
      simp only [readParam, hm, T.mate_symm _ _ hm, Option.elim, T.outgoing_mate hm]
      cases T.outgoing c' <;> norm_num
  plaque_injective t t' q q' hq hq' e := by
    rw [← (h.upright t).2.2 q hq, ← (h.upright t').2.2 q' hq'] at e
    have e' : T.chart t _ = T.chart t' _ := Subtype.ext (h.positive_map.injOn trivial trivial e)
    have hmem : ∀ (t : Fin T.card) {q : ℝ × ℝ}, q ∈ unitSquare →
        (q.1, if T.positive t then q.2 else 1 - q.2) ∈ unitSquare := fun t q hq => by
      refine ⟨hq.1, ?_⟩
      show (if T.positive t then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
      split
      · exact hq.2
      · constructor <;> linarith [hq.2.1, hq.2.2]
    rcases T.eq_of_chart_eq (Or.inl (DualModel.square_mem_openTetrahedron (hmem t hq)))
      (Or.inl (DualModel.square_mem_openTetrahedron (hmem t' hq'))) e' with
      ⟨rfl, e''⟩ | ⟨j, j', -, hj, -⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (DualModel.square_injective e'')
      refine ⟨rfl, Prod.ext e₁ ?_⟩
      revert e₂
      cases T.positive t <;> simp
    · exact absurd hj (DualModel.leg_ne_square zero_lt_one (hmem t hq)).symm
  strand_plaque r t s q hs hq e := h.strand_avoids r t hs hq (congrArg Prod.snd e)
  legs_attached t top := by
    refine ⟨[1 / 3, 2 / 3], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, ?_⟩
    have key : ∀ i, DualModel.port (T.port t top i) = ![(1 / 3 : ℝ), 2 / 3] i := fun i => by
      cases hp : T.positive t <;> cases top <;> fin_cases i <;>
        simp [TetraSystem.port, hp, DualModel.port, DualModel.side] <;> norm_num
    exact List.Forall₂.cons (h.isLegAt (t, T.port t top 0) (key 0) (T.outgoing_port t top 0))
      (List.Forall₂.cons (h.isLegAt (t, T.port t top 1) (key 1) (T.outgoing_port t top 1))
        List.Forall₂.nil)
  strand_mem_openCube r s hs hfree := by
    obtain ⟨c, u, hu, hle, he, hr, hsc⟩ := h.exists_point r hs
    rw [he]
    refine h.leg_mem c u hu fun hm => lt_of_le_of_ne (hle hm) fun hcut => ?_
    refine hfree (T.outgoing c) (T.isFree_iff.2 ⟨c, hm, Prod.ext hr rfl⟩) ?_
    rw [hsc, hcut]
    have := (h.cut_mem c hm).1.ne'
    simp only [readParam, hm, Option.elim]
    cases T.outgoing c <;> simp [level, div_self this]
  plaque_mem_openCube t q hq := (h.upright t).2.2 q hq ▸ h.plaque_mem t q hq
  free_end b hb := by
    obtain ⟨a, hm, rfl⟩ := T.isFree_iff.1 hb
    obtain ⟨top, p, hp, hcol, hdir, hpt, hvec, x₀, hx, hev⟩ := h.free_end a hm
    refine ⟨top, p, hp, ?_, ?_, hvec ▸ h.isVerticalEnd hm hpt hx hev⟩
    · exact (d.obj_arcOf a).trans hcol.symm ▸ congrArg (fun z : T.Arc => d.obj z.1)
        (T.arcEquiv.symm_apply_apply (T.arcOf a))
    · rw [hdir]
      cases T.outgoing a <;> cases top <;> simp [upward, dualGraph]

/-- **The drawing is a front picture.** -/
theorem isFrontPicture_drawing : h.drawing.IsFrontPicture where
  annular _ := rfl
  upright t := ⟨_, _, _, _, (h.upright t).1, (h.upright t).2.1, fun _ _ => rfl⟩
  immersed r _ hs := h.immersed r hs
  avoids r t _ hs _ hq e := h.strand_avoids r t hs hq e

/-- The coupons of the drawing are upright in the plane of the centres. -/
theorem drawing_upright (x : Fin h.drawing.graph.coupons) (q : ℝ × ℝ) :
    (h.drawing.plaque x q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (h.drawing.plaque x) q (0, 1) = (0, 0, s) :=
  ⟨rfl, _, sub_pos.2 (h.upright x).2.1, by
    refine (fderiv_drawnPlaque (T := T) (f := f) x q (0, 1)).trans ?_
    simp⟩

end IsDrawnBy

end DefectTQFT.TetraSystem

end
