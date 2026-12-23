/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnPoints

/-!
# The dual graph as a drawing in a column and free tails

When beyond its cut the leg to each free face runs vertically to the end of the column and stays
outside the column afterwards, the dual graph of a drawn system is the drawing in the column and
the tails of the legs outside.

## Main definitions

* `DefectTQFT.TetraSystem.IsColumnedBy`: the conditions beyond the cuts.
* `DefectTQFT.TetraSystem.DualData.freeTail`: the tails.

## Main results

* `DefectTQFT.TetraSystem.IsDrawnBy.image_spaceFigure`: the dual graph.
* `DefectTQFT.TetraSystem.DualData.freeTail_congr`: systems with equal germs at the free faces
  have the same tails.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open RibbonGraphB
open DGGPR.Spanning (shift column columnSlab)
open LatticeConjectures.Skein (IsPositiveMap)

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {K : Set (ℝ × ℝ × ℝ)} (T : TetraSystem K (Subtype.val ⁻¹' frontier K))
  (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (cut far : Fin T.card × Fin 4 → ℝ)

/-- **A reading shows the legs beyond their cuts as the ends of a column**: up to the parameter
`far` a leg to a free face is vertical, framed in the plane across the picture on the side of the
viewer, and leaves the cube from its face to the end of the column, where it stays outside. -/
structure IsColumnedBy : Prop where
  lt_far : ∀ a, T.mate a = none → cut a < far a ∧ far a < 1
  band : ∀ a, T.mate a = none → ∀ u ∈ Icc (cut a) (far a),
    (f (T.spaceChart a.1 (DualModel.leg a.2 u))).1 =
        (f (T.spaceChart a.1 (DualModel.leg a.2 (cut a)))).1 ∧
      (f (T.spaceChart a.1 (DualModel.leg a.2 u))).2.1 =
        (f (T.spaceChart a.1 (DualModel.leg a.2 (cut a)))).2.1 ∧
      0 < (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (DualModel.legFraming a.2 u)).1 ∧
      (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (DualModel.legFraming a.2 u)).2.1 = 0
  rising : ∀ a, T.mate a = none → ∀ top,
    (f (T.spaceChart a.1 (DualModel.leg a.2 (cut a)))).2.2 = level top →
    (f (T.spaceChart a.1 (DualModel.leg a.2 (far a)))).2.2 = level top + outward top ∧
      ∀ u ∈ Icc (cut a) (far a), 0 < outward top *
        (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
          (deriv (DualModel.leg a.2) u)).2.2
  tail : ∀ a, T.mate a = none → ∀ u ∈ Ico (far a) 1,
    f (T.spaceChart a.1 (DualModel.leg a.2 u)) ∉ columnSlab

variable {T} {f} {cut} {far} {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tails of the legs to free faces, in space. -/
def DualData.freeTail (d : T.DualData C) (far : Fin T.card × Fin 4 → ℝ) : Figure C :=
  (⋃ (a) (_ : T.mate a = none),
    legPoints (T.spaceChart a.1) a.2 (outward (T.outgoing a)) (d.obj a) (Ico (far a) 1), ∅)

/-- Corresponding free faces with the same germs have the same tails. -/
theorem DualData.freeTail_congr {T' : TetraSystem K (Subtype.val ⁻¹' frontier K)}
    (d : T.DualData C) (d' : T'.DualData C) {far : Fin T.card × Fin 4 → ℝ}
    {far' : Fin T'.card × Fin 4 → ℝ} (hT : T.IsInnerRegular) (hT' : T'.IsInnerRegular)
    (e : {a // T.mate a = none} ≃ {a // T'.mate a = none})
    (hfar : ∀ a, 9 / 10 ≤ far a.1 ∧ far' (e a).1 = far a.1)
    (hout : ∀ a, T'.outgoing (e a).1 = T.outgoing a.1) (hobj : ∀ a, d'.obj (e a).1 = d.obj a.1)
    (hgerm : ∀ a, ∀ σ ∈ Ioc (0 : ℝ) (17 / 20 * (1 - far a.1)),
      ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 (0, 0, σ),
        T.spaceChart a.1.1 (inward a.1.2 w.1 w.2.1 w.2.2) =
          T'.spaceChart (e a).1.1 (inward (e a).1.2 w.1 w.2.1 w.2.2)) :
    d.freeTail far = d'.freeTail far' := by
  have key : ∀ a, legPoints (T.spaceChart a.1.1) a.1.2 (outward (T.outgoing a.1)) (d.obj a.1)
      (Ico (far a.1) 1) = legPoints (T'.spaceChart (e a).1.1) (e a).1.2
        (outward (T'.outgoing (e a).1)) (d'.obj (e a).1) (Ico (far' (e a).1) 1) := by
    intro a
    rw [hout a, hobj a, (hfar a).2]
    have hσ : ∀ u ∈ Ico (far a.1) 1,
        17 / 20 * (1 - u) ∈ Ioc (0 : ℝ) (17 / 20 * (1 - far a.1)) := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ribbonSet_congr (fun u hu => ?_) fun u hu => ?_
    · have hline : Continuous fun u : ℝ => ((0 : ℝ), (0 : ℝ), 17 / 20 * (1 - u)) := by fun_prop
      filter_upwards [hline.continuousAt.eventually (hgerm a _ (hσ u hu)),
        eventually_gt_nhds (show (4 / 5 : ℝ) < u by linarith [hu.1, (hfar a).1])] with v hv hv'
      rw [leg_eq_inward hv'.le, leg_eq_inward hv'.le]
      exact hv
    · refine ⟨1, one_pos, 0, ?_⟩
      rw [one_smul, zero_smul, add_zero]
      have hu9 : 9 / 10 ≤ u := by linarith [hu.1, (hfar a).1]
      have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hu.2⟩
      set σ := 17 / 20 * (1 - u) with hσdef
      have hpath : Tendsto (fun t : ℝ => ((t * (1 / 2), 0, σ) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0, σ)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have hev := hpath.eventually (hgerm a _ (hσ u hu))
      have hd : ∀ {S : TetraSystem K (Subtype.val ⁻¹' frontier K)} (_ : S.IsInnerRegular)
          (c : Fin S.card × Fin 4),
          HasDerivAt (fun t : ℝ => S.spaceChart c.1 (inward c.2 (t * (1 / 2)) 0 σ))
            (fderiv ℝ (S.spaceChart c.1) (DualModel.leg c.2 u) (DualModel.legFraming c.2 u))
            0 := by
        intro S hS c
        have hline : HasDerivAt (fun t : ℝ => DualModel.leg c.2 u + t • DualModel.legFraming c.2 u)
            (DualModel.legFraming c.2 u) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (DualModel.legFraming c.2 u)).const_add
            (DualModel.leg c.2 u)
        refine ((((hS.smooth_chart c.1 _ (leg_mem_smoothSet c.2 hu')).self_of_nhds
          |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
            (by simp))).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [comp_apply, inward_add_legFraming c.2 hu9 t, hσdef]
      exact ((hd hT a.1).congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)).unique
        (hd hT' (e a).1)
  refine Prod.ext (ext fun z => ?_) rfl
  simp only [freeTail, mem_iUnion]
  constructor
  · rintro ⟨a, ha, hz⟩
    exact ⟨_, (e ⟨a, ha⟩).2, key ⟨a, ha⟩ ▸ hz⟩
  · rintro ⟨a, ha, hz⟩
    obtain ⟨b, hb⟩ := e.surjective ⟨a, ha⟩
    have hk := key b
    rw [hb] at hk
    exact ⟨_, b.2, hk ▸ hz⟩

variable {d : T.DualData C} {A B : Boundary C}

omit [Category.{v} C] [MonoidalCategory C] in
theorem fderiv_verticalShift (o : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (shift o) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have e : shift o = fun p => p + ((0 : ℝ), (0 : ℝ), o) := by
    funext p
    simp [shift, Prod.ext_iff]
  rw [e]
  exact ((hasFDerivAt_id p).add_const _).fderiv

namespace IsDrawnBy

variable (h : T.IsDrawnBy f cut d A B) (hc : T.IsColumnedBy f cut far)
include h hc

/-- Beyond its cut a leg runs monotonically to the end of the column. -/
theorem height_band {a : Fin T.card × Fin 4} (hm : T.mate a = none) {top : Bool}
    (h0 : (f (T.spaceChart a.1 (DualModel.leg a.2 (cut a)))).2.2 = level top) :
    (fun u => outward top * ((f (T.spaceChart a.1 (DualModel.leg a.2 u))).2.2 - level top)) ''
      Ico (cut a) (far a) = Ico 0 1 := by
  obtain ⟨hlt, hfar⟩ := hc.lt_far a hm
  obtain ⟨hend, hpos⟩ := hc.rising a hm top h0
  set φ := fun u => outward top * ((f (T.spaceChart a.1 (DualModel.leg a.2 u))).2.2 - level top)
  have hd : ∀ u ∈ Icc (cut a) (far a), HasDerivAt φ (outward top *
      (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
        (deriv (DualModel.leg a.2) u)).2.2) u := fun u hu => by
    have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1, (h.cut_mem a hm).1], by linarith [hu.2]⟩
    have hD := hasDerivAt_leg_image ((spaceChart_differentiable h.regular h.positive_map
      (t := a.1) (leg_mem_smoothSet a.2 hu')).1.differentiableAt (by simp))
    exact ((hasFDerivAt_snd.comp_hasDerivAt u
      (hasFDerivAt_snd.comp_hasDerivAt u hD)).sub_const (level top)).const_mul _
  have hcont : ContinuousOn φ (Icc (cut a) (far a)) := fun u hu =>
    (hd u hu).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc (cut a) (far a)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hd u (Ioo_subset_Icc_self hu)).deriv]
    exact hpos u (Ioo_subset_Icc_self hu)
  have e₀ : φ (cut a) = 0 := by simp [φ, h0]
  have e₁ : φ (far a) = 1 := by
    simp only [φ, hend, add_sub_cancel_left]
    cases top <;> simp [outward]
  have himg : φ '' Ico (cut a) (far a) = Ico (φ (cut a)) (φ (far a)) := by
    refine Subset.antisymm ?_ (intermediate_value_Ico hlt.le hcont)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.2 hlt.le) (Ico_subset_Icc_self hu) hu.1,
      hmono (Ico_subset_Icc_self hu) (right_mem_Icc.2 hlt.le) hu.2⟩
  rw [himg, e₀, e₁]

/-- Beyond its cut a leg has the velocity and the framing of the line through its mark. -/
theorem exists_band {a : Fin T.card × Fin 4} (hm : T.mate a = none) :
    ∃ top, ∃ p ∈ (if top then B else A).pts,
      p.2.2.1 = d.obj a ∧ p.2.2.2 = (T.outgoing a == top) ∧ p.2.1 = (1, 0) ∧
      f (T.spaceChart a.1 (DualModel.leg a.2 (cut a))) = (p.1.1, p.1.2, level top) ∧
      ∀ u ∈ Icc (cut a) (far a), ∃ k b' c' : ℝ, 0 < k * outward top ∧ 0 < b' ∧
        deriv (fun u => (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)) u = (0, 0, k) ∧
        fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u) (DualModel.legFraming a.2 u) =
          (b', 0, c') ∧
        ((f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)).1 = p.1.1 ∧
        ((f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)).2.1 = p.1.2 := by
  obtain ⟨hlt, hfar⟩ := hc.lt_far a hm
  obtain ⟨top, p, hp, hcol, hdir, hpt, hvec, -⟩ := h.free_end a hm
  obtain ⟨-, hpos⟩ := hc.rising a hm top (by rw [hpt])
  refine ⟨top, p, hp, hcol, hdir, hvec, hpt, fun u hu => ?_⟩
  obtain ⟨e₁, e₂, hX, hY⟩ := hc.band a hm u hu
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1, (h.cut_mem a hm).1], by linarith [hu.2]⟩
  have hd := hasDerivAt_leg_image ((spaceChart_differentiable h.regular h.positive_map
    (t := a.1) (leg_mem_smoothSet a.2 hu')).1.differentiableAt (by simp))
  set v := fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u) (deriv (DualModel.leg a.2) u)
  have huniq : UniqueDiffWithinAt ℝ (Icc (cut a) (far a)) u := uniqueDiffOn_Icc hlt u hu
  refine ⟨v.2.2, _, _, by rw [mul_comm]; exact hpos u hu, hX, hd.deriv.trans ?_,
    Prod.ext rfl (Prod.ext hY rfl), e₁.trans (by rw [hpt]), e₂.trans (by rw [hpt])⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact huniq.eq_deriv _ (hasFDerivAt_fst.comp_hasDerivAt u hd).hasDerivWithinAt
      ((hasDerivWithinAt_const u _ _).congr (fun w hw => (hc.band a hm w hw).1) e₁)
  · exact huniq.eq_deriv _
      (hasFDerivAt_fst.comp_hasDerivAt u
        (hasFDerivAt_snd.comp_hasDerivAt u hd)).hasDerivWithinAt
      ((hasDerivWithinAt_const u _ _).congr (fun w hw => (hc.band a hm w hw).2.1) e₂)

/-- The lines in the column over the marks are legs beyond the cuts. -/
theorem mem_band_of_mem_cylinder {top : Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((if top then B else A).cylinder.map (shift (outward top))).1)
    (hslab : z.1 ∈ columnSlab) :
    z ∈ ⋃ (a) (_ : T.mate a = none), legPoints (f ∘ T.spaceChart a.1) a.2
        (outward (T.outgoing a)) (d.obj a) (Ico (cut a) (far a)) := by
  obtain ⟨-, ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ := hz
  simp only [fderiv_verticalShift, ContinuousLinearMap.id_apply, shift] at hslab ⊢
  obtain ⟨a, hm, hpa⟩ := h.covered top p hp
  obtain ⟨top', p', hp', hcol, hdir, hvec, hpt, hu⟩ := h.exists_band hc hm
  rw [hpa] at hpt
  have e₁ : p.1 = p'.1 :=
    Prod.ext (congrArg (fun z => z.1) hpt) (congrArg (fun z => z.2.1) hpt)
  have et : top = top' := by
    have e₂ : level top = level top' := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpt
    clear * - e₂
    cases top <;> cases top' <;> simp [level] at e₂ ⊢
  subst et
  obtain rfl := (if top then B else A).position_injective p hp p' hp' e₁
  have hs : outward top * (t + outward top - level top) ∈ Ico (0 : ℝ) 1 := by
    have h2 : t + outward top ∈ Ioo (-1 : ℝ) 2 := hslab.2
    cases top <;> simp [outward, level] at h2 ⊢ <;> constructor <;>
      linarith [ht.1, ht.2, h2.1, h2.2]
  rw [← h.height_band hc hm (by rw [hpa])] at hs
  obtain ⟨u, hu', he⟩ := hs
  obtain ⟨k, b', c', hk, hb', hv, hn, e₃, e₄⟩ := hu u (Ico_subset_Icc_self hu')
  refine mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨hm, u, hu', ?_⟩⟩
  have hz' : (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u) =
      (p.1.1, p.1.2, t + outward top) := by
    refine Prod.ext e₃ (Prod.ext e₄ ?_)
    have := mul_left_cancel₀ (outward_ne_zero top) he
    simp only [Function.comp_apply]
    linarith
  have hk₀ : k ≠ 0 := fun e => by simp [e] at hk
  have hco : outward p.2.2.2 = outward (T.outgoing a) * outward top := by
    rw [hdir]
    cases T.outgoing a <;> cases top <;> simp [outward]
  refine ⟨x * outward top / k, ?_, y / b', div_pos hy hb', (w - y / b' * c') / k, ?_⟩
  · rw [show x * outward top / k = x * (k * outward top) / (k * k) by field_simp]
    exact div_pos (mul_pos hx hk) (mul_self_pos.2 hk₀)
  · simp only [Function.comp_apply] at hz' hv hn ⊢
    rw [hz', hv, hn, hvec, hco, hcol]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only
      field_simp
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> field_simp
      ring

/-- The legs beyond the cuts are lines in the column over the marks. -/
theorem mem_cylinder_of_mem_band {a : Fin T.card × Fin 4} (hm : T.mate a = none)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ legPoints (f ∘ T.spaceChart a.1) a.2 (outward (T.outgoing a)) (d.obj a)
      (Ico (cut a) (far a))) :
    z ∈ {z ∈ (A.cylinder.map (shift (-1))).1 ∪ (B.cylinder.map (shift 1)).1 |
      z.1 ∈ columnSlab} := by
  have hsq : ∀ b, outward b ^ 2 = 1 := fun b => by cases b <;> simp [outward]
  have hop : ∀ top, ∀ p ∈ (if top then B else A).pts, ∀ t ∈ Ico (0 : ℝ) 1,
      ((p.1.1, p.1.2, level top + outward top * t) : ℝ × ℝ × ℝ) ∈ columnSlab := by
    intro top p hp t ht
    obtain ⟨hx, hy⟩ := (if top then B else A).mem_openSquare p hp
    refine ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩, ?_⟩
    cases top <;> simp [level, outward] <;> constructor <;> linarith [ht.1, ht.2]
  obtain ⟨u, hu, a₀, ha, b, hb, e, rfl⟩ := hz
  obtain ⟨top, p, hp, hcol, hdir, hvec, hpt, hall⟩ := h.exists_band hc hm
  obtain ⟨k, b', c', hk, hb', hv, hn, e₃, e₄⟩ := hall u (Ico_subset_Icc_self hu)
  have hh := (h.height_band hc hm (top := top) (by rw [hpt])).subset (mem_image_of_mem _ hu)
  set t₀ := outward top * ((f (T.spaceChart a.1 (DualModel.leg a.2 u))).2.2 - level top)
  have hz' : (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u) =
      (p.1.1, p.1.2, level top + outward top * t₀) := by
    refine Prod.ext e₃ (Prod.ext e₄ ?_)
    simp only [t₀, ← mul_assoc, ← pow_two, hsq, one_mul, add_sub_cancel, comp_apply]
  refine ⟨?_, ?_⟩
  · have hco : outward p.2.2.2 = outward (T.outgoing a) * outward top := by
      rw [hdir]
      cases T.outgoing a <;> cases top <;> simp [outward]
    have hmem : ((p.1.1, p.1.2, level top + outward top * t₀ - outward top),
        (0, 0, a₀ * (k * outward top) * outward p.2.2.2),
        (b * b' * p.2.1.1, b * b' * p.2.1.2, b * c' + e * k), p.2.2.1) ∈
          (if top then B else A).cylinder.1 := by
      refine ⟨p, hp, level top + outward top * t₀ - outward top, ?_, a₀ * (k * outward top),
        mul_pos ha hk, b * b', mul_pos hb hb', b * c' + e * k, rfl⟩
      cases top <;> simp [level, outward] <;> constructor <;> linarith [hh.1, hh.2]
    have himg : ((f ∘ T.spaceChart a.1) (DualModel.leg a.2 u),
        (a₀ * outward (T.outgoing a)) •
          deriv (fun u => (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)) u,
        b • fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)
            (DualModel.legFraming a.2 u) +
          e • deriv (fun u => (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u)) u, d.obj a) ∈
        ((if top then B else A).cylinder.map (shift (outward top))).1 := by
      refine ⟨_, hmem, ?_⟩
      simp only [fderiv_verticalShift, ContinuousLinearMap.id_apply, shift]
      rw [hz', hv, hn, hvec, hcol, hco]
      refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext (by simp) rfl))
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      linear_combination (a₀ * k * outward (T.outgoing a)) * hsq top
    cases top
    · exact Or.inl himg
    · exact Or.inr himg
  · show (f ∘ T.spaceChart a.1) (DualModel.leg a.2 u) ∈ columnSlab
    rw [hz']
    exact hop top p hp t₀ hh

/-- The coloured points of the lines in the column are those of the legs beyond the cuts. -/
theorem cylinders_eq :
    {z ∈ (A.cylinder.map (shift (-1))).1 ∪ (B.cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} =
      ⋃ (a) (_ : T.mate a = none), legPoints (f ∘ T.spaceChart a.1) a.2
        (outward (T.outgoing a)) (d.obj a) (Ico (cut a) (far a)) := by
  refine Subset.antisymm ?_ (iUnion_subset fun a => iUnion_subset fun hm z hz =>
    h.mem_cylinder_of_mem_band hc hm hz)
  rintro z ⟨hz | hz, hslab⟩
  · exact h.mem_band_of_mem_cylinder hc (top := false) (by simpa [outward] using hz) hslab
  · exact h.mem_band_of_mem_cylinder hc (top := true) (by simpa [outward] using hz) hslab

omit hc in
/-- The points of the drawing lie in the slab of the column. -/
theorem strand_mem_columnSlab (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h.strand r s ∈ columnSlab := by
  obtain ⟨c, u, hu, hle, he, -, -⟩ := h.exists_point r hs
  rw [he]
  by_cases hfree : T.mate c = none ∧ u = cut c
  · obtain ⟨top, p, hp, -, -, hpt, -⟩ := h.free_end c hfree.1
    rw [hfree.2, hpt]
    obtain ⟨hx, hy⟩ := (if top then B else A).mem_openSquare p hp
    exact ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩,
      by cases top <;> simp [level]⟩
  · obtain ⟨⟨hx, hy⟩, hz⟩ := h.leg_mem c u hu fun hm =>
      lt_of_le_of_ne (hle hm) fun e => hfree ⟨hm, e⟩
    exact ⟨⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩,
      by linarith [hz.1], by linarith [hz.2]⟩

variable [RightRigidCategory C]

/-- **The dual graph in space.** -/
theorem spaceFigure_eq {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hgs : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) :
    d.spaceFigure =
      d.freeTail far ⊔ Figure.map g (RT.drawingColumn A B h.drawing.figure) := by
  have hg : Differentiable ℝ g := hgs.differentiable (by simp)
  have hcomp : ∀ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, g ∘ (f ∘ Φ) = Φ := fun Φ =>
    funext fun x => hgf (Φ x)
  have hdiff : ∀ c : Fin T.card × Fin 4, ∀ u ∈ Ico (0 : ℝ) 1,
      DifferentiableAt ℝ (T.spaceChart c.1) (DualModel.leg c.2 u) ∧
        DifferentiableAt ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u) := fun c u hu =>
    ⟨(h.regular.smooth_chart c.1 _ (leg_mem_smoothSet c.2 hu)).self_of_nhds.differentiableAt
      (by simp), (spaceChart_differentiable h.regular h.positive_map
        (leg_mem_smoothSet c.2 hu)).1.differentiableAt (by simp)⟩
  have hsew : ∀ a b, T.mate a = some b → DifferentiableAt ℝ (T.spaceSew a b) 0 ∧
      DifferentiableAt ℝ (f ∘ T.spaceSew a b) 0 := fun a b hm =>
    ⟨(h.regular.smooth_sew a b hm).self_of_nhds.differentiableAt (by simp),
      ((h.positive_map.contDiffOn.contDiffAt univ_mem).comp 0
        (h.regular.smooth_sew a b hm).self_of_nhds).differentiableAt (by simp)⟩
  have hdc : (RT.drawingColumn A B h.drawing.figure).1 =
      h.drawing.strandFigure ∪ ⋃ (a) (_ : T.mate a = none), legPoints (f ∘ T.spaceChart a.1) a.2
        (outward (T.outgoing a)) (d.obj a) (Ico (cut a) (far a)) := by
    rw [← h.cylinders_eq hc]
    ext z
    simp only [RT.drawingColumn, Diagram.figure, mem_ofPred_eq, mem_union]
    refine ⟨by tauto, ?_⟩
    rintro (hz | ⟨hz | hz, hs⟩)
    · obtain ⟨r, s, hs, _, _, _, _, _, rfl⟩ := id hz
      exact ⟨Or.inl (Or.inr hz), h.strand_mem_columnSlab r hs⟩
    · exact ⟨Or.inl (Or.inl hz), hs⟩
    · exact ⟨Or.inr hz, hs⟩
  refine Prod.ext ?_ ?_
  · show d.spaceFigure.1 = (d.freeTail far).1 ∪ _ '' (RT.drawingColumn A B h.drawing.figure).1
    rw [hdc, h.strandFigure_drawing, image_union, image_union, image_iUnion, image_iUnion]
    simp only [image_iUnion]
    have e₁ : ∀ (c : Fin T.card × Fin 4) (S : Set ℝ), S ⊆ Ico 0 1 →
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
            (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
            legPoints (f ∘ T.spaceChart c.1) c.2 (outward (T.outgoing c)) (d.obj c) S =
          legPoints (T.spaceChart c.1) c.2 (outward (T.outgoing c)) (d.obj c) S := fun c S hS => by
      rw [image_legPoints (fun u hu => (hdiff c u (hS hu)).2) hg, hcomp]
    have e₂ : ∀ a b, T.mate a = some b ∧ T.outgoing a = true →
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
            (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
            crossPoints (f ∘ T.spaceSew a b) (d.obj a) =
          crossPoints (T.spaceSew a b) (d.obj a) := fun a b hm => by
      rw [image_crossPoints (hsew a b hm.1).2 hg, hcomp]
    have e₃ : d.spaceFigure.1 =
        (⋃ c : Fin T.card × Fin 4, legPoints (T.spaceChart c.1) c.2 (outward (T.outgoing c))
          (d.obj c) (Ico 0 1)) ∪
        ⋃ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
          crossPoints (T.spaceSew a b) (d.obj a) := by
      simp only [DualData.spaceFigure, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion]
      refine congrArg₂ _ ?_ (iUnion_congr fun a => iUnion_congr fun b => iUnion_congr fun hm =>
        fst_map_crossFigure (hsew a b hm.1).1)
      rw [iUnion_prod']
      exact iUnion_congr fun t => fst_map_pieceFigure fun j u hu => (hdiff (t, j) u hu).1
    have hband : ∀ a, T.mate a = none → Ico (cut a) (far a) ⊆ Ico 0 1 := fun a hm u hu =>
      ⟨by linarith [hu.1, (h.cut_mem a hm).1], by linarith [hu.2, (hc.lt_far a hm).2]⟩
    rw [e₃, iUnion_congr fun c => e₁ c {u ∈ Ico (0 : ℝ) 1 | T.mate c = none → u ≤ cut c}
        fun u hu => hu.1,
      iUnion_congr fun a => iUnion_congr fun b => iUnion_congr fun hm => e₂ a b hm,
      iUnion_congr fun a => iUnion_congr fun hm => e₁ a _ (hband a hm)]
    ext z
    simp only [DualData.freeTail, mem_union, mem_iUnion]
    constructor
    · rintro (⟨c, u, hu, r⟩ | hz)
      · by_cases hle : T.mate c = none → u ≤ cut c
        · exact Or.inr (Or.inl (Or.inl ⟨c, u, ⟨hu, hle⟩, r⟩))
        · obtain ⟨hm, hgt⟩ := Classical.not_imp.1 hle
          by_cases hfar : u < far c
          · exact Or.inr (Or.inr ⟨c, hm, u, ⟨(not_le.1 hgt).le, hfar⟩, r⟩)
          · exact Or.inl ⟨c, hm, u, ⟨not_lt.1 hfar, hu.2⟩, r⟩
      · exact Or.inr (Or.inl (Or.inr hz))
    · rintro (⟨c, hm, u, hu, r⟩ | (⟨c, u, hu, r⟩ | hz) | ⟨c, hm, u, hu, r⟩)
      · exact Or.inl ⟨c, u, ⟨by linarith [hu.1, (hc.lt_far c hm).1, (h.cut_mem c hm).1], hu.2⟩, r⟩
      · exact Or.inl ⟨c, u, hu.1, r⟩
      · exact Or.inr hz
      · exact Or.inl ⟨c, u, hband c hm hu, r⟩
  · have hplaque : ∀ t, g ∘ unitSquare.domRestrict (T.drawnPlaque f t) = T.spaceChart t ∘
        unitSquare.domRestrict fun q =>
          DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2) := fun t =>
      funext fun q => by
        show g (T.drawnPlaque f t q) = _
        rw [← (h.upright t).2.2 q q.2, readSquare, hgf]
        rfl
    have hcp : ∀ t, Arrow.mk (d.colouring.coupon t) = Arrow.mk (d.coupon t) := fun t =>
      Arrow.ext (d.baseColour_eq t false) (d.baseColour_eq t true) (by simp [DualData.colouring])
    simp only [DualData.spaceFigure, DualData.freeTail, Prod.snd_sup, Prod.snd_iSup, sup_eq_union,
      iSup_eq_iUnion, Figure.map, DualModel.crossFigure, image_empty, iUnion_empty, union_empty,
      empty_union, DualModel.pieceFigure, image_singleton, iUnion_singleton_eq_range,
      RT.drawingColumn, Diagram.figure, Diagram.couponFigure, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    exact Prod.ext (hplaque t).symm (hcp t).symm

/-- **The dual graph is the drawing in the column and the tails.** -/
theorem image_spaceFigure {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hgs : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id d.spaceFigure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (d.freeTail far) ⊔
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) g (RT.drawingColumn A B h.drawing.figure) := by
  rw [h.spaceFigure_eq hc hgs hgf]
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · show _ '' (_ ∪ _ '' _) = _ '' _ ∪ _ '' _
    rw [image_union, image_image]
    refine congrArg₂ _ rfl (image_congr fun z _ => ?_)
    simp only [mfderiv_id, mfderiv_eq_fderiv, id_eq]
    rfl
  · constructor
    · rintro ⟨w₀, hw | ⟨w₁, hw, rfl⟩, e, hs⟩
      exacts [Or.inl ⟨w₀, hw, e, hs⟩, Or.inr ⟨w₁, hw, e, hs⟩]
    · rintro (⟨w₀, hw, e, hs⟩ | ⟨w₁, hw, e, hs⟩)
      exacts [⟨w₀, Or.inl hw, e, hs⟩, ⟨_, Or.inr ⟨w₁, hw, rfl⟩, e, hs⟩]

omit h [RightRigidCategory C] in
/-- The tails stay outside the column. -/
theorem freeTail_notMem {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hfg : LeftInverse f g) :
    (∀ z ∈ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (d.freeTail far)).1, z.1 ∉ g '' columnSlab) ∧
      ∀ w ∈ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (d.freeTail far)).2, ∀ q, w.1 q ∉ g '' column := by
  refine ⟨?_, fun w ⟨w₀, hw, _⟩ => absurd hw (notMem_empty _)⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
  obtain ⟨a, hm, hz⟩ := by simpa only [DualData.freeTail, mem_iUnion] using hz
  obtain ⟨u, hu, he⟩ := fst_mem_of_mem_ribbonSet hz
  refine hc.tail a hm u hu ?_
  rw [show f (T.spaceChart a.1 (DualModel.leg a.2 u)) = f z.1 from congrArg f he,
    show z.1 = g p from e.symm, hfg p]
  exact hp

end IsDrawnBy

end DefectTQFT.TetraSystem

end
