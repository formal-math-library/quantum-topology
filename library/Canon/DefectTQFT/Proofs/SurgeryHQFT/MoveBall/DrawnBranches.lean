/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteRegular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnPoints
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches

/-!
# Branches of a drawn system

A stretch of a leg along which the read height is strictly monotone is a branch of the drawing,
pointing up when the leg rises and is outgoing or falls and is incoming.  Branches cover the
drawing between two heights when they cover the points of the legs there.

## Main definitions

* `DefectTQFT.TetraSystem.legHeight`: the read height along a leg.
* `DefectTQFT.TetraSystem.IsDrawnBy.legBranch`: the branch.

## Main results

* `DefectTQFT.TetraSystem.IsDrawnBy.strand_readParam`: the drawing at the point of a leg.
* `DefectTQFT.TetraSystem.IsDrawnBy.sign_legBranch`: the direction of a branch.
* `DefectTQFT.TetraSystem.IsDrawnBy.isCoveredBy_drawing`: covering, read on the legs.
* `DefectTQFT.TetraSystem.IsDrawnBy.isFramedToViewer_drawing`: the framings.
* `DefectTQFT.TetraSystem.IsDrawnBy.hasSlabValue_coupon_drawing`: the slab of a coupon.
-/

open Set Function CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat
open scoped ContDiff
open RibbonGraphB

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {K : Set (ℝ × ℝ × ℝ)} (T : TetraSystem K (Subtype.val ⁻¹' frontier K))
  (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) {cut : Fin T.card × Fin 4 → ℝ}

/-- The read height along a leg. -/
def legHeight (c : Fin T.card × Fin 4) (u : ℝ) : ℝ :=
  (f (T.spaceChart c.1 (DualModel.leg c.2 u))).2.2

variable {T f} {C : Type u} [Category.{v} C] [MonoidalCategory C] {d : T.DualData C}
  {A B : Boundary C}

/-- The time on its ribbon of a point of a leg is affine and runs with the direction. -/
theorem readParam_affine (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1)
    (c : Fin T.card × Fin 4) : ∃ k l : ℝ, 0 < k * outward (T.outgoing c) ∧
      ∀ u, T.readParam cut c u = k * u + l := by
  cases hm : T.mate c with
  | none =>
    have hc := (hcut c hm).1
    cases ho : T.outgoing c
    · exact ⟨-(cut c)⁻¹, 1, by simp [outward, hc], fun u => by
        simp only [readParam, hm, Option.elim, ho, Bool.false_eq_true, if_false]
        ring⟩
    · exact ⟨(cut c)⁻¹, 0, by simp [outward, hc], fun u => by
        simp only [readParam, hm, Option.elim, ho, if_true]
        ring⟩
  | some b =>
    cases ho : T.outgoing c
    · exact ⟨-(1 / 2), 1, by simp [outward], fun u => by
        simp only [readParam, hm, Option.elim, ho, Bool.false_eq_true, if_false]
        ring⟩
    · exact ⟨1 / 2, 0, by simp [outward], fun u => by
        simp only [readParam, hm, Option.elim, ho, if_true]
        ring⟩

namespace IsDrawnBy

variable (h : T.IsDrawnBy f cut d A B)
include h

/-- **The drawing at every point of a leg**, the common face included. -/
theorem strand_readParam (c : Fin T.card × Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hle : T.mate c = none → u ≤ cut c) :
    T.readParam cut c u ∈ Icc (0 : ℝ) 1 ∧
      h.strand (T.arcEquiv (T.arcOf c)) (T.readParam cut c u) =
        f (T.spaceChart c.1 (DualModel.leg c.2 u)) := by
  rcases hu.2.lt_or_eq with hlt | rfl
  · obtain ⟨hs, he, -⟩ := h.drawing_at_leg c ⟨hu.1, hlt⟩ hle
    exact ⟨hs, he⟩
  cases hm : T.mate c with
  | none => exact absurd (hle hm) (not_le.2 (h.cut_mem c hm).2)
  | some b =>
    have hend : ∀ a : Fin T.card × Fin 4, T.spaceChart a.1 (DualModel.leg a.2 1) =
        (T.cell a.1 (stdSimplex.map a.2.succAbove triangleCentre) : ℝ × ℝ × ℝ) := fun a => by
      rw [← T.chart_inward_zero, leg_eq_inward (by norm_num : (4 : ℝ) / 5 ≤ 1)]
      simp [spaceChart]
    have hpar : T.readParam cut c 1 = 1 / 2 := by
      simp only [readParam, hm, Option.elim]
      split <;> norm_num
    have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [hpar]
    refine ⟨hs, ?_⟩
    cases ho : T.outgoing c
    · have hnc : ¬ T.IsArc c := by simp [IsArc, ho, hm]
      refine (h.strand_eq _ hs).trans ?_
      rw [Equiv.symm_apply_apply, T.arcOf_val_of_not hnc hm]
      simp only [readStrand, T.mate_symm c b hm, Option.elim, le_refl, if_true]
      norm_num
      rw [hend b, hend c, T.cell_face c b hm triangleCentre]
    · refine (h.strand_eq _ hs).trans ?_
      rw [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inl ho)]
      simp only [readStrand, hm, Option.elim, le_refl, if_true]
      norm_num

/-- The velocity of the height at a point of a leg. -/
theorem exists_deriv_height (c : Fin T.card × Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hle : T.mate c = none → u ≤ cut c) : ∃ k : ℝ, 0 < k * outward (T.outgoing c) ∧
      (deriv (h.strand (T.arcEquiv (T.arcOf c))) (T.readParam cut c u)).2.2 =
        k * deriv (T.legHeight f c) u := by
  obtain ⟨-, -, k, hk, hd, -⟩ := h.drawing_at_leg c hu hle
  refine ⟨k, hk, ?_⟩
  have hdiff : DifferentiableAt ℝ (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u :=
    (hasDerivAt_leg_image ((spaceChart_differentiable h.regular h.positive_map
      (leg_mem_smoothSet c.2 hu)).1.differentiableAt (by simp))).differentiableAt
  have hz : HasDerivAt (T.legHeight f c)
      (deriv (fun u => (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)) u).2.2 u :=
    (hasFDerivAt_snd.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u hdiff.hasDerivAt) :)
  rw [hd, hz.deriv]
  rfl

variable [RightRigidCategory C]

/-- The drawing is framed to the viewer. -/
theorem isFramedToViewer_drawing : h.drawing.IsFramedToViewer := by
  intro r s hs e
  have h₀ := h.framing_depth r hs (by
    rw [DefectTQFT.FRS.im_depthCoord, sub_eq_zero]
    exact e)
  refine lt_of_lt_of_eq h₀ ?_
  rw [DefectTQFT.FRS.re_depthCoord]
  simp only [Diagram.viewerPart, drawing]
  ring

variable (c : Fin T.card × Fin 4) {u₀ u₁ : ℝ} (h01 : u₀ < u₁) (h₀ : 0 ≤ u₀) (h₁ : u₁ ≤ 1)
  (hle : T.mate c = none → u₁ ≤ cut c) (up : Bool)
  (hd : ∀ u ∈ Ioo u₀ u₁, 0 < outward up * deriv (T.legHeight f c) u)

/-- **A monotone stretch of a leg as a branch.** -/
def legBranch : h.drawing.Branch where
  ribbon := T.arcEquiv (T.arcOf c)
  start := T.readParam cut c (if T.outgoing c then u₀ else u₁)
  stop := T.readParam cut c (if T.outgoing c then u₁ else u₀)
  start_lt_stop := by
    obtain ⟨k, l, hk, hkl⟩ := readParam_affine (cut := cut) h.cut_mem c
    rw [hkl, hkl]
    cases ho : T.outgoing c <;> simp [ho, outward] at hk ⊢ <;> nlinarith
  subset := by
    have hmem : ∀ u ∈ Icc u₀ u₁, T.readParam cut c u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      (h.strand_readParam c ⟨h₀.trans hu.1, hu.2.trans h₁⟩ fun hm => hu.2.trans (hle hm)).1
    exact Icc_subset_Icc (hmem _ (by split <;> simp [h01.le])).1
      (hmem _ (by split <;> simp [h01.le])).2
  up := up == T.outgoing c
  height_deriv s hs := by
    obtain ⟨k, l, hk, hkl⟩ := readParam_affine (cut := cut) h.cut_mem c
    have hk₀ : k ≠ 0 := fun e => by simp [e] at hk
    set u := (s - l) / k with hu
    have hsu : s = T.readParam cut c u := by rw [hkl, hu]; field_simp; ring
    have huI : u ∈ Ioo u₀ u₁ := by
      rw [hkl, hkl] at hs
      cases ho : T.outgoing c <;> simp [ho, outward] at hk hs
      · rw [hu, mem_Ioo, lt_div_iff_of_neg hk, div_lt_iff_of_neg hk]
        constructor <;> nlinarith [hs.1, hs.2]
      · rw [hu, mem_Ioo, lt_div_iff₀ hk, div_lt_iff₀ hk]
        constructor <;> nlinarith [hs.1, hs.2]
    obtain ⟨k', hk', e⟩ := h.exists_deriv_height c
      ⟨h₀.trans huI.1.le, lt_of_lt_of_le huI.2 h₁⟩ fun hm => huI.2.le.trans (hle hm)
    show 0 < outward (up == T.outgoing c) *
      (deriv (h.strand (T.arcEquiv (T.arcOf c))) s).2.2
    rw [hsu, e]
    have := hd u huI
    cases up <;> cases ho : T.outgoing c <;> simp [ho, outward] at hk' this ⊢ <;> nlinarith

theorem legBranch_ribbon :
    (h.legBranch c h01 h₀ h₁ hle up hd).ribbon = T.arcEquiv (T.arcOf c) :=
  rfl

/-- A branch rises or falls as its stretch does, relative to the direction. -/
theorem sign_legBranch : (h.legBranch c h01 h₀ h₁ hle up hd).sign = (up == T.outgoing c) := by
  show (if (up == T.outgoing c) = true then true else !true) = _
  cases up == T.outgoing c <;> rfl

/-- A branch has the colour of its face. -/
theorem colour_legBranch :
    h.drawing.colouring.ribbon (h.legBranch c h01 h₀ h₁ hle up hd).ribbon = d.obj c :=
  (congrArg (fun z : T.Arc => d.obj z.1) (T.arcEquiv.symm_apply_apply _)).trans (d.obj_arcOf c)

/-- A stretch from its coupon of an incoming leg ends at the end of the ribbon. -/
theorem stop_legBranch_of_incoming (ho : T.outgoing c = false) (h0 : u₀ = 0) :
    (h.legBranch c h01 h₀ h₁ hle up hd).stop = 1 := by
  show T.readParam cut c (if T.outgoing c then u₁ else u₀) = 1
  simp only [readParam, ho, h0, Bool.false_eq_true, if_false]
  cases T.mate c <;> simp

/-- A stretch from its coupon of an outgoing leg starts at the start of the ribbon. -/
theorem start_legBranch_of_outgoing (ho : T.outgoing c = true) (h0 : u₀ = 0) :
    (h.legBranch c h01 h₀ h₁ hle up hd).start = 0 := by
  show T.readParam cut c (if T.outgoing c then u₀ else u₁) = 0
  simp only [readParam, ho, h0, if_true]
  cases T.mate c <;> simp

/-- The times of a branch are those of the points of its stretch. -/
theorem mem_legBranch_iff {s : ℝ} :
    s ∈ Icc (h.legBranch c h01 h₀ h₁ hle up hd).start (h.legBranch c h01 h₀ h₁ hle up hd).stop ↔
      ∃ u ∈ Icc u₀ u₁, s = T.readParam cut c u := by
  obtain ⟨k, l, hk, hkl⟩ := readParam_affine (cut := cut) h.cut_mem c
  show s ∈ Icc (T.readParam cut c _) (T.readParam cut c _) ↔ _
  simp only [hkl]
  have hk₀ : k ≠ 0 := fun e => by simp [e] at hk
  constructor
  · intro hs
    refine ⟨(s - l) / k, ?_, by field_simp; ring⟩
    cases ho : T.outgoing c <;> simp [ho, outward] at hk hs
    · rw [mem_Icc, le_div_iff_of_neg hk, div_le_iff_of_neg hk]
      constructor <;> nlinarith [hs.1, hs.2]
    · rw [mem_Icc, le_div_iff₀ hk, div_le_iff₀ hk]
      constructor <;> nlinarith [hs.1, hs.2]
  · rintro ⟨u, hu, rfl⟩
    cases ho : T.outgoing c <;> simp [ho, outward] at hk ⊢
    · constructor <;> nlinarith [hu.1, hu.2]
    · constructor <;> nlinarith [hu.1, hu.2]

/-- The height of a branch is that of the leg. -/
theorem height_legBranch {u : ℝ} (hu : u ∈ Icc u₀ u₁) :
    (h.legBranch c h01 h₀ h₁ hle up hd).height (T.readParam cut c u) = T.legHeight f c u :=
  congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (h.strand_readParam c ⟨h₀.trans hu.1, hu.2.trans h₁⟩
    fun hm => hu.2.trans (hle hm)).2

/-- The least height of a branch. -/
theorem bottom_legBranch : (h.legBranch c h01 h₀ h₁ hle up hd).bottom =
    T.legHeight f c (if up then u₀ else u₁) := by
  refine Eq.trans ?_ (h.height_legBranch c h01 h₀ h₁ hle up hd
    (u := if up then u₀ else u₁) (by split <;> simp [h01.le]))
  show Diagram.Branch.height _ (if (up == T.outgoing c) = true then T.readParam cut c _ else
    T.readParam cut c _) = _
  cases up <;> cases T.outgoing c <;> rfl

/-- The greatest height of a branch. -/
theorem top_legBranch : (h.legBranch c h01 h₀ h₁ hle up hd).top =
    T.legHeight f c (if up then u₁ else u₀) := by
  refine Eq.trans ?_ (h.height_legBranch c h01 h₀ h₁ hle up hd
    (u := if up then u₁ else u₀) (by split <;> simp [h01.le]))
  show Diagram.Branch.height _ (if (up == T.outgoing c) = true then T.readParam cut c _ else
    T.readParam cut c _) = _
  cases up <;> cases T.outgoing c <;> rfl

/-- A branch crosses the height of a point of its stretch short of the face where the leg rises or
falls as the stretch does, the ends included. -/
theorem crosses_legBranch {u : ℝ} (hu : u ∈ Icc u₀ u₁) (hu₁ : u < 1)
    (hpos : 0 < outward up * deriv (T.legHeight f c) u) :
    (h.legBranch c h01 h₀ h₁ hle up hd).Crosses (T.legHeight f c u) := by
  set β := h.legBranch c h01 h₀ h₁ hle up hd with hβ
  have hs : T.readParam cut c u ∈ Icc β.start β.stop :=
    (h.mem_legBranch_iff c h01 h₀ h₁ hle up hd).2 ⟨u, hu, rfl⟩
  have he : β.height (T.readParam cut c u) = T.legHeight f c u :=
    h.height_legBranch c h01 h₀ h₁ hle up hd hu
  refine ⟨⟨_, hs, he⟩, fun s hs' e => ?_⟩
  rw [β.injOn hs' hs (e.trans he.symm)]
  obtain ⟨k, hk, e'⟩ := h.exists_deriv_height c ⟨h₀.trans hu.1, hu₁⟩ fun hm => hu.2.trans (hle hm)
  show 0 < outward (up == T.outgoing c) *
    (deriv (h.strand (T.arcEquiv (T.arcOf c))) _).2.2
  rw [e']
  cases up <;> cases ho : T.outgoing c <;> simp [ho, outward] at hk hpos ⊢ <;> nlinarith

omit c h01 h₀ h₁ hle up hd in
/-- Ribbons run upwards through the coupons. -/
theorem legs_drawing (t : Fin h.drawing.graph.coupons) (r : Fin h.drawing.graph.ribbons)
    (e top : Bool) (hm : (r, e) ∈ h.drawing.graph.legs t top) :
    e = !top ∧ h.drawing.graph.dir r = true := by
  obtain ⟨i, hi⟩ := T.mem_legs_iff.1 hm
  exact ⟨congrArg Prod.snd hi, rfl⟩

omit c h01 h₀ h₁ hle up hd in
/-- The height of a coupon is between those of two corners. -/
theorem plaque_height_mem (t : Fin h.drawing.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (h.drawing.plaque t q).2.2 ∈
      Icc (T.readSquare f t (0, 0)).2.2 (T.readSquare f t (1, 1)).2.2 := by
  have hlt := (h.upright t).2.1
  obtain ⟨h₀, h₁⟩ := hq.2
  show _ + _ ∈ Icc _ _
  constructor <;> nlinarith

omit c h01 h₀ h₁ hle up hd in
/-- **Covering, read on the legs.** -/
theorem isCoveredBy_drawing {a b : ℝ} {ι : Type*} (β : ι → h.drawing.Branch)
    (hcov : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, (T.mate c = none → u ≤ cut c) →
      T.legHeight f c u ∈ Icc a b → ∃ i, (β i).ribbon = T.arcEquiv (T.arcOf c) ∧
        T.readParam cut c u ∈ Icc (β i).start (β i).stop) :
    h.drawing.IsCoveredBy a b β := by
  intro r s hs hz
  obtain ⟨c, u, hu, hle, he, hr, hsc⟩ := h.exists_point r hs
  have hz' : T.legHeight f c u ∈ Icc a b := by
    rw [legHeight, ← he]
    exact hz
  obtain ⟨i, hi, hi'⟩ := hcov c u hu hle hz'
  exact ⟨i, hi.trans hr.symm, hsc ▸ hi'⟩

omit c h01 h₀ h₁ hle up hd in
variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} in
/-- **The slab of a coupon of the drawing**, to which the two outer branches below it lead, in
the colours of its faces. -/
theorem hasSlabValue_coupon_drawing {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
    {z z' : ℝ} {n m : ℕ} {γ : Fin n → h.drawing.Branch} {γ' : Fin m → h.drawing.Branch}
    (hP : h.drawing.IsRowOf z γ) (hQ : h.drawing.IsRowOf z' γ') (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (h.drawing.strand r s).2.2 ∈ Icc z z' →
      (deriv (h.drawing.strand r) s).2.2 ≠ 0)
    (t : Fin T.card) (hlow : z < (T.readSquare f t (0, 0)).2.2)
    (hhigh : (T.readSquare f t (1, 1)).2.2 < z')
    (honly : ∀ t', t' ≠ t → (T.readSquare f t' (1, 1)).2.2 < z ∨
      z' < (T.readSquare f t' (0, 0)).2.2)
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : a₀ ⊗ a₁ ⟶ b₀ ⊗ b₁)
    (hg : Arrow.mk g = Arrow.mk (d.coupon t))
    (ha₀ : d.obj (t, T.port t false 0) = a₀) (ha₁ : d.obj (t, T.port t false 1) = a₁)
    (hb₀ : d.obj (t, T.port t true 0) = b₀) (hb₁ : d.obj (t, T.port t true 1) = b₁)
    (hp : hP.row.word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (hq : hQ.row.word = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ i : Fin n, i.1 = Lc.length ∨ i.1 = Lc.length + 1 →
      (∃ k, (γ i).ribbon = T.arcEquiv (T.arcOf (t, T.port t false k))) ∧ ((γ i).stop = 1 ∨
        ∃ β : h.drawing.Branch, β.ribbon = (γ i).ribbon ∧ β.stop = 1 ∧
          ∃ c ∈ Icc (γ i).start (γ i).stop,
            c ∈ Icc β.start β.stop ∧ (γ i).height c ∈ Icc z z')) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [(a₀, true), (a₁, true)] Rc).hom ≫
        ((tensorListIso signedObj [(a₀, true), (a₁, true)]).inv ≫ g ≫
          (tensorListIso signedObj [(b₀, true), (b₁, true)]).hom) ▷ listObj signedObj Rc ≫
        (appIso signedObj [(b₀, true), (b₁, true)] Rc).inv) ≫ (castIso signedObj hq).inv) := by
  have hin : ∀ q ∈ unitSquare, (h.drawing.plaque t q).2.2 ∈ Ioo z z' := fun q hq => by
    obtain ⟨h₁, h₂⟩ := h.plaque_height_mem t hq
    exact ⟨hlow.trans_le h₁, h₂.trans_lt hhigh⟩
  refine Diagram.hasSlabValue_coupon_of_branches hP hQ hlt hW hmono (c₀ := t) (h.legs_drawing t)
    hin (fun t' q hq hz => by_contra fun hne => ?_)
    (Mc := [(a₀, true), (a₁, true)]) (Mc' := [(b₀, true), (b₁, true)]) g ?_ (fun top => ?_)
    (by simp) hp hq
    fun i hi => ?_
  · obtain ⟨h₁, h₂⟩ := h.plaque_height_mem t' hq
    rcases honly t' hne with h' | h' <;> linarith [hz.1, hz.2]
  · refine hg.trans ?_
    show _ = Arrow.mk (eqToHom (d.baseColour_eq t false) ≫ d.coupon t ≫
      eqToHom (d.baseColour_eq t true).symm)
    refine Arrow.ext (d.baseColour_eq t false).symm (d.baseColour_eq t true).symm ?_
    simp
  · have hcol : ∀ c, d.colouring.ribbon (T.arcEquiv (T.arcOf c)) = d.obj c := fun c =>
      (congrArg (fun x : T.Arc => d.obj x.1) (T.arcEquiv.symm_apply_apply _)).trans (d.obj_arcOf c)
    show List.map (fun p => (d.colouring.ribbon p.1, true)) [T.baseAt t top 0, T.baseAt t top 1] = _
    simp only [List.map_cons, List.map_nil, TetraSystem.baseAt, hcol]
    cases top <;> simp [ha₀, ha₁, hb₀, hb₁]
  · obtain ⟨⟨k, hk⟩, hs⟩ := hend i (by simp only [List.length_cons, List.length_nil] at hi; omega)
    have hleg : ((γ i).ribbon, true) ∈ h.drawing.graph.legs t false :=
      T.mem_legs_iff.2 ⟨k, Prod.ext hk rfl⟩
    refine ⟨hleg, hs, ?_⟩
    obtain ⟨xs, -, hxs, hf₂⟩ := h.drawing.legs_attached t false
    obtain ⟨⟨j, hj⟩, ej⟩ := List.mem_iff_get.1 hleg
    have hj' : j < xs.length := (List.forall₂_iff_get.1 hf₂).1 ▸ hj
    obtain ⟨he, -, -⟩ := (List.forall₂_iff_get.1 hf₂).2 j hj hj'
    rw [ej] at he
    rw [show (1 : ℝ) = level true from rfl, he]
    refine Ioo_subset_Icc_self (hin _ ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), ?_⟩)
    simp [level]

end IsDrawnBy

end DefectTQFT.TetraSystem

end
