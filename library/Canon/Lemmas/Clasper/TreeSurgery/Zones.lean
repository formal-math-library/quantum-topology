/-
The regions of the places of a tree: what curves avoid and where surgery on the tree acts.
-/
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem
import Canon.Lemmas.Clasper.EdgeTree

/-!
# The regions of a tree of places

Curves to which surgery on a tree of places is applied avoid, at a place which is alone at its
constituent, the lens and the tube, and at the other places the whole cylinder of the end.  The
moves involved happen in the cylinders of the ends, a little taller at the places which are not
alone.  This file fixes these regions and records which of them are disjoint.

## Main definitions and results

* `Clasper.TreeSurgery.PlaceSystem.forb`, `PlaceSystem.reg`: the two regions.
* `Clasper.TreeSurgery.exists_vertical_free`: a vertical way out of a cylinder past a tube.
* `Clasper.TreeSurgery.PlaceSystem.chart_ne_of_zone`: above or below two cylinders of one node no
  chart of another constituent reaches.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TreeSurgery

/-- The closed cylinder at an end which is not alone at its constituent, a little taller. -/
def tallCylinder : Set (ℝ × ℂ) := cylinder (99 / 100) (21 / 10)

/-- A flat cylinder of radius at most `21/10` lies in the domain of a disk-leaf chart. -/
theorem cylinder_subset_diskLeafDomain {h r : ℝ} (hh : h < 1) (hr : r ≤ 21 / 10) :
    cylinder h r ⊆ diskLeafDomain := fun q hq => by
  have hq1 : |q.1| < 1 := hq.1.trans_lt hh
  have h0 : ((0 : ℝ), q.2) ∈ endCylinder := ⟨by norm_num, hq.2.trans hr⟩
  rcases endCylinder_subset_diskLeafDomain h0 with h | h
  · exact Or.inl ⟨hq1, h.2⟩
  · exact Or.inr ⟨hq1, h.2⟩

/-- The taller cylinder lies in the domain of a disk-leaf chart. -/
theorem tallCylinder_subset_diskLeafDomain : tallCylinder ⊆ diskLeafDomain :=
  cylinder_subset_diskLeafDomain (by norm_num) le_rfl

/-- The cylinder of an end lies in the taller one. -/
theorem endCylinder_subset_tallCylinder : endCylinder ⊆ tallCylinder :=
  cylinder_mono (by norm_num) le_rfl

/-- A point lies in the rotated image of a set exactly when the point turned back lies in it. -/
theorem mem_slotRot_image {σ : Fin 3} {S : Set (ℝ × ℂ)} {p : ℝ × ℂ} :
    p ∈ slotRot σ '' S ↔ slotRot (-σ) p ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [slotRot_add, neg_add_cancel, slotRot_zero]
  · exact fun h => ⟨_, h, by rw [slotRot_add, add_neg_cancel, slotRot_zero]⟩

/-- The tube meets a vertical line in an interval. -/
theorem mem_tubeRegion_of_between {s₁ s₂ s : ℝ} {ζ : ℂ} (h₁ : (s₁, ζ) ∈ tubeRegion)
    (h₂ : (s₂, ζ) ∈ tubeRegion) (hs : s ∈ Icc s₁ s₂) : (s, ζ) ∈ tubeRegion := by
  obtain ⟨⟨t₁, w₁⟩, ⟨-, hw₁⟩, e₁⟩ := h₁
  obtain ⟨⟨t₂, w₂⟩, ⟨-, hw₂⟩, e₂⟩ := h₂
  rw [mem_closedBall_zero_iff] at hw₁ hw₂
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t₁ w₁
  obtain ⟨b1, b2, b3⟩ := stdTube_coords t₂ w₂
  rw [e₁] at a1 a2 a3
  rw [e₂] at b1 b2 b3
  simp only at a1 a2 a3 b1 b2 b3
  have hpos₁ : 0 < 2 + w₁.re / 20 := by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm w₁).trans hw₁)).1]
  have hpos₂ : 0 < 2 + w₂.re / 20 := by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm w₂).trans hw₂)).1]
  have hsq₁ : (2 + w₁.re / 20) ^ 2 = (ζ.re - 1) ^ 2 + ζ.im ^ 2 := by
    rw [a2, a3]
    linear_combination (-(2 + w₁.re / 20) ^ 2) * Real.sin_sq_add_cos_sq t₁
  have hsq₂ : (2 + w₂.re / 20) ^ 2 = (ζ.re - 1) ^ 2 + ζ.im ^ 2 := by
    rw [b2, b3]
    linear_combination (-(2 + w₂.re / 20) ^ 2) * Real.sin_sq_add_cos_sq t₂
  have hρ : 2 + w₁.re / 20 = 2 + w₂.re / 20 :=
    (sq_eq_sq₀ hpos₁.le hpos₂.le).1 (hsq₁.trans hsq₂.symm)
  have hre : w₂.re = w₁.re := by linarith
  have hsin : Real.sin t₁ = Real.sin t₂ := by
    refine mul_left_cancel₀ hpos₁.ne' ?_
    rw [← a3, hρ, ← b3]
  have h3 : Real.sin (3 * t₁) = Real.sin (3 * t₂) := by
    rw [Real.sin_three_mul, Real.sin_three_mul, hsin]
  refine ⟨(t₁, ⟨w₁.re, 20 * (-(Real.sin (3 * t₁) / 4) - s)⟩), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have n₁ := pow_le_pow_left₀ (norm_nonneg _) hw₁ 2
    have n₂ := pow_le_pow_left₀ (norm_nonneg _) hw₂ 2
    rw [Complex.sq_norm, Complex.normSq_apply] at n₁ n₂
    rw [hre] at n₂
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    set v := 20 * (-(Real.sin (3 * t₁) / 4) - s) with hv
    have hv₁ : v ≤ w₁.im := by linarith [hs.1]
    have hv₂ : w₂.im ≤ v := by linarith [hs.2]
    rcases le_total 0 v with h | h
    · nlinarith [mul_le_mul hv₁ hv₁ h (h.trans hv₁)]
    · nlinarith [mul_le_mul (neg_le_neg hv₂) (neg_le_neg hv₂) (neg_nonneg.2 h)
        ((neg_nonneg.2 h).trans (neg_le_neg hv₂))]
  · obtain ⟨c1, c2, c3⟩ :=
      stdTube_coords t₁ ⟨w₁.re, 20 * (-(Real.sin (3 * t₁) / 4) - s)⟩
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · rw [c1]; dsimp only; ring
    · rw [c2]; exact a2.symm
    · rw [c3]; exact a3.symm

/-- From a point outside the tube of a slot a vertical way leads to the height `H` or to the
height `-H` outside that tube. -/
theorem exists_vertical_free {σ : Fin 3} {r : ℝ × ℂ} (hr : r ∉ slotRot σ '' tubeRegion) {H : ℝ}
    (hrH : |r.1| ≤ H) : ∃ s' : ℝ, |s'| = H ∧
      ∀ s ∈ uIcc r.1 s', (s, r.2) ∉ slotRot σ '' tubeRegion := by
  have hrot : ∀ s, slotRot (-σ) (s, r.2) = (s, slotDir (-σ) * r.2) := fun _ => rfl
  have hr' : (r.1, r.2) ∉ slotRot σ '' tubeRegion := hr
  have hH : 0 ≤ H := (abs_nonneg _).trans hrH
  have hb := abs_le.1 hrH
  by_cases hu : ∀ s ∈ uIcc r.1 H, (s, r.2) ∉ slotRot σ '' tubeRegion
  · exact ⟨H, abs_of_nonneg hH, hu⟩
  refine ⟨-H, by rw [abs_neg, abs_of_nonneg hH], fun s₂ hs₂ h₂ => ?_⟩
  push Not at hu
  obtain ⟨s₁, hs₁, h₁⟩ := hu
  refine hr' ?_
  simp only [mem_slotRot_image, hrot] at h₁ h₂ ⊢
  rw [mem_uIcc] at hs₁ hs₂
  rcases hs₁ with a | a <;> rcases hs₂ with b | b
  all_goals first
    | exact mem_tubeRegion_of_between h₁ h₂ ⟨by linarith [a.1, b.1, a.2, b.2, hb.1, hb.2], by
        linarith [a.1, b.1, a.2, b.2, hb.1, hb.2]⟩
    | exact mem_tubeRegion_of_between h₂ h₁ ⟨by linarith [a.1, b.1, a.2, b.2, hb.1, hb.2], by
        linarith [a.1, b.1, a.2, b.2, hb.1, hb.2]⟩

/-- Seen from another slot, a point over the cylinder of an end is not in the overlap box. -/
theorem re_slotRot_le_of_zone {δ : Fin 3} (hδ : δ ≠ 0) {q : ℝ × ℂ}
    (hq : ((0 : ℝ), q.2) ∈ endCylinder) : (slotRot δ q).2.re ≤ 8 / 5 :=
  (re_of_mem_slotRot_endCylinder hδ hq :)

namespace PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- The cylinders of two ends at different constituents which are not joined by an edge are
disjoint. -/
theorem disjoint_endCylinder {u v : ι} (hcon : S.con u ≠ S.con v) (hv : v ≠ S.partner u) :
    Disjoint (S.chart u '' endCylinder) (S.chart v '' endCylinder) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
  exact hv (S.eq_partner_of_endCylinder hcon hp hp' he.symm).1

/-- The two cylinders of an edge meet in the lens of either. -/
theorem mem_lens_of_partner {x : ι} {p p' : ℝ × ℂ} (hp : p ∈ endCylinder) (hp' : p' ∈ endCylinder)
    (he : S.chart x p = S.chart (S.partner x) p') : p ∈ lens := by
  obtain ⟨-, -, e⟩ := S.eq_partner_of_endCylinder (S.con_partner_ne x).symm hp hp' he
  refine ⟨hp, mem_flip_image.2 ?_⟩
  have h2 : turn (S.twist x) (stdFlip false p) = p' := by
    rw [e, turn_stdFlip (S.twist x) (S.twist x) false p, stdFlip_eq_turn (S.twist x)]
    simp
  have h3 := turn_mem_cylinder (S.twist x) (h := 95 / 100) (r := 21 / 10) hp'
  rwa [← h2, turn_turn] at h3

/-- At one constituent the lens of a place misses the cylinders of the other places. -/
theorem disjoint_lens {u v : ι} (hcon : S.con u = S.con v) (huv : u ≠ v) :
    Disjoint (S.chart u '' lens) (S.chart v '' endCylinder) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
  have e := (S.chart_eq_iff_of_con_eq hcon (endCylinder_subset_diskLeafDomain hp.1)
    (endCylinder_subset_diskLeafDomain hp')).1 he.symm
  have hs : S.slot v - S.slot u ≠ 0 := fun h =>
    huv (S.eq_of_slot u v hcon (sub_eq_zero.1 h).symm)
  have h1 := re_of_mem_slotRot_endCylinder hs hp'
  rw [← e] at h1
  linarith [re_of_mem_flip_endCylinder hp.2]

/-- At one constituent the tubes of two places are disjoint. -/
theorem disjoint_tubeRegion {u v : ι} (hcon : S.con u = S.con v) (huv : u ≠ v) :
    Disjoint (S.chart u '' tubeRegion) (S.chart v '' tubeRegion) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
  have e := (S.chart_eq_iff_of_con_eq hcon
    (endCylinder_subset_diskLeafDomain (innerCylinder_subset (tubeRegion_subset_innerCylinder hp)))
    (endCylinder_subset_diskLeafDomain
      (innerCylinder_subset (tubeRegion_subset_innerCylinder hp')))).1 he.symm
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hp
  obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ := hp'
  have hs : S.slot v - S.slot u ≠ 0 := fun h =>
    huv (S.eq_of_slot u v hcon (sub_eq_zero.1 h).symm)
  refine slotRot_stdTube_ne_of_ne (k := 0) (Ne.symm hs) t t'
    ((mem_closedBall_zero_iff.1 hw).trans (by norm_num))
    ((mem_closedBall_zero_iff.1 hw').trans (by norm_num)) ?_
  rwa [slotRot_zero]

/-- **Over two cylinders of one node no chart of another constituent reaches.** -/
theorem chart_ne_of_zone {u w : ι} (hcon : S.con w ≠ S.con u) {p p' : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain) (hp' : p' ∈ diskLeafDomain) (h0 : ((0 : ℝ), p.2) ∈ endCylinder)
    {τ : Fin 3} (hτ : τ ≠ 0) (hτp : ((0 : ℝ), (slotRot (-τ) p).2) ∈ endCylinder) :
    S.chart u p ≠ S.chart w p' := by
  intro he
  obtain ⟨z, -, -, q, hq, e1, -⟩ := S.exists_edge_of_chart_eq hcon.symm hp hp' he
  have e : q = slotRot (S.slot u - S.slot z) p := by
    refine slotRot_injective (S.slot z) ?_
    rw [slotRot_add, ← e1, add_sub_cancel]
  have h1 := hq.2.1
  by_cases hs : S.slot u - S.slot z = 0
  · have h2 := re_slotRot_le_of_zone hτ hτp
    rw [slotRot_add, add_neg_cancel, slotRot_zero] at h2
    rw [e, hs, slotRot_zero] at h1
    linarith
  · have h2 := re_slotRot_le_of_zone hs h0
    rw [← e] at h2
    linarith

/-- What curves avoid at a place of a set of places. -/
def forbAt (C : Set ι) (x : ι) : Set (ℝ × ℂ) :=
  open Classical in if S.IsFree C x then lens ∪ tubeRegion else endCylinder

/-- The region of the moves at a place of a set of places. -/
def regAt (C : Set ι) (x : ι) : Set (ℝ × ℂ) :=
  open Classical in if S.IsFree C x then endCylinder else tallCylinder

/-- What curves avoid at a set of places. -/
def forb (C : Set ι) : Set M := ⋃ x ∈ C, S.chart x '' S.forbAt C x

/-- The region of the moves of a set of places. -/
def reg (C : Set ι) : Set M := ⋃ x ∈ C, S.chart x '' S.regAt C x

/-- At every place the avoided part lies in the cylinder of the end. -/
theorem forbAt_subset (C : Set ι) (x : ι) : S.forbAt C x ⊆ endCylinder := by
  rw [forbAt]
  split_ifs
  · exact union_subset inter_subset_left
      (tubeRegion_subset_innerCylinder.trans innerCylinder_subset)
  · exact Subset.rfl

/-- At every place the tube is avoided. -/
theorem tubeRegion_subset_forbAt (C : Set ι) (x : ι) : tubeRegion ⊆ S.forbAt C x := by
  rw [forbAt]
  split_ifs
  · exact subset_union_right
  · exact tubeRegion_subset_innerCylinder.trans innerCylinder_subset

/-- At every place the lens is avoided. -/
theorem lens_subset_forbAt (C : Set ι) (x : ι) : lens ⊆ S.forbAt C x := by
  rw [forbAt]
  split_ifs
  · exact subset_union_left
  · exact inter_subset_left

/-- At every place the region of the moves contains the cylinder of the end. -/
theorem endCylinder_subset_regAt (C : Set ι) (x : ι) : endCylinder ⊆ S.regAt C x := by
  rw [regAt]
  split_ifs
  · exact Subset.rfl
  · exact endCylinder_subset_tallCylinder

/-- At every place the region of the moves lies in the taller cylinder. -/
theorem regAt_subset (C : Set ι) (x : ι) : S.regAt C x ⊆ tallCylinder := by
  rw [regAt]
  split_ifs
  · exact endCylinder_subset_tallCylinder
  · exact Subset.rfl

/-- At a place which is not alone the region of the moves is the taller cylinder. -/
theorem regAt_of_not_isFree {C : Set ι} {x : ι} (h : ¬ S.IsFree C x) :
    S.regAt C x = tallCylinder := if_neg h

/-- At a place which is not alone the whole cylinder of the end is avoided. -/
theorem forbAt_of_not_isFree {C : Set ι} {x : ι} (h : ¬ S.IsFree C x) :
    S.forbAt C x = endCylinder := if_neg h

/-- A place alone in a set is alone in every smaller set containing it. -/
theorem IsFree.mono {C D : Set ι} {x : ι} (h : S.IsFree D x) (hCD : C ⊆ D) (hx : x ∈ C) :
    S.IsFree C x := ⟨hx, fun y hy => h.2 y (hCD hy)⟩

/-- The avoided set grows with the set of places. -/
theorem forb_mono {C D : Set ι} (hCD : C ⊆ D) : S.forb C ⊆ S.forb D := by
  refine iUnion₂_subset fun x hx => Subset.trans ?_ (subset_iUnion₂ x (hCD hx))
  refine image_mono ?_
  by_cases hf : S.IsFree D x
  · rw [forbAt, forbAt, if_pos hf, if_pos (IsFree.mono S hf hCD hx)]
  · rw [S.forbAt_of_not_isFree hf]
    exact S.forbAt_subset C x

/-- The region of the moves grows with the set of places. -/
theorem reg_mono {C D : Set ι} (hCD : C ⊆ D) : S.reg C ⊆ S.reg D := by
  refine iUnion₂_subset fun x hx => Subset.trans ?_ (subset_iUnion₂ x (hCD hx))
  refine image_mono ?_
  by_cases hf : S.IsFree D x
  · rw [regAt, regAt, if_pos hf, if_pos (IsFree.mono S hf hCD hx)]
  · rw [S.regAt_of_not_isFree hf]
    exact S.regAt_subset C x

/-- The image under a chart of a compact set of the domain is compact. -/
theorem isCompact_chart_image (x : ι) {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKd : K ⊆ diskLeafDomain) : IsCompact (S.chart x '' K) :=
  hK.image_of_continuousOn ((S.contMDiffOn_chart x).continuousOn.mono hKd)

/-- The cylinder of an end is compact in the manifold. -/
theorem isCompact_chart_endCylinder (x : ι) : IsCompact (S.chart x '' endCylinder) :=
  S.isCompact_chart_image x (isCompact_cylinder _ _) endCylinder_subset_diskLeafDomain

/-- The avoided set is compact. -/
theorem isCompact_forb {C : Set ι} (hC : C.Finite) : IsCompact (S.forb C) := by
  refine hC.isCompact_biUnion fun x _ => S.isCompact_chart_image x ?_
    ((S.forbAt_subset C x).trans endCylinder_subset_diskLeafDomain)
  rw [forbAt]
  split_ifs
  · exact ((isCompact_cylinder _ _).inter_right
      ((isCompact_cylinder _ _).image continuous_stdFlip_false).isClosed).union isCompact_tubeRegion
  · exact isCompact_cylinder _ _

/-- The region of the moves is compact. -/
theorem isCompact_reg {C : Set ι} (hC : C.Finite) : IsCompact (S.reg C) := by
  refine hC.isCompact_biUnion fun x _ => S.isCompact_chart_image x ?_
    ((S.regAt_subset C x).trans tallCylinder_subset_diskLeafDomain)
  rw [regAt]
  split_ifs <;> exact isCompact_cylinder _ _

variable {S}

end PlaceSystem

end Clasper.TreeSurgery
