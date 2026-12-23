/-
The smoothings of a crossing in its strip.
-/
import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.Bend
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModelEnds
import Canon.Lemmas.Jordan.Arc

/-!
# Smoothings in a strip

A smoothing of the crossing of a strip replaces the lower arc through the crossing by a chord
from one of its ends to the inner end of the gap, or by two segments which go down the under
strand to a height between `-2/5` and `0` first, and the gap by the chord between the other ends.
The bent chord is a tent over the straight one in coordinates in which the kite about it meets no
other lower arc.

## Main definitions

* `FloerAnalysis.BDC.StripModel.crossChord`, `FloerAnalysis.BDC.StripModel.bentChord`,
  `FloerAnalysis.BDC.StripModel.gapChord`: the new arcs.
* `FloerAnalysis.BDC.StripModel.smoothArc`: the lower arcs after a smoothing.

## Main results

* `FloerAnalysis.BDC.StripModel.exists_bendFrame`: the coordinates of the bend.
-/

open Set BranchedCover.BridgeLink

noncomputable section

namespace FloerAnalysis.BDC.StripModel

/-- An end of the lower arc through the crossing. -/
def underEnd (b : Bool) : ℂ :=
  bif b then ⟨0, 1 / 2⟩ else ⟨0, -1⟩

/-- The straight chord of a smoothing to the inner end of the gap. -/
def crossChord (b : Bool) : Set ℂ :=
  segment ℝ (underEnd b) ⟨-(1 / 2), 0⟩

/-- The same chord through the point of height `y` of the under strand. -/
def bentChord (y : ℝ) (b : Bool) : Set ℂ :=
  segment ℝ (underEnd b) ⟨0, y⟩ ∪ segment ℝ ⟨0, y⟩ ⟨-(1 / 2), 0⟩

/-- The other chord of a smoothing. -/
def gapChord (b : Bool) : Set ℂ :=
  segment ℝ ⟨-1, 0⟩ (underEnd !b)

variable (e : ℤˣ) {n : ℕ}

/-- The lower arcs of a strip with its crossing left or smoothed, with straight or bent chord. -/
def smoothArc (y : ℝ) (v : Option Bool) (bent : Bool) (r : LowerRole n) : Set ℂ :=
  match v, r with
  | some b, .cross => bif bent then bentChord y b else crossChord b
  | some b, .gap => gapChord b
  | _, r => lowerArc e r

/-- Their ends. -/
def smoothEnd (v : Option Bool) (r : LowerRole n) (side : Bool) : ℂ :=
  match v, r with
  | some b, .cross => bif side then ⟨-(1 / 2), 0⟩ else underEnd b
  | some b, .gap => bif side then underEnd (!b) else ⟨-1, 0⟩
  | _, r => lowerEnd e r side

variable {e}

theorem smoothArc_none (y : ℝ) (bent : Bool) (r : LowerRole n) :
    smoothArc e y none bent r = lowerArc e r := by
  cases r <;> rfl

theorem smoothArc_of_ne (y : ℝ) (v : Option Bool) (bent : Bool) {r : LowerRole n}
    (h : r ≠ .cross) (h' : r ≠ .gap) : smoothArc e y v bent r = lowerArc e r := by
  cases r with
  | cross => exact absurd rfl h
  | gap => exact absurd rfl h'
  | _ => cases v <;> rfl

/-- The ends of the lower arcs are the same. -/
theorem range_smoothEnd (v : Option Bool) :
    range (fun p : LowerRole n × Bool => smoothEnd e v p.1 p.2) =
      range fun p : LowerRole n × Bool => lowerEnd e p.1 p.2 := by
  cases v with
  | none => exact congrArg range (funext fun ⟨r, s⟩ => by cases r <;> rfl)
  | some b =>
    refine Subset.antisymm (range_subset_iff.2 fun ⟨r, s⟩ => ?_)
      (range_subset_iff.2 fun ⟨r, s⟩ => ?_)
    · cases r with
      | cross => cases s; exacts [⟨(.cross, b), rfl⟩, ⟨(.gap, true), rfl⟩]
      | gap => cases s; exacts [⟨(.gap, false), rfl⟩, ⟨(.cross, !b), rfl⟩]
      | leg i => exact ⟨(.leg i, s), rfl⟩
      | hit j t => exact ⟨(.hit j t, s), rfl⟩
    · cases r with
      | cross =>
        cases b <;> cases s
        exacts [⟨(.cross, false), rfl⟩, ⟨(.gap, true), rfl⟩, ⟨(.gap, true), rfl⟩,
          ⟨(.cross, false), rfl⟩]
      | gap => cases s; exacts [⟨(.gap, false), rfl⟩, ⟨(.cross, true), rfl⟩]
      | leg i => exact ⟨(.leg i, s), rfl⟩
      | hit j t => exact ⟨(.hit j t, s), rfl⟩

/-- The plane in coordinates with a given origin and axes. -/
def axesFrame (M d a : ℂ) (h : d.re * a.im - d.im * a.re ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := M + z.re • d + z.im • a
  invFun z := ⟨((z - M).re * a.im - (z - M).im * a.re) / (d.re * a.im - d.im * a.re),
    (d.re * (z - M).im - d.im * (z - M).re) / (d.re * a.im - d.im * a.re)⟩
  left_inv z := by
    refine Complex.ext ?_ ?_ <;>
      simp only [add_assoc, add_sub_cancel_left, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      rw [div_eq_iff h] <;> ring
  right_inv z := by
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_assoc, ← add_div, ← eq_sub_iff_add_eq',
        div_eq_iff h] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;> fun_prop

theorem axesFrame_apply {M d a : ℂ} {h} (z : ℂ) :
    axesFrame M d a h z = M + z.re • d + z.im • a := rfl

/-- Coordinates with the chord on `[-1, 1]` and its bend as the tent of height one. -/
theorem exists_bendFrame {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (b : Bool) :
    ∃ φ : ℂ ≃ₜ ℂ, crossChord b = (fun u : ℝ => φ u) '' Icc (-1) 1 ∧
      bentChord y b = (fun u : ℝ => φ ⟨u, 1 * tentHeight u⟩) '' Icc (-1) 1 ∧
      (φ (-1) = underEnd b ∧ φ 1 = ⟨-(1 / 2), 0⟩) ∧
      Disjoint (φ '' kite 1 1) (gapChord b) ∧
      ∀ z ∈ φ '' kite 1 1, z.re ∈ Ioo (-1) 1 ∧ z.im ∈ Ioo (-2) 2 := by
  obtain ⟨hy0, hy1⟩ := hy
  let M : ℂ := bif b then ⟨-(1 / 4), 1 / 4⟩ else ⟨-(1 / 4), -(1 / 2)⟩
  let d : ℂ := bif b then ⟨-(1 / 4), -(1 / 4)⟩ else ⟨-(1 / 4), 1 / 2⟩
  let a : ℂ := ⟨0, y⟩ - M
  have hdet : d.re * a.im - d.im * a.re ≠ 0 := by
    cases b <;> simp only [M, d, a, cond_false, cond_true, Complex.sub_re, Complex.sub_im] <;>
      intro h <;> linarith
  refine ⟨axesFrame M d a hdet, ?_, ?_, ?_, ?_, ?_⟩
  · have hl : crossChord b = segment ℝ (M + (-1 : ℝ) • d) (M + (1 : ℝ) • d) := by
      cases b <;>
        refine congrArg₂ (segment ℝ) ?_ ?_ <;>
          apply Complex.ext <;> norm_num [M, d, underEnd]
    rw [hl, segment_line M d (by norm_num)]
    exact image_congr fun u _ => by simp [axesFrame_apply]
  · have h1 : segment ℝ (underEnd b) ⟨0, y⟩ =
        segment ℝ ((M + a) + (-1 : ℝ) • (d + a)) ((M + a) + (0 : ℝ) • (d + a)) := by
      cases b <;> refine congrArg₂ (segment ℝ) ?_ ?_ <;>
        apply Complex.ext <;> norm_num [M, d, a, underEnd] <;> ring
    have h2 : segment ℝ (⟨0, y⟩ : ℂ) ⟨-(1 / 2), 0⟩ =
        segment ℝ ((M + a) + (0 : ℝ) • (d - a)) ((M + a) + (1 : ℝ) • (d - a)) := by
      cases b <;> refine congrArg₂ (segment ℝ) ?_ ?_ <;>
        apply Complex.ext <;> simp [M, d, a] <;> ring
    rw [bentChord, h1, h2, segment_line _ _ (by norm_num : (-1 : ℝ) ≤ 0),
      segment_line _ _ (by norm_num : (0 : ℝ) ≤ 1), ← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by
        norm_num) (show (0 : ℝ) ≤ 1 by norm_num), image_union]
    refine congrArg₂ _ (image_congr fun u hu => ?_) (image_congr fun u hu => ?_)
    · rw [axesFrame_apply, tentHeight, abs_of_nonpos hu.2, max_eq_right (by linarith [hu.1])]
      simp only [one_mul, sub_neg_eq_add]
      module
    · rw [axesFrame_apply, tentHeight, abs_of_nonneg hu.1, max_eq_right (by linarith [hu.2])]
      simp only [one_mul]
      module
  · constructor <;> cases b <;>
      apply Complex.ext <;> norm_num [axesFrame_apply, M, d, underEnd]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩ hz
    have hu : -1 < z.re ∧ z.re < 1 := by
      by_contra hc
      have : tentHeight z.re = 0 := max_eq_left (by
        rcases not_and_or.1 hc with h | h <;>
          linarith [le_abs_self z.re, neg_le_abs z.re, not_lt.1 h])
      rw [this] at h1 h2
      linarith
    have ht : tentHeight z.re = 1 - |z.re| :=
      max_eq_right (by linarith [abs_lt.2 hu])
    rw [ht] at h1 h2
    rw [gapChord, segment_eq_image'] at hz
    obtain ⟨t, -, e⟩ := hz
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    cases b <;> simp [axesFrame_apply, M, d, a, underEnd] at er ei <;>
      rcases abs_cases z.re with ⟨hc, hu₀⟩ | ⟨hc, hu₀⟩ <;> rw [hc] at h1 h2 <;>
      rcases abs_cases z.im with ⟨hv, -⟩ | ⟨hv, -⟩ <;>
      (have k₁ := mul_nonneg (sub_nonneg.2 hy0.le) (abs_nonneg z.im)
       have k₂ := mul_nonneg (neg_nonneg.2 hy1.le) (abs_nonneg z.im)
       rw [hv] at k₁ k₂
       linarith [abs_nonneg z.im])
  · rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    have hu : -1 < z.re ∧ z.re < 1 := by
      by_contra hc
      have : tentHeight z.re = 0 := max_eq_left (by
        rcases not_and_or.1 hc with h | h <;>
          linarith [le_abs_self z.re, neg_le_abs z.re, not_lt.1 h])
      rw [this] at h1 h2
      linarith
    have ht : tentHeight z.re = 1 - |z.re| :=
      max_eq_right (by linarith [abs_lt.2 hu])
    rw [ht] at h1 h2
    cases b <;> simp only [axesFrame_apply, M, d, a, cond_false, cond_true, mem_Ioo,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] <;>
      rcases abs_cases z.re with ⟨hc, hu₀⟩ | ⟨hc, hu₀⟩ <;> rw [hc] at h1 h2 <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      rcases abs_cases z.im with ⟨hv, -⟩ | ⟨hv, -⟩ <;>
      (have k₁ := mul_nonneg (sub_nonneg.2 hy0.le) (abs_nonneg z.im)
       have k₂ := mul_nonneg (neg_nonneg.2 hy1.le) (abs_nonneg z.im)
       rw [hv] at k₁ k₂
       linarith [abs_nonneg z.im])

theorem isArc_segment_ne {p q : ℂ} (h : p ≠ q) : Jordan.IsArc (segment ℝ p q) p q :=
  ⟨AffineMap.lineMap p q, AffineMap.lineMap_continuous.continuousOn,
    (AffineMap.lineMap_injective ℝ h).injOn, (segment_eq_image_lineMap ℝ p q).symm,
    AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩

theorem underEnd_mem (b : Bool) :
    (underEnd b).re = 0 ∧ (underEnd b).im ∈ Icc (-1) (1 / 2) := by
  cases b <;> norm_num [underEnd]

/-- The new arcs are close to the crossing. -/
theorem smoothArc_small {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) {b bent : Bool} {r : LowerRole n}
    (hr : r = .cross ∨ r = .gap) {z : ℂ} (hz : z ∈ smoothArc e y (some b) bent r) :
    z.re ∈ Icc (-1) 0 ∧ z.im ∈ Icc (-1) (1 / 2) := by
  have hc : Convex ℝ (Icc (-1 : ℝ) 0 ×ℂ Icc (-1) (1 / 2)) :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  have hu : ∀ b, underEnd b ∈ Icc (-1 : ℝ) 0 ×ℂ Icc (-1) (1 / 2) := fun b => by
    obtain ⟨h, h'⟩ := underEnd_mem b
    exact ⟨by rw [mem_preimage, h]; norm_num, h'⟩
  have hyI : (⟨0, y⟩ : ℂ) ∈ Icc (-1 : ℝ) 0 ×ℂ Icc (-1) (1 / 2) :=
    ⟨by simp, by simp; constructor <;> linarith [hy.1, hy.2]⟩
  have hh : (⟨-(1 / 2), 0⟩ : ℂ) ∈ Icc (-1 : ℝ) 0 ×ℂ Icc (-1) (1 / 2) := by
    norm_num [Complex.mem_reProdIm]
  have hm : (⟨-1, 0⟩ : ℂ) ∈ Icc (-1 : ℝ) 0 ×ℂ Icc (-1) (1 / 2) := by
    norm_num [Complex.mem_reProdIm]
  rcases hr with rfl | rfl
  · cases bent
    · exact hc.segment_subset (hu b) hh hz
    · exact hz.elim (fun h => hc.segment_subset (hu b) hyI h) fun h => hc.segment_subset hyI hh h
  · exact hc.segment_subset hm (hu !b) hz

theorem smoothArc_subset_strip {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (v : Option Bool) (bent : Bool)
    (r : LowerRole n) : smoothArc e y v bent r ⊆ strip e n := by
  cases v with
  | none => exact smoothArc_none (e := e) y bent r ▸ lowerArc_subset_strip r
  | some b =>
    by_cases hr : r = .cross ∨ r = .gap
    · intro z hz
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := smoothArc_small hy hr hz
      exact mem_strip_of_small (by
        linarith [abs_le.2 (⟨by linarith, by linarith⟩ : -(1 : ℝ) ≤ z.re ∧ z.re ≤ 1),
          abs_le.2 (⟨by linarith, by linarith⟩ : -(1 : ℝ) ≤ z.im ∧ z.im ≤ 1)])
    · rw [not_or] at hr
      exact smoothArc_of_ne (e := e) y (some b) bent hr.1 hr.2 ▸ lowerArc_subset_strip r

/-- The other lower arcs keep away from the crossing. -/
theorem disjoint_lowerArc_box {r : LowerRole n} (hr : r ≠ .cross) (hr' : r ≠ .gap) :
    Disjoint (lowerArc e r) {z | z.re ∈ Icc (-1) 1 ∧ z.im ∈ Ioo (-2) 2} := by
  refine disjoint_left.2 fun z hz ⟨⟨b1, b2⟩, b3, b4⟩ => ?_
  cases r with
  | cross => exact hr rfl
  | gap => exact hr' rfl
  | leg i =>
    have a := mem_lowerArc_leg.1 hz
    fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;> linarith
  | hit j side =>
    obtain ⟨a0, -⟩ := mem_lowerArc_hit.1 hz
    have := le_level (j : ℕ)
    rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith

/-- The two new arcs are disjoint. -/
theorem disjoint_smoothArc {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (b bent : Bool) :
    Disjoint (smoothArc e y (some b) bent (.cross : LowerRole n))
      (smoothArc e y (some b) bent (.gap : LowerRole n)) := by
  let f : ℂ →ₗ[ℝ] ℝ := bif b then -Complex.reLm - Complex.imLm
    else (2 : ℝ) • Complex.imLm - Complex.reLm
  have hc : Convex ℝ {z | f z < 1} := convex_halfSpace_lt f.isLinear 1
  have hc' : Convex ℝ {z | f z = 1} := convex_hyperplane f.isLinear 1
  have h1 : underEnd b ∈ {z | f z < 1} := by cases b <;> norm_num [f, underEnd]
  have h2 : (⟨0, y⟩ : ℂ) ∈ {z | f z < 1} := by
    cases b <;> simp [f] <;> linarith [hy.1, hy.2]
  have h3 : (⟨-(1 / 2), 0⟩ : ℂ) ∈ {z | f z < 1} := by cases b <;> norm_num [f]
  have h4 : underEnd (!b) ∈ {z | f z = 1} := by cases b <;> norm_num [f, underEnd]
  have h5 : (⟨-1, 0⟩ : ℂ) ∈ {z | f z = 1} := by cases b <;> norm_num [f]
  refine disjoint_left.2 fun z hz hz' => ?_
  have e1 : f z = 1 := hc'.segment_subset h5 h4 hz'
  have e2 : f z < 1 := by
    cases bent
    · exact hc.segment_subset h1 h3 hz
    · exact hz.elim (fun h => hc.segment_subset h1 h2 h) fun h => hc.segment_subset h2 h3 h
  exact absurd e1 e2.ne

theorem isArc_smoothArc {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (v : Option Bool) (bent : Bool)
    (r : LowerRole n) :
    Jordan.IsArc (smoothArc e y v bent r) (smoothEnd e v r false) (smoothEnd e v r true) := by
  cases v with
  | none => cases r <;> exact isArc_segment_ne (lowerEnd_ne _)
  | some b =>
    cases r with
    | gap =>
      refine isArc_segment_ne fun h => ?_
      have := congrArg Complex.re h
      cases b <;> norm_num [smoothEnd, underEnd] at this
    | cross =>
      cases bent
      · refine isArc_segment_ne fun h => ?_
        have := congrArg Complex.re h
        cases b <;> norm_num [smoothEnd, underEnd] at this
      · obtain ⟨φ, -, hbent, ⟨hl, hr⟩, -⟩ := exists_bendFrame hy b
        have hcont : Continuous fun u : ℝ => φ ⟨u, 1 * tentHeight u⟩ := by
          refine φ.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_id.prodMk ?_))
          unfold tentHeight
          fun_prop
        have h := Jordan.IsArc.of_Icc (show (-1 : ℝ) < 1 by norm_num) hcont.continuousOn
          fun u _ w _ h => congrArg Complex.re (φ.injective h)
        rw [← hbent] at h
        have e1 : φ ⟨-1, 1 * tentHeight (-1)⟩ = underEnd b := by
          rw [← hl]; congr 1; apply Complex.ext <;> norm_num [tentHeight]
        have e2 : φ ⟨1, 1 * tentHeight 1⟩ = ⟨-(1 / 2), 0⟩ := by
          rw [← hr]; congr 1; apply Complex.ext <;> norm_num [tentHeight]
        rwa [e1, e2] at h
    | _ => exact isArc_segment_ne (lowerEnd_ne _)

/-- The new arcs are inside the disc of the gap. -/
theorem smoothArc_subset_gapDisc {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (b bent : Bool)
    {r : LowerRole n} (hr : r = .cross ∨ r = .gap) :
    smoothArc e y (some b) bent r ⊆ openRectangle gapSides := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := smoothArc_small hy hr hz
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [gapSides] <;> linarith

/-- The chords meet the upper arcs of the strip only in their ends and at the crossing. -/
theorem smoothArc_inter_upperSet {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0) (v : Option Bool)
    (bent : Bool) {r : LowerRole n} {z : ℂ} (hz : z ∈ smoothArc e y v bent r)
    (hz' : z ∈ upperSet e n) :
    (∃ p : LowerRole n × Bool, z = lowerEnd e p.1 p.2) ∨
      (z = 0 ∧ r = .cross ∧ (v = none ∨ bent = true)) := by
  by_cases hnew : v = none ∨ (r ≠ .cross ∧ r ≠ .gap)
  · have hz : z ∈ lowerArc e r := by
      rcases hnew with rfl | ⟨h, h'⟩
      · rwa [smoothArc_none] at hz
      · rwa [smoothArc_of_ne y v bent h h'] at hz
    rcases mem_upperSet.1 hz' with ⟨r', hr'⟩ | ⟨r', hr'⟩
    swap
    · obtain ⟨rfl, rfl⟩ := eq_stemEnd_of_mem hz hr'
      exact Or.inl ⟨(r'.lowerRole, true), stemEnd_false e r'⟩
    have hac := across_along_cases e z
    cases r with
    | cross =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_cross.1 hz
      cases r' with
      | west => obtain ⟨b0, b1, b2⟩ := mem_upperArc_west.1 hr'; linarith
      | east =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_east.1 hr'
        exact Or.inr ⟨Complex.ext a0 b0, rfl, hnew.imp id fun h => absurd rfl h.1⟩
      | south =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hr'
        exact Or.inl ⟨(.cross, false), Complex.ext a0 (le_antisymm b2 a1)⟩
      | north =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_north.1 hr'
        exact Or.inl ⟨(.cross, true), Complex.ext a0 (le_antisymm a2 b1)⟩
      | mid j =>
        obtain ⟨b0, -⟩ := mem_upperArc_mid.1 hr'
        have := le_level (j : ℕ)
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | gap =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_gap.1 hz
      cases r' with
      | west =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_west.1 hr'
        exact Or.inl ⟨(.gap, false), Complex.ext (le_antisymm b2 a1) a0⟩
      | east =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_east.1 hr'
        exact Or.inl ⟨(.gap, true), Complex.ext (le_antisymm a2 b1) a0⟩
      | south => obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hr'; linarith
      | north => obtain ⟨b0, b1, b2⟩ := mem_upperArc_north.1 hr'; linarith
      | mid j =>
        obtain ⟨b0, -⟩ := mem_upperArc_mid.1 hr'
        have := le_level (j : ℕ)
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | leg i =>
      have a := mem_lowerArc_leg.1 hz
      cases r' with
      | west =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_west.1 hr'
        fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;> try linarith
        refine Or.inl ⟨(.leg 2, false), Complex.ext ?_ ?_⟩ <;> simp [lowerEnd] <;> linarith
      | east =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_east.1 hr'
        fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;> try linarith
        refine Or.inl ⟨(.leg 0, false), Complex.ext ?_ ?_⟩ <;> simp [lowerEnd] <;> linarith
      | south =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hr'
        fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;> try linarith
        refine Or.inl ⟨(.leg 3, false), Complex.ext ?_ ?_⟩ <;> simp [lowerEnd, pow_succ] <;> linarith
      | north =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_north.1 hr'
        fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;> try linarith
        refine Or.inl ⟨(.leg 1, false), Complex.ext ?_ ?_⟩ <;> simp [lowerEnd] <;> linarith
      | mid j =>
        obtain ⟨b0, -⟩ := mem_upperArc_mid.1 hr'
        have := le_level (j : ℕ)
        fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;>
          rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | hit j side =>
      obtain ⟨a0, a1, a2⟩ := mem_lowerArc_hit.1 hz
      have hj := le_level (j : ℕ)
      cases r' with
      | west =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_west.1 hr'
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      | east =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_east.1 hr'
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      | south =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hr'
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      | north =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_north.1 hr'
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      | mid k =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_mid.1 hr'
        obtain rfl : j = k := Fin.ext (by
          have : ((j : ℕ) : ℝ) = (k : ℕ) := by simp only [level] at a0 b0; linarith
          exact_mod_cast this)
        refine Or.inl ⟨(.hit j side, false), ?_⟩
        rw [← point_across_along e z, a0]
        simp only [lowerEnd, cond_false]
        congr 1
        cases side <;> simp [sideSign] at a1 a2 ⊢ <;> linarith
  · rw [not_or, not_and_or, not_not, not_not] at hnew
    obtain ⟨hv, hr⟩ := hnew
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hv
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := smoothArc_small hy hr hz
    have hac := across_along_cases e z
    rcases mem_upperSet.1 hz' with ⟨r', hr'⟩ | ⟨r', hr'⟩
    · cases r' with
      | west =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_west.1 hr'
        exact Or.inl ⟨(.gap, false), Complex.ext (le_antisymm b2 h1) b0⟩
      | south =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_south.1 hr'
        exact Or.inl ⟨(.cross, false), Complex.ext b0 (le_antisymm b2 h3)⟩
      | north =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_north.1 hr'
        exact Or.inl ⟨(.cross, true), Complex.ext b0 (le_antisymm h4 b1)⟩
      | mid j =>
        obtain ⟨b0, -⟩ := mem_upperArc_mid.1 hr'
        have := le_level (j : ℕ)
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      | east =>
        obtain ⟨b0, b1, b2⟩ := mem_upperArc_east.1 hr'
        rcases hr with rfl | rfl
        · suffices (z.re = -(1 / 2)) ∨ (z.re = 0 ∧ bent = true) by
            rcases this with h | ⟨h, hb⟩
            exacts [Or.inl ⟨(.gap, true), Complex.ext h b0⟩,
              Or.inr ⟨Complex.ext h b0, rfl, Or.inr hb⟩]
          cases bent
          · left
            have hz : z ∈ segment ℝ (underEnd b) ⟨-(1 / 2), 0⟩ := hz
            rw [segment_eq_image'] at hz
            obtain ⟨t, -, rfl⟩ := hz
            cases b <;> simp [underEnd] at b0 ⊢ <;> linarith
          · rcases (show z ∈ bentChord y b from hz) with h | h <;> rw [segment_eq_image'] at h <;>
              obtain ⟨t, -, rfl⟩ := h
            · right
              cases b <;> simp [underEnd]
            · left
              have ht : t = 1 := by
                simp at b0
                rcases mul_left_cancel₀ hy.2.ne (show y * t = y * 1 by linarith) with rfl
                rfl
              subst ht
              simp
        · exfalso
          have hz : z ∈ segment ℝ (⟨-1, 0⟩ : ℂ) (underEnd !b) := hz
          rw [segment_eq_image'] at hz
          obtain ⟨t, -, rfl⟩ := hz
          cases b <;> simp [underEnd] at b0 b1 <;> linarith
    · exfalso
      cases r' with
      | leg i =>
        have b' := mem_stem_leg.1 hr'
        fin_cases i <;> obtain ⟨c0, c1, c2⟩ := b' <;> linarith
      | hit j side =>
        obtain ⟨c0, -⟩ := mem_stem_hit.1 hr'
        have := le_level (j : ℕ)
        rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith

end FloerAnalysis.BDC.StripModel
