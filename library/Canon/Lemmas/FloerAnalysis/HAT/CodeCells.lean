/-
The ends of a cell code of two crossing curve families as darts.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts
import Canon.Lemmas.FloerAnalysis.HAT.CodeOrientation
import Canon.Lemmas.FloerAnalysis.NICE.CellsEdge
import Canon.Lemmas.HeegaardFloer.MirrorDiagram

/-!
# The ends of a cell code as darts

A code read off two crossing families of curves on a Riemann surface has charts at the crossings
that differ from the straight positive charts by the signs of the two coordinates, with one
product of the signs at all crossings.  So its ends are the darts, and the arc of an end is the
edge of its dart, because a connected piece of the curves without crossings lies in one edge.
When the product is `-1` the mirror of the code is read in this way.

## Main results

* `FloerAnalysis.CodeCells.IsReading`: ends as darts, arcs as edges, base as marked corners.
* `FloerAnalysis.CodeCells.exists_signs`: the signs of the charts of a code against the frames.
* `FloerAnalysis.CodeCells.exists_isReading`: the code or its mirror has such a reading.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.CodeCells

/-- The end to which the end `j` goes when the coordinates are multiplied by the signs `e₁`,
`e₂`. -/
def endFlip (e₁ e₂ : ℤ) (j : ZMod 4) : ZMod 4 :=
  if e₁ = e₂ then (if e₁ = 1 then j else j + 2) else (if e₁ = 1 then -j else 2 - j)

/-- Flipping an end twice returns it. -/
theorem endFlip_endFlip (e₁ e₂ : ℤ) (j : ZMod 4) : endFlip e₁ e₂ (endFlip e₁ e₂ j) = j := by
  have : ∀ j : ZMod 4, j + 2 + 2 = j ∧ - -j = j ∧ 2 - (2 - j) = j := by decide
  unfold endFlip
  split_ifs <;> simp [this j]

/-- A flipped end stays in its family. -/
theorem endColour_endFlip (e₁ e₂ : ℤ) (j : ZMod 4) :
    Cells.endFamily (endFlip e₁ e₂ j) = Cells.endFamily j := by
  have : ∀ j : ZMod 4, Cells.endFamily (j + 2) = Cells.endFamily j ∧
      Cells.endFamily (-j) = Cells.endFamily j ∧
      Cells.endFamily (2 - j) = Cells.endFamily j := by decide
  unfold endFlip
  split_ifs <;> simp [this j]

/-- Equal signs turn ends and corners alike. -/
theorem flip_of_eq {e : ℤ} (he : e = 1 ∨ e = -1) (j : ZMod 4) :
    endFlip e e (j + 1) = endFlip e e j + 1 ∧
      CornerChart.quarterFlip e e j = endFlip e e j := by
  rcases he with rfl | rfl <;> revert j <;> decide

/-- Opposite signs turn the mirrored ends and corners alike. -/
theorem flip_of_ne {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) (h : e₁ ≠ e₂)
    (j : ZMod 4) :
    endFlip e₁ e₂ (-(j + 1)) = endFlip e₁ e₂ (-j) + 1 ∧
      CornerChart.quarterFlip e₁ e₂ (-j - 1) = endFlip e₁ e₂ (-j) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    first | exact absurd rfl h | (revert j; decide)

/-- A point of an axis with the signed coordinates of a point in the direction `j` has the
direction of the flipped end. -/
theorem exists_eq_mul_dir {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    {j : ZMod 4} {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : z = (r : ℂ) * Cells.dir j)
    (hre0 : z.re = 0 → w.re = 0) (him0 : z.im = 0 → w.im = 0)
    (hre : z.re ≠ 0 → 0 < (e₁ : ℝ) * (z.re * w.re))
    (him : z.im ≠ 0 → 0 < (e₂ : ℝ) * (z.im * w.im)) :
    ∃ s : ℝ, 0 < s ∧ s = ‖w‖ ∧ w = (s : ℂ) * Cells.dir (endFlip e₁ e₂ j) := by
  have d0 : Cells.dir 0 = 1 := rfl
  have d1 : Cells.dir 1 = Complex.I := by simp [Cells.dir, show (1 : ZMod 4).val = 1 from rfl]
  have d2 : Cells.dir 2 = -1 := by simp [Cells.dir, show (2 : ZMod 4).val = 2 from rfl]
  have d3 : Cells.dir 3 = -Complex.I := by
    simp [Cells.dir, show (3 : ZMod 4).val = 3 from rfl, pow_succ]
  suffices h : ∃ s : ℝ, 0 < s ∧ w = (s : ℂ) * Cells.dir (endFlip e₁ e₂ j) by
    obtain ⟨s, hs, hw⟩ := h
    refine ⟨s, hs, ?_, hw⟩
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    simp [Cells.dir]
  have re_real : ∀ {t : ℝ}, w.im = 0 → t = w.re → w = (t : ℂ) := fun h ht =>
    Complex.ext (by simp [ht]) (by simp [h])
  subst hz
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp only [d0, d1, d2, d3, mul_one, mul_neg, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, sub_self, add_zero, neg_zero, ne_eq, hr.ne', neg_eq_zero,
      not_false_eq_true, forall_true_left, not_true, IsEmpty.forall_iff] at hre0 him0 hre him <;>
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    simp only [endFlip, Int.reduceNeg, if_true, if_false,
      show (-(0 : ZMod 4)) = 0 from rfl, show (-(1 : ZMod 4)) = 3 from rfl,
      show (-(2 : ZMod 4)) = 2 from rfl, show (-(3 : ZMod 4)) = 1 from rfl,
      show (2 - 0 : ZMod 4) = 2 from rfl, show (2 - 1 : ZMod 4) = 1 from rfl,
      show (2 - 2 : ZMod 4) = 0 from rfl, show (2 - 3 : ZMod 4) = 3 from rfl,
      show (0 + 2 : ZMod 4) = 2 from rfl, show (1 + 2 : ZMod 4) = 3 from rfl,
      show (2 + 2 : ZMod 4) = 0 from rfl, show (3 + 2 : ZMod 4) = 1 from rfl,
      show ((1 : ℤ) = -1) = False from by simp, show ((-1 : ℤ) = 1) = False from by simp,
      d0, d1, d2, d3] <;>
    push_cast at hre him ⊢ <;>
    first
      | exact ⟨w.re, by nlinarith, Complex.ext (by simp) (by simp [him0])⟩
      | exact ⟨-w.re, by nlinarith, Complex.ext (by simp) (by simp [him0])⟩
      | exact ⟨w.im, by nlinarith, Complex.ext (by simp [hre0]) (by simp)⟩
      | exact ⟨-w.im, by nlinarith, Complex.ext (by simp [hre0]) (by simp)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  (P : Cells.CurvePair S g)

/-! ### A chart of a code against the frame -/

/-- The signs by which the coordinates of a crossing chart differ from those of the frame on a
disc of radius `r`. -/
def HasSigns (p : P.Crossing) (c : OpenPartialHomeomorph (univ : Set S) ℂ) (r : ℝ)
    (e₁ e₂ : ℤ) : Prop :=
  ∀ z ∈ ball (0 : ℂ) r, ((c.symm z : S)) ∈ (P.frame p).chart.source ∧
    (z.re ≠ 0 → 0 < (e₁ : ℝ) * (z.re * ((P.frame p).chart (c.symm z : S)).re)) ∧
    (z.im ≠ 0 → 0 < (e₂ : ℝ) * (z.im * ((P.frame p).chart (c.symm z : S)).im))

variable {P} {p : P.Crossing} {c : OpenPartialHomeomorph (univ : Set S) ℂ}

/-- A crossing chart has signs against the frame, and their product is its local sign. -/
theorem exists_hasSigns
    (hc : Manifold3.IsCrossingChart univ (P.union false) (P.union true) (p : S) c) :
    ∃ (r : ℝ) (e₁ e₂ : ℤ), 0 < r ∧ r ≤ 1 ∧ (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧
      HasSigns P p c r e₁ e₂ ∧
      Complex.localSign (fun z => (P.frame p).chart (c.symm z : S)) 0 = (e₁ : ℝ) * e₂ := by
  obtain ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hT⟩ :=
    CornerChart.exists_signs hc (P.isCrossingChart_frame p)
  set χ := (P.frame p).chart
  have hs : HasSigns P p c r e₁ e₂ := fun z hz => by
    obtain ⟨ha, hb⟩ := hT z hz
    exact ⟨by simpa [CornerChart.onUniv] using ha, hb⟩
  have hball : ball (0 : ℂ) r ⊆ c.target := hc.1 ▸ ball_subset_ball hr1
  refine ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hs, CodeOrientation.localSign_eq_mul hr ?_ ?_ ?_ h₁ h₂
    (fun z hz => (hs z hz).2.1) fun z hz => (hs z hz).2.2⟩
  · exact χ.continuousOn.comp
      (continuous_subtype_val.comp_continuousOn (c.continuousOn_symm.mono hball))
      fun z hz => (hs z hz).1
  · exact fun z hz z' hz' e => c.symm.injOn (hball hz) (hball hz')
      (Subtype.ext (χ.injOn (hs z hz).1 (hs z' hz').1 e))
  · show χ (c.symm 0 : S) = 0
    rw [hc.2.1, ← (P.frame p).symm_zero]
    exact χ.right_inv (by simp [χ, (P.frame p).target_eq])

variable {r : ℝ} {e₁ e₂ : ℤ}

/-- Near its crossing an end of a chart runs inside the edge of the flipped dart. -/
theorem eventually_mem_edge
    (hc : Manifold3.IsCrossingChart univ (P.union false) (P.union true) (p : S) c)
    (hr : 0 < r) (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (hs : HasSigns P p c r e₁ e₂) (j : ZMod 4) :
    ∀ᶠ y in 𝓝 (p : S), ∀ s ∈ Ioo (0 : ℝ) 1, y = (c.symm (s * Complex.I ^ j.val) : S) →
      y ∈ P.edgePath (p, endFlip e₁ e₂ j) '' Ioo 0 1 := by
  set F := P.frame p
  set e : P.Dart := (p, endFlip e₁ e₂ j)
  have hl := (P.len_spec e).1
  have h0 : (0 : ℂ) ∈ F.chart.target := by simp [F.target_eq]
  have hp : (p : S) ∈ F.chart.source := mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target h0)
  have hp0 : F.chart p = 0 := (congrArg F.chart F.symm_zero).symm.trans (F.chart.right_inv h0)
  have hsmall : ∀ᶠ y in 𝓝 (p : S), y ∈ F.chart.source ∧
      ‖F.chart y‖ < min 1 (P.len e / F.radius) := by
    refine (F.chart.open_source.eventually_mem hp).and ?_
    have := (F.chart.continuousAt hp).norm
    refine this.eventually_lt continuousAt_const ?_
    rw [hp0, norm_zero]
    exact lt_min one_pos (div_pos hl F.radius_pos)
  have hc0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have hcs : ∀ᶠ y in 𝓝 (p : S), ‖c ⟨y, mem_univ y⟩‖ < r := by
    have h1 : ContinuousAt (fun y : S => c ⟨y, mem_univ y⟩) (p : S) := by
      refine ContinuousAt.comp (c.continuousAt ?_) (by fun_prop)
      rw [show (⟨(p : S), mem_univ _⟩ : (univ : Set S)) = c.symm 0 from Subtype.ext hc.2.1.symm]
      exact c.map_target hc0
    refine h1.norm.eventually_lt continuousAt_const ?_
    rw [show (⟨(p : S), mem_univ _⟩ : (univ : Set S)) = c.symm 0 from Subtype.ext hc.2.1.symm,
      c.right_inv hc0, norm_zero]
    exact hr
  filter_upwards [hsmall, hcs] with y ⟨hy, hyb⟩ hyc s hs1 heq
  set z : ℂ := (s : ℂ) * Cells.dir j
  have hz1 : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1.1.le]
    simpa [Cells.dir] using hs1.2
  have hzr : z ∈ ball (0 : ℂ) r := by
    rw [show (⟨y, mem_univ y⟩ : (univ : Set S)) = c.symm z from Subtype.ext heq,
      c.right_inv (hc.1 ▸ hz1)] at hyc
    exact mem_ball_zero_iff.2 hyc
  have heq' : y = (c.symm z : S) := heq
  set w := F.chart (c.symm z : S) with hw
  have hax := hc.2.2 z hz1
  have hwmem : w ∈ ball (0 : ℂ) 1 := F.target_eq ▸ F.chart.map_source (hs z hzr).1
  have hfx := F.mem_union_iff w hwmem
  rw [hw, F.chart.left_inv (hs z hzr).1, ← hw] at hfx
  obtain ⟨t, ht, htn, hwt⟩ := exists_eq_mul_dir h₁ h₂ hs1.1 (rfl : z = _)
    (fun h => hfx.2.1 (hax.2.2 h)) (fun h => hfx.1.1 (hax.1.2 h)) (hs z hzr).2.1 (hs z hzr).2.2
  rw [heq', ← hw, ← htn, lt_min_iff, lt_div_iff₀ F.radius_pos] at hyb
  refine ⟨F.radius * t / P.len e, ⟨div_pos (mul_pos F.radius_pos ht) hl,
    (div_lt_one hl).2 (by linarith [hyb.2])⟩, ?_⟩
  have h := F.symm_dir (endFlip e₁ e₂ j) t (by rw [abs_of_pos ht]; exact hyb.1)
  rw [← hwt, hw, F.chart.left_inv (hs z hzr).1, ← heq'] at h
  rw [h]
  show P.path _ _ (P.angleOf e + Cells.sgn (P.forward e) *
    (P.len e * (F.radius * t / P.len e))) = _
  rw [mul_div_cancel₀ _ hl.ne', mul_left_comm]
  rfl

/-- A corner of a code chart lies in the region of a point exactly when that is the region of
the flipped corner of the frame. -/
theorem cornerSet_subset_iff
    (hc : Manifold3.IsCrossingChart univ (P.union false) (P.union true) (p : S) c)
    (hr : 0 < r) (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (hs : HasSigns P p c r e₁ e₂) (j : ZMod 4) (y : S) :
    cornerSet c j ⊆ region univ (P.union false ∪ P.union true) y ↔
      P.cornerRegion (p, CornerChart.quarterFlip e₁ e₂ j) = P.regionOf y := by
  set F := P.frame p
  set e : P.Dart := (p, CornerChart.quarterFlip e₁ e₂ j)
  obtain ⟨z, hzj, hzr⟩ := Manifold3.exists_mem_sector_inter_ball j hr
  obtain ⟨hsrc, hre, him⟩ := hs z hzr
  have hy : (c.symm z : S) ∈ P.quarter e :=
    ⟨_, CornerChart.mem_sector_quarterFlip h₁ h₂ hzj
      (mem_ball_zero_iff.1 (F.target_eq ▸ F.chart.map_source hsrc))
      (hre (Manifold3.re_ne_zero_of_mem_sector hzj))
      (him (Manifold3.im_ne_zero_of_mem_sector hzj)), F.chart.left_inv hsrc⟩
  have hyR := P.quarter_subset_cornerRegion e hy
  have hreg : region univ (P.union false ∪ P.union true) y = P.regionOf y := by
    rw [region, ← Set.compl_eq_univ_sdiff]; rfl
  constructor
  · intro h
    have hyw := h ⟨z, hzj, rfl⟩
    rw [hreg] at hyw
    exact (connectedComponentIn_eq hyR).trans (connectedComponentIn_eq hyw).symm
  · intro h
    rw [region, hc.cornerSet_subset_iff]
    refine ⟨_, ⟨z, hzj, rfl⟩, ?_⟩
    show (c.symm z : S) ∈ region univ (P.union false ∪ P.union true) y
    rwa [hreg, ← h]

variable (P)

/-- **A connected piece of the curves without crossings lies in one edge.** -/
theorem subset_edge_of_isPreconnected {A : Set S} (hA : IsPreconnected A)
    (hsub : A ⊆ (P.union false ∪ P.union true) \ P.crossings) (e : P.Dart)
    (hmeet : (A ∩ P.edgePath e '' Ioo 0 1).Nonempty) : A ⊆ P.edgePath e '' Ioo 0 1 := by
  have hcl : IsClosed (P.edgePath e '' Icc 0 1) :=
    (isCompact_Icc.image (P.continuous_edgePath e)).isClosed
  have hin : ∀ y ∈ A, y ∈ P.edgePath e '' Icc 0 1 → y ∈ P.edgePath e '' Ioo 0 1 := by
    rintro _ hy ⟨t, ht, rfl⟩
    refine ⟨t, ⟨ht.1.lt_of_ne fun h => ?_, ht.2.lt_of_ne fun h => ?_⟩, rfl⟩
    · rw [← h, P.edgePath_zero] at hy
      exact (hsub hy).2 e.1.2
    · rw [h, P.edgePath_one] at hy
      exact (hsub hy).2 (P.flipDart e).1.2
  have hnear : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ O : Set S, IsOpen O ∧ P.edgePath e t ∈ O ∧
      ∀ y ∈ O, y ∈ (P.union false ∪ P.union true) \ P.crossings →
        y ∈ P.edgePath e '' Ioo 0 1 := by
    intro t ht
    obtain ⟨χ, ρ, hρ, -, htgt, h0, hax, hmem⟩ :=
      P.exists_edge_chart (mt P.path_mem_crossings_iff.2 (P.edgePath_not_mem_crossings e ht))
    have hl := (P.len_spec e).1
    set δ := min 1 (P.len e * min t (1 - t) / ρ)
    have hδ : 0 < δ :=
      lt_min one_pos (div_pos (mul_pos hl (lt_min ht.1 (by linarith [ht.2]))) hρ)
    refine ⟨χ.symm '' ball 0 δ, χ.isOpen_image_symm_of_subset_target isOpen_ball
      (htgt ▸ ball_subset_ball (min_le_left _ _)), ⟨0, mem_ball_self hδ, h0⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨hyu, -⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (min_le_left _ _) hz
    obtain ⟨hre, hoth⟩ := hmem z hz1
    have him : z.im = 0 := hre.1 (by
      cases hb : P.family e <;> rw [hb] at hoth <;> rcases hyu with h | h
      exacts [h, absurd h hoth, absurd h hoth, h])
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hzs : |z.re| < δ := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
    have h1 : |z.re| < P.len e * min t (1 - t) / ρ := hzs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hρ] at h1
    have h2 : |ρ * (Cells.sgn (P.forward e) * z.re)| < P.len e * min t (1 - t) := by
      cases P.forward e <;> simpa [abs_mul, abs_of_pos hρ, mul_comm] using h1
    rw [abs_lt] at h2
    have hm1 := mul_le_mul_of_nonneg_left (min_le_left t (1 - t)) hl.le
    have hm2 := mul_le_mul_of_nonneg_left (min_le_right t (1 - t)) hl.le
    refine ⟨(P.len e * t + ρ * (Cells.sgn (P.forward e) * z.re)) / P.len e,
      ⟨div_pos (by linarith) hl, (div_lt_one hl).2 (by linarith)⟩, ?_⟩
    rw [hzre, hax _ (hzs.trans_le (min_le_left _ _)), Complex.ofReal_re]
    show P.path _ _ _ = P.path _ _ _
    congr 1
    rw [mul_div_cancel₀ _ hl.ne', mul_add, mul_left_comm (Cells.sgn (P.forward e)) ρ, ← mul_assoc
      (Cells.sgn (P.forward e)) (Cells.sgn (P.forward e)) z.re, Cells.sgn_mul_self, one_mul]
    ring
  choose! O hOo hOmem hOsub using hnear
  intro y hy
  by_contra hyn
  obtain ⟨a, haA, t, ht, rfl⟩ := hmeet
  obtain ⟨b, hbA, hb1, hb2⟩ := hA (⋃ t ∈ Ioo (0 : ℝ) 1, O t) (P.edgePath e '' Icc 0 1)ᶜ
    (isOpen_biUnion hOo) hcl.isOpen_compl
    (fun x hx => by
      by_cases hxe : x ∈ P.edgePath e '' Icc 0 1
      · obtain ⟨u, hu, rfl⟩ := hin x hx hxe
        exact Or.inl (mem_iUnion₂.2 ⟨u, hu, hOmem u hu⟩)
      · exact Or.inr hxe)
    ⟨_, haA, mem_iUnion₂.2 ⟨t, ht, hOmem t ht⟩⟩ ⟨y, hy, fun h => hyn (hin y hy h)⟩
  obtain ⟨u, hu, hbu⟩ := mem_iUnion₂.1 hb1
  exact hb2 (image_mono Ioo_subset_Icc_self (hOsub u hu b hbu (hsub hbA)))

/-! ### The reading -/

/-- An identification of the ends of a code with the darts of a pair: quarter turns, arcs,
families, curves and the corners of the region of the basepoint correspond. -/
structure IsReading {m : ℕ} (w : S) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (circ : Fin m × Bool → Fin g) (B : Finset (Fin m × ZMod 4))
    (σ : Fin m × ZMod 4 ≃ P.Dart) : Prop where
  /-- The ends at one crossing go to the darts at one crossing, in their cyclic order. -/
  rot : ∀ p j, σ (p, j + 1) = ((σ (p, j)).1, (σ (p, j)).2 + 1)
  /-- An arc goes to an edge. -/
  flip : ∀ d, σ (edge d) = P.flipDart (σ d)
  /-- The families correspond. -/
  family : ∀ d, P.family (σ d) = CodeDarts.endColour d
  /-- The curves correspond. -/
  curve : ∀ d, P.curveIndex (σ d) = circ (d.1, CodeDarts.endColour d)
  /-- The corners of the region of the basepoint are the marked corners. -/
  base : ∀ d, d ∈ B ↔ P.IsMarked {w} (σ d)
  /-- The region of an unmarked corner is an open disc. -/
  isDisc : ∀ e, ¬ P.IsMarked {w} e → Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1)
  /-- A region without the basepoint has a corner. -/
  exists_corner : ∀ q ∈ P.off, w ∉ P.regionOf q → ∃ e, P.cornerRegion e = P.regionOf q

/-- **The signs of a code.**  Crossing charts that induce one orientation differ from the frames
by signs whose product is the same at all crossings.  Flipped by them, the two ends of an arc are
the two darts of one edge. -/
theorem exists_signs {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {pt : Fin m → S}
    {c : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ} (hinj : Function.Injective pt)
    (hcr : range pt = P.crossings)
    (hchart : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) (pt p) (c p))
    (hcoh : AreCoherentlyOriented c)
    (hedge : ∀ d : Fin m × ZMod 4, edge d ≠ d ∧ ∃ γ : ℝ → S, ContinuousOn γ (Icc 0 1) ∧
      γ 0 = pt d.1 ∧ γ 1 = pt (edge d).1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ P.union false ∪ P.union true ∧ γ t ∉ range pt) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ s ∈ Ioo (0 : ℝ) 1,
        γ t = ((c d.1).symm (s * Complex.I ^ d.2.val) : S)) ∧
      ∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ s ∈ Ioo (0 : ℝ) 1,
        γ t = ((c (edge d).1).symm (s * Complex.I ^ (edge d).2.val) : S)) :
    ∃ (ptc : Fin m ≃ P.Crossing) (r : Fin m → ℝ) (e₁ e₂ : Fin m → ℤ),
      (∀ p, (ptc p : S) = pt p) ∧ (∀ p, 0 < r p) ∧ (∀ p, e₁ p = 1 ∨ e₁ p = -1) ∧
      (∀ p, e₂ p = 1 ∨ e₂ p = -1) ∧ (∀ p, HasSigns P (ptc p) (c p) (r p) (e₁ p) (e₂ p)) ∧
      ((∀ p, e₁ p = e₂ p) ∨ ∀ p, e₁ p ≠ e₂ p) ∧
      ∀ d, P.flipDart (ptc d.1, endFlip (e₁ d.1) (e₂ d.1) d.2) =
        (ptc (edge d).1, endFlip (e₁ (edge d).1) (e₂ (edge d).1) (edge d).2) := by
  let ptc : Fin m ≃ P.Crossing := Equiv.ofBijective (fun p => ⟨pt p, hcr ▸ mem_range_self p⟩)
    ⟨fun p q e => hinj (congrArg Subtype.val e), fun y =>
      let ⟨p, hp⟩ := (hcr.symm ▸ y.2 : (y : S) ∈ range pt)
      ⟨p, Subtype.ext hp⟩⟩
  have hcc : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) (ptc p : S) (c p) :=
    fun p => hchart p
  choose r e₁ e₂ hr _ h₁ h₂ hs hsign using fun p => exists_hasSigns (hcc p)
  have hconst : ∀ p q, (e₁ p : ℝ) * e₂ p = (e₁ q : ℝ) * e₂ q := fun p q => by
    rw [← hsign p, ← hsign q]
    exact CodeOrientation.localSign_eq_of_areCoherentlyOriented hcoh
      (fun k => (P.frame (ptc k)).isPositive)
      (fun k => (hs k 0 (mem_ball_self (hr k))).1) p q
  let E : Fin m × ZMod 4 ≃ P.Dart := Equiv.prodShear ptc fun p =>
    Function.Involutive.toPerm (endFlip (e₁ p) (e₂ p)) (endFlip_endFlip _ _)
  have hE : ∀ d, E d = (ptc d.1, endFlip (e₁ d.1) (e₂ d.1) d.2) := fun d => rfl
  have hflip : ∀ d, E (edge d) = P.flipDart (E d) := by
    intro d
    obtain ⟨hne, γ, hγ, hk0, hk1, hin, ⟨ε₀, hε₀, hstart⟩, ⟨ε₁, hε₁, hend⟩⟩ := hedge d
    set A := γ '' Ioo 0 1
    have hA : IsPreconnected A :=
      isPreconnected_Ioo.image _ (hγ.mono Ioo_subset_Icc_self)
    have hAsub : A ⊆ (P.union false ∪ P.union true) \ P.crossings := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hin t ht).1, fun h => (hin t ht).2 (hcr ▸ h)⟩
    have hmeet : ∀ (a : Fin m × ZMod 4) (t₀ : ℝ) (l : Filter ℝ), l.NeBot → l ≤ 𝓝[Icc 0 1] t₀ →
        Ioo 0 1 ∈ l → t₀ ∈ Icc (0 : ℝ) 1 → γ t₀ = pt a.1 →
        (∀ᶠ t in l, ∃ s ∈ Ioo (0 : ℝ) 1,
          γ t = ((c a.1).symm (s * Complex.I ^ a.2.val) : S)) →
        A ⊆ P.edgePath (E a) '' Ioo 0 1 := by
      intro a t₀ l hl hle hio ht₀ hγ0 hev
      have hlim : Tendsto γ l (𝓝 (ptc a.1 : S)) := by
        have := (hγ t₀ ht₀).mono_left hle
        rwa [hγ0] at this
      obtain ⟨t, ⟨hmem, s, hs1, he⟩, ht⟩ := (((hlim.eventually (eventually_mem_edge (hcc a.1)
        (hr a.1) (h₁ a.1) (h₂ a.1) (hs a.1) a.2)).and hev).and hio).exists
      exact subset_edge_of_isPreconnected P hA hAsub _
        ⟨γ t, ⟨t, ht, rfl⟩, hE a ▸ hmem s hs1 he⟩
    have hd := hmeet d 0 (𝓝[>] 0) inferInstance
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
      (Ioo_mem_nhdsGT one_pos) (left_mem_Icc.2 zero_le_one) hk0
      (eventually_of_mem (Ioo_mem_nhdsGT hε₀) hstart)
    have hd' := hmeet (edge d) 1 (𝓝[<] 1) inferInstance
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
      (Ioo_mem_nhdsLT zero_lt_one) (right_mem_Icc.2 zero_le_one) hk1
      (eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) hend)
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨t, ht, het⟩ := hd ⟨_, hhalf, rfl⟩
    obtain ⟨u, hu', heu⟩ := hd' ⟨_, hhalf, rfl⟩
    rcases P.eq_or_eq_flipDart_of_edgePath_eq ht hu' (het.trans heu.symm) with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (E.injective h) hne
    · exact h
  refine ⟨ptc, r, e₁, e₂, fun p => rfl, hr, h₁, h₂, hs, ?_, fun d => ?_⟩
  · by_cases hneg : ∃ p, e₁ p ≠ e₂ p
    · obtain ⟨p₀, hp₀⟩ := hneg
      refine Or.inr fun p e => ?_
      have h := hconst p p₀
      rw [e] at h
      rcases h₁ p₀ with a | a <;> rcases h₂ p₀ with b | b <;> rcases h₂ p with d | d <;>
        rw [a, b, d] at h <;> simp [a, b] at hp₀ <;> norm_num at h
    · exact Or.inl fun p => by_contra fun h => hneg ⟨p, h⟩
  · rw [← hE, ← hE]
    exact (hflip d).symm

/-- **The ends of a code are darts.**  A code read off a pair of curve families on a Riemann
surface, or its mirror, has a reading. -/
theorem exists_isReading {m : ℕ} {w : S} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {B : Finset (Fin m × ZMod 4)}
    (h : IsCellCode (univ : Set S) (Function.uncurry (P.curve false))
      (Function.uncurry (P.curve true)) w edge circ B) :
    (∃ σ, IsReading P w edge circ B σ) ∨
      ∃ σ, IsReading P w (mirrorEdge edge) circ (mirrorBase B) σ := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, hcirc, hchart, hcoh, hedge, ⟨hw, hB⟩,
    hdisc, hcorner⟩ := h
  have hu : ∀ b, range (Function.uncurry (P.curve b)) = P.union b := fun b => by
    ext y
    simp [Cells.CurvePair.union, curveUnion, Function.uncurry]
  rw [hu, hu] at hw
  simp only [hu] at hB hedge hpt hchart hdisc hcorner
  have hoff : w ∈ P.off := by
    rw [P.mem_off_iff, Bool.forall_bool]
    exact ⟨fun h => hw.2 (Or.inl h), fun h => hw.2 (Or.inr h)⟩
  have hcr : ∀ y, y ∈ P.crossings ↔ y ∈ range pt := fun y => by
    rw [hpt]; rfl
  obtain ⟨ptc, r, e₁, e₂, hval, hr, h₁, h₂, hs, hsign, hflip'⟩ := exists_signs P hinj
    (ext fun y => (hcr y).symm) hchart hcoh fun d => by
      obtain ⟨-, hne, k, hk, hk0, hk1, hin, hstart, hend, -⟩ := hedge d
      exact ⟨hne, fun t => k t 0, hk.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
        fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩, hk0, hk1, hin, hstart, hend⟩
  have hcc : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) (ptc p : S) (c p) :=
    fun p => (hval p).symm ▸ hchart p
  let E : Fin m × ZMod 4 ≃ P.Dart := Equiv.prodShear ptc fun p =>
    Function.Involutive.toPerm (endFlip (e₁ p) (e₂ p)) (endFlip_endFlip _ _)
  have hE : ∀ d, E d = (ptc d.1, endFlip (e₁ d.1) (e₂ d.1) d.2) := fun d => rfl
  have hflip : ∀ d, E (edge d) = P.flipDart (E d) := fun d => (hflip' d).symm
  have hfam : ∀ d, P.family (E d) = CodeDarts.endColour d := fun d => by
    rw [hE]
    exact endColour_endFlip _ _ _
  have hcurve : ∀ d, P.curveIndex (E d) = circ (d.1, CodeDarts.endColour d) := by
    intro d
    have hon : ∀ b, (ptc d.1 : S) ∈ range (P.curve b (circ (d.1, b))) := fun b => by
      obtain ⟨⟨u, hu⟩, v, hv⟩ := hcirc d.1
      rw [hval]
      cases b
      exacts [⟨u, hu⟩, ⟨v, hv⟩]
    obtain ⟨u, hu⟩ := hon (CodeDarts.endColour d)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h1 := P.path_angleOf (E d)
    rw [hfam] at h1
    exact (P.eq_of_path_eq (h1.trans (hu.symm : _ = P.path _ _ θ))).1
  set Q : Fin m × ZMod 4 → P.Dart :=
    fun d => (ptc d.1, CornerChart.quarterFlip (e₁ d.1) (e₂ d.1) d.2) with hQ
  have hsub : ∀ d y, cornerSet (c d.1) d.2 ⊆ region univ (P.union false ∪ P.union true) y ↔
      P.cornerRegion (Q d) = P.regionOf y := fun d y =>
    cornerSet_subset_iff (hcc d.1) (hr d.1) (h₁ d.1) (h₂ d.1) (hs d.1) d.2 y
  have hbase : ∀ d, d ∈ B ↔ P.IsMarked {w} (Q d) := fun d => by
    rw [hB, hsub, Cells.CurvePair.IsMarked, disjoint_singleton_right, not_not]
    exact ⟨fun h => h ▸ mem_connectedComponentIn hoff, fun h => connectedComponentIn_eq h⟩
  have hd : ∀ e, ¬ P.IsMarked {w} e → Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1) := by
    intro e he
    obtain ⟨d, rfl⟩ : ∃ d, Q d = e := ⟨(ptc.symm e.1,
      CornerChart.quarterFlip (e₁ (ptc.symm e.1)) (e₂ (ptc.symm e.1)) e.2), Prod.ext
        (ptc.apply_symm_apply e.1) (IND.involutive_quarterFlip (h₁ _) (h₂ _) e.2)⟩
    obtain ⟨y, hy, ⟨φ⟩⟩ := hdisc d fun h => he ((hbase d).1 h)
    have hyr := (hsub d y).1 hy
    rw [hyr]
    refine ⟨(Homeomorph.setCongr ?_).trans φ⟩
    rw [region, hu, hu, ← Set.compl_eq_univ_sdiff]; rfl
  have hcor : ∀ q ∈ P.off, w ∉ P.regionOf q → ∃ e, P.cornerRegion e = P.regionOf q := by
    intro q hq hwq
    rw [P.mem_off_iff, Bool.forall_bool] at hq
    obtain ⟨d, hdq⟩ := hcorner q ⟨mem_univ _, fun h => h.elim hq.1 hq.2⟩
      (by rwa [region, ← Set.compl_eq_univ_sdiff])
    exact ⟨_, (hsub d q).1 hdq⟩
  rcases hsign with hneg | hne
  swap
  · refine Or.inr ⟨(Function.Involutive.toPerm mirrorEnd mirrorEnd_mirrorEnd).trans E,
      ⟨fun p j => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, hd, hcor⟩⟩
    · show E (p, -(j + 1)) = ((E (p, -j)).1, (E (p, -j)).2 + 1)
      rw [hE, hE]
      exact Prod.ext rfl (flip_of_ne (h₁ p) (h₂ p) (hne p) j).1
    · show E (mirrorEnd (mirrorEdge edge d)) = P.flipDart (E (mirrorEnd d))
      rw [← hflip, mirrorEdge, mirrorEnd_mirrorEnd]
    · show P.family (E (mirrorEnd d)) = _
      rw [hfam]
      exact (show ∀ j : ZMod 4, decide (-j = 1 ∨ -j = 3) = decide (j = 1 ∨ j = 3) by decide) d.2
    · show P.curveIndex (E (mirrorEnd d)) = _
      rw [hcurve]
      congr 2
      exact (show ∀ j : ZMod 4, decide (-j = 1 ∨ -j = 3) = decide (j = 1 ∨ j = 3) by decide) d.2
    · show _ ↔ P.IsMarked {w} (E (mirrorEnd d))
      rw [mem_mirrorBase, hbase, hE, hQ]
      simp only [mirrorCorner, mirrorEnd]
      rw [(flip_of_ne (h₁ d.1) (h₂ d.1) (hne d.1) d.2).2]
  · refine Or.inl ⟨E, ⟨fun p j => ?_, hflip, hfam, hcurve, fun d => ?_, hd, hcor⟩⟩
    · rw [hE, hE, ← hneg p]
      exact Prod.ext rfl (flip_of_eq (h₁ p) j).1
    · rw [hbase, hE, hQ]
      simp only
      rw [← hneg d.1, (flip_of_eq (h₁ d.1) d.2).2]

end FloerAnalysis.CodeCells
