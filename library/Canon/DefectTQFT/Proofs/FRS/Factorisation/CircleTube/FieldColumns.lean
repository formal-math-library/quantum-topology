/-
The columns of the picture of a sheet that is cut, as ribbons of the column of two fields.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnTurn
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullDomain
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze

/-!
# The columns of a sheet that is cut, in the column

The four columns are given where the pull is, and their images are ribbons of the column of two
fields: a time along a column is chosen for each time of its ribbon, so that the rising ones have
the levels of the clock and the turning one passes the middle in the first seven fifteenths of it.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.columnStrand_mem_pullDomain`: the columns are where the pull is given.
* `DefectTQFT.FRS.Horseshoe.exists_columnTrack`: their images as ribbons of the column.
-/

open CategoryTheory Set Real Filter RibbonGraphB
open DefectTQFT.FRS.FieldsColumn (height middle)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.Horseshoe

variable {ε l s₀ s : ℝ}

/-- **The columns are where the pull is given**, the lower ones up to `78 ε` below the pole. -/
theorem columnStrand_mem_pullDomain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (h₀ : s₀ < 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) (b above : Bool) {t : ℝ}
    (ht : t ∈ columnTimes s) (hway : above = true ∨ columnWay t ≤ 78 * ε) :
    columnStrand b above l s₀ t ∈ pullDomain ε := by
  have hπ := pi_gt_three
  obtain ⟨⟨t0, t1⟩, -⟩ := ht
  have w0 : 0 ≤ columnWay t := mul_nonneg (by positivity) (sq_nonneg _)
  have w1 : columnWay t ≤ π / 2 := mul_le_of_le_one_right (by positivity) (by nlinarith)
  obtain ⟨hA, hB0, hB1⟩ := columnAside_mem hl h₀ t1 above
  have hfirst : ∀ p : ℝ × ℝ × ℝ, (polesUndo ε p).1 = p.1 := fun p => rfl
  rcases le_or_gt t s₀ with h | h
  · rw [(columnStrand_of_le b above l h₀ h).1]
    rcases eq_or_ne above true with rfl | hab
    · refine ⟨loopUndo_mem hε hε1 ?_ (by simp; positivity), ?_⟩
      · cases b <;> simp [columnTurn_eq, capAngle, side] <;> constructor <;> linarith
      · rw [← hfirst]
        cases b <;> simp only [columnTurn_eq, capAngle, side, Bool.false_eq_true, if_false, if_true,
          one_mul, neg_one_mul, sub_neg_eq_add, zero_add]
        · rw [(polesUndo_core hε hε1).1 ⟨by linarith, by linarith⟩]
          obtain ⟨⟨h1, h2⟩, -⟩ := polePlace_mem (t := columnWay t) ⟨by linarith, by linarith⟩
          rw [min_eq_right w0] at h1
          exact abs_lt.2 ⟨by linarith, by linarith⟩
        · rw [(polesUndo_core hε hε1).2 ⟨by linarith, by linarith⟩, sub_sub_cancel]
          obtain ⟨⟨h1, h2⟩, -⟩ := polePlace_mem (t := columnWay t) ⟨by linarith, by linarith⟩
          rw [min_eq_right w0] at h1
          exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain rfl : above = false := by simpa using hab
    have hw : columnWay t ≤ 78 * ε := hway.resolve_left (by simp)
    set u := columnTurn b false t with hu
    set x := if b then 0 else π with hx
    have e : spiralsUndo (tubeUndo (u, 0, 0)) = (-columnWay t, x, 0) := by
      have e0 : tubeUndo (u, 0, 0) = (0, π - u, 0) := by simp [tubeUndo, planeSpin]
      rw [e0]
      obtain ⟨p1, p2⟩ :=
        pole_cases.1 (show |-columnWay t| ≤ 7 / 20 by rw [abs_neg, abs_of_nonneg w0]; linarith)
      cases b
      · rw [show u = -columnWay t by simp [hu, columnTurn_eq, capAngle, side],
          corePlace_lower ⟨by linarith, by linarith⟩, p1, p2]
        simp [hx]
      · rw [show u = π + columnWay t by simp [hu, columnTurn_eq, capAngle, side],
          corePlace_upper ⟨by linarith, by linarith⟩,
          show π - (π + columnWay t) = -columnWay t by ring, p1, p2]
        simp [hx]
    have hz : ∀ c, c = 0 ∨ c = π → ∀ φ, discTurn c φ (poleRadius ε) (-columnWay t, x, 0) =
        (-columnWay t, x, 0) := fun c hc φ => by
      rcases eq_or_ne x c with rfl | hne
      · simp [discTurn, planeSpin]
      · refine discTurn_of_zero ?_
        have hd : π ^ 2 ≤ (x - c) ^ 2 + 0 ^ 2 := by
          rcases hc with rfl | rfl <;> cases b <;> simp [hx] at hne ⊢
        rw [poleRadius_of_ge hε (by nlinarith), mul_zero]
    have et : turnsUndo ε (-columnWay t, x, 0) = (-columnWay t, x, 0) := by
      rw [turnsUndo, Function.comp_apply, Function.comp_apply, hz 0 (Or.inl rfl),
        hz π (Or.inr rfl)]
      refine discTurn_middle_of_far hε _ ?_
      show 4 * ε ≤ |x - π / 2|
      cases b <;> simp [hx] <;> rw [le_abs] <;> exact Or.inl (by linarith)
    refine ⟨?_, ?_⟩
    · rw [loopUndo, Function.comp_apply, Function.comp_apply, Function.comp_apply, e, et,
        bendUndo]
      have hc : bendCutoff x = 1 :=
        bendCutoff_of_near (by cases b <;> simp [hx])
      simp only [hc, mul_one, zero_add]
      set L := lowerWeight (-columnWay t / ε)
      have L0 : 0 ≤ L := smoothTransition.nonneg _
      have L1 : L ≤ 1 := smoothTransition.le_one _
      obtain ⟨d0, d1⟩ := cubeDepth_mem (-columnWay t * L / ε)
      have hz' : |-columnWay t * L| ≤ 78 * ε := by
        rw [abs_mul, abs_neg, abs_of_nonneg w0, abs_of_nonneg L0]
        exact (mul_le_of_le_one_right w0 L1).trans hw
      have hd : ε * cubeDepth (-columnWay t * L / ε) ≤ 78 * ε := by
        refine (mul_le_mul_of_nonneg_left d1 hε.le).trans ?_
        rw [abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne']
        exact hz'
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · dsimp only
        linarith [mul_nonneg hε.le d0]
      · dsimp only
        linarith
      · cases b <;> simp [hx] <;> linarith
      · dsimp only
        linarith
    · rw [e, abs_neg, abs_of_nonneg w0]
      linarith
  have hwε : columnWay t ≤ ε / 16 := by
    rw [columnWay]
    nlinarith [pi_lt_d2, mul_le_mul_of_nonneg_left
      (show (1 - t) ^ 2 ≤ ε / 256 by nlinarith) (show 0 ≤ π / 2 by positivity)]
  rw [columnStrand_eq]
  set w := side above * columnWay t with hw
  obtain ⟨h1, h2⟩ : -(ε / 16) ≤ w ∧ w ≤ ε / 16 := by
    cases above <;> simp [hw, side] <;> constructor <;> linarith
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  set u := capAngle b - side b * w with hu
  refine ⟨?_, ?_⟩
  · obtain ⟨e1, ⟨e2, e3⟩, e4⟩ := loopUndo_bounds hε hε1 le_rfl (by linarith)
      (show u ∈ Icc (-(2 * ε)) (π + 2 * ε) by
        cases b <;> simp [hu, capAngle, side] <;> constructor <;> linarith)
      (show |-side b * columnAbove l s₀ t| + |columnAside above l s₀ t| ≤ 2 * ε by
        rw [abs_mul, abs_neg, show |side b| = 1 by cases b <;> simp [side], one_mul,
          abs_of_nonneg hB0]
        linarith)
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith⟩
  · rw [← hfirst]
    cases b
    · rw [show u = w by simp [hu, capAngle, side],
        polesUndo_lowerPole hε hε1 ⟨h1, by linarith⟩ (hA.trans (by linarith))]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rw [show u = π - w by simp [hu, capAngle, side],
        polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ (hA.trans (by linarith))]
      exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### The times along a column -/

/-- An increasing change of the time, kept in an open set about the times that are wanted. -/
theorem exists_clampedTime {θ : ℝ → ℝ} {σ : ℝ} {O : Set ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv θ t) (h0 : θ 0 = σ) (h1 : θ 1 = 1) (hO : IsOpen O)
    (hI : Icc σ 1 ⊆ O) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ t ∈ O) ∧ EqOn φ θ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧ φ '' Icc 0 1 = Icc σ 1 ∧
      StrictMonoOn φ (Icc 0 1) := by
  have hmono : StrictMonoOn θ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hθ.continuous.continuousOn fun t ht => hθ' t (interior_subset ht)
  have himg : θ '' Icc 0 1 = Icc σ 1 := by
    rw [← h0]
    nth_rw 2 [← h1]
    refine Subset.antisymm (image_subset_iff.2 fun t ht =>
      ⟨hmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1, hmono.monotoneOn ht
        (right_mem_Icc.2 zero_le_one) ht.2⟩) ?_
    exact intermediate_value_Icc zero_le_one hθ.continuous.continuousOn
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_cthickening_subset_open
    (hO.preimage hθ.continuous) fun t ht => hI (himg ▸ mem_image_of_mem θ ht)
  obtain ⟨f, hf, hf', hf1, hf2⟩ := Canon.exists_bounded_squeeze (show (1 : ℝ) < 1 + δ by linarith)
  obtain ⟨g, hg, hg', hg1, hg2⟩ := Canon.exists_bounded_squeeze (show (0 : ℝ) < δ by linarith)
  set c : ℝ → ℝ := fun t => -g (-f t)
  have hc : ContDiff ℝ ∞ c := (hg.comp hf.neg).neg
  have hid : EqOn c id (Icc 0 1) := fun t ht => by
    simp [c, hf1 t ht.2, hg1 (-t) (by linarith [ht.1])]
  have hmem : ∀ t, c t ∈ Icc (-δ) (1 + δ) := fun t => by
    refine ⟨by linarith [hg2 (-f t)], ?_⟩
    rcases le_or_gt 0 (f t) with h | h
    · simp only [c, hg1 (-f t) (by linarith)]
      linarith [hf2 t]
    · have := (strictMono_of_deriv_pos hg').monotone (show (0 : ℝ) ≤ -f t by linarith)
      rw [hg1 0 le_rfl] at this
      linarith
  have heq : EqOn (θ ∘ c) θ (Icc 0 1) := fun t ht => congrArg θ (hid ht)
  refine ⟨θ ∘ c, hθ.comp hc, fun t => hsub ?_, heq, fun t ht => ?_, heq.image_eq.trans himg,
    hmono.congr heq.symm⟩
  · obtain ⟨m1, m2⟩ := hmem t
    refine Metric.mem_cthickening_of_dist_le (c t) (max 0 (min 1 (c t))) δ _
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    constructor <;>
      rcases le_total (c t) 0 with h | h <;> rcases le_total (c t) 1 with h' | h' <;>
        simp [h, h'] <;> linarith
  · have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    rw [← ((hθ.comp hc).differentiable (by simp) t).derivWithin hu,
      derivWithin_congr heq (heq ht), (hθ.differentiable (by simp) t).derivWithin hu]
    exact hθ' t ht

/-- The time along a rising column at which it has the level of a rising clock. -/
theorem exists_risingTime {Z h : ℝ → ℝ} {σ : ℝ} {O : Set ℝ} (hO : IsOpen O) (hσ : σ ≤ 1)
    (hI : Icc σ 1 ⊆ O) (hZ : ContDiffOn ℝ ∞ Z O) (hZ' : ∀ u ∈ Icc σ 1, 0 < deriv Z u)
    (hh : ContDiff ℝ ∞ h) (hh' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv h t) (h0 : h 0 = Z σ)
    (h1 : h 1 = Z 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv θ t) ∧ θ 0 = σ ∧ θ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Z (θ t) = h t := by
  obtain ⟨H, hH, hH', hHsurj, hHeq⟩ := Canon.exists_extension_deriv_pos hO hσ hI hZ hZ'
  have hmono := strictMono_of_deriv_pos hH'
  set e := (hmono.orderIsoOfSurjective H hHsurj).toHomeomorph
  have hinv : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (f' := deriv H) (fun t => (hH' t).ne')
    (fun t => (hH.differentiable (by simp) t).hasDerivAt) hH
  have hHe : ∀ y, H (e.symm y) = y := fun y => e.apply_symm_apply y
  have hθ : ContDiff ℝ ∞ (e.symm ∘ h) := hinv.comp hh
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (e.symm ∘ h) t := fun t ht => by
    have h2 := ((hH.differentiable (by simp) ((e.symm ∘ h) t)).hasDerivAt.comp t
      (hθ.differentiable (by simp) t).hasDerivAt)
    have h3 := h2.unique (((hh.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hHe (h y)))
    exact pos_of_mul_pos_right (h3 ▸ hh' t ht) (hH' _).le
  have e0 : (e.symm ∘ h) 0 = σ := hmono.injective (by
    rw [Function.comp_apply, hHe, hHeq (left_mem_Icc.2 hσ), h0])
  have e1 : (e.symm ∘ h) 1 = 1 := hmono.injective (by
    rw [Function.comp_apply, hHe, hHeq (right_mem_Icc.2 hσ), h1])
  refine ⟨_, hθ, hd, e0, e1, fun t ht => ?_⟩
  have hm : StrictMonoOn (e.symm ∘ h) (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hθ.continuous.continuousOn fun u hu => hd u (interior_subset hu)
  rw [← hHeq ⟨e0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
    e1 ▸ hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩]
  exact hHe (h t)

/-- Only the rays of the velocity and of the framing of a ribbon matter, the latter up to the
velocity: the image of a ribbon under a map, at an increasing time. -/
theorem map_curveFigureOn_time {C : Type u} [Category.{v} C] (X : C)
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ μ P ν : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} {I J : Set ℝ}
    (hIJ : φ '' J = I) {k : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hP : ∀ t ∈ J, P t = G (γ (φ t)) ∧ ∃ d > (0 : ℝ),
      deriv P t = d • fderiv ℝ G (γ (φ t)) (deriv γ (φ t)))
    (hν : ∀ t ∈ J, ν t = b • (fderiv ℝ G (γ (φ t)) (μ (φ t)) + k t • deriv P t)) :
    (Figure.map G (curveFigureOn I γ μ 1 X)).1 = (curveFigureOn J P ν 1 X).1 := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨u, hu, α, hα, β, hβ, e, rfl⟩, rfl⟩
    rw [← hIJ] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    obtain ⟨e1, d, hd, e2⟩ := hP t ht
    refine ⟨t, ht, α / d, div_pos hα hd, β / b, div_pos hβ hb, e / d - β * k t, ?_⟩
    refine Prod.ext e1.symm (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [map_smul, e2, smul_smul, mul_one, div_mul_cancel₀ _ hd.ne']
    · simp only [map_add, map_smul, hν t ht, e2, smul_smul, smul_add,
        div_mul_cancel₀ _ hb.ne', add_assoc, ← add_smul]
      congr 2
      field_simp
      ring
  · rintro _ ⟨t, ht, α, hα, β, hβ, e, rfl⟩
    obtain ⟨e1, d, hd, e2⟩ := hP t ht
    refine ⟨_, ⟨φ t, hIJ ▸ mem_image_of_mem φ ht, α * d, mul_pos hα hd, β * b, mul_pos hβ hb,
      β * b * k t * d + e * d, rfl⟩, ?_⟩
    refine Prod.ext e1.symm (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp only [map_smul, e2, smul_smul, mul_one]
    · simp only [map_add, map_smul, hν t ht, e2, smul_smul, smul_add, add_assoc, ← add_smul]
      congr 2
      ring

/-! ### The tracks -/

/-- The ribbon of the column above or below the field of the half `b`. -/
def columnRibbon (b above : Bool) : FieldsRibbon :=
  (b, if above then .left else .right)

/-- The four columns as ribbons of the column of two fields: `c` is the scale of the windows. -/
structure IsColumnTrack (ε c δ : ℝ) (Ψ : Bool → ℝ → ℝ)
    (P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ∀ b above, ContDiff ℝ ∞ (P (columnRibbon b above)) ∧
    ContDiff ℝ ∞ (ν (columnRibbon b above))
  omit_ray : ∀ b above, ∃ k : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
    let d := depthCoord (deriv (P (columnRibbon b above)) t) (ν (columnRibbon b above) t)
    d.im = k * d.re → 0 < d.re
  inside : ∀ b above, ∀ t ∈ Icc (0 : ℝ) 1,
    (P (columnRibbon b above) t).1 ∈ Ioo (0 : ℝ) 1 ∧
      (P (columnRibbon b above) t).2.1 ∈ Ioo (0 : ℝ) 1
  height_eq : ∀ b above, columnRibbon b above ≠ (true, .left) → ∀ t ∈ Icc (0 : ℝ) 1,
    (P (columnRibbon b above) t).2.2 = Ψ false (height (columnRibbon b above) t) ∧
      0 < (deriv (P (columnRibbon b above)) t).2.2
  left_front : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (P (b, .left) t).1 ∧
    (t < 1 → Ψ false (1 / 4) ≤ (P (b, .left) t).2.2 → 1 / 2 < (P (b, .left) t).1)
  right_back : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, (P (b, .right) t).1 ≤ 1 / 2 ∧
    (t < 1 → -8 < height (b, .right) t → (P (b, .right) t).1 < 1 / 2)
  halves : ∀ t ∈ Icc (0 : ℝ) 1,
    (P (false, .left) t).2.1 ≤ 1 / 2 ∧ 1 / 2 ≤ (P (true, .left) t).2.1 ∧
      (P (false, .right) t).2.1 < 1 / 2 ∧ 1 / 2 < (P (true, .right) t).2.1
  outer_box : ∀ t ∈ Icc (0 : ℝ) 1,
    (height (false, .right) t ∈ Icc (-7 : ℝ) (-6) →
        (P (false, .right) t).2.1 < handleSide δ 0) ∧
      (height (true, .right) t ∈ Icc (-7 : ℝ) (-6) →
        handleSide δ 1 < (P (true, .right) t).2.1)
  turn_above : ∀ t ∈ Icc (0 : ℝ) 1, Ψ false (-8) < (P (true, .left) t).2.2 ∧
    (P (true, .left) t).2.2 ≤ Ψ false 3 ∧ ((P (true, .left) t).2.2 = Ψ false 3 ↔ t = 1)
  turn_start : ∀ t ∈ Icc (0 : ℝ) 1,
    (t ≤ 1 / 15 → (P (true, .left) t).2.2 ≤ Ψ false (-7)) ∧
      ((P (true, .left) t).2.1 = 1 / 2 → (P (true, .left) t).2.2 ≤ Ψ false (-7))
  turn_box : ∀ t ∈ Icc (0 : ℝ) 1, 0 < t →
    (t ≤ 4 / 15 → (P (true, .left) t).2.2 < Ψ false (-7)) ∧
      ((P (true, .left) t).2.2 < Ψ false (-7) ∨ handleSide δ 1 < (P (true, .left) t).2.1)
  turn_order : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
    (P (true, .left) x).2.2 = (P (true, .left) y).2.2 →
      (P (true, .left) x).2.1 < (P (true, .left) y).2.1
  turn_velocity : ∀ t ∈ Icc (0 : ℝ) 1,
    ((deriv (P (true, .left)) t).2.2 = 0 → 0 < (deriv (P (true, .left)) t).2.1) ∧
      (t ≤ 1 / 15 → (deriv (P (true, .left)) t).2.2 < 0) ∧
        (7 / 15 ≤ t → 0 < (deriv (P (true, .left)) t).2.2)
  handle : P (false, .left) 0 = (1 / 2, 1 / 2, Ψ false (-6)) ∧
    P (true, .left) 0 = (1 / 2, 1 / 2, Ψ false (-7))
  field : ∀ b above, P (columnRibbon b above) 1 =
    (1 / 2, windowSide c b (if above then -2 else -1), Ψ false 3)
  leg : ∀ b above (e : Bool), (above = true ∨ e = true) →
    (deriv (P (columnRibbon b above)) (level e)).1 = 0 ∧
      0 < (ν (columnRibbon b above) (level e)).1
  floor : ∀ b, P (b, .right) 0 = (1 / 2, middle b, 0) ∧ ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ),
    (P (b, .right) t).1 = 1 / 2 ∧ (P (b, .right) t).2.1 = middle b ∧
      ν (b, .right) t = (1, 0, 0)

/-- The place across a ribbon forgets multiples of the velocity. -/
theorem depthCoord_affine (a c k : ℝ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord (a • T) (c • (ν + k • a • T))).re = a ^ 2 * c * (depthCoord T ν).re ∧
      (depthCoord (a • T) (c • (ν + k • a • T))).im = a * c * (depthCoord T ν).im := by
  simp only [re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  constructor <;> ring

variable {Ψ : Bool → ℝ → ℝ}

/-- A clock along a ribbon rises at the rate of its span. -/
theorem deriv_clock_linear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a m t : ℝ) :
    deriv (fun u => f (a + m * u)) t = deriv f (a + m * t) * m := by
  have h : HasDerivAt (fun u => f (a + m * u)) (deriv f (a + m * t) * (m * 1)) t :=
    (hf.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_mul m).const_add a)
  rw [h.deriv, mul_one]

/-- The times along the columns for the times of their ribbons. -/
theorem exists_columnTrackTime (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hs : 0 < s) (hsε : s ≤ ε / 4000) (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1)
    (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) (hΨ : IsFieldClock ε (l / 16) s Ψ) (b above : Bool) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ t ∈ columnSlabTimes ε l s₀ b above) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (columnStart ε s above) 1 ∧ 0 < deriv φ t) ∧
      φ '' Icc 0 1 = Icc (columnStart ε s above) 1 ∧ StrictMonoOn φ (Icc 0 1) ∧
      φ 0 = columnStart ε s above ∧ φ 1 = 1 ∧
      (columnRibbon b above ≠ (true, .left) → ∀ t ∈ Icc (0 : ℝ) 1,
        (columnCurve ε l s₀ b above (φ t)).2.2 = Ψ false (height (columnRibbon b above) t) ∧
          0 < deriv (fun u => Ψ false (height (columnRibbon b above) u)) t) ∧
      (columnRibbon b above = (true, .left) → ∀ t ∈ Icc (0 : ℝ) 1,
        (t ≤ 1 / 15 → π / 2 - columnWay (φ t) ≤ ε / 100) ∧
          (t ≤ 4 / 15 → π / 2 - columnWay (φ t) ≤ ε / 80) ∧
            (7 / 15 ≤ t → ε / 20 < π / 2 - columnWay (φ t))) := by
  have hπ := pi_gt_three
  have hsh : s ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hs, by linarith⟩
  have hO := isOpen_columnSlabTimes ε l s₀ b above
  have hI := Icc_subset_columnSlabTimes hε hε1 hl hlε hs₀.2 hs₀ε hsh b above
  have hσ := (columnStart_mem hε hε1 (Ioc_subset_Icc_self hsh) above).2.le
  suffices h : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv θ t) ∧
      θ 0 = columnStart ε s above ∧ θ 1 = 1 ∧
      (columnRibbon b above ≠ (true, .left) → ∀ t ∈ Icc (0 : ℝ) 1,
        (columnCurve ε l s₀ b above (θ t)).2.2 = Ψ false (height (columnRibbon b above) t) ∧
          0 < deriv (fun u => Ψ false (height (columnRibbon b above) u)) t) ∧
      (columnRibbon b above = (true, .left) → ∀ t ∈ Icc (0 : ℝ) 1,
        (t ≤ 1 / 15 → π / 2 - columnWay (θ t) ≤ ε / 100) ∧
          (t ≤ 4 / 15 → π / 2 - columnWay (θ t) ≤ ε / 80) ∧
            (7 / 15 ≤ t → ε / 20 < π / 2 - columnWay (θ t))) by
    obtain ⟨θ, hθ, hθ', h0, h1, hrise, hturn⟩ := h
    obtain ⟨φ, hφ, hφO, heq, hφ', himg, hmono⟩ := exists_clampedTime hθ hθ' h0 h1 hO hI
    refine ⟨φ, hφ, hφO, fun t ht => ⟨himg ▸ mem_image_of_mem φ ht, hφ' t ht⟩, himg, hmono,
      (heq (left_mem_Icc.2 zero_le_one)).trans h0, (heq (right_mem_Icc.2 zero_le_one)).trans h1,
      fun hr t ht => ?_, fun hr t ht => ?_⟩
    · rw [heq ht]
      exact hrise hr t ht
    · rw [heq ht]
      exact hturn hr t ht
  by_cases hr : columnRibbon b above = (true, .left)
  · obtain ⟨rfl, rfl⟩ : b = true ∧ above = true := by
      cases b <;> cases above <;> simp [columnRibbon] at hr ⊢
    have hps : π * s / 2 < ε / 100 := by nlinarith [pi_lt_d2]
    obtain ⟨f, hf, hf', hfp⟩ := Canon.exists_increasing_through 4
      (![0, 1 / 15, 4 / 15, 7 / 15, 1] : Fin 5 → ℝ)
      ![turnTime (π * s / 2), turnTime (ε / 100), turnTime (ε / 80), turnTime (ε / 16),
        turnTime (π / 2)]
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp <;> apply turnTime_lt <;> linarith)
    have hmono := strictMono_of_deriv_pos hf'
    refine ⟨f, hf, fun t _ => hf' t, ?_, (hfp 4).trans turnTime_pole,
      fun h => absurd rfl h, fun _ t ht => ?_⟩
    · exact (hfp 0).trans (by simp [columnStart, turnTime_handle])
    have h1 : f 1 = 1 := (hfp 4).trans turnTime_pole
    have ht1 : f t ≤ 1 := h1 ▸ hmono.monotone ht.2
    have key : ∀ (x e : ℝ), e ≤ π / 2 → f x = turnTime e → x ≤ 1 →
        (t ≤ x → π / 2 - columnWay (f t) ≤ e) ∧ (x ≤ t → e ≤ π / 2 - columnWay (f t)) := by
      intro x e he hx hx1
      have hm : f x ≤ 1 := h1 ▸ hmono.monotone hx1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := strictAntiOn_columnWay.antitoneOn ht1 hm (hmono.monotone h)
        rw [hx, columnWay_turnTime he] at this
        linarith
      · have := strictAntiOn_columnWay.antitoneOn hm ht1 (hmono.monotone h)
        rw [hx, columnWay_turnTime he] at this
        linarith
    exact ⟨(key _ _ (by linarith) (hfp 1) (by norm_num)).1,
      (key _ _ (by linarith) (hfp 2) (by simp; norm_num)).1,
      fun h => lt_of_lt_of_le (by linarith)
        ((key _ _ (by linarith) (hfp 3) (by simp; norm_num)).2 h)⟩
  obtain ⟨y₀, hht, hy₀, hy₁⟩ : ∃ y₀ : ℝ,
      height (columnRibbon b above) = (fun t => y₀ + (3 - y₀) * t) ∧ y₀ < 3 ∧
      Ψ false y₀ = (columnCurve ε l s₀ b above (columnStart ε s above)).2.2 := by
    obtain ⟨e1, e2, -⟩ := columnCurve_ends hε hε1 hl hlε hs₀ hs₀ε hs hsε b
    cases above
    · refine ⟨-11, ?_, by norm_num, by rw [e2]; exact hΨ.floor⟩
      cases b <;> rfl
    · cases b
      · refine ⟨-6, rfl, by norm_num, ?_⟩
        rw [e1, hΨ.handle.2]
        simp [side]
      · exact absurd rfl hr
  have hh : ContDiff ℝ ∞ fun u => Ψ false (height (columnRibbon b above) u) := by
    rw [hht]
    exact (hΨ.smooth false).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hh' : ∀ t, 0 < deriv (fun u => Ψ false (height (columnRibbon b above) u)) t := fun t => by
    simp only [hht]
    rw [deriv_clock_linear (hΨ.smooth false)]
    exact mul_pos (hΨ.rising _ _) (by linarith)
  obtain ⟨θ, hθ, hθ', h0, h1, heq⟩ := exists_risingTime hO hσ hI
    (Z := fun u => (columnCurve ε l s₀ b above u).2.2)
    (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn
      (contDiffOn_columnCurve hε hε1 b above))) (fun u hu => by
      obtain ⟨p, p0, hp⟩ := exists_hasDerivAt_columnHeight hε hε1 hl hlε hs₀.2 hs₀ε b above hu.2
        (columnWay_le_start hε hε1 hsh above hu).2
        fun hb ha => absurd (by simp [columnRibbon, hb, ha]) hr
      exact hp.deriv ▸ p0)
    hh (fun t _ => hh' t) (by simp only [hht, mul_zero, add_zero, hy₁])
    (by
      simp only [hht, mul_one, add_sub_cancel, hΨ.field.1,
        (columnCurve_ends hε hε1 hl hlε hs₀ hs₀ε hs hsε b).2.2 above])
  exact ⟨θ, hθ, hθ', h0, h1, fun _ t ht => ⟨heq t ht, hh' t⟩, fun h => absurd h hr⟩

/-- An upper column has the level of the bend only within `7 / 20` of its pole. -/
theorem columnWay_le_of_bend (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (hs : 0 < s) (hsε : s ≤ ε / 4000) (b : Bool)
    {u : ℝ} (hu : u ∈ Icc (columnStart ε s true) 1)
    (hz : columnLevel ε (valleyShift ε (7 / 20)) ≤ (columnCurve ε l s₀ b true u).2.2) :
    columnWay u ≤ 7 / 20 := by
  have hπ := pi_gt_three
  have hsh : s ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hs, by linarith⟩
  set t₇ := turnTime (π / 2 - 7 / 20)
  have hw₇ : columnWay t₇ = 7 / 20 := by
    rw [columnWay_turnTime (by linarith)]
    ring
  have ht₇ : t₇ < 1 := turnTime_pole ▸ turnTime_lt le_rfl (by linarith)
  have hlt : t₇ < s₀ := lt_of_lt_columnWay hε hs₀ ht₇.le (by rw [hw₇]; linarith)
  have hσ : side true * columnWay t₇ = 7 / 20 := by simp [side, hw₇]
  have hz₇ : (columnCurve ε l s₀ b true t₇).2.2 = columnLevel ε (valleyShift ε (7 / 20)) := by
    rw [columnCurve_side hε hε1 b true h₀ hlt.le (by rw [hσ]; constructor <;> linarith), hσ,
      valleyRise_of_ge hε (by linarith)]
    rfl
  by_contra hn
  have hu7 : u < t₇ := by
    by_contra h
    linarith [strictAntiOn_columnWay.antitoneOn (mem_Iic.2 ht₇.le) (mem_Iic.2 hu.2) (not_lt.1 h)]
  rw [← hz₇] at hz
  by_cases hb : b = true ∧ π / 2 - columnWay u ≤ ε / 20
  · obtain ⟨rfl, he⟩ := hb
    have h₇ : t₇ ∈ Icc (columnStart ε s true) 1 := ⟨hu.1.trans hu7.le, ht₇.le⟩
    obtain ⟨-, h1, -, -⟩ := turn_levels hε hε1 hl hlε h₀ hs₀ hs hsε hu
    obtain ⟨-, -, h2, -⟩ := turn_levels hε hε1 hl hlε h₀ hs₀ hs hsε h₇
    linarith [h1 he, h2 (by rw [hw₇]; linarith)]
  · have := strictMonoOn_columnHeight (σ := u) hε hε1 hl hlε h₀ hs₀ hsh b true hu.1
      (fun hb' _ => by linarith [not_le.1 fun h => hb ⟨hb', h⟩])
      (left_mem_Icc.2 hu.2) ⟨hu7.le, ht₇.le⟩ hu7
    linarith

/-- At the coupon across the glued disc a column leaves along the plane of the centres, framed
out of it. -/
theorem columnLeg_start (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) (hs : 0 < s)
    (hsε : s ≤ ε / 4000) (b : Bool) {γ μ : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ}
    (hγ : deriv γ 0 = deriv φ 0 • deriv (columnCurve ε l s₀ b true) (φ 0))
    (hμ : μ 0 = (12 / 5 : ℝ) • fderiv ℝ (valleyPull ε) (columnStrand (!b) true l s₀ (φ 0))
      (columnFraming (!b) true s₀ (φ 0))) (hφ : φ 0 = columnStart ε s true) :
    (deriv γ 0).1 = 0 ∧ 0 < (μ 0).1 := by
  have hπ := pi_gt_three
  have hπ' := pi_lt_d2
  rw [hγ, hμ, hφ]
  set σ := columnStart ε s true with hσ
  have hw : columnWay σ = π / 2 * (1 - s) := by
    rw [hσ, columnWay_columnStart hε (by linarith)]
    simp
  have ho : middleOffset b σ = side (!b) * (π * s / 2) := by
    rw [middleOffset, hw]
    ring
  have ho' : |middleOffset b σ| < ε / 80 := by
    have h2 : |π * s / 2| = π * s / 2 := abs_of_pos (by positivity)
    rw [ho, abs_mul, h2]
    cases b <;> simp [side] <;> nlinarith
  have hσs : σ < s₀ := hs₀.1
  have hd : DifferentiableAt ℝ (valleyPull ε) (columnStrand (!b) true l s₀ σ) :=
    (contDiffAt_valleyPull hε hε1 (polesUndo_columnStrand_mem hε hε1 hl hlε hs₀.2 hs₀ε (!b) true
      (hσs.le.trans hs₀.2.le) (by rw [hw]; simp only [if_true]; nlinarith))).differentiableAt
      (by simp)
  constructor
  · have hev : (fun y => (columnCurve ε l s₀ b true y).1) =ᶠ[𝓝 σ] fun _ => 1 / 2 := by
      have hc : Continuous fun y => |middleOffset b y| := by
        unfold middleOffset columnWay
        fun_prop
      filter_upwards [Iio_mem_nhds hσs, (hc.tendsto σ).eventually (Iio_mem_nhds ho')] with y h1 h2
      rw [columnCurve_middle hε hε1 b hs₀.2 (le_of_lt h1)
        ((le_of_lt (mem_Iio.1 h2)).trans (by linarith)), columnUndo_mk]
      norm_num
    have hκ : HasDerivAt (columnCurve ε l s₀ b true)
        (deriv (columnCurve ε l s₀ b true) σ) σ :=
      (DifferentiableAt.comp σ hd
        ((contDiff_columnStrand (!b) true l s₀).1.differentiable (by simp) σ)).hasDerivAt
    have h' : (deriv (columnCurve ε l s₀ b true) σ).1 = 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt σ hκ).unique
        ((hasDerivAt_const σ (1 / 2 : ℝ)).congr_of_eventuallyEq hev)
    rw [Prod.smul_fst, h', smul_zero]
  · rw [(columnStrand_of_le (!b) true l hs₀.2 hσs.le).1] at hd ⊢
    rw [(columnStrand_of_le (!b) true l hs₀.2 hσs.le).2,
      show columnTurn (!b) true σ = π / 2 + middleOffset b σ by
        cases b <;> simp [columnTurn_eq, middleOffset, capAngle, side]
        ring] at *
    obtain ⟨d, -, hA⟩ := exists_hasDerivAt_columnAcross
      (x := π / 2 - middleStep ε (middleOffset b σ))
      (by rw [(middleStep_middleLift_of_le hε ho'.le).1]; constructor <;> linarith)
    have hline : HasDerivAt
        (fun t : ℝ => valleyPull ε ((π / 2 + middleOffset b σ, 0, 0) + t • (0, 0, side true)))
        (5 / 12 * 1, d * 0, 0 / (50 * ε)) 0 := by
      refine (hasDerivAt_columnUndo (x := fun _ => π / 2 - middleStep ε (middleOffset b σ)) hA
        (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
        (hasDerivAt_const (0 : ℝ) (middleLift ε (middleOffset b σ)))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
        (Iic_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with t ht
      rw [show ((π / 2 + middleOffset b σ, 0, 0) : ℝ × ℝ × ℝ) + t • (0, 0, side true) =
          (π / 2 + middleOffset b σ, 0, t) by simp [side],
        valleyPull_middle hε hε1 (ho'.le.trans (by linarith)) ht]
    rw [fderiv_valleyPull_eq hd hline]
    simp only [Prod.smul_fst, smul_eq_mul]
    norm_num

/-- At a field a column arrives along the plane of the centres, framed out of it. -/
theorem columnLeg_field (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (b above : Bool)
    {γ μ : ℝ → ℝ × ℝ × ℝ} {φ k : ℝ → ℝ}
    (hγ : deriv γ 1 = deriv φ 1 • deriv (columnCurve ε l s₀ b above) (φ 1))
    (hμ : μ 1 = (12 / 5 : ℝ) • (fderiv ℝ (valleyPull ε) (columnStrand (!b) above l s₀ (φ 1))
      (columnFraming (!b) above s₀ (φ 1)) + k 1 • deriv γ 1)) (hφ : φ 1 = 1)
    (hd : ContDiffAt ℝ ∞ (valleyPull ε) (columnStrand (!b) above l s₀ (φ 1))) :
    (deriv γ 1).1 = 0 ∧ 0 < (μ 1).1 := by
  rw [hφ] at hγ hμ hd
  have hd' := hd.differentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hκ : HasDerivAt (columnCurve ε l s₀ b above) (deriv (columnCurve ε l s₀ b above) 1) 1 :=
    (DifferentiableAt.comp (1 : ℝ) hd'
      ((contDiff_columnStrand (!b) above l s₀).1.differentiable (by simp) 1)).hasDerivAt
  have h1 : (deriv γ 1).1 = 0 := by
    have hev : (fun y => (columnCurve ε l s₀ b above y).1) =ᶠ[𝓝 (1 : ℝ)]
        fun y => 5 / 12 * (side above * columnWay y) + 1 / 2 := by
      filter_upwards [eventually_valleyPull_columnStrand hε hε1 hl hlε (!b) above hs₀.2 le_rfl
        (by norm_num; positivity)] with y hy
      simp only [columnCurve, Function.comp_apply, hy, columnUndo_mk]
    have h := ((((hasDerivAt_columnWay 1).const_mul (side above)).const_mul (5 / 12 : ℝ)
      ).add_const (1 / 2)).congr_of_eventuallyEq hev
    have h' : (deriv (columnCurve ε l s₀ b above) 1).1 =
        5 / 12 * (side above * -(π * (1 - 1))) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hκ).unique h
    rw [hγ, Prod.smul_fst, h']
    simp
  refine ⟨h1, ?_⟩
  set z := CapPiece.fieldMap ((if above then 1 else 3) * columnReach s₀ 1, columnReach s₀ 1)
  have hz : columnStrand (!b) above l s₀ 1 = windowPlace (!b) (l / 16) 0 z := by
    simp [columnStrand, z]
  have hf : columnFraming (!b) above s₀ 1 = windowFraming (!b) := by
    simp [columnFraming, windowFraming, columnLean_one hs₀.2]
  obtain ⟨hA, hB, -⟩ := columnAside_mem (l := l) hl hs₀.2 le_rfl above
  rw [hμ, Prod.smul_fst, Prod.fst_add, Prod.smul_fst, h1, smul_zero, add_zero, hf, hz,
    fderiv_valleyPull_framing hε hε1 (!b) (c := l / 16) (z := z) ?_ ?_ (hz ▸ hd')]
  · norm_num
  · simpa [columnAbove, z, CapPiece.fieldMap] using hB
  · exact le_trans (le_of_eq (by simp [columnAside, columnFactor, z])) (hA.trans (by linarith))

/-- Near the floor a lower column is the vertical in the plane of the centres, framed by the
depth. -/
theorem columnFloor_eventually (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) (hs : 0 < s)
    (hsε : s ≤ ε / 4000) (b : Bool) {γ μ : ℝ → ℝ × ℝ × ℝ} {φ h : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = columnStart ε s false)
    (hat : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (valleyPull ε) (columnStrand (!b) false l s₀ (φ t)) ∧
        deriv γ t = deriv φ t • deriv (columnCurve ε l s₀ b false) (φ t) ∧
        (columnCurve ε l s₀ b false (φ t)).2.2 = h t ∧ 0 < deriv h t)
    (hγ : ∀ t, γ t = columnCurve ε l s₀ b false (φ t))
    (hμ : ∀ t, μ t = (12 / 5 : ℝ) • (fderiv ℝ (valleyPull ε) (columnStrand (!b) false l s₀ (φ t))
      (columnFraming (!b) false s₀ (φ t)) + (1 / (50 * ε) / deriv h t) • deriv γ t)) :
    ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ),
      (γ t).1 = 1 / 2 ∧ (γ t).2.1 = middle b ∧ μ t = (1, 0, 0) := by
  have hπ := pi_gt_three
  have hsh : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs.le, by linarith⟩
  set U : Set ℝ := {y | y < 1 ∧ ε < columnWay y ∧ columnWay y < 1 / 4} with hU
  have hUo : IsOpen U := by
    have hc : Continuous columnWay := by
      unfold columnWay
      fun_prop
    exact (isOpen_Iio.inter ((isOpen_lt continuous_const hc).inter
      (isOpen_lt hc continuous_const)) :)
  have hform : ∀ y ∈ U, columnCurve ε l s₀ b false y =
      (1 / 2, middle b, columnLevel ε (-columnWay y)) ∧ y < s₀ := by
    intro y ⟨y1, y2, y3⟩
    have hys : y < s₀ := lt_of_lt_columnWay hε hs₀ε y1.le (by linarith)
    refine ⟨?_, hys⟩
    rw [columnCurve, Function.comp_apply, (columnStrand_of_le (!b) false l hs₀.2 hys.le).1,
      show columnTurn (!b) false y = capAngle (!b) - side (!b) * -columnWay y by
        simp [columnTurn_eq, side],
      valleyPull_below hε hε1 (!b) (by linarith) (by nlinarith) (by simp; linarith),
      columnUndo_mk]
    cases b <;> simp [middle, columnAcross_zero, columnAcross_pi]
  have h0 : φ 0 ∈ U := by
    have hw := columnWay_columnStart (ε := ε) hε (show s ≤ 1 by linarith) false
    simp only [Bool.false_eq_true, if_false] at hw
    exact hφ0 ▸ ⟨(columnStart_mem hε hε1 hsh false).2, by linarith, by linarith⟩
  filter_upwards [(hφ.continuous.tendsto 0).eventually (hUo.mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htI
  obtain ⟨hd, hder, hz, hh⟩ := hat t htI
  obtain ⟨e, hys⟩ := hform _ ht
  refine ⟨by rw [hγ, e], by rw [hγ, e], ?_⟩
  have hd' := hd.differentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  -- the velocity is vertical
  have hvert : HasDerivAt γ ((0 : ℝ), (0 : ℝ), deriv h t) t := by
    have hev : γ =ᶠ[𝓝 t] fun u => (1 / 2, middle b, columnLevel ε (-columnWay (φ u))) := by
      filter_upwards [(hφ.continuous.tendsto t).eventually (hUo.mem_nhds ht)] with u hu
      rw [hγ, (hform _ hu).1]
    have hc : HasDerivAt (fun u => columnLevel ε (-columnWay (φ u)))
        (-(-(π * (1 - φ t)) * deriv φ t) / (50 * ε)) t :=
      ((((hasDerivAt_columnWay (φ t)).comp t (hφ.differentiable (by simp) t).hasDerivAt).neg
        ).div_const (50 * ε)).add_const (1 / 2)
    have hγd := ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const t (middle b)).prodMk hc)).congr_of_eventuallyEq hev
    refine hγd.congr_deriv (Prod.ext rfl (Prod.ext rfl ?_))
    by_cases hdh : DifferentiableAt ℝ h t
    · have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t htI
      have hg := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγd
      exact hu.eq_deriv _ hg.hasDerivWithinAt (hdh.hasDerivAt.hasDerivWithinAt.congr
        (fun u hu => by
          show (γ u).2.2 = h u
          rw [hγ]; exact (hat u hu).2.2.1)
        (by show (γ t).2.2 = h t; rw [hγ]; exact hz))
    · exact absurd (deriv_zero_of_not_differentiableAt hdh) hh.ne'
  -- the framing
  set w := -columnWay (φ t) with hw
  obtain ⟨-, y2, y3⟩ := ht
  have hcore := columnStrand_of_le (!b) false l hs₀.2 hys.le
  have hst : columnStrand (!b) false l s₀ (φ t) = (capAngle (!b) - side (!b) * w, 0, 0) := by
    rw [hcore.1, columnTurn_eq, hw]
    simp [side]
  obtain ⟨d, -, hA⟩ := exists_hasDerivAt_columnAcross (x := halfPole b)
    (by cases b <;> simp [halfPole] <;> linarith)
  have hline : HasDerivAt (fun u : ℝ => valleyPull ε (columnStrand (!b) false l s₀ (φ t) +
      u • columnFraming (!b) false s₀ (φ t))) (5 / 12 * 1, d * 0, (-1) / (50 * ε)) 0 := by
    refine (hasDerivAt_columnUndo (x := fun _ => halfPole b) hA (hasDerivAt_id' (0 : ℝ))
      (hasDerivAt_const (0 : ℝ) _) ((hasDerivAt_neg (0 : ℝ)).add_const w)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with u hu
    have hu' : |u| < ε / 16 := hu
    obtain ⟨u1, u2⟩ := abs_lt.1 hu'
    rw [hst, hcore.2, show ((capAngle (!b) - side (!b) * w, 0, 0) : ℝ × ℝ × ℝ) +
        u • (0, 0, side false) = (capAngle (!b) - side (!b) * w, 0, -u) by simp [side],
      valleyPull_below hε hε1 (!b) (by linarith) (by nlinarith) (by rw [abs_neg]; linarith),
      neg_neg, add_comm w]
    cases b <;> rfl
  have hraw := fderiv_valleyPull_eq hd' hline
  rw [hμ, hraw, hvert.deriv]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mul_one]
  refine Prod.ext (by norm_num) (Prod.ext (by simp) ?_)
  dsimp only
  rw [div_mul_cancel₀ _ hh.ne']
  ring

/-- **The columns under the pull**: `b` is the half of the column, `!b` the side of the cap. -/
theorem exists_columnTrack {δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (hs : 0 < s) (hsε : s ≤ ε / 4000) (hδ : 0 < δ) (hδε : δ ≤ ε / 32)
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256)
    (hΨ : IsFieldClock ε (l / 16) s Ψ) :
    ∃ P ν, IsColumnTrack ε (l / 16) δ Ψ P ν ∧
      ∀ (C : Type u) [Category.{v} C] (X : C) (b above : Bool),
        (Figure.map (valleyPull ε) (curveFigureOn (Icc (columnStart ε s above) 1)
          (columnStrand (!b) above l s₀) (columnFraming (!b) above s₀) 1 X)).1 =
        (curveFigureOn (Icc 0 1) (P (columnRibbon b above)) (ν (columnRibbon b above)) 1 X).1 := by
  have hπ := pi_gt_three
  have hsh : s ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hs, by linarith⟩
  choose φ hφ hφO hφ' himg hmono hφ0 hφ1 hrise hturn using
    exists_columnTrackTime hε hε1 hl hlε hs hsε hs₀ hs₀ε hΨ
  -- the curves and framings
  set γ : Bool → Bool → ℝ → ℝ × ℝ × ℝ := fun b above t =>
    columnCurve ε l s₀ b above (φ b above t) with hγ
  set k : Bool → Bool → ℝ → ℝ := fun b above t => if above then 0 else
    1 / (50 * ε) / deriv (fun u => Ψ false (height (b, .right) u)) t with hk
  set μ : Bool → Bool → ℝ → ℝ × ℝ × ℝ := fun b above t => (12 / 5 : ℝ) •
    (fderiv ℝ (valleyPull ε) (columnStrand (!b) above l s₀ (φ b above t))
      (columnFraming (!b) above s₀ (φ b above t)) + k b above t • deriv (γ b above) t) with hμ
  set P : FieldsRibbon → ℝ → ℝ × ℝ × ℝ := fun r => γ r.1 (decide (r.2 = .left)) with hPdef
  set ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ := fun r => μ r.1 (decide (r.2 = .left)) with hνdef
  have hP : ∀ b above, P (columnRibbon b above) = γ b above ∧
      ν (columnRibbon b above) = μ b above := fun b above => by
    cases above <;> simp [hPdef, hνdef, columnRibbon]
  have hPl : ∀ b, P (b, .left) = γ b true := fun b => (hP b true).1
  have hPr : ∀ b, P (b, .right) = γ b false ∧ ν (b, .right) = μ b false := fun b => hP b false
  -- the curve at a time
  have hdiffG : ∀ b above t, ContDiffAt ℝ ∞ (valleyPull ε)
      (columnStrand (!b) above l s₀ (φ b above t)) := fun b above t =>
    contDiffAt_valleyPull hε hε1 (hφO b above t)
  have hγs : ∀ b above, ContDiff ℝ ∞ (γ b above) := fun b above => contDiff_iff_contDiffAt.2
    fun t => (((contDiffOn_columnCurve hε hε1 b above).contDiffAt
      ((isOpen_columnSlabTimes ε l s₀ b above).mem_nhds (hφO b above t))).comp t
        (hφ b above).contDiffAt :)
  have hvel : ∀ b above t, HasDerivAt (columnCurve ε l s₀ b above)
      (fderiv ℝ (valleyPull ε) (columnStrand (!b) above l s₀ (φ b above t))
        (deriv (columnStrand (!b) above l s₀) (φ b above t))) (φ b above t) := fun b above t =>
    ((hdiffG b above t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (φ b above t)
      ((contDiff_columnStrand (!b) above l s₀).1.differentiable (by simp) _).hasDerivAt
  have hder : ∀ b above t, deriv (γ b above) t = deriv (φ b above) t •
      deriv (columnCurve ε l s₀ b above) (φ b above t) := fun b above t => by
    rw [(hvel b above t).deriv]
    exact ((hvel b above t).scomp t ((hφ b above).differentiable (by simp) t).hasDerivAt).deriv
  have hmem : ∀ b above, ∀ t ∈ Icc (0 : ℝ) 1,
      φ b above t ∈ Icc (columnStart ε s above) 1 := fun b above t ht => (hφ' b above t ht).1
  have hlt1 : ∀ b above, ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → φ b above t < 1 := fun b above t ht h =>
    hφ1 b above ▸ hmono b above ht (right_mem_Icc.2 zero_le_one) h
  have hbelow : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∃ h z, γ b false t =
      columnUndo ε (h, halfPole b + columnAside false l s₀ (φ b false t), z) ∧
      h ∈ Icc (-(50 * ε)) 0 ∧ (t < 1 → -(ε / 8) < z → h < 0) := fun b t ht => by
    obtain ⟨h, z, e, hh, hs'⟩ := columnCurve_below hε hε1 hl hlε hs₀.2 hs₀ε b (hmem b false t ht).2
      (by simpa using (columnWay_le_start hε hε1 hsh false (hmem b false t ht)).1)
    exact ⟨h, z, e, hh, fun h1 => hs' (hlt1 b false t ht h1)⟩
  have haside : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1,
      |columnAside false l s₀ (φ b false t)| ≤ 3 / 16 * l := fun b t ht =>
    (columnAside_mem hl hs₀.2 (hmem b false t ht).2 false).1
  have habove : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∃ h x z, γ b true t = columnUndo ε (h, x, z) ∧
      h ∈ Icc 0 (3 / 5) ∧ x ∈ Icc (-(1 / 20)) (π + 1 / 20) ∧
      (if b then π / 2 ≤ x else x ≤ π / 2) ∧
      (t < 1 → columnWay (φ b true t) ≤ 7 / 20 → 0 < h) := fun b t ht => by
    obtain ⟨h, x, z, e, h1, h2, h3, h4, -⟩ := columnCurve_above hε hε1 hl hlε hs₀.2 hs₀ε b
      (hmem b true t ht).2 (columnWay_le_start hε hε1 hsh true (hmem b true t ht)).2.le
    exact ⟨h, x, z, e, h1, h2, h3, fun h' => h4 (hlt1 b true t ht h')⟩
  have hends := columnCurve_ends hε hε1 hl hlε hs₀ hs₀ε hs hsε
  have hγ0 : ∀ b above, γ b above 0 = columnCurve ε l s₀ b above (columnStart ε s above) :=
    fun b above => by simp only [hγ, hφ0]
  have hγ1 : ∀ b above, γ b above 1 = (1 / 2,
      windowSide (l / 16) b (if above then -2 else -1), Ψ false 3) := fun b above => by
    simp only [hγ, hφ1, (hends b).2.2 above, hΨ.field.1]
  refine ⟨P, ν, ?_, fun C _ X b above => ?_⟩
  swap
  · rw [(hP b above).1, (hP b above).2]
    exact map_curveFigureOn_time X (himg b above) (b := 12 / 5) (k := k b above) (by norm_num)
      (fun t ht => ⟨rfl, deriv (φ b above) t, (hφ' b above t ht).2,
        by rw [hder, (hvel b above t).deriv]⟩)
      fun t _ => rfl
  refine
    { smooth := fun b above => ?_, omit_ray := fun b above => ?_,
      inside := fun b above t ht => ?_, height_eq := fun b above hr t ht => ?_,
      left_front := fun b t ht => ?_, right_back := fun b t ht => ?_,
      halves := fun t ht => ?_, outer_box := fun t ht => ?_, turn_above := fun t ht => ?_,
      turn_start := fun t ht => ?_, turn_box := fun t ht ht0 => ?_,
      turn_order := fun x hx y hy hxy => ?_, turn_velocity := fun t ht => ?_,
      handle := ?_, field := fun b above => ?_, leg := fun b above e he => ?_,
      floor := fun b => ?_ }
  · -- smoothness
    rw [(hP b above).1, (hP b above).2]
    refine ⟨hγs b above, ?_⟩
    have hraw : ContDiff ℝ ∞ fun t => fderiv ℝ (valleyPull ε)
        (columnStrand (!b) above l s₀ (φ b above t))
        (columnFraming (!b) above s₀ (φ b above t)) := contDiff_iff_contDiffAt.2 fun t =>
      (((hdiffG b above t).fderiv_right (m := ∞) (by simp)).comp t
        ((contDiff_columnStrand (!b) above l s₀).1.comp (hφ b above)).contDiffAt).clm_apply
        ((contDiff_columnStrand (!b) above l s₀).2.comp (hφ b above)).contDiffAt
    have hk' : ContDiff ℝ ∞ (k b above) := by
      cases above
      · simp only [hk, Bool.false_eq_true, if_false]
        have hh : ContDiff ℝ ∞ fun u => Ψ false (height (b, .right) u) := by
          cases b <;> exact (hΨ.smooth false).comp
            (contDiff_const.add (contDiff_const.mul contDiff_id))
        refine contDiff_const.div (contDiff_infty_iff_deriv.1 hh).2 fun t => ?_
        cases b <;> simp only [height] <;> rw [deriv_clock_linear (hΨ.smooth false)] <;>
          refine mul_ne_zero (hΨ.rising _ _).ne' ?_ <;> norm_num [FieldsColumn.span]
      · simp only [hk, if_true]
        exact contDiff_const
    exact (hraw.add (hk'.smul (contDiff_infty_iff_deriv.1 (hγs b above)).2)).const_smul (12 / 5 : ℝ)
  · -- the rays
    refine ⟨side above, fun t ht => ?_⟩
    rw [(hP b above).1, (hP b above).2]
    intro d hd
    obtain ⟨hu, ha⟩ := hφ' b above t ht
    obtain ⟨h1, h2⟩ := depthCoord_columnStrand hε hε1 hl hlε hs₀.2 hs₀ε (!b) above hu.2 (by
      have := columnWay_le_start hε hε1 hsh above hu
      cases above
      · simp only [Bool.false_eq_true, if_false] at this ⊢
        linarith
      · exact this.2)
    set T := deriv (columnCurve ε l s₀ b above) (φ b above t) with hT
    obtain ⟨hre, him⟩ := depthCoord_affine (deriv (φ b above) t) (12 / 5) (k b above t) T
      (fderiv ℝ (valleyPull ε) (columnStrand (!b) above l s₀ (φ b above t))
        (columnFraming (!b) above s₀ (φ b above t)))
    rw [hT, ← hder b above t] at hre him
    set c := depthCoord T (fderiv ℝ (valleyPull ε) (columnStrand (!b) above l s₀ (φ b above t))
        (columnFraming (!b) above s₀ (φ b above t))) with hc
    change d.re = _ at hre
    change d.im = _ at him
    change 0 ≤ side above * c.im at h1
    change c ≠ 0 at h2
    have hσ : side above * side above = 1 := by cases above <;> simp [side]
    have hpos : 0 ≤ d.re := by
      have : 0 ≤ side above * d.im := by
        rw [him, ← mul_assoc, mul_comm (side above), mul_assoc]
        exact mul_nonneg (by positivity) h1
      rwa [hd, ← mul_assoc, hσ, one_mul] at this
    refine lt_of_le_of_ne hpos fun h0 => h2 (Complex.ext ?_ ?_)
    · rw [← h0] at hre
      simpa [ha.ne'] using hre.symm
    · rw [← h0, mul_zero] at hd
      rw [hd] at him
      simpa [ha.ne'] using him.symm
  · -- inside
    rw [(hP b above).1]
    cases above
    · obtain ⟨h, z, e, ⟨h0, h1⟩, -⟩ := hbelow b t ht
      rw [e, columnUndo_mk]
      obtain ⟨a1, a2⟩ := abs_le.1 (haside b t ht)
      exact ⟨⟨by linarith, by linarith⟩,
        columnAcross_mem (by cases b <;> simp [halfPole] <;> constructor <;> linarith)⟩
    · obtain ⟨h, x, z, e, ⟨h0, h1⟩, hx, -, -⟩ := habove b t ht
      rw [e, columnUndo_mk]
      exact ⟨⟨by linarith, by linarith⟩, columnAcross_mem hx⟩
  · -- the levels
    rw [(hP b above).1]
    obtain ⟨hz, hpos⟩ := hrise b above hr t ht
    refine ⟨hz, ?_⟩
    obtain ⟨hu, ha⟩ := hφ' b above t ht
    obtain ⟨p, p0, hp⟩ := exists_hasDerivAt_columnHeight hε hε1 hl hlε hs₀.2 hs₀ε b above hu.2
      (columnWay_le_start hε hε1 hsh above hu).2
      fun hb hab => absurd (by simp [columnRibbon, hb, hab]) hr
    have : (deriv (columnCurve ε l s₀ b above) (φ b above t)).2.2 = p :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (φ b above t)
          (hvel b above t).differentiableAt.hasDerivAt).unique hp
    rw [hder, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, this]
    exact mul_pos ha p0
  · -- in front
    rw [hPl]
    obtain ⟨h, x, z, e, hh, -, -, hstrict⟩ := habove b t ht
    rw [e]
    simp only [columnUndo_mk]
    refine ⟨by linarith [hh.1], fun h1 hz => ?_⟩
    have := hstrict h1 (columnWay_le_of_bend (l := l) (s₀ := s₀) hε hε1 hl hlε hs₀.2 hs₀ε hs hsε b
      (hmem b true t ht) ?_)
    · linarith
    · rw [← hΨ.bend, show columnCurve ε l s₀ b true (φ b true t) = γ b true t from rfl, e]
      exact hz
  · -- behind
    rw [(hPr b).1]
    obtain ⟨h, z, e, hh, hstrict⟩ := hbelow b t ht
    refine ⟨by rw [e]; simp only [columnUndo_mk]; linarith [hh.2], fun h1 h8 => ?_⟩
    have hz := (hrise b false (by simp [columnRibbon]) t ht).1
    have hz8 : columnLevel ε (-(ε / 8)) < columnLevel ε z := by
      rw [← hΨ.vertical]
      calc Ψ false (-8) < Ψ false (height (b, .right) t) :=
            strictMono_of_deriv_pos (hΨ.rising false) h8
        _ = (γ b false t).2.2 := hz.symm
        _ = columnLevel ε z := by rw [e]; rfl
    rw [e]
    simp only [columnUndo_mk]
    linarith [hstrict h1 ((strictMono_columnLevel hε).lt_iff_lt.1 hz8)]
  · -- the halves
    rw [hPl, hPl, (hPr _).1, (hPr _).1]
    obtain ⟨_, x, _, e, -, hx, hside, -⟩ := habove false t ht
    obtain ⟨_, x', _, e', -, hx', hside', -⟩ := habove true t ht
    obtain ⟨_, _, f, -, -⟩ := hbelow false t ht
    obtain ⟨_, _, f', -, -⟩ := hbelow true t ht
    obtain ⟨a1, a2⟩ := abs_le.1 (haside false t ht)
    obtain ⟨c1, c2⟩ := abs_le.1 (haside true t ht)
    simp only [Bool.false_eq_true, if_false] at hside
    simp only [if_true] at hside'
    simp only [e, e', f, f', columnUndo_mk, halfPole, Bool.false_eq_true, if_false, if_true,
      zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact columnAcross_half ▸ strictMonoOn_columnAcross.monotoneOn
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hside
    · exact columnAcross_half ▸ strictMonoOn_columnAcross.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ hside'
    · exact columnAcross_half ▸ strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (show _ < π / 2 by linarith)
    · exact columnAcross_half ▸ strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (show π / 2 < _ by linarith)
  · -- beside the coupon across the glued disc
    rw [(hPr _).1, (hPr _).1]
    obtain ⟨_, _, f, -, -⟩ := hbelow false t ht
    obtain ⟨_, _, f', -, -⟩ := hbelow true t ht
    obtain ⟨a1, a2⟩ := abs_le.1 (haside false t ht)
    obtain ⟨c1, c2⟩ := abs_le.1 (haside true t ht)
    simp only [f, f', columnUndo_mk, handleSide, halfPole, Bool.false_eq_true, if_false, if_true,
      zero_add]
    exact ⟨fun _ => strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith),
      fun _ => strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)⟩
  · -- the turn is above the vertical and below the field
    rw [hPl]
    obtain ⟨h1, -, -, h2⟩ := turn_levels hε hε1 hl hlε hs₀.2 hs₀ε hs hsε (hmem true true t ht)
    have h3 : (columnCurve ε l s₀ true true 1).2.2 = Ψ false 3 := by
      rw [(hends true).2.2 true, hΨ.field.1]
    rw [h3] at h2
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · refine ⟨by rw [hΨ.vertical]; exact h1, le_of_eq ?_, iff_of_true ?_ rfl⟩ <;> rw [hγ1]
    · have := h2 (hlt1 true true t ht hlt)
      exact ⟨by rw [hΨ.vertical]; exact h1, this.le, iff_of_false this.ne hlt.ne⟩
  · -- the turn at its start
    rw [hPl, hΨ.handle.1]
    obtain ⟨h1, h2, -⟩ := turn_apart hε hε1 hl hlε hs₀.2 hs₀ε hs hsε hδ hδε (hmem true true t ht)
    exact ⟨fun h => (h1 (((hturn true true rfl t ht).1 h).trans (by linarith))).1, h2⟩
  · -- the turn beside the coupon
    rw [hPl, hΨ.handle.1]
    obtain ⟨h1, -, h3⟩ := turn_apart hε hε1 hl hlε hs₀.2 hs₀ε hs hsε hδ hδε (hmem true true t ht)
    have hst : columnStart ε s true < φ true true t :=
      hφ0 true true ▸ hmono true true (left_mem_Icc.2 zero_le_one) ht ht0
    exact ⟨fun h => (h1 ((hturn true true rfl t ht).2.1 h)).2 hst, h3 hst⟩
  · rw [hPl]
    exact turn_order hε hε1 hl hlε hs₀.2 hs₀ε hs hsε (hmem true true x hx) (hmem true true y hy)
      (hmono true true hx hy hxy)
  · -- the velocity of the turn
    rw [hPl, hder]
    obtain ⟨h1, h2, h3⟩ := turn_rates hε hε1 hl hlε hs₀.2 hs₀ε hs hsε (hmem true true t ht)
    have ha := (hφ' true true t ht).2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨fun h => mul_pos ha (h1 ((mul_eq_zero.1 h).resolve_left ha.ne')),
      fun h => mul_neg_of_pos_of_neg ha
        (h2 (((hturn true true rfl t ht).1 h).trans (by linarith))),
      fun h => mul_pos ha (h3 ((hturn true true rfl t ht).2.2 h))⟩
  · -- the handle
    rw [hPl, hPl, hγ0, hγ0, (hends _).1, (hends _).1, hΨ.handle.1, hΨ.handle.2]
    simp [side, sub_eq_add_neg]
  · rw [(hP b above).1, hγ1]
  · -- the legs
    rw [(hP b above).1, (hP b above).2]
    cases e
    · obtain rfl : above = true := he.resolve_right Bool.false_ne_true
      exact columnLeg_start hε hε1 hl hlε hs₀ hs₀ε hs hsε b (hder b true 0)
        (by simp only [hμ, hk, if_true, zero_smul, add_zero]) (hφ0 b true)
    · exact columnLeg_field hε hε1 hl hlε hs₀ b above (hder b above 1)
        (by simp only [hμ]; rfl) (hφ1 b above) (hdiffG b above 1)
  · -- the floor
    rw [(hPr b).1, (hPr b).2, hγ0]
    refine ⟨(hends b).2.1, ?_⟩
    exact columnFloor_eventually hε hε1 hs₀ hs₀ε hs hsε b (hφ b false) (hφ0 b false)
      (fun t ht => ⟨hdiffG b false t, hder b false t,
        (hrise b false (by simp [columnRibbon]) t ht)⟩)
      (fun t => rfl) fun t => by simp [hμ, hk]; rfl

end DefectTQFT.FRS.Horseshoe

end
