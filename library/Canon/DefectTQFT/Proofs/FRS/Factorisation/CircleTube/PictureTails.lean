/-
The pictures in the new tube off the slab of the column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnPull
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PictureStretch
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingMember

/-!
# The tails of the pictures in the tube

The slab of the column about the upper arc contains a strip about the arc and a little beyond
both of its ends, and in the planes of the two poles the column keeps near the core.  Off the slab
the picture of the sheet and that of the sheet that is cut are therefore the same tails: the two
verticals away from the core and the core away from the upper arc.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.loopUndo_mem_columnSlab`: the strip is in the slab.
* `DefectTQFT.FRS.near_of_mem_ringPicture`, `DefectTQFT.FRS.near_of_mem_fieldPicture`: the
  ribbons keep near the core, except for the two verticals.
* `DefectTQFT.FRS.ringPicture_coupon_mem`, `DefectTQFT.FRS.fieldPicture_coupon_mem`: the coupons
  lie in the tube of radius `1`.
* `DefectTQFT.FRS.ringPicture_offSlab_eq`: off the slab the two pictures agree.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real Filter
open DGGPR.Spanning (columnSlab)
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open Net (Plane)

namespace Horseshoe

variable {ε : ℝ}

/-- **A strip about the arc lies in the slab of the column.** -/
theorem loopUndo_mem_columnSlab (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {u a b : ℝ}
    (hu : u ∈ Icc (-(17 * ε)) (π + 17 * ε)) (hab : |a| + |b| ≤ 2 * ε) :
    loopUndo ε (u, a, b) ∈ columnCoord ε '' columnSlab := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := loopUndo_bounds hε hε1 (δ := 17 * ε) (by linarith) le_rfl hu hab
  set w := loopUndo ε (u, a, b)
  have hπ := pi_pos
  obtain ⟨y1, y2⟩ := columnUndo_place_mem (ε := ε) (p := w) ⟨by linarith, by linarith⟩
  obtain ⟨g1, g2⟩ := abs_le.1 h1
  obtain ⟨g3, g4⟩ := abs_le.1 h4
  have g5 : w.2.2 / (50 * ε) < 3 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have g6 : -(3 / 2) < w.2.2 / (50 * ε) := by rw [lt_div_iff₀ (by positivity)]; linarith
  refine ⟨columnUndo ε w, ⟨⟨⟨?_, ?_⟩, y1, y2⟩, ?_, ?_⟩,
    columnCoord_columnUndo hε ⟨by linarith, by linarith⟩⟩ <;>
    simp only [columnUndo] <;> linarith

end Horseshoe

/-- So it moves along the core. -/
theorem deriv_columnStrand_of_lt {s₀ t : ℝ} (hs₀ : s₀ < 1) (ht : t < s₀) (b : Bool) (l : ℝ) :
    deriv (columnStrand b false l s₀) t =
      (-(side b * (π * (1 - t)))) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  have hev : columnStrand b false l s₀ =ᶠ[𝓝 t] fun t =>
      (capAngle b + side b * (π / 2 * (1 - t) ^ 2), 0, 0) :=
    mem_of_superset (Iio_mem_nhds ht) fun t' ht' => by
      show _ = _
      rw [(columnStrand_of_le b false l hs₀ (le_of_lt ht')).1, columnTurn]
      simp [side]
  rw [hev.deriv_eq, ((((((hasDerivAt_id' t).const_sub 1).fun_pow 2).const_mul (π / 2)).const_mul
    (side b)).const_add (capAngle b)).prodMk (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))) |>.deriv]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    push_cast
    ring
  · simp [Prod.mk_zero_zero]

theorem deriv_coreLine (u : ℝ) :
    deriv (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) u = (1, 0, 0) :=
  ((hasDerivAt_id' u).prodMk (hasDerivAt_const u ((0 : ℝ), (0 : ℝ)))).deriv

/-- A point near the core is in the tube of radius `1`. -/
theorem sq_add_sq_le_one {a b : ℝ} (h : |a| + |b| ≤ 1) : a ^ 2 + b ^ 2 ≤ 1 := by
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

section Tails

variable {ε l : ℝ}

/-- The box of a window is near the core. -/
theorem windowPlace_near (hl : 0 < l) (hl' : l ≤ ε / 64) (b : Bool) {c o : ℝ} (hc : 0 < c)
    (hc' : c ≤ l) (ho : o ∈ Icc (0 : ℝ) 3) {z : Plane} (hz : z ∈ CapPiece.box) :
    |(windowPlace b c o z).2.1| + |(windowPlace b c o z).2.2| ≤ 2 * ε := by
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hz
  simp only [windowPlace]
  rw [abs_mul, abs_neg, show |side b| = 1 by cases b <;> simp [side], one_mul, abs_mul, abs_mul,
    abs_of_pos hc, ← mul_add]
  have h1 : |z 1 - o| ≤ 8 := abs_le.2 ⟨by linarith [ho.2], by linarith [ho.1]⟩
  have h2 : |z 0| ≤ 3 := abs_le.2 ⟨x1.le, x2.le⟩
  nlinarith [abs_nonneg (z 1 - o), abs_nonneg (z 0)]

/-- The loop of a window is in the slab. -/
theorem loop_mem_slab (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hl' : l ≤ ε / 64) (b : Bool)
    {c o : ℝ} (hc : 0 < c) (hc' : c ≤ l) (ho : o ∈ Icc (0 : ℝ) 3) (t : ℝ) :
    Horseshoe.loopUndo ε (windowPlace b c o (CapPiece.loop t)) ∈
      Horseshoe.columnCoord ε '' columnSlab :=
  Horseshoe.loopUndo_mem_columnSlab hε hε1
    (by cases b <;> simp [capAngle] <;> constructor <;> linarith [pi_pos])
    (windowPlace_near hl hl' b hc hc' ho (CapPiece.loop_mem_box t))

/-- A column stays near the core. -/
theorem columnStrand_near (hl : 0 < l) {s₀ t : ℝ} (hs₀ : s₀ < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (b above : Bool) :
    ∃ x y, columnStrand b above l s₀ t = (columnTurn b above t, x, y) ∧ |x| + |y| ≤ l := by
  obtain ⟨r0, r1⟩ : columnReach s₀ t ∈ Icc (0 : ℝ) 1 :=
    ⟨columnReach_nonneg hs₀ t, columnReach_le_one hs₀ ht.2⟩
  set r := columnReach s₀ t
  obtain ⟨k, hk, hk'⟩ : ∃ k ∈ Icc (1 : ℝ) 3, k = if above then 1 else 3 :=
    ⟨_, by cases above <;> norm_num, rfl⟩
  refine ⟨-side b * (l / 16 * (r + 2 * CapPiece.fieldShift (5 / 4) r)),
    l / 16 * (k * r / 2 - 5 / 2 * CapPiece.fieldShift 8 r), ?_, ?_⟩
  · simp [columnStrand, columnTurn, windowPlace, CapPiece.fieldMap, hk', r]
  obtain ⟨g1, g2⟩ : CapPiece.fieldShift 8 r ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  obtain ⟨g3, g4⟩ : CapPiece.fieldShift (5 / 4) r ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hkr : k * r ∈ Icc (0 : ℝ) 3 := ⟨by nlinarith [hk.1], by nlinarith [hk.2]⟩
  rw [abs_mul, abs_neg, show |side b| = 1 by cases b <;> simp [side], one_mul, abs_mul, abs_mul,
    abs_of_pos (show 0 < l / 16 by linarith), ← mul_add]
  have e1 : |r + 2 * CapPiece.fieldShift (5 / 4) r| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |k * r / 2 - 5 / 2 * CapPiece.fieldShift 8 r| ≤ 4 :=
    abs_le.2 ⟨by linarith [hkr.1], by linarith [hkr.2]⟩
  nlinarith

/-- The columns towards the upper arc are in the slab. -/
theorem column_above_mem_slab (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hl' : l ≤ ε / 64)
    {s₀ t : ℝ} (hs₀ : s₀ < 1) (ht : t ∈ Icc (0 : ℝ) 1) (b : Bool) :
    Horseshoe.loopUndo ε (columnStrand b true l s₀ t) ∈
      Horseshoe.columnCoord ε '' columnSlab := by
  obtain ⟨x, y, e, hxy⟩ := columnStrand_near hl hs₀ ht b true
  have h1 : π / 2 * (1 - t) ^ 2 ≤ π / 2 :=
    mul_le_of_le_one_right (by positivity) (by nlinarith [ht.1, ht.2])
  have h0 : 0 ≤ π / 2 * (1 - t) ^ 2 := by positivity
  rw [e]
  refine Horseshoe.loopUndo_mem_columnSlab hε hε1 ?_ (by linarith)
  cases b <;> simp [capAngle, columnTurn, side] <;> constructor <;> linarith [pi_pos]

/-- The bent arc is near the core. -/
theorem arcPlace_near {R ρ x : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ) (hρ : ρ ≤ ε) (hx : x ∈ Icc (-ρ) ρ) :
    |(arcPlace R x).2.1| + |(arcPlace R x).2.2| ≤ 2 * ε := by
  simp only [arcPlace, abs_neg, abs_zero, add_zero, abs_norm]
  linarith [norm_bendLine_le hR (show 4 / 5 * R ≤ ρ by linarith) (abs_le.2 hx)]

/-- The bent arc is in the slab. -/
theorem arc_mem_slab (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {R ρ x : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ)
    (hρ : ρ ≤ ε) (hx : x ∈ Icc (-ρ) ρ) :
    Horseshoe.loopUndo ε (arcPlace R x) ∈ Horseshoe.columnCoord ε '' columnSlab := by
  obtain ⟨h1, h2⟩ := arcPlace_fst_mem hR x
  exact Horseshoe.loopUndo_mem_columnSlab hε hε1 ⟨le_trans (by linarith) h1, h2.trans (by linarith)⟩
    (arcPlace_near hR hRρ hρ hx)

variable {C : Type u} [Category.{v} C] {S : Set (ℝ × ℝ × ℝ)}

/-- Off a set a ribbon along a curve is a ribbon along another one which has there its places,
its framings and, up to positive factors, its velocities. -/
theorem mem_curveFigureOn_of_tail {I J : Set ℝ} {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {σ σ' : ℝ}
    (hσ : σ' * σ' = 1) {X : C}
    (h : ∀ s ∈ I, γ s ∉ S → ∃ t ∈ J, γ' t = γ s ∧ ν' t = ν s ∧
      ∃ c, deriv γ s = c • deriv γ' t ∧ 0 < σ * c * σ')
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (curveFigureOn I γ ν σ X).1) (hzS : z.1 ∉ S) :
    z ∈ (curveFigureOn J γ' ν' σ' X).1 := by
  obtain ⟨s, hs, a, ha, b, hb, e, rfl⟩ := hz
  obtain ⟨t, ht, hp, hν, c, hc, hpos⟩ := h s hs hzS
  refine ⟨t, ht, a * (σ * c * σ'), mul_pos ha hpos, b, hb, e * c, ?_⟩
  rw [hp, hν, hc]
  simp only [smul_smul]
  rw [show a * (σ * c * σ') * σ' = a * σ * c by linear_combination a * σ * c * hσ]

/-- Far from the core the verticals of two windows at one pole are one ribbon. -/
theorem windowLine_tail {b : Bool} {c o c' o' : ℝ} (hc : 0 < c) (hc' : 0 < c') {J J' : Set ℝ}
    {X : C} (hJ : ∀ t ∈ J, windowPlace b c o !₂[0, t] ∉ S → o' + c * (t - o) / c' ∈ J')
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (windowLine b c o J X).1) (hzS : z.1 ∉ S) :
    z ∈ (windowLine b c' o' J' X).1 := by
  refine mem_curveFigureOn_of_tail (one_mul 1) (fun t ht htS =>
    ⟨o' + c * (t - o) / c', hJ t ht htS, ?_, rfl, c / c', ?_, ?_⟩) hz hzS
  · show windowPlace b c' o' _ = windowPlace b c o _
    rw [(windowPlace_line _ _ _ _).1, (windowPlace_line _ _ _ _).1, add_sub_cancel_left,
      mul_div_cancel₀ _ hc'.ne']
  · rw [(windowPlace_line _ _ _ _).2, (windowPlace_line _ _ _ _).2, Prod.smul_mk, Prod.smul_mk,
      smul_eq_mul, smul_eq_mul, mul_zero, mul_left_comm, div_mul_cancel₀ _ hc'.ne']
  · simpa using div_pos hc hc'

/-- The core beyond the pole `b`, away from the upper arc, as the column of the cap there. -/
theorem column_below_tail {s₀ : ℝ} (hs₀ : s₀ < 1) (b : Bool) (l : ℝ) {I J : Set ℝ} {X : C}
    (hJ : ∀ t ∈ I, columnStrand b false l s₀ t ∉ S →
      t < s₀ ∧ capAngle b + side b * (π / 2 * (1 - t) ^ 2) ∈ J)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (curveFigureOn I (columnStrand b false l s₀) (columnFraming b false s₀) 1 X).1)
    (hzS : z.1 ∉ S) :
    z ∈ (curveFigureOn J (fun t => (t, 0, 0)) (fun _ => (0, 0, -1)) (-side b) X).1 := by
  refine mem_curveFigureOn_of_tail (by cases b <;> simp [side])
    (fun t ht htS => ?_) hz hzS
  obtain ⟨h1, h2⟩ := hJ t ht htS
  obtain ⟨e1, e2⟩ := columnStrand_of_le b false l hs₀ h1.le
  refine ⟨_, h2, by rw [e1, columnTurn]; simp [side], by rw [e2]; rfl,
    -(side b * (π * (1 - t))), ?_, ?_⟩
  · rw [deriv_columnStrand_of_lt hs₀ h1, deriv_coreLine]
  · have hlt : t < 1 := h1.trans hs₀
    cases b <;> simp [side] <;> nlinarith [pi_pos]

/-- And conversely. -/
theorem core_tail {s₀ : ℝ} (hs₀ : s₀ < 1) (b : Bool) (l : ℝ) {I J : Set ℝ} {X : C}
    (hJ : ∀ u ∈ J, ((u, 0, 0) : ℝ × ℝ × ℝ) ∉ S → ∃ t ∈ I,
      t < s₀ ∧ u = capAngle b + side b * (π / 2 * (1 - t) ^ 2))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (curveFigureOn J (fun t => (t, 0, 0)) (fun _ => (0, 0, -1)) (-side b) X).1)
    (hzS : z.1 ∉ S) :
    z ∈ (curveFigureOn I (columnStrand b false l s₀) (columnFraming b false s₀) 1 X).1 := by
  refine mem_curveFigureOn_of_tail (one_mul 1) (fun u hu huS => ?_) hz hzS
  obtain ⟨t, ht, h1, rfl⟩ := hJ u hu huS
  obtain ⟨e1, e2⟩ := columnStrand_of_le b false l hs₀ h1.le
  have hlt : t < 1 := h1.trans hs₀
  refine ⟨t, ht, by rw [e1, columnTurn]; simp [side], by rw [e2]; rfl,
    -(1 / (side b * (π * (1 - t)))), ?_, ?_⟩
  · rw [deriv_columnStrand_of_lt hs₀ h1, deriv_coreLine, smul_smul, neg_mul_neg,
      one_div_mul_cancel (mul_ne_zero (by cases b <;> simp [side])
        (mul_ne_zero pi_ne_zero (by linarith))), one_smul]
  · have hp : 0 < 1 / (π * (1 - t)) := one_div_pos.2 (mul_pos pi_pos (by linarith))
    cases b <;> simp [side] at hp ⊢ <;> linarith

variable [MonoidalCategory C] [RightRigidCategory C] (A : C) [FrobeniusObj A]

/-- Near the core, or on the verticals of the poles. -/
theorem windowLine_near (b : Bool) (c o t : ℝ) :
    ((windowPlace b c o !₂[0, t]).1 = 0 ∨ (windowPlace b c o !₂[0, t]).1 = π) ∧
      (windowPlace b c o !₂[0, t]).2.2 = 0 := by
  rw [(windowPlace_line b c o t).1]
  cases b <;> simp [capAngle]

/-- **The ribbons of the picture of the sheet keep near the core**, except for the two
verticals. -/
theorem near_of_mem_ringPicture {R ρ s w top bot : ℝ} (hl : 0 < l) (hlε : l ≤ ε / 64) (hR : 0 < R)
    (hRρ : R ≤ ρ) (hρl : ρ ≤ l) {x y : C} (h : y ⟶ (xᘁ : C))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (ringPicture A h l R ρ s w top bot).1) :
    |z.1.2.1| + |z.1.2.2| ≤ 2 * ε ∨ (z.1.1 = 0 ∨ z.1.1 = π) ∧ z.1.2.2 = 0 := by
  simp only [ringPicture, Prod.fst_sup, sup_eq_union, mem_union, mem_empty_iff_false,
    or_false] at hz
  have hρε : ρ ≤ ε := by linarith
  rcases hz with ((((hz | hz) | hz) | hz) | hz) | hz
  · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;>
      exact Or.inl (windowPlace_near hl hlε false hl le_rfl ⟨by norm_num, le_rfl⟩
        (CapPiece.loop_mem_box t))
  · obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
    exact Or.inr (windowLine_near false _ _ t)
  · obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
    exact Or.inr (windowLine_near true _ _ t)
  · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
    exact Or.inl (arcPlace_near hR hRρ hρε ht)
  all_goals
    obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
    refine Or.inl ?_
    simp
    linarith

/-- **The ribbons of the picture of a sheet that is cut keep near the core**, except for the two
verticals. -/
theorem near_of_mem_fieldPicture {s₀ s δ : ℝ} (hl : 0 < l) (hlε : l ≤ ε / 64) (hs₀ : s₀ < 1)
    {U V U' V' : C} (φ : (U ⊗ A) ⊗ V ⟶ A) (φ' : (U' ⊗ A) ⊗ V' ⟶ A) (h : (U'ᘁ : C) ⟶ U)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (fieldPicture A φ φ' h l s₀ s δ).1) :
    |z.1.2.1| + |z.1.2.2| ≤ 2 * ε ∨ (z.1.1 = 0 ∨ z.1.1 = π) ∧ z.1.2.2 = 0 := by
  simp only [fieldPicture, capPicture, Prod.fst_sup, sup_eq_union, mem_union, mem_empty_iff_false,
    or_false] at hz
  have h16 : 0 < l / 16 := by linarith
  have hloop : ∀ b t, |(windowPlace b (l / 16) 0 (CapPiece.loop t)).2.1| +
      |(windowPlace b (l / 16) 0 (CapPiece.loop t)).2.2| ≤ 2 * ε := fun b t =>
    windowPlace_near hl hlε b h16 (by linarith) ⟨le_rfl, by norm_num⟩ (CapPiece.loop_mem_box t)
  have hcol : ∀ b above, ∀ t ∈ columnTimes s, |(columnStrand b above l s₀ t).2.1| +
      |(columnStrand b above l s₀ t).2.2| ≤ 2 * ε := fun b above t ht => by
    obtain ⟨x, y, e, hxy⟩ := columnStrand_near hl hs₀ ht.1 b above
    rw [e]
    simp only
    linarith
  rcases hz with (((hz | hz) | hz) | hz) | (((hz | hz) | hz) | hz)
  · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;>
      exact Or.inl (hloop true t)
  · obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
    exact Or.inr (windowLine_near true _ _ t)
  · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
    exact Or.inl (hcol true true t ht)
  · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
    exact Or.inl (hcol true false t ht)
  · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;>
      exact Or.inl (hloop false t)
  · obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
    exact Or.inr (windowLine_near false _ _ t)
  · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
    exact Or.inl (hcol false true t ht)
  · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
    exact Or.inl (hcol false false t ht)

/-- **The coupons of the picture of the sheet lie in the tube of radius `1`.** -/
theorem ringPicture_coupon_mem {R ρ s w top bot : ℝ} (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (hw : |w| ≤ 1) {x y : C} (h : y ⟶ (xᘁ : C))
    {v : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hv : v ∈ (ringPicture A h l R ρ s w top bot).2)
    (q : unitSquare) : (v.1 q).2.1 ^ 2 + (v.1 q).2.2 ^ 2 ≤ 1 := by
  simp only [ringPicture, windowLoop, windowLine, Prod.snd_sup, curveFigureOn_snd, sup_eq_union,
    empty_union, union_singleton, mem_insert_iff, mem_range] at hv
  rcases hv with rfl | ⟨i, rfl⟩
  · obtain ⟨⟨a0, a1⟩, -⟩ := q.2
    simp only [legSquare]
    refine sq_add_sq_le_one ?_
    rw [abs_zero, add_zero, abs_mul]
    exact mul_le_one₀ hw (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact sq_add_sq_le_one ((windowPlace_near hl hlε false hl le_rfl ⟨by norm_num, le_rfl⟩
      ((affineSquare_mem_box q.2).1 i)).trans (by linarith))

/-- **The coupons of the picture of a sheet that is cut lie in the tube of radius `1`.** -/
theorem fieldPicture_coupon_mem {s₀ s δ : ℝ} (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hδ : |δ| ≤ 1) {U V U' V' : C} (φ : (U ⊗ A) ⊗ V ⟶ A) (φ' : (U' ⊗ A) ⊗ V' ⟶ A)
    (h : (U'ᘁ : C) ⟶ U) {v : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hv : v ∈ (fieldPicture A φ φ' h l s₀ s δ).2) (q : unitSquare) :
    (v.1 q).2.1 ^ 2 + (v.1 q).2.2 ^ 2 ≤ 1 := by
  have hwin : ∀ b {z : Plane}, z ∈ CapPiece.box →
      (windowPlace b (l / 16) 0 z).2.1 ^ 2 + (windowPlace b (l / 16) 0 z).2.2 ^ 2 ≤ 1 :=
    fun b z hz => sq_add_sq_le_one ((windowPlace_near hl hlε b (by linarith) (by linarith)
      ⟨le_rfl, by norm_num⟩ hz).trans (by linarith))
  obtain ⟨hq₁, hq₂⟩ := affineSquare_mem_box q.2
  simp only [fieldPicture, capPicture, windowLoop, windowLine, Prod.snd_sup, curveFigureOn_snd,
    sup_eq_union, empty_union, mem_union, mem_insert_iff, mem_singleton_iff, mem_range] at hv
  rcases hv with ((⟨i, rfl⟩ | rfl | rfl) | ⟨i, rfl⟩ | rfl | rfl) | rfl
  · exact hwin true (hq₁ i.1)
  · exact hwin true (hq₂ true)
  · exact hwin true (hq₂ false)
  · exact hwin false (hq₁ i.1)
  · exact hwin false (hq₂ true)
  · exact hwin false (hq₂ false)
  · obtain ⟨⟨a0, a1⟩, -⟩ := q.2
    simp only [handleSquare]
    refine sq_add_sq_le_one ?_
    rw [abs_zero, add_zero, abs_div, abs_mul, div_le_one (by norm_num), abs_of_pos
      (show (0 : ℝ) < 16 by norm_num)]
    have : |(q : ℝ × ℝ).1 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [mul_le_one₀ hδ (abs_nonneg _) this]

/-- **Off the slab the two pictures are the same tails.** -/
theorem ringPicture_offSlab_eq {R ρ s₀ s δ w : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (hR : 0 < R) (hRρ : R ≤ ρ) (hρl : ρ ≤ l) (hlε : l ≤ ε / 64) (hs : s ∈ Ioo (0 : ℝ) (1 / 4))
    (hs₀ : s₀ ∈ Ioo (1 - √(1 - s)) 1) (hs₀ε : (1 - s₀) ^ 2 ≤ ε / 256) {U V U' V' : C}
    (φ : (U ⊗ A) ⊗ V ⟶ A) (φ' : (U' ⊗ A) ⊗ V' ⟶ A) (h : V ⟶ (V'ᘁ : C)) (h' : (U'ᘁ : C) ⟶ U) :
    {z ∈ (ringPicture A h l R ρ s w (π + 12 * ε) (π + 16 * ε)).1 |
        Horseshoe.loopUndo ε z.1 ∉ Horseshoe.columnCoord ε '' columnSlab} =
      {z ∈ (fieldPicture A φ φ' h' l s₀ s δ).1 |
        Horseshoe.loopUndo ε z.1 ∉ Horseshoe.columnCoord ε '' columnSlab} := by
  have hl : 0 < l := hR.trans_le (hRρ.trans hρl)
  have hπ := pi_gt_three
  have h16 : 0 < l / 16 := by linarith
  have he0 := (CapPiece.apex_pos 0).2.1
  have he1 := (CapPiece.apex_pos 1).2.1
  set K : Set (ℝ × ℝ × ℝ) := Horseshoe.loopUndo ε ⁻¹' (Horseshoe.columnCoord ε '' columnSlab)
  have hstrip : ∀ {u a : ℝ}, ((u, a, 0) : ℝ × ℝ × ℝ) ∉ K →
      u ∈ Icc (-(17 * ε)) (π + 17 * ε) → 2 * ε < |a| := fun hK hu =>
    lt_of_not_ge fun ha => hK (Horseshoe.loopUndo_mem_columnSlab hε hε1 hu (by simpa using ha))
  have hpole : ∀ b, capAngle b ∈ Icc (-(17 * ε)) (π + 17 * ε) := fun b => by
    cases b <;> simp [capAngle] <;> constructor <;> linarith
  -- a column at a time off the slab is below the switch
  have hbelow : ∀ (b : Bool) {t : ℝ}, t ∈ columnTimes s → columnStrand b false l s₀ t ∉ K →
      t < s₀ ∧ π / 2 * (1 - t) ^ 2 ∈ Ioc (17 * ε) (π / 2 - π * s / 2) := by
    intro b t ht hK
    obtain ⟨⟨t0, t1⟩, t2⟩ := ht
    have hv : π / 2 * (1 - t) ^ 2 ≤ π / 2 - π * s / 2 := by nlinarith
    have hlt : t < s₀ := by
      by_contra hlt
      obtain ⟨x, y, e, hxy⟩ := columnStrand_near hl hs₀.2 ⟨t0, t1⟩ b false
      have h1 : (1 - t) ^ 2 ≤ ε / 256 := le_trans (by nlinarith) hs₀ε
      have h2 : π / 2 * (1 - t) ^ 2 ≤ 4 / 2 * (ε / 256) :=
        mul_le_mul (by linarith [pi_le_four]) h1 (sq_nonneg _) (by norm_num)
      have h3 : 0 ≤ π / 2 * (1 - t) ^ 2 := by positivity
      rw [e] at hK
      refine hK (Horseshoe.loopUndo_mem_columnSlab hε hε1 ?_ (by linarith))
      cases b <;> simp [capAngle, columnTurn, side] <;> constructor <;> linarith
    refine ⟨hlt, ?_, hv⟩
    by_contra hle
    refine hK ?_
    rw [(columnStrand_of_le b false l hs₀.2 hlt.le).1]
    refine Horseshoe.loopUndo_mem_columnSlab hε hε1 ?_ (by simp; linarith)
    have h3 : 0 ≤ π / 2 * (1 - t) ^ 2 := by positivity
    cases b <;> simp [capAngle, side, columnTurn] <;> constructor <;> linarith
  -- the time of a point of the core
  have hcore : ∀ {v : ℝ}, v ∈ Ioc (17 * ε) (π / 2 - π * s / 2) →
      ∃ t ∈ columnTimes s, t < s₀ ∧ π / 2 * (1 - t) ^ 2 = v := by
    intro v hv
    have h0 : 0 ≤ 2 * v / π := div_nonneg (by linarith [hv.1]) pi_pos.le
    have h1 : 2 * v / π ≤ 1 - s := (div_le_iff₀ pi_pos).2 (by linarith [hv.2])
    refine ⟨1 - √(2 * v / π), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · linarith [Real.sqrt_le_one.2 (h1.trans (by linarith [hs.1]))]
    · linarith [Real.sqrt_nonneg (2 * v / π)]
    · rw [sub_sub_cancel, sq_sqrt h0]
      exact h1
    · have h2 : (1 - s₀) ^ 2 < 2 * v / π := by
        rw [lt_div_iff₀ pi_pos]
        nlinarith [pi_le_four, hv.1]
      linarith [Real.lt_sqrt_of_sq_lt h2]
    · rw [sub_sub_cancel, sq_sqrt h0]
      field_simp
  ext z
  refine and_congr_left fun hzK => ?_
  replace hzK : z.1 ∉ K := hzK
  simp only [ringPicture, fieldPicture, capPicture, Prod.fst_sup, sup_eq_union, mem_union,
    mem_empty_iff_false, or_false]
  constructor
  · rintro ((((((hz | hz) | hz) | hz) | hz) | hz))
    · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;>
        exact absurd (loop_mem_slab hε hε1 hl hlε false hl le_rfl ⟨by norm_num, le_rfl⟩ t) hzK
    · refine Or.inr (Or.inl (Or.inl (Or.inr (windowLine_tail (S := K) hl h16 ?_ hz hzK))))
      intro t ht htK
      rw [(windowPlace_line _ _ _ t).1] at htK
      have h2 := hstrip htK (hpole false)
      simp only [side, Bool.false_eq_true, if_false, neg_neg, one_mul] at h2
      rw [zero_add, mem_Ici, le_div_iff₀ h16]
      have h5 : (5 + CapPiece.apexHeight 1) * (l / 16) ≤ 2 * ε := by
        simp [CapPiece.apexHeight]; linarith
      rcases ht with ht | ht
      · have h3 : |l * (t - 3)| ≤ 2 * ε := by
          rw [abs_mul, abs_of_pos hl]
          have h4 : |t - 3| ≤ 3 := abs_le.2
            ⟨by linarith [ht.1], by linarith [ht.2, div_pos (hR.trans_le hRρ) hl]⟩
          nlinarith [abs_nonneg (t - 3)]
        exact absurd h2 (not_lt.2 h3)
      · have ht' := mem_Ici.1 ht
        rw [abs_of_nonneg (mul_nonneg hl.le (by linarith))] at h2
        linarith
    · refine Or.inl (Or.inl (Or.inl (Or.inr (windowLine_tail (S := K) one_pos h16 ?_ hz hzK))))
      intro t ht htK
      rw [(windowPlace_line _ _ _ t).1] at htK
      have h2 := hstrip htK (hpole true)
      have ht' := mem_Ici.1 ht
      simp [side, abs_of_nonneg (show 0 ≤ t by linarith)] at h2
      rw [zero_add, mem_Ici, le_div_iff₀ h16]
      simp [CapPiece.apexHeight]
      linarith
    · obtain ⟨x, hx, a, -, b', -, c, rfl⟩ := hz
      exact absurd (arc_mem_slab hε hε1 hR hRρ (by linarith) hx) hzK
    · refine Or.inr (Or.inr (core_tail (S := K) hs₀.2 false l ?_ (by simpa [side] using hz) hzK))
      intro u hu huK
      have h1 : u < -(17 * ε) := by
        by_contra hn
        have := hstrip huK ⟨not_lt.1 hn, by linarith [hu.2]⟩
        simp at this
        linarith
      obtain ⟨t, ht, h2, h3⟩ := hcore (v := -u) ⟨by linarith, by linarith [hu.1]⟩
      exact ⟨t, ht, h2, by simp [capAngle, side, h3]⟩
    · refine Or.inl (Or.inr (core_tail (S := K) hs₀.2 true l ?_ (by simpa [side] using hz) hzK))
      intro u hu huK
      have h1 : π + 17 * ε < u := by
        by_contra hn
        have := hstrip huK ⟨by linarith [hu.1], not_lt.1 hn⟩
        simp at this
        linarith
      obtain ⟨t, ht, h2, h3⟩ := hcore (v := u - π) ⟨by linarith, by linarith [hu.2]⟩
      exact ⟨t, ht, h2, by simp [capAngle, side, h3]⟩
  · rintro ((((hz | hz) | hz) | hz) | (((hz | hz) | hz) | hz))
    · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;>
        exact absurd (loop_mem_slab hε hε1 hl hlε true h16 (by linarith)
          ⟨le_rfl, by norm_num⟩ t) hzK
    · refine Or.inl (Or.inl (Or.inl (Or.inr
        (windowLine_tail (S := K) h16 one_pos ?_ hz hzK))))
      intro t ht htK
      rw [(windowPlace_line _ _ _ t).1] at htK
      have h2 := hstrip htK (hpole true)
      have ht' := mem_Ici.1 ht
      simp [side, abs_of_pos h16, abs_of_nonneg (show 0 ≤ t by linarith)] at h2
      simp
      linarith
    · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
      exact absurd (column_above_mem_slab hε hε1 hl hlε hs₀.2 ht.1 true) hzK
    · refine Or.inr ?_
      have h := column_below_tail (S := K) hs₀.2 true l
        (J := Icc (π + 16 * ε) (3 * π / 2 - π * s / 2)) ?_ hz hzK
      · simpa [side] using h
      intro t ht htK
      obtain ⟨h1, h2, h3⟩ := hbelow true ht htK
      exact ⟨h1, by simp [capAngle, side]; linarith, by simp [capAngle, side]; linarith⟩
    · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;>
        exact absurd (loop_mem_slab hε hε1 hl hlε false h16 (by linarith)
          ⟨le_rfl, by norm_num⟩ t) hzK
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (windowLine_tail (S := K) h16 hl ?_ hz hzK)))))
      intro t ht htK
      rw [(windowPlace_line _ _ _ t).1] at htK
      have h2 := hstrip htK (hpole false)
      have ht' := mem_Ici.1 ht
      simp [side, abs_of_pos h16, abs_of_nonneg (show 0 ≤ t by linarith)] at h2
      refine Or.inr ?_
      rw [mem_Ici, ← sub_le_iff_le_add', le_div_iff₀ hl]
      simp [CapPiece.apexHeight]
      linarith
    · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
      exact absurd (column_above_mem_slab hε hε1 hl hlε hs₀.2 ht.1 false) hzK
    · refine Or.inl (Or.inr ?_)
      have h := column_below_tail (S := K) hs₀.2 false l
        (J := Icc (-(π / 2) + π * s / 2) (π + 12 * ε)) ?_ hz hzK
      · simpa [side] using h
      intro t ht htK
      obtain ⟨h1, h2, h3⟩ := hbelow false ht htK
      exact ⟨h1, by simp [capAngle, side]; linarith, by simp [capAngle, side]; linarith⟩

end Tails

end DefectTQFT.FRS

end
