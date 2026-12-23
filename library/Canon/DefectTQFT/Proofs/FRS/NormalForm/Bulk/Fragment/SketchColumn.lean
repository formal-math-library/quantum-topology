/-
The column figure of a window of a sketch.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.CubeFigure
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Figure

/-!
# The column of a sketch

When the ribbons of a sketch stand still for one length of the window below and above it, the
diagram of the window, continued straight in the column, shows the sketch over the three windows.

## Main results

* `DefectTQFT.FRS.GraphSketch.mem_drawingColumn_diagram`: the ribbons in the column.
* `DefectTQFT.FRS.GraphSketch.drawingColumn_diagram_snd`: the rectangles.
-/

open CategoryTheory Set
open RibbonGraphB (Boundary outward)
open DGGPR.Spanning (column columnSlab shift)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS.GraphSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : GraphSketch C} {a b : ℝ}

/-- A move along the column has the identity as derivative. -/
theorem fderiv_columnShift (a : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
  (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).prodMk
    ((hasFDerivAt_snd.comp _ hasFDerivAt_snd).add_const a)) |>.congr_fderiv
      (by ext <;> simp) : HasFDerivAt (shift a) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p).fderiv

omit [RightRigidCategory C] in
/-- The straight lines over a row, moved by `d` windows, are the ribbons next to it. -/
theorem mem_cylinder_row {lo hi : ℝ} (hab : a < b) {c : ℝ} (hc : S.IsCut c)
    (hs : S.IsStill lo hi) (hcm : c ∈ Icc lo hi) (d : ℝ) (hlo : lo = a + d * (b - a))
    (hhi : hi = a + (d + 1) * (b - a))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((S.row c hc).cylinder.map (shift d)).1) :
    ∃ r, ∃ t ∈ Icc (S.start r) (S.finish r), t ∈ Icc lo hi ∧
      z ∈ figureClass (S.cubePoint a b r t) (S.cubeSpeed a b r t) (1, 0, 0) (S.colour r) := by
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨y, ⟨p, ⟨⟨r, h1, h2⟩, rfl⟩, τ, hτ, x, hx, y', hy, w, rfl⟩, rfl⟩ := hz
  obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Icc lo hi, t = a + (τ + d) * (b - a) :=
    ⟨_, ⟨by rw [hlo]; nlinarith [hτ.1], by rw [hhi]; nlinarith [hτ.2]⟩, rfl⟩
  -- a time of the ribbon inside the interval
  obtain ⟨u, hu1, hu2⟩ : ∃ u ∈ Ioo lo hi, u ∈ Icc (S.start r) (S.finish r) := by
    have hlh : lo < hi := by rw [hlo, hhi]; linarith
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt (lt_min hlh (show lo < S.finish r by
      linarith [hcm.1])) (lt_min (show S.start r < hi by linarith [hcm.2]) (S.start_lt_finish r))
      : max lo (S.start r) < min hi (S.finish r))
    obtain ⟨u1, u2⟩ := max_lt_iff.1 hu
    obtain ⟨u3, u4⟩ := lt_min_iff.1 hu'
    exact ⟨u, ⟨u1, u3⟩, u2.le, u4.le⟩
  obtain ⟨hst, hfin, hpath⟩ := hs r u hu2 hu1
  have htm : t ∈ Icc (S.start r) (S.finish r) := ⟨hst.trans ht.1, ht.2.trans hfin⟩
  refine ⟨r, t, htm, ht, ?_⟩
  have hp : S.cubePoint a b r t = (1 / 2, S.path r c, τ + d) := by
    simp only [cubePoint, (hpath t ht).2, (hpath t ht).1, (hpath c hcm).1]
    rw [hteq, add_sub_cancel_left, mul_div_cancel_right₀ _ hL.ne']
  have hv : S.cubeSpeed a b r t = (0, 0, (b - a)⁻¹) := by
    have hev : ∀ (g : ℝ → ℝ) (v : ℝ), ContDiff ℝ ∞ g → (∀ h' ∈ Icc lo hi, g h' = v) →
        deriv g t = 0 := fun g v hg hgv =>
      (uniqueDiffOn_Icc (show lo < hi by rw [hlo, hhi]; linarith) t ht).eq_deriv _
        (hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const t (Icc lo hi) v).congr hgv (hgv t ht))
    simp only [cubeSpeed, hev _ _ (S.contDiff_depth r) fun h' h => (hpath h' h).2,
      hev _ _ (S.contDiff_path r) fun h' h => (hpath h' h).1]
  refine ⟨x * (b - a), mul_pos hx hL, y', hy, w * (b - a), ?_⟩
  rw [hp, hv]
  have hne := hL.ne'
  simp [fderiv_columnShift, shift, outward, hne]

omit [RightRigidCategory C] in
/-- The straight lines over a row hold the ribbons which stand still next to it. -/
theorem cylinder_row_mem {lo hi : ℝ} (hab : a < b) {c : ℝ} (hc : S.IsCut c)
    (hs : S.IsStill lo hi) (hcm : c ∈ Icc lo hi) (d : ℝ) (hlo : lo = a + d * (b - a))
    (hhi : hi = a + (d + 1) * (b - a)) {r : S.Ribbon} {t : ℝ}
    (ht : t ∈ Icc (S.start r) (S.finish r)) (hlt : t ∈ Ioo lo hi)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ figureClass (S.cubePoint a b r t) (S.cubeSpeed a b r t) (1, 0, 0) (S.colour r)) :
    z ∈ ((S.row c hc).cylinder.map (shift d)).1 := by
  have hL : 0 < b - a := sub_pos.2 hab
  obtain ⟨hst, hfin, hpath⟩ := hs r t ht hlt
  obtain ⟨x, hx, y, hy, w, rfl⟩ := hz
  have hτ : (t - lo) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hlt.1.le) hL.le, (div_le_one hL).2 (by
      have := hlt.2.le
      rw [hhi] at this
      linarith [hlo])⟩
  rw [hs.cubeSpeed_eq a b ht hlt]
  refine ⟨_, ⟨((1 / 2, S.path r c), (1, 0), S.colour r, true), ⟨⟨r,
    lt_of_le_of_ne (hst.trans hcm.1) (hc.ends r).1,
    lt_of_le_of_ne (hcm.2.trans hfin) (hc.ends r).2.symm⟩, rfl⟩, (t - lo) / (b - a), hτ,
    x / (b - a), div_pos hx hL, y, hy, w / (b - a), rfl⟩, ?_⟩
  have hp : ((1 / 2, S.path r c, (t - lo) / (b - a) + d) : ℝ × ℝ × ℝ) = S.cubePoint a b r t := by
    simp only [cubePoint, (hpath t (Ioo_subset_Icc_self hlt)).2, (hpath c hcm).1]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    rw [hlo]
    field_simp
    ring
  simp [fderiv_columnShift, shift, outward, ← hp, div_eq_mul_inv]

/-- **The ribbons of a window in the column.** -/
theorem mem_drawingColumn_diagram (h : S.IsWindow a b) (hlo : S.IsStill (a - (b - a)) a)
    (hhi : S.IsStill b (b + (b - a))) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (drawingColumn (S.row a h.low) (S.row b h.high) (S.diagram h).figure).1 ↔
      z.1 ∈ columnSlab ∧ ∃ r, ∃ t ∈ Icc (S.start r) (S.finish r),
        t ∈ Ioo (a - (b - a)) (b + (b - a)) ∧
          z ∈ figureClass (S.cubePoint a b r t) (S.cubeSpeed a b r t) (1, 0, 0) (S.colour r) := by
  have hL : 0 < b - a := sub_pos.2 h.lt
  constructor
  · rintro ⟨hz, hslab⟩
    have key : ∀ r : S.Ribbon, ∀ t : ℝ,
        z ∈ figureClass (S.cubePoint a b r t) (S.cubeSpeed a b r t) (1, 0, 0) (S.colour r) →
          t ∈ Ioo (a - (b - a)) (b + (b - a)) := by
      rintro r t ⟨x, -, y, -, w, rfl⟩
      obtain ⟨h1, h2⟩ := hslab.2
      change -1 < (t - a) / (b - a) at h1
      change (t - a) / (b - a) < 2 at h2
      rw [lt_div_iff₀ hL] at h1
      rw [div_lt_iff₀ hL] at h2
      constructor <;> linarith
    refine ⟨hslab, ?_⟩
    rcases hz with (hz | hz) | hz
    · obtain ⟨r, t, ht, -, hc⟩ := mem_cylinder_row h.lt h.low hlo
        ⟨by linarith, le_rfl⟩ (-1) (by ring) (by ring) hz
      exact ⟨r, t, ht, key r t hc, hc⟩
    · obtain ⟨r, t, ht, -, x, hx, y, hy, w, rfl⟩ := (S.mem_strandFigure_diagram h).1 hz
      exact ⟨r, t, ht, key r t ⟨x, hx, y, hy, w, rfl⟩, x, hx, y, hy, w, rfl⟩
    · obtain ⟨r, t, ht, -, hc⟩ := mem_cylinder_row h.lt h.high hhi
        ⟨le_rfl, by linarith⟩ 1 (by ring) (by ring) hz
      exact ⟨r, t, ht, key r t hc, hc⟩
  · rintro ⟨hslab, r, t, ht, hlt, hz⟩
    refine ⟨?_, hslab⟩
    rcases lt_or_ge t a with h1 | h1
    · exact Or.inl (Or.inl (cylinder_row_mem h.lt h.low hlo ⟨by linarith, le_rfl⟩ (-1) (by ring)
        (by ring) ht ⟨hlt.1, h1⟩ hz))
    rcases le_or_gt t b with h2 | h2
    · obtain ⟨x, hx, y, hy, w, rfl⟩ := hz
      exact Or.inl (Or.inr ((S.mem_strandFigure_diagram h).2
        ⟨r, t, ht, ⟨h1, h2⟩, x, hx, y, hy, w, rfl⟩))
    · exact Or.inr (cylinder_row_mem h.lt h.high hhi ⟨le_rfl, by linarith⟩ 1 (by ring)
        (by ring) ht ⟨h2, hlt.2⟩ hz)

/-- **The rectangles of a window in the column.** -/
theorem drawingColumn_diagram_snd (h : S.IsWindow a b) :
    (drawingColumn (S.row a h.low) (S.row b h.high) (S.diagram h).figure).2 =
      (fun c => (RibbonGraphB.unitSquare.domRestrict (S.cubeSquare a b c), Arrow.mk (S.morph c))) ''
        {c | a < S.bot c ∧ S.top c < b} :=
  S.couponFigure_diagram h

end DefectTQFT.FRS.GraphSketch
