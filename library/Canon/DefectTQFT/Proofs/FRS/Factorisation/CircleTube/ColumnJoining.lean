/-
Joining a drawn picture in the tube with what lies outside it.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnDrawing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.TubeBall
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames

/-!
# Joining in the column

Far from the core the picture of a handle consists of pieces of the axes of the two poles, and
these keep off the domain of the chart of the column.  So a drawn picture may be cut to the closed
tube of radius one, and, with a coupon on the lower arc and a figure outside that tube, it is
carried to what lies off the slab together with the drawing in the column.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.IsColumnDrawing.restrict_ball`: the picture may be cut to the tube.
* `DefectTQFT.FRS.IsColumnDrawing.map_ball_sup_outside`: the joining.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Real Filter
open DGGPR.Spanning (column columnSlab columnSlab_subset_column)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The axes of the poles leave the domain of the chart at the radius `80 ε`. -/
theorem Horseshoe.loopUndo_axis_notMem {ε : ℝ} (hε : 0 < ε) {u a : ℝ} (hu : u = 0 ∨ u = π)
    (ha : 80 * ε ≤ |a|) : Horseshoe.loopUndo ε (u, a, 0) ∉ Horseshoe.loopDomain ε := by
  have hπ := pi_gt_three
  obtain ⟨z, hz, x, hx, hxu⟩ : ∃ z : ℝ, |z| = |a| ∧ ∃ x, (x = 0 ∨ x = π) ∧
      Horseshoe.tubeUndo (u, a, 0) = (0, x, z) := by
    rcases hu with rfl | rfl
    · refine ⟨a, rfl, π, Or.inr rfl, ?_⟩
      have h0 : Horseshoe.tubeTurn π = 0 := by
        simp [Horseshoe.tubeTurn,
          smoothTransition.zero_of_nonpos (show (6 / 5 - π) * (5 / 2) ≤ 0 by nlinarith)]
      simp [Horseshoe.tubeUndo, planeSpin, h0]
    · refine ⟨-a, abs_neg a, 0, Or.inl rfl, ?_⟩
      have h1 : Horseshoe.tubeTurn 0 = π := by
        simp [Horseshoe.tubeTurn,
          smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 6 / 5 * (5 / 2) by norm_num)]
      simp [Horseshoe.tubeUndo, planeSpin, h1]
  have hspiral : Horseshoe.spiralsUndo (0, x, z) = (0, x, z) := by
    have hout : ∀ {q : ℝ}, 9 / 25 ≤ q → Horseshoe.spiralTurn q = 0 := fun {q} hq => by
      simp [Horseshoe.spiralTurn,
        smoothTransition.zero_of_nonpos (show (9 / 25 - q) * (80 / 19) ≤ 0 by nlinarith)]
    rcases hx with rfl | rfl
    · simp [Horseshoe.spiralsUndo, Horseshoe.spiral, planeSpin,
        hout (show 9 / 25 ≤ π ^ 2 by nlinarith)]
    · simp [Horseshoe.spiralsUndo, Horseshoe.spiral, planeSpin,
        hout (show 9 / 25 ≤ π ^ 2 by nlinarith)]
  have hturn : ∀ (c : ℝ) (φ ρ : ℝ → ℝ), ρ ((x - c) ^ 2 + z ^ 2) = 0 →
      Horseshoe.discTurn c φ ρ (0, x, z) = (0, x, z) := fun c φ ρ h => by
    simp [Horseshoe.discTurn, planeSpin, h]
  have hzz : (4 * ε) ^ 2 ≤ z ^ 2 := by nlinarith [sq_abs z]
  have hturns : Horseshoe.turnsUndo ε (0, x, z) = (0, x, z) := by
    have hp : ∀ c, Horseshoe.poleRadius ε ((x - c) ^ 2 + z ^ 2) = 0 := fun c =>
      Horseshoe.poleRadius_of_ge hε (by nlinarith [sq_nonneg (x - c)])
    simp only [Horseshoe.turnsUndo, Function.comp_apply, hturn _ _ _ (hp _),
      hturn _ _ _ (Horseshoe.middleRadius_of_ge hε
        (show (4 * ε) ^ 2 ≤ (x - π / 2) ^ 2 + z ^ 2 by nlinarith [sq_nonneg (x - π / 2)]))]
  intro h
  simp only [Horseshoe.loopUndo, Function.comp_apply, hxu, hspiral, hturns, Horseshoe.bendUndo,
    zero_mul, add_zero] at h
  linarith [h.2.2]

/-- Beside the axis of the upper pole, too, the domain of the chart is left. -/
theorem Horseshoe.loopUndo_upper_notMem {ε : ℝ} (hε : 0 < ε) {a b : ℝ}
    (hab : |b| + 80 * ε ≤ |a|) : Horseshoe.loopUndo ε (π, a, b) ∉ Horseshoe.loopDomain ε := by
  have hπ := pi_gt_three
  have h1 : Horseshoe.tubeTurn 0 = π := by
    simp [Horseshoe.tubeTurn,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 6 / 5 * (5 / 2) by norm_num)]
  have e : Horseshoe.tubeUndo (π, a, b) = (-b, 0, -a) := by
    simp [Horseshoe.tubeUndo, planeSpin, h1]
  obtain ⟨η, x, hη, hw⟩ : ∃ η x, |η| ≤ |b| ∧
      Horseshoe.spiralsUndo (-b, 0, -a) = (η, x, -a) := by
    set t := Horseshoe.spiralTurn (b ^ 2)
    have h0 : Horseshoe.spiralTurn (π ^ 2 + b ^ 2) = 0 := by
      simp [Horseshoe.spiralTurn, smoothTransition.zero_of_nonpos
        (show (9 / 25 - (π ^ 2 + b ^ 2)) * (80 / 19) ≤ 0 by nlinarith)]
    refine ⟨(planeSpin t (0, -b)).2, (planeSpin t (0, -b)).1, ?_, ?_⟩
    · simp only [planeSpin]
      simp [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg b) (abs_cos_le_one t)
    · simp [Horseshoe.spiralsUndo, Horseshoe.spiral, planeSpin, h0, t]
  have hz : 80 * ε ≤ |a| := by linarith [abs_nonneg b]
  have hturn : ∀ (c : ℝ) (φ ρ : ℝ → ℝ), ρ ((x - c) ^ 2 + (-a) ^ 2) = 0 →
      Horseshoe.discTurn c φ ρ (η, x, -a) = (η, x, -a) := fun c φ ρ h => by
    simp only [Horseshoe.discTurn, h]
    simp [planeSpin]
  have hzz : (4 * ε) ^ 2 ≤ (-a) ^ 2 := by nlinarith [sq_abs a]
  have hturns : Horseshoe.turnsUndo ε (η, x, -a) = (η, x, -a) := by
    have hp : ∀ c, Horseshoe.poleRadius ε ((x - c) ^ 2 + (-a) ^ 2) = 0 := fun c =>
      Horseshoe.poleRadius_of_ge hε (by nlinarith [sq_nonneg (x - c)])
    simp only [Horseshoe.turnsUndo, Function.comp_apply, hturn _ _ _ (hp _),
      hturn _ _ _ (Horseshoe.middleRadius_of_ge hε
        (show (4 * ε) ^ 2 ≤ (x - π / 2) ^ 2 + (-a) ^ 2 by nlinarith [sq_nonneg (x - π / 2)]))]
  intro h
  simp only [Horseshoe.loopUndo, Function.comp_apply, e, hw, hturns, Horseshoe.bendUndo] at h
  obtain ⟨c1, c2⟩ := Horseshoe.bendCutoff_mem x
  have c3 : lowerWeight (η / ε) * Horseshoe.bendCutoff x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (smoothTransition.nonneg _) c1,
      mul_le_one₀ (smoothTransition.le_one _) c1 c2⟩
  have c4 : |η * lowerWeight (η / ε) * Horseshoe.bendCutoff x| ≤ |b| := by
    rw [_root_.mul_assoc, abs_mul, abs_of_nonneg c3.1]
    exact (mul_le_of_le_one_right (abs_nonneg η) c3.2).trans hη
  have c5 := h.2.2
  have c6 := abs_sub_abs_le_abs_sub (-a) (-(η * lowerWeight (η / ε) * Horseshoe.bendCutoff x))
  rw [sub_neg_eq_add, abs_neg, abs_neg] at c6
  linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {W : BordismB S.surface T.surface}
  {τ : Circle × ℂ → W.carrier} {Sg : RT.TubeSurgery W τ} {ε : ℝ}
  {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P : Figure C} {A A' : Boundary C} {d : Diagram A A'}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the tube in the column has the coordinates of the chart, when its angle is taken
within a turn about the upper arc. -/
theorem loopUndo_mem_of_tubePlace_eq (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {z p : ℝ × ℝ × ℝ}
    (hz : z.1 ∈ Ico (-(π / 2)) (2 * π - 3 / 5)) (hp : p ∈ column)
    (e : tubeColumn Sg ε p = tubePlace Sg z) :
    Horseshoe.loopUndo ε z = Horseshoe.columnCoord ε p ∧ z.1 ≤ π + 3 / 5 := by
  have hπ := pi_gt_three
  have hp' := Horseshoe.columnCoord_mem hε hp
  obtain ⟨l1, l2⟩ := Horseshoe.loopChart_fst_mem hε hε1
    (p := Horseshoe.columnCoord ε p) ⟨by linarith [hp'.2.1.1], by linarith [hp'.2.1.2]⟩
  obtain ⟨e1, e2⟩ := (tubePlace_eq_iff Sg).1 e
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1
  simp only [Function.comp_apply] at hm e2
  have hm0 : m = 0 := by
    have h1 : -1 < (m : ℝ) := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) (show 0 ≤ 2 * π by positivity), hz.2]
    have h2 : (m : ℝ) < 1 := by
      by_contra hn
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) (show 0 ≤ 2 * π by positivity), hz.1]
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  have e3 : Horseshoe.loopChart ε (Horseshoe.columnCoord ε p) = z :=
    Prod.ext (by simpa [hm0] using hm) e2
  exact ⟨by rw [← e3, Horseshoe.loopUndo_loopChart], e3 ▸ l2⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the tube is in the closed tube of radius one when its radius is at most one. -/
theorem tubePlace_mem_tubeBall_iff {q : ℝ × ℝ × ℝ} :
    tubePlace Sg q ∈ tubeBall Sg 1 ↔ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 := by
  rw [tubePlace, newTube_mem_tubeBall_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_mk, sq, sq]

/-- **A drawn picture may be cut to the closed tube of radius one.** -/
theorem IsColumnDrawing.restrict_ball (h : IsColumnDrawing ε G P d) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 1000)
    (hfar : ∀ z ∈ P.1, 1 < z.1.2.1 ^ 2 + z.1.2.2 ^ 2 → (z.1.1 = 0 ∨ z.1.1 = π) ∧ z.1.2.2 = 0) :
    IsColumnDrawing ε G
      (({z ∈ P.1 | z.1.2.1 ^ 2 + z.1.2.2 ^ 2 ≤ 1}, P.2) : Figure C) d := by
  refine ⟨fun z hz => h.angle z hz.1, fun z hz => h.mem_domain z hz.1, h.coupon_domain, ?_,
    h.coupon_mem, h.coupon_cover⟩
  have e : {z ∈ P.1 | z.1 ∈ Horseshoe.pullDomain ε} =
      {z ∈ {z ∈ P.1 | z.1.2.1 ^ 2 + z.1.2.2 ^ 2 ≤ 1} | z.1 ∈ Horseshoe.pullDomain ε} := by
    refine Set.ext fun z => ⟨fun ⟨hz, hd⟩ => ⟨⟨hz, not_lt.1 fun hn => ?_⟩, hd⟩,
      fun hz => ⟨hz.1.1, hz.2⟩⟩
    obtain ⟨hu, hb⟩ := hfar z hz hn
    have ha : 1 ≤ |z.1.2.1| := one_le_sq_iff_one_le_abs _ |>.1 (by rw [hb] at hn; linarith)
    have hq : z.1 = (z.1.1, z.1.2.1, (0 : ℝ)) := Prod.ext rfl (Prod.ext rfl hb)
    exact Horseshoe.loopUndo_axis_notMem hε hu (by linarith) (hq ▸ hd.1)
  rw [h.strands, e]

/-- **A part in the closed tube with a drawn picture and a part outside give the drawing in the
column and what is off the slab.** -/
theorem IsColumnDrawing.map_ball_sup_outside (h : IsColumnDrawing ε G P d) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) (hG : ∀ q ∈ Horseshoe.pullDomain ε, DifferentiableAt ℝ G q)
    (hGdom : ∀ q ∈ Horseshoe.pullDomain ε,
      Horseshoe.columnCoord ε (G q) ∈ Horseshoe.loopDomain ε)
    (hfar : ∀ z ∈ P.1, 1 < z.1.2.1 ^ 2 + z.1.2.2 ^ 2 → (z.1.1 = 0 ∨ z.1.1 = π) ∧ z.1.2.2 = 0)
    (hcoupon : ∀ w ∈ P.2, ∀ q, (w.1 q).2.1 ^ 2 + (w.1 q).2.2 ^ 2 ≤ 1)
    {L : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hL : ∀ q, (L.1 q).2.1 ^ 2 + (L.1 q).2.2 ^ 2 ≤ 1 ∧
      (L.1 q).1 ∈ Ioo (π + 3 / 5) (2 * π - 3 / 5))
    {Out : BordismFigure C Sg.manifold.carrier}
    (hO₁ : ∀ z ∈ Out.1, z.1 ∈ range Sg.newTube →
      ∃ b a, 1 < |a| ∧ z.1 = tubePlace Sg (capAngle b, a, 0))
    (hO₂ : ∀ w ∈ Out.2, ∀ q, w.1 q ∈ range Sg.newTube →
      ∃ a b, |b| + 1 / 2 ≤ |a| ∧ w.1 q = tubePlace Sg (π, a, b))
    {H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier}
    (hfix : ∀ y ∉ tubeColumn Sg ε '' columnSlab, ∀ᶠ y' in 𝓝 y, H y' = y')
    (hHG : ∀ q ∈ Horseshoe.pullDomain ε, H (tubePlace Sg q) = tubeColumn Sg ε (G q)) :
    let off : Figure C := ({z ∈ P.1 | z.1.2.1 ^ 2 + z.1.2.2 ^ 2 ≤ 1 ∧
      Horseshoe.loopUndo ε z.1 ∉ Horseshoe.columnCoord ε '' columnSlab}, {L})
    let rest := Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) off ⊔ Out
    BordismFigure.map H (BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (P ⊔ (∅, {L}))) (tubeBall Sg 1) ⊔ Out) =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) (tubeColumn Sg ε) (drawingColumn A A' d.figure) ∧
    (∀ z ∈ rest.1, z.1 ∉ tubeColumn Sg ε '' columnSlab) ∧
    ∀ w ∈ rest.2, ∀ q, w.1 q ∉ tubeColumn Sg ε '' column := by
  intro off rest
  have hπ := pi_gt_three
  have hrange : ∀ {K : Set (ℝ × ℝ × ℝ)} {y : Sg.manifold.carrier},
      y ∈ tubeColumn Sg ε '' K → y ∈ range Sg.newTube := by
    rintro K _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have hLcol : ∀ q, tubePlace Sg (L.1 q) ∉ tubeColumn Sg ε '' column := by
    rintro q ⟨p, hp, e⟩
    obtain ⟨-, h1⟩ := loopUndo_mem_of_tubePlace_eq hε hε1
      ⟨by linarith [(hL q).2.1], (hL q).2.2⟩ hp e
    linarith [(hL q).2.1]
  have hOcol : ∀ z ∈ Out.1, z.1 ∉ tubeColumn Sg ε '' column := by
    rintro z hz hmem
    obtain ⟨b, a, ha, e⟩ := hO₁ z hz (hrange hmem)
    obtain ⟨p, hp, hpe⟩ := hmem
    have hu : capAngle b = 0 ∨ capAngle b = π := by cases b <;> simp [capAngle]
    obtain ⟨h1, -⟩ := loopUndo_mem_of_tubePlace_eq hε hε1 (z := (capAngle b, a, 0))
      (by rcases hu with hu | hu <;> rw [hu] <;> constructor <;> linarith) hp (hpe.trans e)
    exact Horseshoe.loopUndo_axis_notMem hε hu (by linarith)
      (h1 ▸ Horseshoe.columnCoord_mem hε hp)
  have hO2col : ∀ w ∈ Out.2, ∀ q, w.1 q ∉ tubeColumn Sg ε '' column := by
    rintro w hw q hmem
    obtain ⟨a, b, hab, e⟩ := hO₂ w hw q (hrange hmem)
    obtain ⟨p, hp, hpe⟩ := hmem
    obtain ⟨h1, -⟩ := loopUndo_mem_of_tubePlace_eq hε hε1 (z := (π, a, b))
      ⟨by linarith, by linarith⟩ hp (hpe.trans e)
    exact Horseshoe.loopUndo_upper_notMem hε (by linarith)
      (h1 ▸ Horseshoe.columnCoord_mem hε hp)
  have hiff : ∀ z ∈ P.1, tubePlace Sg z.1 ∈ tubeColumn Sg ε '' columnSlab ↔
      Horseshoe.loopUndo ε z.1 ∈ Horseshoe.columnCoord ε '' columnSlab := by
    refine fun z hz => ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, e⟩ => ⟨p, hp, ?_⟩⟩
    · obtain ⟨z1, z2⟩ := h.angle z hz
      exact (loopUndo_mem_of_tubePlace_eq hε hε1 ⟨z1, by linarith⟩
        (columnSlab_subset_column hp) e).1.symm
    · simp only [tubeColumn, Function.comp_apply, e, Horseshoe.loopChart_loopUndo]
  have hP := (h.restrict_ball hε hε1 hfar).map_image hε hε1 hG hGdom hfix hHG
  set P' : Figure C := ({z ∈ P.1 | z.1.2.1 ^ 2 + z.1.2.2 ^ 2 ≤ 1}, P.2)
  set F := Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) ((∅, {L}) : Figure C) with hF
  have hpart : BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
      (P ⊔ (∅, {L}))) (tubeBall Sg 1) =
      Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) P' ⊔ F := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨z, hz | hz, rfl⟩, hb⟩
      · exact Or.inl ⟨z, ⟨hz, tubePlace_mem_tubeBall_iff.1 hb⟩, rfl⟩
      · exact hz.elim
    · rintro (⟨z, ⟨hz, hb⟩, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨⟨z, Or.inl hz, rfl⟩, tubePlace_mem_tubeBall_iff.2 hb⟩
      · exact hz.elim
    · rintro ⟨⟨w₀, hw₀ | hw₀, hs⟩, -⟩
      exacts [Or.inl ⟨w₀, hw₀, hs⟩, Or.inr ⟨w₀, hw₀, hs⟩]
    · have hin : ∀ w₀ : (unitSquare → ℝ × ℝ × ℝ) × Arrow C,
          (∀ q, (w₀.1 q).2.1 ^ 2 + (w₀.1 q).2.2 ^ 2 ≤ 1) → IsSameCoupon (tubePlace Sg ∘ w₀.1) w.1 →
          ∀ q, w.1 q ∈ tubeBall Sg 1 := by
        rintro w₀ h0 ⟨σ, hσ, -⟩ q
        rw [hσ q]
        exact tubePlace_mem_tubeBall_iff.2 (h0 _)
      rintro (⟨w₀, hw₀, hc, hs⟩ | ⟨w₀, hw₀, hc, hs⟩)
      · exact ⟨⟨w₀, Or.inl hw₀, hc, hs⟩, hin w₀ (hcoupon w₀ hw₀) hs⟩
      · refine ⟨⟨w₀, Or.inr hw₀, hc, hs⟩, hin w₀ ?_ hs⟩
        rw [mem_singleton_iff.1 hw₀]
        exact fun q => (hL q).1
  have hid : ∀ T : BordismFigure C Sg.manifold.carrier,
      (∀ z ∈ T.1, z.1 ∉ tubeColumn Sg ε '' column) →
      (∀ w ∈ T.2, ∀ q, w.1 q ∉ tubeColumn Sg ε '' column) → BordismFigure.map H T = T := by
    intro T h₁ h₂
    have hw : ∀ w ∈ T.2, (H ∘ w.1, w.2) = w := fun w hw => Prod.ext (funext fun q =>
      (hfix _ fun hy => h₂ w hw q (image_mono columnSlab_subset_column hy)).self_of_nhds) rfl
    have hz : ∀ z ∈ T.1, (⟨H z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Sg.manifold.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) = z := by
      intro z hz
      have h0 := hfix _ fun hy => h₁ z hz (image_mono columnSlab_subset_column hy)
      have hd : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H z.1 v = v := by
        intro v
        rw [Filter.EventuallyEq.mfderiv_eq (f₁ := ⇑H) (f := id) h0, mfderiv_id]
        rfl
      exact figurePoint_ext h0.self_of_nhds (hd _) (hd _) _
    exact Prod.ext ((image_congr hz).trans (image_id' _)) ((image_congr hw).trans (image_id' _))
  have hF₂ : ∀ w ∈ F.2, ∀ q, w.1 q ∉ tubeColumn Sg ε '' column := by
    rintro w ⟨w₀, hw₀, -, σ, hσ, -⟩ q
    rw [hσ q, mem_singleton_iff.1 hw₀]
    exact hLcol _
  have hF₁ : ∀ z ∈ F.1, z.1 ∉ tubeColumn Sg ε '' column := by
    rintro z ⟨z₀, hz₀, -⟩
    exact hz₀.elim
  refine ⟨?_, ?_, ?_⟩
  · rw [hpart, BordismFigure.map_sup, BordismFigure.map_sup, hP, hid F hF₁ hF₂,
      hid Out hOcol hO2col]
    refine Prod.ext (Set.ext fun y => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro (((⟨⟨z, hz, rfl⟩, hy⟩ | hy) | ⟨z, hz, -⟩) | hy)
      · exact Or.inl (Or.inl ⟨z, ⟨hz.1, hz.2, fun hn => hy ((hiff z hz.1).2 hn)⟩, rfl⟩)
      · exact Or.inr hy
      · exact hz.elim
      · exact Or.inl (Or.inr hy)
    · rintro ((⟨z, ⟨hz, hb, hn⟩, rfl⟩ | hy) | hy)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨z, ⟨hz, hb⟩, rfl⟩, fun hn' => hn ((hiff z hz).1 hn')⟩))
      · exact Or.inr hy
      · exact Or.inl (Or.inl (Or.inr hy))
    · rintro (((hw | hw) | hw) | hw)
      exacts [hw.elim, Or.inr hw, Or.inl (Or.inl hw), Or.inl (Or.inr hw)]
    · rintro ((hw | hw) | hw)
      exacts [Or.inl (Or.inr hw), Or.inr hw, Or.inl (Or.inl (Or.inr hw))]
  · rintro _ (⟨z, ⟨hz, -, hn⟩, rfl⟩ | hy)
    · exact fun hy => hn ((hiff z hz).1 hy)
    · exact fun hs => hOcol _ hy (image_mono columnSlab_subset_column hs)
  · rintro w (hw | hw) q
    · exact hF₂ w hw q
    · exact hO2col w hw q

end DefectTQFT.FRS

end
