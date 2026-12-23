/-
The start graph in the column.
-/
import Canon.DGGPR.Proofs.Local.ColumnPair
import Canon.DGGPR.Proofs.Spanning.Compression.ColumnLines

/-!
# The two strands in the column

In the column beside the new core the start graph is two parallel strands: the core on the left,
directed upwards, and the vertical ribbon over the marked point of the band on the right.  The
rest of the start graph avoids the slab of the column.

## Main definitions

* `DGGPR.Spanning.BandSurgery.verticals`, `DGGPR.Spanning.BandSurgery.startRow`,
  `DGGPR.Spanning.BandSurgery.restFigure`.

## Main results

* `DGGPR.Spanning.BandSurgery.verticals_sup_core_eq`.
* `DGGPR.Spanning.BandSurgery.columnLines_core`.
-/

open scoped Manifold ContDiff Topology Real
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The row of the two strands: the core upwards, then the marked point of the band. -/
def startRow (G : C) : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (G, true))
    (FreeMonoidalCategory.of (B.mark.colour, B.mark.positive))

/-- The directions along the core depend on the angle only. -/
theorem coreTangent_congr {θ φ : ℝ} (h : (θ : Real.Angle) = φ) :
    B.coreTangent θ = B.coreTangent φ ∧ B.coreNormal θ = B.coreNormal φ := by
  set k : ℝ × ℝ × ℝ := (φ - θ, 0, 0)
  have he : B.coreMap = B.coreMap ∘ fun p => p + k := funext fun p => by
    refine (B.coreMap_congr_angle (φ := p.1) (φ' := p.1 + (φ - θ)) ?_ p.2).trans
      (congrArg B.coreMap ?_)
    · show (p.1 : Real.Angle) = ((p.1 + (φ - θ) : ℝ) : Real.Angle)
      rw [Real.Angle.coe_add, Real.Angle.coe_sub, h, sub_self, add_zero]
    · simp [k, Prod.ext_iff]
  have hk : HasFDerivAt (fun p => p + k) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) (θ, 0, 0) :=
    (hasFDerivAt_id _).add_const k
  have hpt : ((θ, 0, 0) : ℝ × ℝ × ℝ) + k = (φ, 0, 0) := by simp [k]
  set M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (φ, 0, 0)
  have key : ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap (θ, 0, 0) v :
        EuclideanSpace ℝ (Fin (2 + 1))) = M v := fun v => by
    refine (congrArg (fun f => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (θ, 0, 0) v :
      EuclideanSpace ℝ (Fin (2 + 1)))) he).trans ?_
    rw [mfderiv_comp ((θ, 0, 0) : ℝ × ℝ × ℝ) (B.contMDiff_coreMap.mdifferentiableAt (by simp))
      hk.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hk.fderiv]
    exact congrArg (fun q : ℝ × ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.coreMap q :
      ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) v) hpt
  exact ⟨key _, key _⟩

/-- In the column the core is met on the left line only. -/
theorem eq_low_of_columnChart_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ columnRegion) {θ : ℝ}
    (h : B.columnChart p = B.coreMap (θ, 0, 0)) :
    p = (1 / 2, 1 / 4, p.2.2) ∧ (θ : Real.Angle) = columnAngle p.2.2 := by
  obtain ⟨⟨m, hm⟩, h2⟩ := B.coreMap_eq_iff.1 h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  have hc := (cos_columnAngle_pos hp).ne'
  have hg : planeShear (p.1, p.2.1) = planeShear (1 / 2, 1 / 4) := by
    rw [planeShear_low]
    exact Prod.ext ((div_eq_zero_iff.1 h2).resolve_right hc)
      ((div_eq_zero_iff.1 h3).resolve_right hc)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_planeShear hg)
  refine ⟨Prod.ext e1 (Prod.ext e2 rfl), ?_⟩
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨-((B.sign : ℤ) * m), ?_⟩
  change B.sense * columnAngle p.2.2 = B.sense * θ + m * (2 * π) at hm
  rw [Int.cast_neg, Int.cast_mul, show ((B.sign : ℤ) : ℝ) = B.sense from rfl]
  linear_combination -B.sense * hm + (columnAngle p.2.2 - θ) * B.sense_mul_self

/-- In the column the carried verticals are met on the right line only. -/
theorem eq_high_of_columnChart_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ columnRegion)
    {q : MarkedPoint C S.surface} (hq : q ∈ S.marks) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : B.columnChart p = B.carriedPoint (t, q.pt)) :
    q = B.mark ∧ p = (1 / 2, 3 / 4, p.2.2) ∧ t = markTime p.2.2 := by
  set φ := columnAngle p.2.2
  have hcos : 0 < Real.cos φ := cos_columnAngle_pos hp
  set g := planeShear (p.1, p.2.1) with hg
  set a := g.1 / Real.cos φ with ha
  set b := g.2 / Real.cos φ with hb
  have hP : B.columnChart p = B.coreMap (φ, a, b) := rfl
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0
    simp only [not_or, not_not] at h0
    rw [hP, h0.1, h0.2] at h
    exact B.coreMap_axis_ne_carry φ (B.mark_mem_exterior hq _) h
  set w : ℂ := ⟨a, -(B.sense * b)⟩
  set r := ‖Complex.mk a b‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 fun e => by
    rcases hne with h | h
    exacts [h (congrArg Complex.re e), h (congrArg Complex.im e)]
  have hc : Real.cos φ * r ≠ 0 := (mul_pos hcos hr0).ne'
  rw [hP, B.coreMap_eq_carry φ hne] at h
  have e := congrArg Prod.fst ((cylinderSwap S.surface).injective (B.injOn_carry
    (B.mem_exterior fun u => B.band_ne_core hc u) (B.mark_mem_exterior hq _) h))
  change B.band (w.arg / (2 * π), Real.cos φ * r) = q.pt at e
  have hqm : q = B.mark := by
    by_contra hne'
    exact B.notMem_range q hq hne' ⟨_, e⟩
  subst hqm
  obtain ⟨e2, m, em⟩ := B.isAnnularBand.injective_mod _ _ (B.band_mark.trans e.symm)
  simp only at e2 em
  have harg : w.arg = 0 := by
    have hπ := Real.pi_pos
    rw [zero_add, div_eq_iff Real.two_pi_pos.ne'] at em
    have hm : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Complex.neg_pi_lt_arg w, Complex.arg_le_pi w]
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
    rw [em, hm0]
    simp
  obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 harg
  have hb0 : b = 0 := by
    have : B.sense * b = 0 := neg_eq_zero.1 him
    exact (mul_eq_zero.1 this).resolve_left B.sense_ne_zero
  have hra : r = a := by
    rw [hr, hb0, show Complex.mk a 0 = (a : ℂ) from Complex.ext rfl rfl, Complex.norm_real]
    exact Real.norm_of_nonneg hre
  have hga : g = planeShear (1 / 2, 3 / 4) := by
    rw [planeShear_high]
    rw [hra, ha, mul_div_cancel₀ _ hcos.ne'] at e2
    exact Prod.ext e2.symm ((div_eq_zero_iff.1 hb0).resolve_right hcos.ne')
  obtain ⟨e1, e1'⟩ := Prod.ext_iff.1 (injective_planeShear (hg.symm.trans hga))
  have hp' : p = (1 / 2, 3 / 4, p.2.2) := Prod.ext e1 (Prod.ext e1' rfl)
  refine ⟨rfl, hp', ?_⟩
  have hh : B.carriedPoint (t, B.mark.pt) = B.carriedPoint (markTime p.2.2, B.mark.pt) := by
    rw [← B.columnChart_high (show p.2.2 ∈ Ioo (-2 : ℝ) 3 from hp), ← hp', hP]
    rw [B.coreMap_eq_carry φ hne]
    exact h.symm
  have hs := congrArg Prod.snd ((cylinderSwap S.surface).injective (B.injOn_carry
    (B.mark_mem_exterior hq _) (B.mark_mem_exterior hq _) hh))
  have hs' := congrArg Subtype.val hs
  simp only [projIcc_of_mem _ (Ioo_subset_Icc_self ht),
    projIcc_of_mem _ (Ioo_subset_Icc_self (markTime_mem p.2.2))] at hs'
  exact hs'

/-- The core is on the left line of the column and off the right one. -/
theorem columnLines_core {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    B.columnChart (1 / 2, 1 / 4, t) ∈ Canon.coreCircle B.upTube ∧
      B.columnChart (1 / 2, 3 / 4, t) ∉ Canon.coreCircle B.upTube := by
  refine ⟨⟨Circle.exp (columnAngle t), by rw [B.columnChart_low]; exact B.upTube_exp _ 0⟩, ?_⟩
  rintro ⟨c, hc⟩
  have hc' : B.coreMap ((c : ℂ).arg, 0, 0) = B.columnChart (1 / 2, 3 / 4, t) := by
    rw [← hc]
    conv_rhs => rw [← Circle.exp_arg c]
    exact (B.upTube_exp _ 0).symm
  have h := (B.eq_low_of_columnChart_eq (p := (1 / 2, 3 / 4, t))
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hc'.symm).1
  norm_num [Prod.ext_iff] at h

/-- The points of the carried verticals are off the core. -/
theorem carriedPoint_notMem_core {q : MarkedPoint C S.surface} (hq : q ∈ S.marks) (t : ℝ) :
    B.carriedPoint (t, q.pt) ∉ Canon.coreCircle B.upTube := by
  rintro ⟨c, hc⟩
  rw [← Circle.exp_arg c] at hc
  simp only [B.upTube_exp, Complex.zero_re, Complex.zero_im] at hc
  exact B.coreMap_axis_ne_carry _ (B.mark_mem_exterior hq _) hc

variable [Category.{v} C]

/-- The carried vertical ribbons. -/
def verticals : BordismFigure C B.manifold.carrier :=
  verticalFigure S fun t x => B.carry (swapPoint S.surface t x)

/-- The start graph outside the slab of the column. -/
def restFigure (G : C) : BordismFigure C B.manifold.carrier :=
  ({z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 | z.1 ∉ B.columnChart '' columnSlab}, ∅)

/-- The points of the vertical ribbons. -/
theorem fst_mem_verticals
    {z : Σ x : B.manifold.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ B.verticals.1) : z.1 ∉ Canon.coreCircle B.upTube := by
  obtain ⟨q, hq, t, -, a, -, b, -, c, rfl⟩ := hz
  exact B.carriedPoint_notMem_core hq t

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The start graph shows the two strands in the column.** -/
theorem verticals_sup_core_eq (G : C) :
    B.verticals ⊔ Spanning.coreFigure B.upTube G = B.restFigure G ⊔
      Figure.image (𝓡∂ (2 + 1)) B.columnChart
        (columnFigure (RibbonDiagramB.id (B.startRow G))) := by
  have hslab : ∀ {y t : ℝ}, y ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (-1 : ℝ) 2 →
      ((1 / 2 : ℝ), y, t) ∈ columnSlab := fun hy ht => ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, ht⟩
  have hI : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 2 → t ∈ Ioo (-2 : ℝ) 3 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have low := image_strandPoints (φ := B.columnChart) (y := 1 / 4) (σ := true) G
    (fun t => B.coreTangent (columnAngle t)) (fun t => B.coreNormal (columnAngle t))
    (fun t ht => (B.mfderiv_columnChart_low (hI ht)).1)
    (fun t ht => (B.mfderiv_columnChart_low (hI ht)).2)
  have high := image_strandPoints (φ := B.columnChart) (y := 3 / 4) (σ := B.mark.positive)
    B.mark.colour (fun t => B.markTangent (markTime t)) (fun t => B.markNormal (markTime t))
    (fun t ht => (B.mfderiv_columnChart_high (hI ht)).1)
    (fun t ht => (B.mfderiv_columnChart_high (hI ht)).2)
  have hfst : (Figure.image (𝓡∂ (2 + 1)) B.columnChart
      (columnFigure (RibbonDiagramB.id (B.startRow G)))).1 =
      pushPoint B.columnChart '' strandPoints (1 / 4) true G ∪
        pushPoint B.columnChart '' strandPoints (3 / 4) B.mark.positive B.mark.colour := by
    rw [startRow, columnFigure_id_pair, ← image_union]
    rfl
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, ?_⟩) ?_
  · by_cases hin : z.1 ∈ B.columnChart '' columnSlab
    swap
    · exact Or.inl ⟨hz, hin⟩
    refine Or.inr (hfst ▸ ?_)
    obtain ⟨p, hp, e⟩ := hin
    have hp' : p ∈ columnRegion := column_subset_columnRegion (columnSlab_subset_column hp)
    rcases hz with hz | hz
    · obtain ⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩ := hz
      obtain ⟨rfl, hpe, rfl⟩ := B.eq_high_of_columnChart_eq hp' hq ht e
      refine Or.inr (high ▸ ⟨p.2.2, hp.2, a, ha, b, hb, c, figurePoint_ext ?_ ?_ rfl _⟩)
      · exact (B.columnChart_high hp').symm
      · exact congrArg (fun r => (a * r) • B.markTangent (markTime p.2.2))
          (by cases B.mark.positive <;> simp [outward])
    · rw [B.coreFigure_upTube] at hz
      obtain ⟨θ, a, ha, b, hb, c, rfl⟩ := hz
      obtain ⟨hpe, hθ⟩ := B.eq_low_of_columnChart_eq hp' e
      obtain ⟨hT, hN⟩ := B.coreTangent_congr hθ
      refine Or.inl (low ▸ ⟨p.2.2, hp.2, a, ha, b, hb, c, figurePoint_ext ?_ ?_ ?_ _⟩)
      · exact (hpe ▸ e).symm
      · show a • B.coreTangent θ = (a * outward true) • B.coreTangent (columnAngle p.2.2)
        rw [hT, show outward true = 1 from rfl, mul_one]
      · show b • B.coreNormal θ + c • B.coreTangent θ = _
        rw [hT, hN]
  · rintro (hz | hz)
    · exact hz.1
    rw [hfst, low, high] at hz
    rcases hz with ⟨t, ht, a, ha, b, hb, c, rfl⟩ | ⟨t, ht, a, ha, b, hb, c, rfl⟩
    · refine Or.inr ?_
      rw [B.coreFigure_upTube]
      refine ⟨columnAngle t, a, ha, b, hb, c, figurePoint_ext (B.columnChart_low t) ?_ rfl _⟩
      show (a * outward true) • B.coreTangent (columnAngle t) = _
      rw [show outward true = 1 from rfl, mul_one]
    · refine Or.inl ⟨B.mark, B.mark_mem, markTime t, markTime_mem t, a, ha, b, hb, c,
        figurePoint_ext (B.columnChart_high (hI ht)) ?_ rfl _⟩
      exact congrArg (fun r => (a * r) • B.markTangent (markTime t))
        (by cases B.mark.positive <;> simp [outward])
  · rw [B.coreFigure_upTube, startRow, columnFigure_id_pair]
    simp [verticals, verticalFigure, restFigure, Figure.image]

end DGGPR.Spanning.BandSurgery

end
