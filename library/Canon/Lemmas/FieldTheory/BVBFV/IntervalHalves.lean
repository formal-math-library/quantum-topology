/-
The unit interval cut in halves.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Manifold.CutAlong
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.IntervalOverPoint
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Sum
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The unit interval cut at its middle

The first piece becomes the half below `1/2`, the second the half above.  The seam is a positive
point: it is the right end of the first piece and the left end of the second.
-/

open Set Function Topology Module Manifold IntervalOverPoint
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalModel

/-- The unit interval, a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- The affine map `t ↦ a + t / 2` of the interval, for `a` in `[0, 1/2]`. -/
def halfMap (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (t : unitInterval) : unitInterval :=
  ⟨a + 1 / 2 * (t : ℝ), by
    have h₁ := t.2.1
    have h₂ := t.2.2
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩

theorem contMDiff_halfMap (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfMap a ha) := by
  have hk : ContDiff ℝ ∞ fun r : ℝ => a + 1 / 2 * r := by fun_prop
  exact contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨(continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _,
      hk.comp_contMDiff contMDiff_subtypeVal_Icc⟩

theorem mfderiv_halfMap (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (t : unitInterval)
    (w : TangentSpace (𝓡∂ 1) t) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfMap a ha) t w =
      (1 / 2 * (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign (halfMap a ha t))) • w := by
  set g := halfMap a ha with hg
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) g t :=
    (contMDiff_halfMap a ha).mdifferentiableAt (by simp)
  have hval : ∀ s, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s :=
    fun s => (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hd : HasFDerivAt (fun r : ℝ => a + 1 / 2 * r) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (t : ℝ) :=
    ((hasFDerivAt_id (t : ℝ)).const_smul (1 / 2 : ℝ)).const_add a
  have hk : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a + 1 / 2 * r) (t : ℝ) :=
    hd.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp t (hval (g t)) hgd
  have h2 : Subtype.val ∘ g = (fun r : ℝ => a + 1 / 2 * r) ∘ Subtype.val := rfl
  have h3 := mfderiv_comp t hk (hval t)
  rw [h2, h3, mfderiv_eq_fderiv, hd.fderiv] at h1
  have h4 : (1 / 2 : ℝ) * (IntervalOverPoint.chartSign t * WithLp.ofLp w 0) =
      IntervalOverPoint.chartSign (g t) * WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) g t w) 0 := by
    have h5 := congrArg (fun L => L w) h1
    rw [← mfderiv_subtypeVal t w, ← mfderiv_subtypeVal (g t)]
    exact h5
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  change WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡∂ 1) g t w) 0 =
    1 / 2 * (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign (g t)) * WithLp.ofLp w 0
  have h6 := congrArg (fun r => IntervalOverPoint.chartSign (g t) * r) h4
  simp only [← mul_assoc, chartSign_mul_self, one_mul] at h6
  rw [← h6]
  ring

theorem bijective_mfderiv_halfMap (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (t : unitInterval) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfMap a ha) t) := by
  have hc : (1 / 2 * (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign (halfMap a ha t)) : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (chartSign_ne_zero _) (chartSign_ne_zero _))
  have he : ⇑(mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfMap a ha) t) =
      ⇑(LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) _ hc) :=
    funext (mfderiv_halfMap a ha t)
  rw [he]
  exact LinearEquiv.bijective _

/-- The sign of a chart is `1` or `-1`. -/
theorem chartSign_eq_or (s : unitInterval) :
    IntervalOverPoint.chartSign s = 1 ∨ IntervalOverPoint.chartSign s = -1 := by
  by_cases h : (s : ℝ) < 1
  exacts [Or.inl (if_pos h), Or.inr (if_neg h)]

/-- The orientation of the segment at a point, as the chart sign times that of the line. -/
theorem icc_toFun_eq (t : unitInterval) :
    (Manifold.Orientation.icc 0 1).toFun t =
      if 0 < IntervalOverPoint.chartSign t then Manifold.Orientation.line
      else -Manifold.Orientation.line := by
  by_cases h : (t : ℝ) < 1
  · rw [Manifold.Orientation.icc_toFun_of_lt h, show IntervalOverPoint.chartSign t = 1 from if_pos h,
      if_pos one_pos]
  · rw [Manifold.Orientation.icc_toFun_of_le (not_lt.1 h),
      show IntervalOverPoint.chartSign t = -1 from if_neg h, if_neg (by norm_num)]

theorem map_smul_signed_line {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hc : 1 / 2 * (σ * τ) ≠ 0) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))
      (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (1 / 2 * (σ * τ)) hc)
      (if 0 < σ then Manifold.Orientation.line else -Manifold.Orientation.line) =
        if 0 < τ then Manifold.Orientation.line else -Manifold.Orientation.line := by
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · rw [if_pos one_pos]
    exact Manifold.Orientation.map_smul_line_of_pos (by norm_num)
  · rw [if_pos one_pos, if_neg (by norm_num)]
    exact Manifold.Orientation.map_smul_line_of_neg (by norm_num)
  · rw [if_pos one_pos, if_neg (by norm_num), _root_.Orientation.map_neg,
      Manifold.Orientation.map_smul_line_of_neg (by norm_num), neg_neg]
  · rw [if_neg (by norm_num), _root_.Orientation.map_neg,
      Manifold.Orientation.map_smul_line_of_pos (by norm_num)]

theorem preserves_halfMap (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 2)) :
    (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1) (halfMap a ha) := by
  intro t
  have hc : (1 / 2 * (IntervalOverPoint.chartSign t *
      IntervalOverPoint.chartSign (halfMap a ha t)) : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (chartSign_ne_zero _) (chartSign_ne_zero _))
  refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) _ hc,
    fun v => (mfderiv_halfMap a ha t v).symm, ?_⟩
  refine (_root_.Orientation.reindex_finCongr_rfl _ _).trans ?_
  rw [icc_toFun_eq, icc_toFun_eq]
  exact map_smul_signed_line (chartSign_eq_or t) (chartSign_eq_or _) hc

/-- The lower half of the interval. -/
def lower : unitInterval → unitInterval :=
  halfMap 0 ⟨le_rfl, by norm_num⟩

/-- The upper half of the interval. -/
def upper : unitInterval → unitInterval :=
  halfMap (1 / 2) ⟨by norm_num, le_rfl⟩

/-- The middle of the interval. -/
def middle : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

theorem coe_lower (t : unitInterval) : (lower t : ℝ) = (t : ℝ) / 2 := by
  show (0 : ℝ) + 1 / 2 * (t : ℝ) = _
  ring

theorem coe_upper (t : unitInterval) : (upper t : ℝ) = ((t : ℝ) + 1) / 2 := by
  show (1 / 2 : ℝ) + 1 / 2 * (t : ℝ) = _
  ring

theorem injective_lower : Injective lower := fun s t h => by
  have h' := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_lower, coe_lower] at h'
  exact Subtype.ext (by linarith)

theorem injective_upper : Injective upper := fun s t h => by
  have h' := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_upper, coe_upper] at h'
  exact Subtype.ext (by linarith)

theorem lower_one : lower 1 = middle :=
  Subtype.ext ((coe_lower 1).trans rfl)

theorem upper_zero : upper 0 = middle :=
  Subtype.ext ((coe_upper 0).trans (by show ((0 : ℝ) + 1) / 2 = 1 / 2; ring))

theorem lower_zero : lower 0 = 0 :=
  Subtype.ext ((coe_lower 0).trans (by show (0 : ℝ) / 2 = 0; ring))

theorem upper_one : upper 1 = 1 :=
  Subtype.ext ((coe_upper 1).trans (by show ((1 : ℝ) + 1) / 2 = 1; ring))

theorem eq_of_lower_eq_upper {s t : unitInterval} (h : lower s = upper t) : s = 1 ∧ t = 0 := by
  have h' := congrArg (Subtype.val : unitInterval → ℝ) h
  rw [coe_lower, coe_upper] at h'
  have hs := s.2.2
  have ht := t.2.1
  exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩

theorem not_lower_eq_one (t : unitInterval) : lower t ≠ 1 := fun h => by
  have h' : (lower t : ℝ) = 1 := congrArg Subtype.val h
  rw [coe_lower] at h'
  linarith [t.2.2]

theorem not_upper_eq_zero (t : unitInterval) : upper t ≠ 0 := fun h => by
  have h' : (upper t : ℝ) = 0 := congrArg Subtype.val h
  rw [coe_upper] at h'
  linarith [t.2.1]

theorem isCutAlong_halves :
    IsCutAlong (𝓡∂ 1) (𝓡∂ 1) (𝓡 0) (fun _ : EuclideanSpace ℝ (Fin 0) => middle)
      (Sum.elim lower upper) (fun _ => Sum.inl 1) (fun _ => Sum.inr 0) := by
  have hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (Sum.elim lower upper) :=
    (contMDiff_halfMap _ _).sumElim (contMDiff_halfMap _ _)
  refine ⟨by simp, ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y, ?_⟩,
    ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y⟩,
    ⟨contMDiff_const, IsEmbedding.of_subsingleton _,
      fun _ x y _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x y⟩,
    by simp, ⟨hs, hs.continuous.isProperMap, ?_, ?_⟩,
    ⟨funext fun _ => ?_, funext fun _ => ?_, ?_, ?_⟩, ?_⟩
  · rintro x ⟨-, rfl⟩
    exact (mem_interior_Icc_iff _).2 ⟨by norm_num [middle], by norm_num [middle]⟩
  · intro x
    rcases le_total (x : ℝ) (1 / 2) with h | h
    · exact ⟨Sum.inl ⟨2 * (x : ℝ), by linarith [x.2.1], by linarith⟩,
        Subtype.ext (by simp [lower, halfMap])⟩
    · refine ⟨Sum.inr ⟨2 * (x : ℝ) - 1, by linarith, by linarith [x.2.2]⟩, Subtype.ext ?_⟩
      show (1 / 2 : ℝ) + 1 / 2 * (2 * (x : ℝ) - 1) = x
      ring
  · rintro (t | t)
    · rw [← mfderiv_comp_inl _ t, Sum.elim_comp_inl]
      exact bijective_mfderiv_halfMap _ _ t
    · rw [← mfderiv_comp_inr _ t, Sum.elim_comp_inr]
      exact bijective_mfderiv_halfMap _ _ t
  · exact lower_one
  · exact upper_zero
  · rw [range_const, range_const, range_const]
    ext (t | t)
    · refine ⟨fun h => Or.inl ?_, ?_⟩
      · exact congrArg Sum.inl (injective_lower (h.trans lower_one.symm))
      · rintro (h | h)
        · rw [Sum.inl.inj h]; exact lower_one
        · cases h
    · refine ⟨fun h => Or.inr ?_, ?_⟩
      · exact congrArg Sum.inr (injective_upper (h.trans upper_zero.symm))
      · rintro (h | h)
        · cases h
        · rw [Sum.inr.inj h]; exact upper_zero
  · rw [range_const]
    rintro (s | s) hs' (t | t) ht hst
    · exact congrArg Sum.inl (injective_lower hst)
    · exact absurd ((congrArg lower (eq_of_lower_eq_upper hst).1).trans lower_one) hs'
    · exact absurd ((congrArg upper (eq_of_lower_eq_upper hst.symm).2).trans upper_zero) hs'
    · exact congrArg Sum.inr (injective_upper hst)
  · rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc, range_const, range_const]
    ext (t | t)
    · constructor
      · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
        · cases h
          rcases hu with rfl | rfl
          exacts [Or.inl (Or.inl lower_zero), Or.inr (Or.inl rfl)]
        · cases h
      · rintro ((h | h) | h | h)
        · exact Or.inl ⟨t, Or.inl (injective_lower (h.trans lower_zero.symm)), rfl⟩
        · exact absurd h (not_lower_eq_one t)
        · exact Or.inl ⟨t, Or.inr (Sum.inl.inj h), rfl⟩
        · cases h
    · constructor
      · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
        · cases h
        · cases h
          rcases hu with rfl | rfl
          exacts [Or.inr (Or.inr rfl), Or.inl (Or.inr upper_one)]
      · rintro ((h | h) | h | h)
        · exact absurd h (not_upper_eq_zero t)
        · exact Or.inr ⟨t, Or.inr (injective_upper (h.trans upper_one.symm)), rfl⟩
        · cases h
        · exact Or.inr ⟨t, Or.inl (Sum.inr.inj h), rfl⟩

/-- The boundary of the glued interval in the boundaries of the halves. -/
def outerEnds : Ends → Ends ⊕ Ends :=
  Sum.map Sum.inl Sum.inr

/-- The polarisation that the glued interval gets from those of the halves. -/
def gluedPart (s₁ s₂ : Set Ends) : Set Ends :=
  outerEnds ⁻¹' (Sum.inl '' s₁ ∪ Sum.inr '' s₂)

end BVBFV.IntervalModel

end
