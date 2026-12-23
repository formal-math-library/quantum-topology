/-
Smooth first-order jets on the strip and the bumps at its two edges.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Models on the strip

Bumps at the two edges of the strip, jets of differentiable maps, and the elementary facts about
test functions that the examples of Sobolev spaces on the strip use.
-/

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis.StripModel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The bump at the point `(c, 0)`, equal to `1` within `1/4` and supported within `1/2`. -/
def bump (c : ℝ) : ContDiffBump ((c, 0) : ℝ × ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The closed strip `[0, 1] × ℝ`. -/
abbrev strip : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ

/-- The jet of a map of the plane: its value and its two partial derivatives. -/
def jet (f : ℝ × ℝ → V) (x : ℝ × ℝ) : V × V × V :=
  (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))

/-- The open square next to the origin on which the bump at `(0, 0)` is `1`. -/
def box : Set (ℝ × ℝ) := Ioo 0 (1 / 4) ×ˢ Ioo (-1 / 4) (1 / 4)

theorem isOpen_box : IsOpen box := isOpen_Ioo.prod isOpen_Ioo

theorem box_subset_interior_strip : box ⊆ interior strip := by
  refine fun x hx => interior_maximal ?_ isOpen_box hx
  exact fun y hy => ⟨⟨hy.1.1.le, by linarith [hy.1.2]⟩, trivial⟩

theorem bump_eq_one {x : ℝ × ℝ} (hx : x ∈ box) : bump 0 x = 1 := by
  refine (bump 0).one_of_mem_closedBall ?_
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le, bump]
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hx
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem bump_eq_zero {c : ℝ} {x : ℝ × ℝ} (hx : 1 / 2 ≤ |x.1 - c|) : bump c x = 0 := by
  refine (bump c).zero_of_le_dist ?_
  rw [Prod.dist_eq]
  exact le_trans hx (le_max_left _ _)

theorem bump_center (c : ℝ) : bump c (c, 0) = 1 :=
  (bump c).one_of_mem_closedBall (Metric.mem_closedBall_self (bump c).rIn_pos.le)

/-- A non-negative test function supported in `box`, with positive integral. -/
theorem exists_test :
    ∃ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ box ∧
      0 < ∫ x, w x := by
  let b : ContDiffBump (((1 / 8 : ℝ), (0 : ℝ))) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, b.integral_pos⟩
  rw [b.tsupport_eq]
  intro x hx
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le, b] at hx
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hx
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The derivative of a map cut off by the bump is, on `box`, that of the map. -/
theorem fderiv_bump_smul (f : ℝ × ℝ → V) {x : ℝ × ℝ} (hx : x ∈ box) :
    fderiv ℝ (fun y => bump 0 y • f y) x = fderiv ℝ f x :=
  Filter.EventuallyEq.fderiv_eq <| (eventually_of_mem (isOpen_box.mem_nhds hx) fun y hy =>
    by simp only [bump_eq_one hy, one_smul])

/-- A map cut off by a bump is again differentiable and has compact support. -/
theorem contDiff_bump_smul (c : ℝ) {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (fun y => bump c y • f y) ∧ HasCompactSupport (fun y => bump c y • f y) :=
  ⟨((bump c).contDiff.smul hf).of_le (by simp), (bump c).hasCompactSupport.smul_right⟩

/-- The jet of a `C^1` map with compact support is in every `L^p` space of every restriction of
the Lebesgue measure. -/
theorem memLp_jet {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (U : Set (ℝ × ℝ)) (p : ℝ≥0∞) : MemLp (jet f) p (volume.restrict U) := by
  refine MemLp.restrict _ (Continuous.memLp_of_hasCompactSupport ?_ ?_)
  · exact hf.continuous.prodMk
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).prodMk
        ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  · exact hc.comp₂_left (m := Prod.mk)
      ((hc.fderiv_apply ℝ (1, 0)).comp₂_left (m := Prod.mk) (hc.fderiv_apply ℝ (0, 1)) rfl) rfl

/-- Integration over a set that contains the support is integration over the plane. -/
theorem setIntegral_smul_eq {w : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hs : tsupport w ⊆ U)
    (f : ℝ × ℝ → V) : ∫ x in U, w x • f x = ∫ x, w x • f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]

/-- Integration of a derivative of a test function over a set that contains its support. -/
theorem setIntegral_fderiv_smul_eq {w : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hs : tsupport w ⊆ U)
    (v : ℝ × ℝ) (f : ℝ × ℝ → V) :
    ∫ x in U, fderiv ℝ w x v • f x = ∫ x, fderiv ℝ w x v • f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h => hx (hs h)]

/-- Integration by parts in the plane against a test function supported in `U`. -/
theorem setIntegral_smul_fderiv {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) {U : Set (ℝ × ℝ)} (hs : tsupport w ⊆ U)
    (v : ℝ × ℝ) :
    ∫ x in U, w x • fderiv ℝ f x v = -∫ x in U, fderiv ℝ w x v • f x := by
  rw [setIntegral_smul_eq hs, setIntegral_fderiv_smul_eq hs]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.smul hf.continuous)
      |>.integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).smul_right)
  · exact (hw.continuous.smul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hc.smul_right
  · exact (hw.continuous.smul hf.continuous).integrable_of_hasCompactSupport hc.smul_right
  · exact fun x _ => hw.differentiable one_ne_zero x
  · exact fun x _ => hf.differentiable one_ne_zero x

omit [NormedSpace ℝ V] in
/-- Two maps continuous on the closed strip and equal almost everywhere there are equal on it. -/
theorem eqOn_strip {f g : ℝ × ℝ → V} (h : f =ᵐ[volume.restrict strip] g)
    (hf : ContinuousOn f strip) (hg : ContinuousOn g strip) : EqOn f g strip := by
  refine Measure.eqOn_of_ae_eq h hf hg ?_
  simp [interior_prod_eq, closure_prod_eq, interior_Icc, closure_Ioo]

/-- The open strip has full measure in the closed one. -/
theorem interior_strip_ae_eq : (interior strip : Set (ℝ × ℝ)) =ᵐ[volume] strip := by
  simp only [interior_prod_eq, interior_Icc, interior_univ]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEq.rfl

/-- Two `L^p` maps on the strip that pair equally with every test function are equal almost
everywhere. -/
theorem ae_eq_of_integral_smul_eq [FiniteDimensional ℝ V] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g g' : ℝ × ℝ → V} (hg : MemLp g p (volume.restrict strip))
    (hg' : MemLp g' p (volume.restrict strip))
    (h : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ interior strip →
      ∫ x in strip, w x • g x = ∫ x in strip, w x • g' x) :
    g =ᵐ[volume.restrict strip] g' := by
  have hloc : LocallyIntegrableOn (g - g') (interior strip) volume := fun x _ => by
    refine ⟨interior strip ∩ univ ×ˢ Ioo (x.2 - 1) (x.2 + 1), ?_, ?_⟩
    · exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod isOpen_Ioo).mem_nhds (by simp)))
    · have hfin : volume (interior strip ∩ univ ×ˢ Ioo (x.2 - 1) (x.2 + 1)) < ⊤ := by
        refine (measure_mono (t := Icc (0 : ℝ) 1 ×ˢ Icc (x.2 - 1) (x.2 + 1)) ?_).trans_lt
          (isCompact_Icc.prod isCompact_Icc).measure_lt_top
        exact fun y hy => ⟨(interior_subset hy.1 : y ∈ strip).1, Ioo_subset_Icc_self hy.2.2⟩
      have : IsFiniteMeasure
          (volume.restrict (interior strip ∩ univ ×ˢ Ioo (x.2 - 1) (x.2 + 1))) :=
        ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact ((hg.sub hg').mono_measure (Measure.restrict_mono
        (inter_subset_left.trans interior_subset) le_rfl)).integrable hp
  have h0 := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun w hw hc hs => ?_
  · rw [← Measure.restrict_congr_set interior_strip_ae_eq, Filter.EventuallyEq,
      ae_restrict_iff' isOpen_interior.measurableSet]
    filter_upwards [h0] with x hx hm using sub_eq_zero.1 (hx hm)
  · rw [← setIntegral_smul_eq (hs.trans interior_subset)]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub, h w hw hc hs, sub_self]
    · exact (hg.locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport hw.continuous hc
    · exact (hg'.locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport hw.continuous hc

end FloerAnalysis.StripModel
