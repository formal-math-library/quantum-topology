import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.DGGPR.Proofs.Spanning.Finger.Factor
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Word
import Canon.DGGPR.StateSpace.Proofs.Model.ArchProfile
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Cofilling

/-!
# The arch of a site over the top sheet

The window of a site is read in a cube over the marks with falling heights.  The legs of the arch
are there two straight strands, and the whole arch is in the plane of the centres.

## Main definitions

* `FieldTheoryResults.DGGPR.guideWindow`: the window.

## Main results

* `FieldTheoryResults.DGGPR.cubeBand_guideLegs`: the legs of the arch are two straight strands.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger
open CGP (tubeWidth)
open DGGPR.StateSpace

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (b : Bool) (δ : ℝ) (K : ℝ → ℝ)

/-- The window of the site of a half with its marks at the places `3 / 8` and `3 / 4`, at the
heights `K`. -/
def guideWindow (p : E3) : ℝ × ℝ × ℝ :=
  (1 / 2 + (27 / 10 - ((siteDisc g 1 b).place (squash (tubeWidth 1) (planePart p))).2) /
      (rowScale g * δ),
    9 / 16 + 25 / 24 * (((siteDisc g 1 b).place (squash (tubeWidth 1) (planePart p))).1 -
      9 / 25 * halfSign b),
    K (p 2))

variable {K} in
theorem contDiff_guideWindow (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (guideWindow g b δ K) := by
  have h := (siteDisc g 1 b).contDiff_place.comp ((contDiff_squash (tubeWidth 1)).comp
    planePart.contDiff)
  exact (contDiff_const.add ((contDiff_const.sub h.snd).div_const _)).prodMk
    ((contDiff_const.add (contDiff_const.mul (h.fst.sub contDiff_const))).prodMk
      (hK.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

/-- The arch is in the plane of the centres. -/
theorem guideWindow_arch (t : ℝ) : guideWindow g b δ K (arch t) =
    (1 / 2, 9 / 16 + 25 / 24 * legOffset (arch t 1), K (arch t 2)) := by
  rw [guideWindow, place_siteDisc_axis g 1 b (w := planePart (arch t)) (by simp),
    planePart_apply_one]
  simp

variable {δ K}

/-- The arch is framed across the plane. -/
theorem exists_fderiv_guideWindow (hδ : 0 < δ) (hK : ContDiff ℝ ∞ K) (t : ℝ) :
    ∃ c > (0 : ℝ), fderiv ℝ (guideWindow g b δ K) (arch t) acrossDir = (c, 0, 0) := by
  obtain ⟨c, hc, hP⟩ := exists_fderiv_siteDisc_axis g 1 b (w := planePart (arch t)) (by simp)
  have hs := mul_pos (rowScale_pos g) hδ
  refine ⟨c / (rowScale g * δ), div_pos hc hs, ?_⟩
  have hp : ContDiff ℝ ∞ fun w : E2 => (siteDisc g 1 b).place (squash (tubeWidth 1) w) :=
    (siteDisc g 1 b).contDiff_place.comp (contDiff_squash _)
  have h := ((hp.differentiable (by simp) (planePart (arch t))).hasFDerivAt).comp (arch t)
    (planePart.hasFDerivAt (x := arch t))
  have H : HasFDerivAt (guideWindow g b δ K) _ (arch t) :=
    (((((hasFDerivAt_snd.comp (arch t) h)).const_sub (27 / 10 : ℝ)).mul_const
      (rowScale g * δ)⁻¹).const_add (1 / 2)).prodMk
      (((((hasFDerivAt_fst.comp (arch t) h)).sub_const (9 / 25 * halfSign b)).const_mul
        (25 / 24 : ℝ)).const_add (9 / 16)
        |>.prodMk ((hK.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
          (arch t) ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := arch t))))
  rw [H.fderiv]
  have hP' : fderiv ℝ (fun w => (siteDisc g 1 b).place (squash (tubeWidth 1) w))
      (planePart (arch t)) (planePart acrossDir) = (0, -c) := by
    rw [planePart_acrossDir, hP]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_neg,
    Pi.neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', hP', smul_eq_mul]
  simp [acrossDir, div_eq_mul_inv, mul_comm]

/-- Along the arch, the window has the speed of the heights where the arch is vertical. -/
theorem exists_guideWindow_leg (hδ : 0 < δ) (hK : ContDiff ℝ ∞ K) (hK' : ∀ u, deriv K u < 0)
    {t σ : ℝ} (hσ : |σ| = 1) (h0 : 0 < σ * t) (ht : t ^ 2 ∈ Ioo (2 / 5 : ℝ) (21 / 25)) :
    ∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
      guideWindow g b δ K (arch t) = (1 / 2, 9 / 16 + 3 / 16 * σ, K (arch t 2)) ∧
        fderiv ℝ (guideWindow g b δ K) (arch t) acrossDir = (c, 0, 0) ∧
        fderiv ℝ (guideWindow g b δ K) (arch t) (deriv arch t) = (0, 0, -(σ * d)) := by
  obtain ⟨c, hc, hcross⟩ := exists_fderiv_guideWindow g b hδ hK t
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hev : (fun r => guideWindow g b δ K (arch r)) =ᶠ[𝓝 t] fun r =>
      (1 / 2, 9 / 16 + 3 / 16 * σ, K (rise ((1 + r ^ 2) / 2))) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const_mul σ)).mem_nhds h0,
      ((continuous_pow 2).continuousAt (x := t)).preimage_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      with r hr hr2
    rw [guideWindow_arch, arch_apply_two, arch_eq_leg hσ (le_of_lt hr) hr2.1 hr2.2]
    simp only [Matrix.cons_val, legOffset_of_sq_eq_one hσ2]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ring
  have e := hev.eq_of_nhds
  rw [← arch_apply_two] at e
  have hd : HasDerivAt (fun r => guideWindow g b δ K (arch r))
      (0, 0, deriv K (rise ((1 + t ^ 2) / 2)) * (deriv rise ((1 + t ^ 2) / 2) * t)) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk ?_)
    refine HasDerivAt.comp (h₂ := K) t (hK.differentiable (by simp) _).hasDerivAt ?_
    have hr : HasDerivAt (fun r : ℝ => (1 + r ^ 2) / 2) t t := by
      simpa using (((hasDerivAt_id t).pow 2).const_add 1).div_const 2
    exact (rise.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt.comp t hr
  have hd' := ((contDiff_guideWindow g b δ hK).differentiable (by simp) (arch t)).hasFDerivAt
    |>.comp_hasDerivAt t (contDiff_arch.differentiable (by simp) t).hasDerivAt
  refine ⟨c, hc, -(deriv K (rise ((1 + t ^ 2) / 2)) *
    (deriv rise ((1 + t ^ 2) / 2) * (σ * t))), ?_, e, hcross, (hd'.unique hd).trans ?_⟩
  · exact neg_pos.2 (mul_neg_of_neg_of_pos (hK' _) (mul_pos (deriv_rise_pos _) h0))
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    linear_combination (-(deriv K (rise ((1 + t ^ 2) / 2)) *
      deriv rise ((1 + t ^ 2) / 2) * t)) * hσ2

/-- The legs of the arch from a height below `1`. -/
theorem exists_arch_leg {σ : ℝ} (hσ : |σ| = 1) {u : ℝ} (hu : u ∈ Ioc (14 / 15 : ℝ) 1) :
    ∃ t, 0 < σ * t ∧ t ^ 2 ∈ Ioc (2 / 5 : ℝ) (1 / 2) ∧ arch t 2 = u := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Icc (7 / 10 : ℝ) (3 / 4), rise q = u :=
    intermediate_value_Icc (by norm_num) rise.continuous.continuousOn
      ⟨by rw [rise_of_mem ⟨by norm_num, by norm_num⟩]; linarith [hu.1],
        hu.2.trans_eq rise_three_quarters.symm⟩
  have h7 : 7 / 10 < q := strictMono_rise.lt_iff_lt.1 (by
    rw [rise_of_mem (t := 7 / 10) ⟨by norm_num, by norm_num⟩]; linarith [hu.1])
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hb2 : (σ * √(2 * q - 1)) ^ 2 = 2 * q - 1 := by
    rw [mul_pow, sq σ, hσ2, one_mul, Real.sq_sqrt (by linarith)]
  refine ⟨σ * √(2 * q - 1), ?_, by rw [hb2]; constructor <;> linarith [hq.2], ?_⟩
  · rw [← mul_assoc, hσ2, one_mul]
    exact Real.sqrt_pos.2 (by linarith)
  · rw [arch_apply_two, hb2]
    congr 1
    ring

variable {C : Type u}

/-- The strands at the ends of the arch. -/
abbrev archRow (A : C) : FreeMonoidalCategory (C × Bool) :=
  guideRow (.of (A, true)) (.of (A, false))

theorem mem_pts_archRow (A : C) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (RibbonDiagramB.boundary (archRow A)).pts ↔
      ∃ top : Bool, a = (((1 / 2 : ℝ), 9 / 16 + 3 / 16 * outward top), ((1 : ℝ), 0), A, !top) := by
  simp only [RibbonDiagramB.boundary]
  simp only [Boundary.mem_tensor_pts_iff]
  simp [RibbonDiagramB.point, Boundary.empty, Bool.exists_bool, outward]
  norm_num

/-- **Along its legs the band of the arch is two straight strands.** -/
theorem cubeBand_guideLegs (hδ : 0 < δ) (hK : ContDiff ℝ ∞ K) (hK' : ∀ u, deriv K u < 0) (A : C)
    {J : Set ℝ} (hJ : J ⊆ Ioo (14 / 15) 1) :
    cubeBand (guideWindow g b δ K) A {t | arch t 2 ∈ J} =
      Spanning.rowLines (archRow A) (fun a _ => a) (K '' J) := by
  have hone : ∀ top : Bool, |outward top| = 1 := fun top => by cases top <;> simp [outward]
  ext z
  rw [Spanning.mem_rowLines_straight]
  constructor
  · rintro ⟨t, ht, α, hα, β, hβ, γ, rfl⟩
    have ht' : arch t 2 ∈ J := ht
    obtain ⟨h1, h2⟩ := hJ ht'
    have hsq : t ^ 2 ∈ Ioo (2 / 5 : ℝ) (21 / 25) := by
      have h3 := (arch_height_lt_one_iff t).1 h2
      rw [arch_apply_two, show (14 / 15 : ℝ) = rise (7 / 10) by
        rw [rise_of_mem ⟨by norm_num, by norm_num⟩]; norm_num, strictMono_rise.lt_iff_lt] at h1
      constructor <;> linarith
    have hne : t ≠ 0 := fun h => by norm_num [h] at hsq
    obtain ⟨top, h0⟩ : ∃ top : Bool, 0 < outward top * t := by
      rcases hne.lt_or_gt with h | h
      exacts [⟨false, by simpa [outward] using h⟩, ⟨true, by simpa [outward] using h⟩]
    obtain ⟨c, hc, d, hd, e, e1, e2⟩ := exists_guideWindow_leg g b hδ hK hK' (hone top) h0 hsq
    refine ⟨_, (mem_pts_archRow A).2 ⟨top, rfl⟩, _, mem_image_of_mem _ ht', α * d, mul_pos hα hd,
      β * c, mul_pos hβ hc, -(γ * (outward top * d)), ?_⟩
    rw [e, e1, e2]
    cases top <;> simp [outward]
  · rintro ⟨a, ha, _, ⟨u, hu, rfl⟩, x, hx, y, hy, w, rfl⟩
    obtain ⟨top, rfl⟩ := (mem_pts_archRow A).1 ha
    obtain ⟨t, ht0, ht2, rfl⟩ := exists_arch_leg (hone top) (Ioo_subset_Ioc_self (hJ hu))
    obtain ⟨c, hc, d, hd, e, e1, e2⟩ := exists_guideWindow_leg g b hδ hK hK' (hone top) ht0
      ⟨ht2.1, by linarith [ht2.2]⟩
    refine ⟨t, hu, x / d, div_pos hx hd, y / c, div_pos hy hc, -(w * outward top) / d, ?_⟩
    rw [e, e1, e2]
    have hc0 := hc.ne'
    have hd0 := hd.ne'
    cases top <;> simp [outward] <;> field_simp <;> simp

end FieldTheoryResults.DGGPR

end
