/-
The arch of a cap at a site of the standard handlebody, read in the bent cube.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Band
import Canon.DGGPR.Proofs.Spanning.Finger.Window
import Canon.DGGPR.StateSpace.Proofs.Model.PlanarCap
import Canon.DGGPR.StateSpace.Proofs.Model.RowSites

/-!
# The arch in the bent cube

Near its arch the window of a site of the standard handlebody is read in the bent cube: the arch
is in the middle plane, over the places `legOffset` from the centre of its half, at the heights
that `rowTime` gives to its depths, and it is framed towards the front.  Rescaled, its part of
depth at most `2` is a cap with one maximum in the plane of the centres.

## Main definitions

* `FieldTheoryResults.DGGPR.archWindow`: the window in the cube.
* `FieldTheoryResults.DGGPR.capSide`, `FieldTheoryResults.DGGPR.capLevel`: the rescaled coordinates of the arch.

## Main results

* `FieldTheoryResults.DGGPR.eventually_rowChart_archWindow`: it is the window of the site.
* `FieldTheoryResults.DGGPR.isCapProfile_arch`: the rescaled arch is a cap with one maximum.
* `FieldTheoryResults.DGGPR.map_capFigure`: maps that carry a cap onto the arch.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory RibbonGraphB Set Filter Function Manifold
open DGGPR.Finger
open CGP (tubeWidth)
open DGGPR.StateSpace

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ)

/-! ### The time of a depth -/

theorem contDiff_collarHeightAt : ContDiff ℝ ∞ (collarHeightAt g) :=
  (contDiff_const.sub (Canon.DoubleModel.contDiff_collarLevel (g + 1))).sqrt fun u =>
    (sub_pos.2 (collarLevel_lt_edge g u)).ne'

theorem deriv_collarHeightAt_neg (u : ℝ) : deriv (collarHeightAt g) u < 0 := by
  have h : HasDerivAt (collarHeightAt g) (-deriv (Canon.DoubleModel.collarLevel (g + 1)) u /
      (2 * √(Canon.HandlebodyProfile.edge - Canon.DoubleModel.collarLevel (g + 1) u))) u :=
    (((Canon.DoubleModel.contDiff_collarLevel (g + 1)).differentiable (by simp) u).hasDerivAt
      |>.const_sub _).sqrt (sub_pos.2 (collarLevel_lt_edge g u)).ne'
  rw [h.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Canon.DoubleModel.deriv_collarLevel_pos (g + 1) u))
    (mul_pos two_pos (collarHeightAt_pos g u))

theorem contDiff_rowTime : ContDiff ℝ ∞ (rowTime g) := by
  have hr : ContDiff ℝ ∞ (raiseIso g).symm :=
    (raiseIso g).toHomeomorph.contDiff_symm_deriv (fun z => (deriv_raiseBy_pos g z).ne')
      (fun z => ((contDiff_raiseBy g).differentiable (by simp) z).hasDerivAt) (contDiff_raiseBy g)
  exact contDiff_const.add ((hr.comp (contDiff_collarHeightAt g)).div_const _)

theorem deriv_rowTime_neg (u : ℝ) : deriv (rowTime g) u < 0 := by
  refine lt_of_le_of_ne (strictAnti_rowTime g).antitone.deriv_nonpos fun h0 => ?_
  have hw : (fun u => raiseBy g (bendHeight g * (rowTime g u - 9 / 10))) = collarHeightAt g :=
    funext fun v => by
      simp only [rowTime, add_sub_cancel_left, mul_div_cancel₀ _ (bendHeight_pos g).ne']
      exact raiseBy_symm g _
  have h1 : HasDerivAt (fun u => raiseBy g (bendHeight g * (rowTime g u - 9 / 10)))
      (deriv (raiseBy g) (bendHeight g * (rowTime g u - 9 / 10)) *
        (bendHeight g * deriv (rowTime g) u)) u :=
    (((contDiff_raiseBy g).differentiable (by simp) _).hasDerivAt).comp u
      ((((contDiff_rowTime g).differentiable (by simp) u).hasDerivAt.sub_const (9 / 10)).const_mul
        _)
  rw [hw, h0, mul_zero, mul_zero] at h1
  exact (deriv_collarHeightAt_neg g u).ne h1.deriv

/-! ### The axis of a disc of a site -/

/-- The offset along the row of the point at `a` on the axis of the plane of a site. -/
def legOffset (a : ℝ) : ℝ :=
  9 / 50 * √20 * (a / √(1 + 19 * a ^ 2))

theorem contDiff_legOffset : ContDiff ℝ ∞ legOffset :=
  contDiff_const.mul (contDiff_id.div
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun a => by positivity)
    fun a => (Real.sqrt_pos.2 (by positivity)).ne')

theorem abs_legOffset_lt (a : ℝ) : |legOffset a| < 37 / 200 := by
  have h : (0 : ℝ) < 1 + 19 * a ^ 2 := by positivity
  have hb : legOffset a ^ 2 < (37 / 200) ^ 2 := by
    rw [legOffset, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow a,
      Real.sq_sqrt h.le, mul_div_assoc', div_lt_iff₀ h]
    nlinarith [sq_nonneg a]
  exact abs_lt_of_sq_lt_sq hb (by norm_num)

theorem legOffset_of_sq_eq_one {σ : ℝ} (h : σ ^ 2 = 1) : legOffset σ = 9 / 50 * σ := by
  have h20 : (0 : ℝ) < √20 := by positivity
  rw [legOffset, h, show (1 : ℝ) + 19 * 1 = 20 by norm_num]
  field_simp

theorem deriv_legOffset_pos (a : ℝ) : 0 < deriv legOffset a := by
  have h : (0 : ℝ) < 1 + 19 * a ^ 2 := by positivity
  have hd : HasDerivAt (fun a : ℝ => 1 + 19 * a ^ 2) (19 * (2 * a)) a := by
    simpa using ((hasDerivAt_pow 2 a).const_mul 19).const_add 1
  have hs : 0 < √(1 + 19 * a ^ 2) := Real.sqrt_pos.2 h
  have H : HasDerivAt legOffset _ a :=
    ((hasDerivAt_id a).div (hd.sqrt h.ne') hs.ne').const_mul (9 / 50 * √20)
  rw [H.deriv]
  refine mul_pos (by positivity) (div_pos ?_ (pow_pos hs 2))
  have e := Real.mul_self_sqrt h.le
  rw [id, one_mul, sub_pos, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [e]

theorem strictMono_legOffset : StrictMono legOffset :=
  strictMono_of_deriv_pos deriv_legOffset_pos

variable (n : ℕ) (b : Bool)

/-- The axis of the plane of a site goes along the line of the row. -/
theorem place_siteDisc_axis {w : E2} (hw : w 0 = 0) :
    (siteDisc g n b).place (squash (tubeWidth n) w) =
      (9 / 25 * halfSign b + legOffset (w 1), 27 / 10) := by
  have hn : ‖w‖ ^ 2 = w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hw]
  have h1 : (0 : ℝ) < √(1 + w 1 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 1 + (3 * √2) ^ 2 * ((√(1 + w 1 ^ 2))⁻¹) ^ 2 * w 1 ^ 2 =
      (1 + 19 * w 1 ^ 2) / (1 + w 1 ^ 2) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  have e : squash 1 (siteStretch n • squash (tubeWidth n) w) =
      (3 * √2 / √(1 + 19 * w 1 ^ 2)) • w := by
    rw [squash_site, squash_eq one_pos w, hn, one_mul, smul_smul, squash_eq one_pos, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, hn, mul_pow, h2, one_mul, smul_smul,
      Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  simp only [TopDisc.place, siteDisc_centre, siteDisc_wide, siteDisc_high, siteDisc_stretch, e,
    halfCentre, PiLp.smul_apply, smul_eq_mul, hw, mul_zero, sub_zero, Prod.mk.injEq, and_true,
    legOffset]
  rw [show √20 = √10 * √2 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
  field_simp

/-- Across the axis the plane of a site goes down the second coordinate. -/
theorem exists_fderiv_siteDisc_axis {w : E2} (hw : w 0 = 0) :
    ∃ c > (0 : ℝ), fderiv ℝ (fun w => (siteDisc g n b).place (squash (tubeWidth n) w)) w
      (EuclideanSpace.single 0 1) = (0, -c) := by
  set e : E2 := EuclideanSpace.single 0 1
  have horth : ∀ r : ℝ, inner ℝ (r • w) e = (0 : ℝ) := fun r => by
    simp [e, EuclideanSpace.inner_single_right, hw]
  have hR := CGP.tubeWidth_pos n
  have hd := fderiv_comp (𝕜 := ℝ) (f := squash (tubeWidth n)) (g := (siteDisc g n b).place) w
    ((siteDisc g n b).contDiff_place.differentiable (by simp) _)
    ((contDiff_squash _).differentiable (by simp) _)
  have horth' : inner ℝ w e = (0 : ℝ) := by simpa using horth 1
  set v := squash (tubeWidth n) w with hv
  refine ⟨(siteDisc g n b).high * ((siteDisc g n b).stretch *
    (1 * (√(1 + ‖(siteDisc g n b).stretch • v‖ ^ 2))⁻¹) * (tubeWidth n * (√(1 + ‖w‖ ^ 2))⁻¹)),
    ?_, ?_⟩
  · have h1 := (siteDisc g n b).high_pos
    have h2 := (siteDisc g n b).stretch_pos
    positivity
  refine (congrArg (fun L => L e) hd).trans ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_squash_of_inner_eq_zero hR horth',
    TopDisc.fderiv_place, map_smul, map_smul, fderiv_squash_of_inner_eq_zero one_pos (by
      rw [hv, squash_eq hR, smul_smul]
      exact horth _)]
  simp [e, v]
  left
  ring

/-! ### The window in the cube -/

/-- The window of the site of a half, in the bent cube. -/
def archWindow (p : E3) : ℝ × ℝ × ℝ :=
  (Handlebody.xinv g ((siteDisc g 1 b).place (squash (tubeWidth 1) (planePart p))).1,
    1 / 2 +
      (((siteDisc g 1 b).place (squash (tubeWidth 1) (planePart p))).2 - 27 / 10) / rowScale g,
    rowTime g (p 2))

theorem contDiff_archWindow : ContDiff ℝ ∞ (archWindow g b) := by
  have h := (siteDisc g 1 b).contDiff_place.comp ((contDiff_squash (tubeWidth 1)).comp
    planePart.contDiff)
  refine (((contDiff_id.add contDiff_const).div_const _).comp h.fst).prodMk
    ((contDiff_const.add ((h.snd.sub contDiff_const).div_const _)).prodMk
      ((contDiff_rowTime g).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))

/-- The arch in the cube. -/
theorem archWindow_arch (t : ℝ) : archWindow g b (arch t) =
    (Handlebody.xinv g (9 / 25 * halfSign b + legOffset (arch t 1)), 1 / 2,
      rowTime g (arch t 2)) := by
  rw [archWindow, place_siteDisc_axis g 1 b (w := planePart (arch t)) (by simp),
    planePart_apply_one]
  simp

/-- The arch is framed towards the front. -/
theorem exists_fderiv_archWindow (t : ℝ) :
    ∃ c > (0 : ℝ), fderiv ℝ (archWindow g b) (arch t) acrossDir = (0, -c, 0) := by
  obtain ⟨c, hc, hP⟩ := exists_fderiv_siteDisc_axis g 1 b (w := planePart (arch t)) (by simp)
  refine ⟨c / rowScale g, div_pos hc (rowScale_pos g), ?_⟩
  have hp : ContDiff ℝ ∞ fun w : E2 => (siteDisc g 1 b).place (squash (tubeWidth 1) w) :=
    (siteDisc g 1 b).contDiff_place.comp (contDiff_squash _)
  have h := ((hp.differentiable (by simp) (planePart (arch t))).hasFDerivAt).comp (arch t)
    (planePart.hasFDerivAt (x := arch t))
  have H : HasFDerivAt (archWindow g b) _ (arch t) :=
    ((((hasFDerivAt_fst.comp (arch t) h)).add_const (3 / 2 : ℝ)).mul_const
      (3 * (g : ℝ) + 6)⁻¹).prodMk
      (((((hasFDerivAt_snd.comp (arch t) h)).sub_const (27 / 10 : ℝ)).mul_const
        (rowScale g)⁻¹).const_add (1 / 2)
        |>.prodMk (((contDiff_rowTime g).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
          (arch t) ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := arch t))))
  rw [(H.congr_of_eventuallyEq (f₁ := archWindow g b) (Eventually.of_forall fun p => by
    simp [archWindow, Handlebody.xinv, div_eq_mul_inv])).fderiv]
  have hP' : fderiv ℝ (fun w => (siteDisc g 1 b).place (squash (tubeWidth 1) w))
      (planePart (arch t)) (planePart acrossDir) = (0, -c) := by
    rw [planePart_acrossDir, hP]
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', hP', smul_eq_mul]
  simp [acrossDir, div_eq_mul_inv, mul_comm]

/-- The arch lies over the part of the top face where the chart is a product. -/
theorem archWindow_mem_rowTopFace (t : ℝ) :
    ((archWindow g b (arch t)).1, (archWindow g b (arch t)).2.1) ∈ rowTopFace g Shrink.id := by
  have hf := abs_lt.1 (abs_legOffset_lt (arch t 1))
  have hg := Nat.cast_nonneg (α := ℝ) g
  rw [archWindow_arch]
  have hq : |9 / 25 * halfSign b + legOffset (arch t 1)| ≤ 9 / 10 := by
    rw [abs_le]
    cases b <;> simp [halfSign, outward] <;> constructor <;> linarith [hf.1, hf.2]
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  refine ⟨⟨⟨Handlebody.xinv_mem g (by linarith) (by linarith), by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · simpa [rowOffset] using rowWidth_pos g
  · show rowFoot g Shrink.id _ ∈ topRegion
    rw [rowFoot_xinv g Shrink.id hq]
    refine ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩ <;> simp <;> linarith

/-- **Near the arch the window in the cube is the collar over the plane of the site.** -/
theorem eventually_rowChart_archWindow {t : ℝ} (ht : arch t 2 < 6) :
    ∀ᶠ p in 𝓝 (arch t), archWindow g b p ∈ rowNhd g Shrink.id ∧
      rowChart g Shrink.id (archWindow g b p) = (Handlebody.bordism g).outCollar
        (halfLineMk (p 2), (siteDisc g 1 b).map g (squash (tubeWidth 1) (planePart p))) := by
  have h0 : 0 < arch t 2 := lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height t)
  have hc := (contDiff_archWindow g b).continuous
  filter_upwards [(hc.fst.prodMk hc.snd.fst).continuousAt
      ((isOpen_rowTopFace g Shrink.id).mem_nhds (archWindow_mem_rowTopFace g b t)),
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt
      (Ioo_mem_nhds h0 ht)] with p hp hu
  obtain ⟨h1, h2⟩ := rowChart_rowTime g Shrink.id hp (u := p 2) ⟨hu.1, hu.2.le⟩
  refine ⟨h1, ?_⟩
  rw [show archWindow g b p = ((archWindow g b p).1, (archWindow g b p).2.1,
    rowTime g (p 2)) from rfl, h2]
  refine congrArg (fun y => (Handlebody.bordism g).outCollar (halfLineMk (p 2), y))
    (congrArg (topPoint g) ?_)
  obtain ⟨hx, -⟩ := (siteDisc g 1 b).place_mem (squash (tubeWidth 1) (planePart p))
  set w := (siteDisc g 1 b).place (squash (tubeWidth 1) (planePart p)) with hw
  have hext : ∀ q : ℝ, Shrink.id.extend q = q := fun q => by simp [Shrink.extend]
  refine Prod.ext ?_ ?_
  · show Shrink.id.extend ((3 * (g : ℝ) + 6) * Handlebody.xinv g w.1 - 3 / 2) = w.1
    rw [hext, Handlebody.xinv]
    field_simp
    ring
  · show 27 / 10 + rowScale g * (1 / 2 + (w.2 - 27 / 10) / rowScale g - 1 / 2) = w.2
    have := (rowScale_pos g).ne'
    field_simp
    ring

/-! ### The cap -/

/-- **The arch between two legs is a cap with one maximum**, at falling heights. -/
theorem isCapProfile_of_arch {e : ℝ} (he : 0 < e) (he2 : e ^ 2 ∈ Ioo (2 / 5 : ℝ) (21 / 25))
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hH' : ∀ u, deriv H u < 0) (h0 : H (arch e 2) = 0)
    (h1 : H (2 / 3) < 1) :
    IsCapProfile (fun s => 1 / 2 + 25 / 18 * legOffset (arch (e * (2 * s - 1)) 1))
      fun s => H (arch (e * (2 * s - 1)) 2) := by
  set τ : ℝ → ℝ := fun s => e * (2 * s - 1) with hτdef
  have hτ : ContDiff ℝ ∞ τ := by fun_prop
  have hτd : ∀ s, HasDerivAt τ (2 * e) s := fun s => by
    have h := (((hasDerivAt_id s).const_mul 2).sub_const 1).const_mul e
    rw [show 2 * e = e * (2 * 1) by ring]
    exact h
  have hHa : StrictAnti H := strictAnti_of_deriv_neg hH'
  set G : ℝ → ℝ := fun q => H (rise q) with hG
  have hGs : ContDiff ℝ ∞ G := hH.comp rise.contMDiff.contDiff
  have hG' : ∀ q, deriv G q < 0 := fun q => by
    have h : HasDerivAt G (deriv H (rise q) * deriv rise q) q :=
      (hH.differentiable (by simp) _).hasDerivAt.comp q
        (rise.contMDiff.contDiff.differentiable (by simp) q).hasDerivAt
    rw [h.deriv]
    exact mul_neg_of_neg_of_pos (hH' _) (deriv_rise_pos q)
  have hz : (fun s => H (arch (τ s) 2)) = fun s => G ((1 + τ s ^ 2) / 2) := funext fun s => by
    simp [hG, arch_apply_two]
  have hdz : deriv (fun s => H (arch (τ s) 2)) = fun s =>
      deriv G ((1 + τ s ^ 2) / 2) * (2 * e * τ s) := funext fun s => by
    rw [hz]
    refine (((hGs.differentiable (by simp) _).hasDerivAt).comp s
      ((((hτd s).pow 2).const_add 1).div_const 2)).deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    ring
  have hside : ∀ σ : ℝ, |σ| = 1 → ∀ t : ℝ, 0 ≤ σ * t → t ^ 2 ∈ Icc (2 / 5 : ℝ) (21 / 25) →
      1 / 2 + 25 / 18 * legOffset (arch t 1) = 1 / 2 + σ / 4 := fun σ hσ t h0 h2 => by
    rw [arch_eq_leg hσ h0 h2.1 h2.2]
    simp only [Matrix.cons_val]
    rw [legOffset_of_sq_eq_one (by rw [← sq_abs, hσ, one_pow])]
    ring
  have hnear : ∀ s₀ : ℝ, τ s₀ ^ 2 = e ^ 2 → ∀ᶠ s in 𝓝 s₀, τ s ^ 2 ∈ Icc (2 / 5 : ℝ) (21 / 25) :=
    fun s₀ e₀ => ((hτ.continuous.pow 2).continuousAt).eventually
      (Icc_mem_nhds (show 2 / 5 < τ s₀ ^ 2 by rw [e₀]; exact he2.1)
        (show τ s₀ ^ 2 < 21 / 25 by rw [e₀]; exact he2.2))
  have hend : ∀ s, τ s ^ 2 = e ^ 2 → H (arch (τ s) 2) = 0 := fun s e₀ => by
    rw [arch_apply_two, e₀, ← arch_apply_two, h0]
  have harch1 : ContDiff ℝ ∞ fun s => arch (τ s) 1 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      ((contDiff_arch.comp hτ : ContDiff ℝ ∞ (arch ∘ τ)))
    exact h
  refine
    { contDiff_side := contDiff_const.add (contDiff_const.mul (contDiff_legOffset.comp harch1))
      contDiff_height := hz ▸ hGs.comp ((contDiff_const.add (hτ.pow 2)).div_const _)
      height_zero := hend 0 (by simp only [hτdef]; ring)
      height_one := hend 1 (by simp only [hτdef]; ring)
      side_zero := ?_
      side_one := ?_
      mem := ?_
      injOn := ?_
      deriv_height_ne := ?_
      deriv_height_half := by rw [hdz]; simp [hτdef]
      concave_half := ?_
      deriv_side_half := ?_ }
  · filter_upwards [nhdsWithin_le_nhds (hnear 0 (by simp only [hτdef]; ring)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with s h2 hs
    rw [hside (-1) (by norm_num) _ (by simp only [hτdef]; nlinarith [mem_Iio.1 hs]) h2]
    norm_num
  · filter_upwards [nhdsWithin_le_nhds (hnear 1 (by simp only [hτdef]; ring)),
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with s h2 hs
    rw [hside 1 (by norm_num) _ (by
      rw [one_mul]; exact mul_nonneg he.le (by linarith [mem_Ioi.1 hs])) h2]
    norm_num
  · intro s hs
    obtain ⟨f1, f2⟩ := abs_lt.1 (abs_legOffset_lt (arch (τ s) 1))
    refine ⟨⟨by linarith, by linarith⟩, ?_,
      (hHa.antitone (two_thirds_le_arch_height _)).trans_lt h1⟩
    rw [← h0]
    refine hHa ?_
    rw [arch_apply_two, arch_apply_two]
    refine strictMono_rise ?_
    have : τ s ^ 2 < e ^ 2 := by
      rw [show τ s ^ 2 = e ^ 2 * (2 * s - 1) ^ 2 by simp only [hτdef]; ring]
      have h2 : (2 * s - 1) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      nlinarith [pow_pos he 2]
    linarith
  · intro s _ s' _ e₀
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e₀
    have h1 : arch (τ s) 1 = arch (τ s') 1 := strictMono_legOffset.injective (by linarith)
    have h : arch (τ s) = arch (τ s') := by
      ext i
      fin_cases i
      exacts [(arch_apply_zero _).trans (arch_apply_zero _).symm, h1, hHa.injective e2]
    have := mul_left_cancel₀ he.ne' (injective_arch h)
    linarith
  · intro s _ hs
    rw [hdz]
    refine mul_ne_zero (hG' _).ne (mul_ne_zero (by linarith) ?_)
    exact mul_ne_zero he.ne' fun h => hs (by linarith)
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hdz]
    have hq : HasDerivAt (fun s => deriv G ((1 + τ s ^ 2) / 2)) _ (1 / 2) :=
      ((((contDiff_infty_iff_deriv.1 hGs).2).differentiable (by simp) _).hasDerivAt).comp (1 / 2)
        ((((hτd (1 / 2)).pow 2).const_add 1).div_const 2)
    rw [(hq.fun_mul ((hτd (1 / 2)).const_mul (2 * e))).deriv]
    have h0 : τ (1 / 2) = 0 := by norm_num [hτdef]
    simp only [h0, mul_zero, zero_add]
    exact mul_neg_of_neg_of_pos (hG' _) (mul_pos (by linarith) (by linarith))
  · obtain ⟨K, -, hK, hfix⟩ := exists_support_straighten
    have h1 : (fun s => legOffset (arch (τ s) 1)) =ᶠ[𝓝 (1 / 2)] fun s => legOffset (τ s) := by
      have hev : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), τ s ^ 2 < 1 / 5 :=
        ((hτ.continuous.pow 2).continuousAt).eventually
          (Iio_mem_nhds (show τ (1 / 2) ^ 2 < 1 / 5 by norm_num [hτdef]))
      filter_upwards [hev] with s hs
      congr 1
      have hnot : roundArch (τ s) ∉ K := fun hm => by
        have := (hK _ hm).1
        rw [roundArch_height] at this
        linarith
      simp only [arch, shape, hfix _ hnot]
      simp [roundArch]
    have hd : HasDerivAt (fun s => 1 / 2 + 25 / 18 * legOffset (arch (τ s) 1))
        (25 / 18 * (deriv legOffset (τ (1 / 2)) * (2 * e))) (1 / 2) :=
      ((((contDiff_legOffset.differentiable (by simp) _).hasDerivAt.comp (1 / 2)
        (hτd _)).congr_of_eventuallyEq h1).const_mul _).const_add _
    rw [hd.deriv]
    have := deriv_legOffset_pos (τ (1 / 2))
    positivity

/-- **A map of the cube carries the cap onto the arch** of a window when it carries its core onto
the arch and its framing to the direction across. -/
theorem map_capFigure {C : Type u} [Category.{v} C] {e : ℝ} (he : 0 < e) {y z : ℝ → ℝ}
    (h : IsCapProfile y z) {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hP : Differentiable ℝ P)
    {Q : E3 → ℝ × ℝ × ℝ} (hQ : Differentiable ℝ Q)
    (key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ),
      (fun r => P (1 / 2, y r, z r)) =ᶠ[𝓝 s] (fun r => Q (arch (e * (2 * r - 1)))) ∧
        fderiv ℝ P (1 / 2, y s, z s) (1, 0, 0) =
          k • fderiv ℝ Q (arch (e * (2 * s - 1))) acrossDir) (D : C) :
    ((capFigure y z D).map P).1 = cubeBand Q D (Icc (-e) e) := by
  set γ₀ : ℝ → ℝ × ℝ × ℝ := fun s => ((1 / 2 : ℝ), y s, z s) with hγ₀
  have hτ : ∀ s, HasDerivAt (fun s => e * (2 * s - 1)) (2 * e) s := fun s => by
    have h := (((hasDerivAt_id s).const_mul 2).sub_const 1).const_mul e
    rw [show 2 * e = e * (2 * 1) by ring]
    exact h
  have hpts : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      (∃ a > (0 : ℝ), ∃ x > (0 : ℝ), ∃ c : ℝ, w = (P (γ₀ s),
        fderiv ℝ P (γ₀ s) (a • ((0 : ℝ), deriv y s, deriv z s)),
        fderiv ℝ P (γ₀ s) (x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), deriv y s, deriv z s)),
          D)) ↔ w ∈ cubeBand Q D {e * (2 * s - 1)} := by
    intro s hs w
    obtain ⟨k, hk, hev, hν⟩ := key s hs
    change fderiv ℝ P (γ₀ s) (1, 0, 0) = _ at hν
    have hd : deriv (fun r => P (γ₀ r)) s =
        fderiv ℝ P (γ₀ s) ((0 : ℝ), deriv y s, deriv z s) :=
      ((hP (γ₀ s)).hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt_strand s)).deriv
    rw [← strandPoints_eq_cubeBand (γ := fun r => P (γ₀ r))
      (ν := fun r => fderiv ℝ Q (arch (e * (2 * r - 1))) acrossDir) (o := 1) D (hQ _) (hτ s)
      (by linarith) hev rfl]
    simp only [map_add, map_smul, hν, hd, mul_one, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, x, hx, c, rfl⟩
      exact ⟨a, ha, x * k, mul_pos hx hk, c, by rw [smul_smul]⟩
    · rintro ⟨a, ha, x, hx, c, rfl⟩
      exact ⟨a, ha, x / k, div_pos hx hk, c, by rw [smul_smul, div_mul_cancel₀ _ hk.ne']⟩
  ext w
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, x, hx, c, rfl⟩, rfl⟩
    obtain ⟨t, rfl, r⟩ := (hpts s hs _).1 ⟨a, ha, x, hx, c, rfl⟩
    exact ⟨_, ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, r⟩
  · rintro ⟨t, ⟨h1, h2⟩, r⟩
    have hs : (t / e + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · linarith [(le_div_iff₀ he).2 (show -1 * e ≤ t by linarith)]
      · linarith [(div_le_iff₀ he).2 (show t ≤ 1 * e by linarith)]
    have et : e * (2 * ((t / e + 1) / 2) - 1) = t := by
      field_simp
      ring
    obtain ⟨a, ha, x, hx, c, e'⟩ := (hpts _ hs w).2 ⟨t, et.symm, r⟩
    exact ⟨_, ⟨_, hs, a, ha, x, hx, c, rfl⟩, e'.symm⟩

theorem exists_capEnd : ∃ b₀ : ℝ, 0 < b₀ ∧ 1 / 2 ≤ b₀ ^ 2 ∧ b₀ ^ 2 ≤ 19 / 25 ∧
    arch b₀ 2 = 2 := by
  obtain ⟨t, h0, h1, h2, e⟩ := exists_arch_height_eq (σ := 1) abs_one (u := 2)
    ⟨by norm_num, by norm_num⟩
  exact ⟨t, by simpa using h0, h1, h2, by simp [e]⟩

/-- The parameter of the arch at depth `2`. -/
def capEnd : ℝ :=
  exists_capEnd.choose

theorem capEnd_pos : 0 < capEnd :=
  exists_capEnd.choose_spec.1

theorem capEnd_sq : capEnd ^ 2 ∈ Icc (1 / 2 : ℝ) (19 / 25) :=
  ⟨exists_capEnd.choose_spec.2.1, exists_capEnd.choose_spec.2.2.1⟩

theorem arch_capEnd : arch capEnd 2 = 2 :=
  exists_capEnd.choose_spec.2.2.2

/-- The arch is not deeper than `2` exactly between `-capEnd` and `capEnd`. -/
theorem arch_le_two_iff {t : ℝ} : arch t 2 ≤ 2 ↔ t ∈ Icc (-capEnd) capEnd := by
  have hm : ∀ r, arch r 2 = rise ((1 + r ^ 2) / 2) := arch_apply_two
  conv_lhs => rw [← arch_capEnd, hm, hm, strictMono_rise.le_iff_le]
  rw [mem_Icc, ← abs_le, ← abs_of_pos capEnd_pos, ← sq_le_sq, abs_of_pos capEnd_pos]
  constructor <;> intro h <;> linarith

/-- The parameter along the cap. -/
def capParam (s : ℝ) : ℝ :=
  capEnd * (2 * s - 1)

theorem capParam_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : capParam s ∈ Icc (-capEnd) capEnd := by
  have := capEnd_pos
  constructor <;> unfold capParam <;> nlinarith [hs.1, hs.2]

/-- The coordinate along the row of the rescaled cap. -/
def capSide (s : ℝ) : ℝ :=
  1 / 2 + 25 / 18 * legOffset (arch (capParam s) 1)

/-- The range of times of the cap. -/
def capRange : ℝ :=
  rowTime g (1 / 3) - rowTime g 2

theorem capRange_pos : 0 < capRange g :=
  sub_pos.2 (strictAnti_rowTime g (by norm_num))

/-- The height of the rescaled cap. -/
def capLevel (s : ℝ) : ℝ :=
  (rowTime g (arch (capParam s) 2) - rowTime g 2) / capRange g

/-- **The rescaled arch is a cap with one maximum.** -/
theorem isCapProfile_arch : IsCapProfile capSide (capLevel g) := by
  have hR := capRange_pos g
  have hG : ContDiff ℝ ∞ fun u => (rowTime g u - rowTime g 2) / capRange g :=
    ((contDiff_rowTime g).sub contDiff_const).div_const _
  refine isCapProfile_of_arch capEnd_pos ⟨by linarith [capEnd_sq.1], by linarith [capEnd_sq.2]⟩ hG
    (fun u => ?_) (by rw [arch_capEnd, sub_self, zero_div]) ?_
  · rw [((((contDiff_rowTime g).differentiable (by simp) u).hasDerivAt).sub_const _).div_const _
      |>.deriv]
    exact div_neg_of_neg_of_pos (deriv_rowTime_neg g _) hR
  · rw [div_lt_one hR]
    exact sub_lt_sub_right (strictAnti_rowTime g (by norm_num)) _

end FieldTheoryResults.DGGPR

end
