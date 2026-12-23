/-
Sections of a disc read in the coordinate at the middle vertex.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TriangleCut
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay

/-!
# The moved disc in the coordinate at the puncture

Where the coordinate at the puncture has the height `t - 2 T + log 2 / π` the coordinates of the
turned strip moved by `2 T` differ from that coordinate moved back by a holomorphic function of the
small number `exp (-π i z) exp (-2π T')`, `2 T' = 2 T - log 2 / π`, that vanishes at zero.  So a
smooth section of a disc that vanishes late, read at those coordinates, tends to itself in the
space of sections.

## Main definitions

* `FarFloer.Signs.neckDefect`: the function.
* `FarFloer.Signs.movedDisc`: the section read at the moved coordinates.

## Main results

* `FarFloer.Signs.stripPointAtCorner_cornerInv`: the moved coordinates.
* `FarFloer.Signs.exists_tendsto_movedDisc`: the sections tend to the one of the disc.
-/

open scoped ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory Complex
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (cornerCoordinate halfPlanePoint)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

/-- The difference between the moved coordinates of the turned strip and the moved coordinate at
the puncture, as a function of the small exponential. -/
def neckDefect (ε : ℂ) : ℝ × ℝ :=
  equivRealProdCLM (((Real.log 2 : ℝ) - log (2 - ε)) * I / π)

/-- The exponential whose multiple measures the defect at a point of the strip. -/
def neckExp (x : ℝ × ℝ) : ℂ :=
  cexp (-(π * I * equivRealProdCLM.symm x))

open Classical in
/-- The map `f` on the levels below `L` in absolute value, read at the coordinates moved for the
neck measured by `s`. -/
def movedDisc {E : Type*} [Zero E] (f : ℝ × ℝ → E) (L s : ℝ) (x : ℝ × ℝ) : E :=
  if |x.2| < L then f (x + neckDefect ((s : ℂ) * neckExp x)) else 0

/-- The defect vanishes at zero. -/
theorem neckDefect_zero : neckDefect 0 = 0 := by
  rw [neckDefect, sub_zero, ofReal_log zero_le_two]
  simp

/-- The defect is smooth near zero. -/
theorem contDiffAt_neckDefect {ε : ℂ} (h : ‖ε‖ < 1) : ContDiffAt ℝ ∞ neckDefect ε := by
  have hs : 2 - ε ∈ slitPlane := Or.inl (by
    have := (Complex.re_le_norm ε).trans_lt h
    simp
    linarith)
  have hl : ContDiffAt ℝ ∞ (fun z : ℂ => log (2 - z)) ε :=
    ((contDiffAt_log hs).restrict_scalars ℝ).comp ε (contDiffAt_const.sub contDiffAt_id)
  exact equivRealProdCLM.contDiff.contDiffAt.comp ε
    (((contDiffAt_const.sub hl).mul contDiffAt_const).div_const _)

/-- The modulus of the exponential. -/
theorem norm_neckExp (x : ℝ × ℝ) : ‖neckExp x‖ = Real.exp (π * x.2) := by
  simp [neckExp, norm_exp, equivRealProdCLM_symm_apply]

/-- The exponential is smooth. -/
theorem contDiff_neckExp : ContDiff ℝ ∞ neckExp := by
  have h : ContDiff ℂ ∞ fun z : ℂ => cexp (-(π * I * z)) := by fun_prop
  exact (h.restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff

/-- **The moved coordinates.**  Deep at the middle vertex they are the coordinate at the puncture
moved back, plus the defect. -/
theorem stripPointAtCorner_cornerInv {x : ℝ × ℝ} (hx : x ∈ strip) {T : ℝ}
    (hdeep : x.2 - (2 * T - Real.log 2 / π) < -1) :
    holoMap (cornerInv 0) (x - (0, 2 * T - Real.log 2 / π)) ∈ FloerAnalysis.triangleStrip ∧
      stripPointAtCorner T (holoMap (cornerInv 0) (x - (0, 2 * T - Real.log 2 / π))) =
        x + neckDefect ((Real.exp (-(π * (2 * T - Real.log 2 / π))) : ℂ) * neckExp x) := by
  set L := 2 * T - Real.log 2 / π with hL
  set y : ℝ × ℝ := x - (0, L) with hy
  have hys : y ∈ strip := ⟨by simpa [hy] using hx.1, mem_univ _⟩
  have hy2 : y.2 = x.2 - L := by simp [hy]
  have hexp : Real.exp (2 * π * y.2) < 1 / 12 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show 2 * π * y.2 ≤ -(2 * π) by
      rw [hy2]; nlinarith [Real.pi_pos])) ?_
    rw [Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    have h3 : (2 : ℝ) * 3 ≤ 2 * π := by linarith [Real.pi_gt_three]
    have := Real.add_one_le_exp (1 : ℝ)
    calc (12 : ℝ) < 2 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ zero_le_two (by linarith) 6
      _ ≤ Real.exp (2 * π) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  set q := holoMap (cornerInv 0) y with hq
  have hqT : q ∈ FloerAnalysis.triangleStrip := by
    rw [← puncturedStrip_zero]
    exact (cornerInv_mem isSpaced_zero (Finset.mem_singleton_self (0 : ℝ)) hys hexp).1
  have hre : (equivRealProdCLM.symm y).re ∈ Icc (0 : ℝ) 1 := by
    simpa [equivRealProdCLM_symm_apply] using hys.1
  have hne : cexp (-(π * I * equivRealProdCLM.symm y)) ≠ 1 := fun h => by
    have h' := congrArg (‖·‖) h
    simp [norm_exp, equivRealProdCLM_symm_apply] at h'
    nlinarith [Real.pi_pos]
  have hc : cornerCoord q = y := by
    simp only [cornerCoord, hq, holoMap, ContinuousLinearEquiv.symm_apply_apply,
      (cornerMap_cornerInv_closed hre hne).1, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨hqT, ?_⟩
  have hlev : (cornerCoord q).2 < -1 := by rw [hc, hy2]; linarith
  have hsh := cornerCoordinate_eq_add_cornerShift hqT hlev
  have hhp : halfPlanePoint q = 1 - cexp (-(π * I * equivRealProdCLM.symm y)) := by
    rw [← cornerExp_cornerInv (c := 0) hne, cornerExp]
    simp only [hq, holoMap, ContactIndependence.halfPlanePoint]
    congr 1
    have hre := (cornerInv 0 (equivRealProdCLM.symm y)).re_add_im
    simp [equivRealProdCLM_apply]
    linear_combination (I * π : ℂ) * hre
  have he : cexp (-(π * I * equivRealProdCLM.symm y)) =
      (Real.exp (-(π * L)) : ℂ) * neckExp x := by
    rw [neckExp, ofReal_exp, ← Complex.exp_add]
    congr 1
    simp [hy, equivRealProdCLM_symm_apply]
    linear_combination (π * L : ℂ) * I_mul_I
  rw [stripPointAtCorner, hsh, hc, cornerShift, hhp, he,
    show (1 : ℂ) + (1 - (Real.exp (-(π * L)) : ℂ) * neckExp x) =
      2 - (Real.exp (-(π * L)) : ℂ) * neckExp x by ring, neckDefect]
  have hlog : (log 2).re = Real.log 2 ∧ (log 2).im = 0 := by simp [log_re, log_im]
  ext
  · simp [hy, equivRealProdCLM_apply, hlog]
  · simp [hy, hL, equivRealProdCLM_apply, hlog]
    ring

/-- Inside the disc the moved coordinates stay in the strip. -/
theorem add_neckDefect_mem {s : ℝ} (hs : 0 ≤ s) {x : ℝ × ℝ} (hx : x ∈ strip)
    (h : s * Real.exp (π * x.2) < Real.exp (-π)) :
    x + neckDefect ((s : ℂ) * neckExp x) ∈ strip := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [neckDefect_zero] using hx
  set T := (Real.log 2 / π - Real.log s / π) / 2 with hT
  have he : 2 * T - Real.log 2 / π = -(Real.log s / π) := by rw [hT]; ring
  have hdeep : x.2 - (2 * T - Real.log 2 / π) < -1 := by
    rw [he]
    have hlog := Real.log_lt_log (mul_pos hs (Real.exp_pos _)) h
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    rw [sub_neg_eq_add]
    rw [← sub_pos] at hlog ⊢
    have := div_pos hlog Real.pi_pos
    rw [sub_div, add_div, neg_div, mul_div_cancel_left₀ _ Real.pi_ne_zero,
      div_self Real.pi_ne_zero] at this
    linarith
  obtain ⟨hq, hpt⟩ := stripPointAtCorner_cornerInv hx hdeep
  have hexp : Real.exp (-(π * (2 * T - Real.log 2 / π))) = s := by
    rw [he, mul_neg, neg_neg, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log hs]
  rw [hexp] at hpt
  rw [← hpt]
  set y : ℝ × ℝ := x - (0, 2 * T - Real.log 2 / π)
  have hys : y ∈ strip := ⟨by simpa [y] using hx.1, mem_univ _⟩
  have hd : Real.exp (2 * π * y.2) < 1 / 12 := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 (show 2 * π * y.2 ≤ -(2 * 3) by
      simp only [y, Prod.snd_sub]; nlinarith [Real.pi_gt_three])) ?_
    have h1 := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    calc (12 : ℝ) < 2 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ zero_le_two (by linarith) 6
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hlev := (cornerCoord_cornerInv hys hd).1
  exact ⟨(cornerCoordinate_mem hq (cornerZone_subset le_rfl
    ⟨hq, by rw [hlev]; simp only [y, Prod.snd_sub]; linarith⟩).1).1.1, mem_univ _⟩

variable {d : ℕ} {f : ℝ × ℝ → Fin d → ℂ} {N : ℝ}

/-- On the levels of the disc small necks move points little. -/
theorem exists_neck_bound (N : ℝ) : ∃ s₀ > 0, ∃ M, ∀ s ∈ Icc (0 : ℝ) s₀, ∀ x ∈ strip,
    |x.2| ≤ N + 3 → ‖(s : ℂ) * neckExp x‖ < 1 ∧ s * Real.exp (π * x.2) < Real.exp (-π) ∧
      ‖neckDefect ((s : ℂ) * neckExp x)‖ < 1 / 2 ∧
      ‖fderiv ℝ (fun z => neckDefect ((s : ℂ) * neckExp z)) x‖ ≤ M * s := by
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1
    (contDiffAt_neckDefect (ε := 0) (by simp)).continuousAt (1 / 2) (by norm_num)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(N + 3)) (b := N + 3))).exists_bound_of_continuousOn
      (f := fderiv ℝ neckExp) (contDiff_neckExp.continuous_fderiv (by simp)).continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (f := fderiv ℝ neckDefect) fun ε hε => by
      have h1 : ‖ε‖ < 1 := (mem_closedBall_zero_iff.1 hε).trans_lt (by norm_num)
      exact (((contDiffAt_neckDefect h1).fderiv_right (m := 0)
        (by simp)).continuousAt).continuousWithinAt
  set e := min (Real.exp (-π)) (min η (1 / 2))
  have he : 0 < e := lt_min (Real.exp_pos _) (lt_min hη one_half_pos)
  refine ⟨e / (2 * Real.exp (π * (N + 3))), by positivity, max K 0 * max B 0,
    fun s hs x hx hxN => ?_⟩
  have hle : s * Real.exp (π * x.2) < e := by
    calc s * Real.exp (π * x.2) ≤ e / (2 * Real.exp (π * (N + 3))) * Real.exp (π * (N + 3)) :=
          mul_le_mul hs.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hxN)
            Real.pi_pos.le)) (Real.exp_pos _).le (by positivity)
      _ = e / 2 := by field_simp
      _ < e := half_lt_self he
  have hn : ‖(s : ℂ) * neckExp x‖ = s * Real.exp (π * x.2) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1, norm_neckExp]
  have hhalf : s * Real.exp (π * x.2) ≤ 1 / 2 :=
    hle.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : ‖(s : ℂ) * neckExp x‖ < 1 := by rw [hn]; linarith
  refine ⟨h1, hle.trans_le (min_le_left _ _), ?_, ?_⟩
  · have := hη' (show dist ((s : ℂ) * neckExp x) 0 < η by
      rw [dist_zero_right, hn]; exact hle.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [neckDefect_zero, dist_zero_right] at this
  · have hi : HasFDerivAt (fun z => (s : ℂ) * neckExp z) (s • fderiv ℝ neckExp x) x := by
      simpa only [← real_smul] using!
        ((contDiff_neckExp.differentiable (by simp)) x).hasFDerivAt.const_smul s
    have hc : HasFDerivAt (fun z => neckDefect ((s : ℂ) * neckExp z))
        ((fderiv ℝ neckDefect ((s : ℂ) * neckExp x)).comp (s • fderiv ℝ neckExp x)) x :=
      ((contDiffAt_neckDefect h1).differentiableAt (by simp)).hasFDerivAt.comp
        (f := fun z => (s : ℂ) * neckExp z) x hi
    rw [hc.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    calc _ ≤ max K 0 * (s * max B 0) := mul_le_mul
          ((hK _ (mem_closedBall_zero_iff.2 (hn.trans_le hhalf))).trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_left
            ((hB x ⟨hx.1, abs_le.1 hxN⟩).trans (le_max_left _ _)) hs.1)
          (mul_nonneg hs.1 (norm_nonneg _)) (le_max_right _ _)
      _ = max K 0 * max B 0 * s := by ring

variable (hf : ContDiffOn ℝ ∞ f strip)
  (hz : ∀ q ∈ strip, N ≤ |q.2| → f q = 0)
  (he : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → f q ∈ CR.realSubspace d)
include hf hz he

/-- **The moved disc.**  For short necks the moved section is smooth, real on the edges and zero
late, with one bound of it and its differential, and these tend to those of the disc. -/
theorem exists_movedDisc_bound : ∃ s₀ > 0, ∃ K ≥ 0, ∀ s ∈ Icc (0 : ℝ) s₀,
    ContDiffOn ℝ ∞ (movedDisc f (N + 2) s) strip ∧
    (∀ x ∈ strip, N + 1 ≤ |x.2| → movedDisc f (N + 2) s x = 0) ∧
    HasPuncturedDecay (∅ : Finset ℝ) K 1 (movedDisc f (N + 2) s) ∧
    ∀ x ∈ openStrip, ∀ σ : ℕ → ℝ, (∀ n, σ n ∈ Icc (0 : ℝ) s₀) → Tendsto σ atTop (𝓝 0) →
      Tendsto (fun n => movedDisc f (N + 2) (σ n) x) atTop (𝓝 (f x)) ∧
      Tendsto (fun n => fderiv ℝ (movedDisc f (N + 2) (σ n)) x) atTop (𝓝 (fderiv ℝ f x)) := by
  obtain ⟨s₀, hs₀, M, hM⟩ := exists_neck_bound N
  have hfd : ContinuousOn (fderivWithin ℝ f strip) strip :=
    hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-(N + 4)) (N + 4) ⊆ strip :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(N + 4)) (b := N + 4))).exists_bound_of_continuousOn
      (hf.continuousOn.mono hbox)
  obtain ⟨B₁, hB₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -(N + 4)) (b := N + 4))).exists_bound_of_continuousOn (hfd.mono hbox)
  -- the moved points
  set G : ℝ → ℝ × ℝ → ℝ × ℝ := fun s x => x + neckDefect ((s : ℂ) * neckExp x)
  have hG : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ x ∈ strip, |x.2| ≤ N + 3 →
      ContDiffAt ℝ ∞ (G s) x ∧ G s x ∈ strip ∧ |(G s x).2 - x.2| < 1 / 2 ∧
      ‖fderiv ℝ (G s) x - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ M * s := by
    intro s hs x hx hxN
    obtain ⟨h1, h2, h3, h4⟩ := hM s hs x hx hxN
    have hd : ContDiffAt ℝ ∞ (fun z => neckDefect ((s : ℂ) * neckExp z)) x :=
      (contDiffAt_neckDefect h1).comp (f := fun z => (s : ℂ) * neckExp z) x
        (contDiff_const.mul contDiff_neckExp).contDiffAt
    refine ⟨contDiffAt_id.add hd, add_neckDefect_mem hs.1 hx h2,
      lt_of_le_of_lt (by simpa [G] using norm_snd_le (neckDefect ((s : ℂ) * neckExp x))) h3, ?_⟩
    rw [show fderiv ℝ (G s) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) +
        fderiv ℝ (fun z => neckDefect ((s : ℂ) * neckExp z)) x from
      ((hasFDerivAt_id x).fun_add ((hd.differentiableAt (by simp)).hasFDerivAt)).fderiv,
      add_sub_cancel_left]
    exact h4
  -- locally a composite or zero
  have hin : ∀ s : ℝ, ∀ x : ℝ × ℝ, |x.2| < N + 2 →
      movedDisc f (N + 2) s =ᶠ[𝓝 x] f ∘ G s := fun s x hx => by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
      (show x ∈ {z : ℝ × ℝ | |z.2| < N + 2} from hx)] with z hz' using if_pos hz'
  have hmov : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ x ∈ strip, N + 1 ≤ |x.2| →
      movedDisc f (N + 2) s x = 0 := fun s hs x hx hle => by
    rw [movedDisc]
    split_ifs with hlt
    · obtain ⟨-, hmem, hd, -⟩ := hG s hs x hx (by linarith)
      exact hz _ hmem (by
        have h' := abs_sub_abs_le_abs_sub x.2 (G s x).2
        rw [abs_sub_comm] at h'
        show N ≤ |(G s x).2|
        linarith)
    · rfl
  have hout : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ x : ℝ × ℝ, N + 1 < |x.2| →
      movedDisc f (N + 2) s =ᶠ[𝓝[strip] x] fun _ => 0 := fun s hs x hx => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_abs.comp continuous_snd)).mem_nhds
        (show x ∈ {z : ℝ × ℝ | N + 1 < |z.2|} from hx))] with z hz₁ hz₂
    exact hmov s hs z hz₁ hz₂.le
  have hmaps : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ x ∈ strip, |x.2| < N + 2 →
      G s ⁻¹' strip ∈ 𝓝[strip] x := fun s hs x hx hlt => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show x ∈ {z : ℝ × ℝ | |z.2| < N + 2} from hlt))] with z hz₁ hz₂
    exact (hG s hs z hz₁ (by linarith [show |z.2| < N + 2 from hz₂])).2.1
  have hsm : ∀ s ∈ Icc (0 : ℝ) s₀, ContDiffOn ℝ ∞ (movedDisc f (N + 2) s) strip := by
    intro s hs x hx
    by_cases hlt : |x.2| < N + 2
    · obtain ⟨hd, hmem, -⟩ := hG s hs x hx (by linarith)
      exact ((hf _ hmem).comp_of_preimage_mem_nhdsWithin x hd.contDiffWithinAt
        (hmaps s hs x hx hlt)).congr_of_eventuallyEq ((hin s x hlt).filter_mono nhdsWithin_le_nhds)
          (hin s x hlt).eq_of_nhds
    · exact contDiffWithinAt_const.congr_of_eventuallyEq (hout s hs x (by linarith [not_lt.1 hlt]))
        (hmov s hs x hx (by linarith [not_lt.1 hlt]))
  have hder : ∀ s ∈ Icc (0 : ℝ) s₀, ∀ x ∈ strip, |x.2| < N + 2 →
      fderivWithin ℝ (movedDisc f (N + 2) s) strip x =
        (fderivWithin ℝ f strip (G s x)).comp (fderiv ℝ (G s) x) := by
    intro s hs x hx hlt
    obtain ⟨hd, hmem, -⟩ := hG s hs x hx (by linarith)
    rw [((hin s x hlt).filter_mono nhdsWithin_le_nhds).fderivWithin_eq (hin s x hlt).eq_of_nhds]
    exact ((((hf _ hmem).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
      (s := G s ⁻¹' strip) x (hd.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      (mapsTo_preimage _ _)).mono_of_mem_nhdsWithin (hmaps s hs x hx hlt)).fderivWithin
        (TR.uniqueDiffOn_strip x hx)
  set K₀ := max B₀ 0 + max B₁ 0 * (1 + |M| * s₀)
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨s₀, hs₀, K₀ * Real.exp (N + 3), by positivity, fun s hs => ⟨hsm s hs, hmov s hs,
    ⟨?_, fun x hx hxe => ?_, fun x hx _ => ?_, fun c hc => by simp at hc⟩,
    fun x hx σ hσ hσ0 => ?_⟩⟩
  · rw [show puncturedStrip (∅ : Finset ℝ) = strip by simp [puncturedStrip]]
    exact (hsm s hs).of_le (by exact_mod_cast le_top)
  · show movedDisc f (N + 2) s x ∈ _
    rw [movedDisc]
    split_ifs with hlt
    · obtain ⟨-, hmem, -⟩ := hG s hs x hx.1 (by linarith)
      refine he _ hmem ?_
      obtain ⟨h1, -, -, -⟩ := hM s hs x hx.1 (by linarith)
      -- the defect is vertical on the edges
      have hreal : ((s : ℂ) * neckExp x).im = 0 := by
        have : (neckExp x).im = 0 := by
          rcases hxe with h | h <;> simp [neckExp, exp_im, equivRealProdCLM_symm_apply, h]
        simp [this]
      have hfst : (neckDefect ((s : ℂ) * neckExp x)).1 = 0 := by
        have harg : (log (2 - (s : ℂ) * neckExp x)).im = 0 := by
          rw [log_im, arg_eq_zero_iff]
          have := (Complex.re_le_norm ((s : ℂ) * neckExp x)).trans_lt h1
          exact ⟨by simp only [sub_re, re_ofNat]; linarith, by simp [hreal]⟩
        simp [neckDefect, equivRealProdCLM_apply, harg, log_im (2 : ℂ)]
      rcases hxe with h | h <;> simp [hfst, h]
    · exact zero_mem _
  · rw [puncturedStrip] at hx
    have hx' : x ∈ strip := hx.1
    have hbd : ‖movedDisc f (N + 2) s x‖ ≤ K₀ ∧
        ‖fderivWithin ℝ (movedDisc f (N + 2) s) strip x‖ ≤ K₀ := by
      by_cases hlt : |x.2| < N + 2
      · obtain ⟨-, hmem, hd, hD⟩ := hG s hs x hx' (by linarith)
        have hb : G s x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(N + 4)) (N + 4) := by
          obtain ⟨h₁, h₂⟩ := abs_lt.1 hlt
          obtain ⟨h₃, h₄⟩ := abs_lt.1 hd
          exact ⟨hmem.1, by linarith, by linarith⟩
        refine ⟨?_, ?_⟩
        · rw [(hin s x hlt).eq_of_nhds]
          exact ((hB₀ _ hb).trans (le_max_left _ _)).trans (le_add_of_nonneg_right (by positivity))
        · rw [hder s hs x hx' hlt]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul ((hB₁ _ hb).trans (le_max_left _ _)) ?_ (norm_nonneg _)
              (le_max_right _ _)).trans (le_add_of_nonneg_left (le_max_right _ _)))
          refine (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ (ℝ × ℝ))).trans ?_
          rw [add_comm (1 : ℝ)]
          exact add_le_add (hD.trans (mul_le_mul (le_abs_self M) hs.2 hs.1 (abs_nonneg M)))
            ContinuousLinearMap.norm_id_le
      · have hgt : N + 1 < |x.2| := by linarith [not_lt.1 hlt]
        rw [(hout s hs x hgt).fderivWithin_eq (hmov s hs x hx' hgt.le), hmov s hs x hx' hgt.le,
          fderivWithin_fun_const]
        simp [hK₀]
    by_cases hlate : N + 3 < |x.2|
    · have hgt : N + 1 < |x.2| := by linarith
      rw [(hout s hs x hgt).fderivWithin_eq (hmov s hs x hx' hgt.le), hmov s hs x hx' hgt.le,
        fderivWithin_fun_const]
      simp only [norm_zero, Pi.zero_apply]
      constructor <;> positivity
    · rw [mul_assoc, ← Real.exp_add]
      exact hbd.imp (fun h => h.trans (le_mul_of_one_le_right hK₀
        (Real.one_le_exp (by linarith [not_lt.1 hlate]))))
        fun h => h.trans
          (le_mul_of_one_le_right hK₀ (Real.one_le_exp (by linarith [not_lt.1 hlate])))
  · have hx' : x ∈ strip := TR.openStrip_subset_strip hx
    have hnh : strip ∈ 𝓝 x := mem_of_superset (isOpen_openStrip.mem_nhds hx) fun z hz' =>
      TR.openStrip_subset_strip hz'
    by_cases hlt : |x.2| < N + 2
    · have hw : Tendsto (fun n => G (σ n) x) atTop (𝓝[strip] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
          (hG _ (hσ n) x hx' (by linarith)).2.1⟩
        have hcont : ContinuousAt (fun u : ℂ => x + neckDefect (u * neckExp x)) 0 := by
          refine continuousAt_const.add (ContinuousAt.comp (g := neckDefect) ?_ (by fun_prop))
          simpa using (contDiffAt_neckDefect (ε := 0) (by simp)).continuousAt
        have := hcont.tendsto.comp ((continuous_ofReal.tendsto 0).comp hσ0)
        simpa [G, Function.comp_def, neckDefect_zero] using this
      refine ⟨((hf.continuousOn x hx').tendsto.comp hw).congr fun n =>
        ((hin _ x hlt).eq_of_nhds).symm, ?_⟩
      have h₁ : Tendsto (fun n => fderivWithin ℝ f strip (G (σ n) x)) atTop
          (𝓝 (fderivWithin ℝ f strip x)) := (hfd x hx').tendsto.comp hw
      have h₂ : Tendsto (fun n => fderiv ℝ (G (σ n)) x) atTop
          (𝓝 (ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
          (fun n => (hG _ (hσ n) x hx' (by linarith)).2.2.2) ?_)
        simpa using hσ0.const_mul M
      have h₃ := (isBoundedBilinearMap_comp.continuous.tendsto _).comp (h₁.prodMk_nhds h₂)
      simp only [Function.comp_def, ContinuousLinearMap.comp_id,
        fderivWithin_of_mem_nhds hnh] at h₃
      exact h₃.congr fun n => by
        rw [← fderivWithin_of_mem_nhds (f := movedDisc f (N + 2) (σ n)) hnh,
          hder _ (hσ n) x hx' hlt]
    · have hgt : N + 1 < |x.2| := by linarith [not_lt.1 hlt]
      have hf0 : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hnh, (isOpen_lt continuous_const
          (continuous_abs.comp continuous_snd)).mem_nhds
            (show x ∈ {z : ℝ × ℝ | N < |z.2|} from show N < |x.2| by linarith)] with z h₁ h₂
          using hz z h₁ h₂.le
      have hm : ∀ n, movedDisc f (N + 2) (σ n) =ᶠ[𝓝 x] fun _ => 0 := fun n =>
        (nhdsWithin_eq_nhds.2 hnh) ▸ hout _ (hσ n) x hgt
      rw [hf0.eq_of_nhds, hf0.fderiv_eq]
      exact ⟨tendsto_const_nhds.congr fun n => (hm n).eq_of_nhds.symm,
        tendsto_const_nhds.congr fun n => (hm n).fderiv_eq.symm⟩

/-- **Convergence.**  The moved sections of a disc tend to it as the neck grows. -/
theorem exists_tendsto_movedDisc {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {C : Finset ℝ}
    {hC : IsSpaced C} (hC₀ : C = ∅) {η : PuncturedSections d hC p}
    (hη : EqOn (rep η) f strip) {m : ℝ} (hm : 0 < m) :
    ∃ s₁ > 0, ∀ s ∈ Ioc (0 : ℝ) s₁, ∃ ζ : PuncturedSections d hC p,
      EqOn (rep ζ) (movedDisc f (N + 2) s) strip ∧
      ContDiffOn ℝ ∞ (movedDisc f (N + 2) s) strip ∧
      (∀ x ∈ strip, N + 1 ≤ |x.2| → movedDisc f (N + 2) s x = 0) ∧ ‖ζ - η‖ ≤ m := by
  subst hC₀
  have hdom : puncturedStrip (∅ : Finset ℝ) = strip := by simp [puncturedStrip]
  obtain ⟨s₀, hs₀, K, hK, h⟩ := exists_movedDisc_bound hf hz he
  choose ζ hζ using fun s : Icc (0 : ℝ) s₀ =>
    exists_section_of_decay (hC := hC) (p := p) hp' hK one_pos (h s s.2).2.2.1
  have h0 : EqOn (movedDisc f (N + 2) 0) f strip := fun x hx => by
    rw [movedDisc]
    split_ifs with hlt
    · simp [neckDefect_zero]
    · exact (hz x hx (by linarith [not_lt.1 hlt])).symm
  by_contra hne
  push Not at hne
  have hpick : ∀ n : ℕ, ∃ s ∈ Ioc (0 : ℝ) (min s₀ (1 / (n + 1))), ∀ ξ : PuncturedSections d hC p,
      EqOn (rep ξ) (movedDisc f (N + 2) s) strip → m < ‖ξ - η‖ := fun n => by
    obtain ⟨s, hs, hbad⟩ := hne (min s₀ (1 / (n + 1))) (lt_min hs₀ (by positivity))
    have hs' : s ∈ Icc (0 : ℝ) s₀ := ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩
    exact ⟨s, hs, fun ξ hξ => hbad ξ hξ (h s hs').1 (h s hs').2.1⟩
  choose σ hσ hbad using hpick
  have hσ' : ∀ n, σ n ∈ Icc (0 : ℝ) s₀ := fun n => ⟨(hσ n).1.le, (hσ n).2.trans (min_le_left _ _)⟩
  have hσ0 : Tendsto σ atTop (𝓝 0) := squeeze_zero (fun n => (hσ n).1.le)
    (fun n => (hσ n).2.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hg : HasPuncturedDecay (∅ : Finset ℝ) K 1 (movedDisc f (N + 2) 0) :=
    (h 0 ⟨le_rfl, hs₀.le⟩).2.2.1
  have hlim := fun x hx => (h 0 ⟨le_rfl, hs₀.le⟩).2.2.2 x hx σ hσ' hσ0
  have hopen : ∀ x ∈ openStrip, movedDisc f (N + 2) 0 =ᶠ[𝓝 x] f := fun x hx =>
    mem_of_superset (isOpen_openStrip.mem_nhds hx) fun z hz' => h0 (TR.openStrip_subset_strip hz')
  have ht : Tendsto (fun n => ζ ⟨σ n, hσ' n⟩) atTop (𝓝 η) :=
    tendsto_section_of_decay hp' hK one_pos hg
    (Eventually.of_forall fun n => (h _ (hσ' n)).2.2.1)
    (fun x hx => by rw [(hopen x hx).eq_of_nhds]; exact (hlim x hx).1)
    (fun x hx => by rw [(hopen x hx).fderiv_eq]; exact (hlim x hx).2)
    (Eventually.of_forall fun n => hζ ⟨σ n, hσ' n⟩) (by rw [hdom]; exact hη.trans h0.symm)
  obtain ⟨n, hn⟩ := (ht.eventually (closedBall_mem_nhds η hm)).exists
  exact absurd (mem_closedBall_iff_norm.1 hn)
    (not_le.2 (hbad n _ (hdom ▸ hζ ⟨σ n, hσ' n⟩)))

end FarFloer.Signs

end
