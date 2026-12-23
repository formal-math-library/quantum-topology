/-
Moves of the square along its horizontal lines.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.PlaneShear
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.RibbonGraph.Boundary

/-!
# Moves of the square along its horizontal lines

An increasing diffeomorphism of the line fixing `0` and `1` takes any place between them to any
other.  Two of them, one used low and one high in the unit square, blend to a map of the plane
which keeps heights and the square.  A curve crossing a height upwards is near it a graph over
the height.

## Main results

* `FieldTheoryResults.RTDefect.exists_increasing_move`: one place moved to another.
* `FieldTheoryResults.RTDefect.exists_blend`: two moves blended.
* `FieldTheoryResults.RTDefect.exists_crossing_graph`: a crossing curve as a graph.
-/

open Set Filter Function
open RibbonGraphB (smoothStep unitSquare)
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- An increasing smooth map of the line fixes `0` and `1` and takes `c` to `x`. -/
theorem exists_increasing_move {c x : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = 0 ∧ g 1 = 1 ∧ g c = x := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hx0, hx1⟩ := hx
  set l : ℝ := x * (1 - c) / (c * (1 - x)) with hl
  have hl0 : 0 < l := div_pos (mul_pos hx0 (by linarith)) (mul_pos hc0 (by linarith))
  set d : ℝ := min 1 l / (2 * (|l - 1| + 1)) with hd
  have hd0 : 0 < d := div_pos (lt_min one_pos hl0) (by positivity)
  have hden : ∀ y ∈ Ioo (-d) (1 + d), 0 < 1 + (l - 1) * y := by
    intro y hy
    have hm : |l - 1| * d < min 1 l := by
      have h2 : d * (2 * (|l - 1| + 1)) = min 1 l := div_mul_cancel₀ _ (by positivity)
      nlinarith [abs_nonneg (l - 1)]
    have h1 := min_le_left 1 l
    have h2 := min_le_right 1 l
    rcases le_or_gt 1 l with h | h
    · rw [abs_of_nonneg (by linarith)] at hm
      nlinarith [hy.1]
    · rw [abs_of_nonpos (by linarith)] at hm
      nlinarith [hy.2]
  set m : ℝ → ℝ := fun y => l * y / (1 + (l - 1) * y) with hm
  have hms : ContDiffOn ℝ ∞ m (Ioo (-d) (1 + d)) :=
    (contDiff_const.mul contDiff_id).contDiffOn.div
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn fun y hy => (hden y hy).ne'
  have hmd : ∀ y ∈ Ioo (-d) (1 + d), 0 < deriv m y := by
    intro y hy
    have h1 : HasDerivAt m (l / (1 + (l - 1) * y) ^ 2) y := by
      refine (((hasDerivAt_id y).const_mul l).div
        (((hasDerivAt_id y).const_mul (l - 1)).const_add 1) (hden y hy).ne').congr_deriv ?_
      simp only [id]
      ring
    rw [h1.deriv]
    exact div_pos hl0 (pow_pos (hden y hy) 2)
  obtain ⟨g, hg, hg', hgm⟩ := Real.exists_increasing_extend hms hmd (a := 0) (b := 1)
    (by linarith) zero_le_one (by linarith)
  refine ⟨g, hg, hg', by rw [hgm 0 (by simp)]; simp [hm], ?_, ?_⟩
  · rw [hgm 1 (by simp)]
    simp only [hm]
    rw [div_eq_one_iff_eq (hden 1 ⟨by linarith, by linarith⟩).ne']
    ring
  · rw [hgm c ⟨hc0.le, hc1.le⟩]
    simp only [hm]
    rw [div_eq_iff (hden c ⟨by linarith, by linarith⟩).ne']
    have h1 : l * (c * (1 - x)) = x * (1 - c) :=
      div_mul_cancel₀ _ (mul_pos hc0 (by linarith)).ne'
    linear_combination h1

/-- A smooth map of the plane which keeps heights and increases strictly along them, with
positive derivative, has bijective differentials of positive determinant. -/
theorem fderiv_heightMap {L : ℝ × ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L) (h2 : ∀ q, (L q).2 = q.2)
    {q : ℝ × ℝ} (hd : 0 < deriv (fun a => (L (a, q.2)).1) q.1) :
    Bijective (fderiv ℝ L q) ∧ 0 < (fderiv ℝ L q (1, 0)).1 ∧ (fderiv ℝ L q (1, 0)).2 = 0 ∧
      (fderiv ℝ L q (0, 1)).2 = 1 := by
  set D := fderiv ℝ L q
  have hD : HasFDerivAt L D q := (hL.differentiable (by simp) q).hasFDerivAt
  have hsnd : ∀ v, (D v).2 = v.2 := fun v => by
    have h : HasFDerivAt (fun p => (L p).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp D) q :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q hD
    simp only [h2] at h
    exact DFunLike.congr_fun (h.unique hasFDerivAt_snd) v
  have hfst : (D (1, 0)).1 = deriv (fun a => (L (a, q.2)).1) q.1 := by
    have h1 : HasDerivAt (fun a : ℝ => ((a, q.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hF : HasFDerivAt (fun p => (L p).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp D) q :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q hD
    have h : HasDerivAt (fun a => (L (a, q.2)).1) (D (1, 0)).1 q.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun a => ((a, q.2) : ℝ × ℝ)) q.1 hF h1
    exact h.deriv.symm
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv2 : v.2 = 0 := by rw [← hsnd v, hv]; rfl
    have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [hv2]
    have h1 : v.1 * (D (1, 0)).1 = 0 := by
      have h := congrArg Prod.fst hv
      rw [hv', map_smul, Prod.smul_fst, smul_eq_mul] at h
      exact h
    have h3 : v.1 = 0 := (mul_eq_zero.1 h1).resolve_right (hfst ▸ hd.ne')
    exact Prod.ext h3 hv2
  exact ⟨⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩, hfst ▸ hd,
    hsnd _, hsnd _⟩

/-- **Two moves blended**: a map of the plane which keeps heights and the unit square is `g₀` on
the heights up to `1/3` and `g₁` on those from `2/3`. -/
theorem exists_blend {g : Bool → ℝ → ℝ} (hg : ∀ b, ContDiff ℝ ∞ (g b))
    (hg' : ∀ b y, 0 < deriv (g b) y) (h0 : ∀ b, g b 0 = 0) (h1 : ∀ b, g b 1 = 1) :
    ∃ L : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ L ∧ Injective L ∧ (∀ q, (L q).2 = q.2) ∧
      (∀ q : ℝ × ℝ, 0 < deriv (fun a => (L (a, q.2)).1) q.1) ∧
      (∀ q, L q ∈ unitSquare ↔ q ∈ unitSquare) ∧
      (∀ z, L (0, z) = (0, z) ∧ L (1, z) = (1, z)) ∧
      (∀ y z, z ≤ 1 / 3 → L (y, z) = (g false y, z)) ∧
      ∀ y z, 2 / 3 ≤ z → L (y, z) = (g true y, z) := by
  set σ := smoothStep (1 / 3 : ℝ) (2 / 3)
  set L : ℝ × ℝ → ℝ × ℝ := fun q => (g false q.1 + σ q.2 * (g true q.1 - g false q.1), q.2)
  have hσ : ContDiff ℝ ∞ σ := RibbonGraphB.contDiff_smoothStep _ _
  have hσ0 : ∀ z, 0 ≤ σ z ∧ σ z ≤ 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd : ∀ z a, HasDerivAt (fun a => (L (a, z)).1)
      ((1 - σ z) * deriv (g false) a + σ z * deriv (g true) a) a := fun z a => by
    have hb := fun b => (((hg b).differentiable (by simp)) a).hasDerivAt
    exact ((hb false).add (((hb true).sub (hb false)).const_mul (σ z))).congr_deriv (by ring)
  have hpos : ∀ z a, 0 < (1 - σ z) * deriv (g false) a + σ z * deriv (g true) a := fun z a => by
    rcases eq_or_lt_of_le (hσ0 z).1 with h | h
    · rw [← h]; simpa using hg' false a
    · exact lt_of_lt_of_le (mul_pos h (hg' true a))
        (le_add_of_nonneg_left (mul_nonneg (by linarith [(hσ0 z).2]) (hg' false a).le))
  have hmono : ∀ z, StrictMono fun a => (L (a, z)).1 := fun z =>
    strictMono_of_deriv_pos fun a => by rw [(hd z a).deriv]; exact hpos z a
  have hL : ContDiff ℝ ∞ L := by
    refine ContDiff.prodMk ?_ contDiff_snd
    exact ((hg false).comp contDiff_fst).add
      ((hσ.comp contDiff_snd).mul (((hg true).comp contDiff_fst).sub ((hg false).comp contDiff_fst)))
  refine ⟨L, hL, fun p q h => ?_, fun q => rfl, fun q => by rw [(hd q.2 q.1).deriv]; exact hpos _ _,
    fun q => ?_, fun z => ⟨by simp [L, h0], by simp [L, h1]⟩, fun y z hz => ?_, fun y z hz => ?_⟩
  · obtain ⟨h1', h2'⟩ := Prod.mk_inj.1 h
    refine Prod.ext ((hmono p.2).injective ?_) h2'
    show (L (p.1, p.2)).1 = (L (q.1, p.2)).1
    simp only [L]
    rw [h1', h2']
  · have e0 : (L (0, q.2)).1 = 0 := by simp [L, h0]
    have e1 : (L (1, q.2)).1 = 1 := by simp [L, h1]
    refine and_congr_left fun _ => ?_
    simp only [mem_Icc]
    refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
    · exact (hmono q.2).le_iff_le.1 (e0.trans_le h)
    · exact e0 ▸ (hmono q.2).monotone h
    · exact (hmono q.2).le_iff_le.1 (h.trans_eq e1.symm)
    · exact e1 ▸ (hmono q.2).monotone h
  · simp only [L, σ]
    rw [RibbonGraphB.smoothStep_of_le (show (1 : ℝ) / 3 < 2 / 3 by norm_num) hz]
    simp
  · simp only [L, σ]
    rw [RibbonGraphB.smoothStep_of_ge (show (1 : ℝ) / 3 < 2 / 3 by norm_num) hz]
    simp

/-- **A curve crossing a height upwards is a graph near it.** -/
theorem exists_crossing_graph {k : ℝ → ℝ × ℝ} {t β : ℝ} {V : Set ℝ} (hV : IsOpen V) (ht : t ∈ V)
    (hk : ContDiffOn ℝ ∞ k V) (hβ : 0 < β) (hd : HasDerivAt (fun s => (k s).2) β t) :
    ∃ (f h : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ f ∧ f (k t).2 = (k t).1 ∧ ContDiff ℝ ∞ h ∧
      (∀ s, 0 < deriv h s) ∧ h t = (k t).2 ∧
      ∀ s, |s - t| ≤ δ → s ∈ V ∧ k s = (f (h s), h s) := by
  have hk2 : ContDiffOn ℝ ∞ (fun s => (k s).2) V := contDiff_snd.comp_contDiffOn hk
  have hpos : ∀ᶠ s in 𝓝 t, s ∈ V ∧ 0 < deriv (fun s => (k s).2) s := by
    refine (hV.eventually_mem ht).and (Filter.Tendsto.eventually_const_lt (v := β) hβ ?_)
    rw [← hd.deriv]
    exact ((hk2.continuousOn_deriv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds ht)).tendsto
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hpos
  have hin : ∀ s ∈ Ioo (t - δ) (t + δ), s ∈ V ∧ 0 < deriv (fun s => (k s).2) s := fun s hs =>
    hδs (show dist s t < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  obtain ⟨h, hh, hh', hhk⟩ := Real.exists_increasing_extend
    (hk2.mono fun s hs => (hin s hs).1) (fun s hs => (hin s hs).2) (a := t - δ / 2) (b := t + δ / 2)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨Γ, hΓ0, -, hΓg, -, hΓ'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (isOpen_univ (X := ℝ)) (mem_univ t) hh.contDiffOn
    (A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hh' t).ne'))
    ((hh.differentiable (by simp) t).hasDerivAt.hasFDerivAt_equiv (hh' t).ne')
  set ℓ := (k t).2 with hℓ
  have hht : h t = ℓ := hhk t ⟨by linarith, by linarith⟩
  have hΓt : Γ.symm ℓ = t := by rw [← hht, ← hΓg t, Γ.left_inv hΓ0]
  -- a ball of heights whose times are close to `t`
  have hT : ℓ ∈ Γ.target := hht ▸ hΓg t ▸ Γ.map_source hΓ0
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ∀ y, dist y ℓ < r →
      y ∈ Γ.target ∧ Γ.symm y ∈ Ioo (t - δ) (t + δ) := by
    refine Metric.eventually_nhds_iff.1 ((Γ.open_target.eventually_mem hT).and ?_)
    exact (Γ.continuousAt_symm hT).eventually (isOpen_Ioo.mem_nhds (by
      rw [hΓt]; constructor <;> linarith))
  set χ : ℝ → ℝ := fun y => DefectTQFT.FRS.heightCutoff (r / 4) (r / 2) (y - ℓ)
  set f : ℝ → ℝ := fun y => (k t).1 + χ y * ((k (Γ.symm y)).1 - (k t).1)
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : dist y ℓ < r
    · refine contDiffAt_const.add ((((DefectTQFT.FRS.contDiff_heightCutoff _ _).comp
        (contDiff_id.sub contDiff_const)).contDiffAt).mul (ContDiffAt.sub ?_ contDiffAt_const))
      exact ((contDiff_fst.comp_contDiffOn hk).contDiffAt
        (hV.mem_nhds (hin _ (hrs y hy).2).1)).comp y
          (hΓ'.contDiffAt (Γ.open_target.mem_nhds (hrs y hy).1))
    · have hlt : r / 2 < |y - ℓ| := by
        rw [Real.dist_eq, not_lt] at hy
        linarith
      refine (contDiffAt_const (c := (k t).1)).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_id.sub continuous_const).abs.tendsto y).eventually
        (lt_mem_nhds hlt)] with u hu
      simp only [f, χ]
      rw [DefectTQFT.FRS.heightCutoff_of_le_abs (by linarith) (by linarith)
        (show r / 2 ≤ |u - ℓ| from hu.le), zero_mul, add_zero]
  -- times whose heights are in the ball
  obtain ⟨η, hη, hηs⟩ : ∃ η > 0, ∀ s, dist s t < η →
      s ∈ Γ.source ∧ dist (h s) ℓ < r / 4 ∧ s ∈ Icc (t - δ / 2) (t + δ / 2) := by
    refine Metric.eventually_nhds_iff.1 ((Γ.open_source.eventually_mem hΓ0).and (?_ : ∀ᶠ s in 𝓝 t,
      dist (h s) ℓ < r / 4 ∧ s ∈ Icc (t - δ / 2) (t + δ / 2)))
    refine Filter.Eventually.and ?_ (Icc_mem_nhds (by linarith) (by linarith))
    exact (hh.continuous.tendsto t).eventually (show ∀ᶠ u in 𝓝 (h t), dist u ℓ < r / 4 from
      Metric.eventually_nhds_iff.2 ⟨r / 4, by linarith, fun u hu => hht ▸ hu⟩)
  refine ⟨f, h, η / 2, half_pos hη, hf, ?_, hh, hh', hht, fun s hs => ?_⟩
  · simp [f, hΓt]
  obtain ⟨hsrc, hlt, hsI⟩ := hηs s (by rw [Real.dist_eq]; linarith)
  refine ⟨(hin s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩).1, Prod.ext ?_ (hhk s hsI).symm⟩
  simp only [f, χ]
  rw [DefectTQFT.FRS.heightCutoff_of_abs_le (by linarith) (by linarith)
      (by rw [← Real.dist_eq]; exact hlt.le), ← hΓg s, Γ.left_inv hsrc]
  ring

end FieldTheoryResults.RTDefect

end
