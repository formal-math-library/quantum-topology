import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Pipe

/-!
# Discs on meridians across a corner of a sheet

In a corner chart the sheet is the graph `w = |Re z|`: two half sheets meeting at a right angle.
A dual disc on one half, piped round the corner along a smoothing of the graph, gives a meridian
disc on the other half.  Along a flat sheet the same pipes turn meridian discs into dual ones.

## Main definitions

* `DiscEmbedding.IsCornerChart`: a chart in which the complement of `O` is `w = |Re z|`.
* `DiscEmbedding.shearMap`: the shear by a function of `Re z`.

## Main results

* `DiscEmbedding.IsCornerChart.isSheetChart_left`, `DiscEmbedding.IsCornerChart.isSheetChart_right`:
  the two halves in straight coordinates.
* `DiscEmbedding.IsCornerChart.eventually_meridianDiscs`: round the corner.
* `DiscEmbedding.HasMeridianDiscs.turn`, `DiscEmbedding.HasDualDiscs.turn`: along a flat sheet.
* `DiscEmbedding.HasDualDiscs.hasMeridianDiscs`: turning at one point.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The shear of the second plane by a function of the first real coordinate. -/
def shearMap (g : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ := (q.1, q.2 + (g q.1.re : ℂ))

theorem contDiff_shearMap {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (shearMap g) :=
  contDiff_fst.prodMk (contDiff_snd.add
    (Complex.ofRealCLM.contDiff.comp (hg.comp (Complex.reCLM.contDiff.comp contDiff_fst))))

theorem isLocalDiffeomorphAt_shearMap {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℂ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (shearMap g) q :=
  isLocalDiffeomorphAt_of_leftInverse (g := shearMap fun t => -g t)
    (Eventually.of_forall fun _ => (contDiff_shearMap hg).contDiffAt)
    ((contDiff_shearMap hg.neg).differentiable (by simp) _)
    (Eventually.of_forall fun p => by simp [shearMap])

theorem injective_shearMap (g : ℝ → ℝ) : Injective (shearMap g) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (show (p.1, p.2 + (g p.1.re : ℂ)) = (q.1, q.2 + (g q.1.re : ℂ))
    from h)
  change p.1 = q.1 at h1
  change p.2 + (g p.1.re : ℂ) = q.2 + (g q.1.re : ℂ) at h2
  rw [h1] at h2
  exact Prod.ext h1 (add_right_cancel h2)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {O : Set M}
  {K C : ℂ × ℂ → M} {U : Set (ℂ × ℂ)}

/-- A chart on `U` in which `O` is the complement of the corner `w = |Re z|`. -/
structure IsCornerChart (J : ModelWithCorners ℝ EM HM) (O : Set M) (K : ℂ × ℂ → M)
    (U : Set (ℂ × ℂ)) : Prop where
  /-- Its domain is open. -/
  isOpen : IsOpen U
  /-- It is regular. -/
  isLocalDiffeomorphAt : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ K p
  /-- It is injective. -/
  injOn : InjOn K U
  /-- It lands in the interior. -/
  mem_interior : ∀ p ∈ U, K p ∈ J.interior M
  /-- Off the corner it is in `O`. -/
  mem_iff : ∀ p ∈ U, K p ∈ O ↔ p.2 ≠ ((|p.1.re| : ℝ) : ℂ)

/-- A half of a corner, sheared straight. -/
theorem IsCornerChart.isSheetChart_shear (h : IsCornerChart J O K U) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {S : Set ℝ} (hS : IsOpen S) (hgS : ∀ t ∈ S, g t = |t|) :
    IsSheetChart J O (fun q => K (shearMap g q))
      (shearMap g ⁻¹' U ∩ (fun q : ℂ × ℂ => q.1.re) ⁻¹' S) := by
  refine ⟨(h.isOpen.preimage (contDiff_shearMap hg).continuous).inter
      (hS.preimage (Complex.continuous_re.comp continuous_fst)),
    fun p hp => IsLocalDiffeomorphAt.comp (f := shearMap g) (g := K) _ _
      (isLocalDiffeomorphAt_shearMap hg p) (h.isLocalDiffeomorphAt _ hp.1),
    fun p hp q hq he => injective_shearMap g (h.injOn hp.1 hq.1 he),
    fun p hp => h.mem_interior _ hp.1, fun p hp => ?_⟩
  rw [h.mem_iff _ hp.1]
  simp only [shearMap, hgS _ hp.2, ne_eq, add_eq_right]

/-- The left half of a corner in straight coordinates. -/
theorem IsCornerChart.isSheetChart_left (h : IsCornerChart J O K U) :
    IsSheetChart J O (fun q => K (shearMap (fun t => -t) q))
      (shearMap (fun t => -t) ⁻¹' U ∩ (fun q : ℂ × ℂ => q.1.re) ⁻¹' Iio 0) :=
  h.isSheetChart_shear contDiff_id.neg isOpen_Iio fun _ ht => (abs_of_neg ht).symm

/-- The right half of a corner in straight coordinates. -/
theorem IsCornerChart.isSheetChart_right (h : IsCornerChart J O K U) :
    IsSheetChart J O (fun q => K (shearMap id q))
      (shearMap id ⁻¹' U ∩ (fun q : ℂ × ℂ => q.1.re) ⁻¹' Ioi 0) :=
  h.isSheetChart_shear contDiff_id isOpen_Ioi fun _ ht => (abs_of_pos ht).symm

/-- **Round the corner.**  For all short legs, dual discs on the left leg give meridian discs on
the right one. -/
theorem IsCornerChart.eventually_meridianDiscs (h : IsCornerChart J O K U)
    (h0 : ((0 : ℂ), (0 : ℂ)) ∈ U) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      HasDualDiscs J O (fun q => K (shearMap (fun t => -t) q)) ((-d : ℝ) : ℂ) →
        HasMeridianDiscs J O (fun q => K (shearMap id q)) (d : ℂ) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 h.isOpen _ h0
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with d ⟨hd, hdε⟩ hdual
  have he := Real.exp_pos (-1)
  filter_upwards [hdual, Ioo_mem_nhdsGT (show 0 < min (ε / 8) (d / 2) from
    lt_min (by positivity) (by positivity))] with r ⟨δ, hδ⟩ ⟨hr, hr'⟩
  obtain ⟨hr1, hr2⟩ := lt_min_iff.1 hr'
  set σ := r * Real.exp (-1) with hσ
  have hσ0 : 0 < σ := mul_pos hr he
  have hσr : σ ≤ r := mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.2 (by norm_num))
  set g : ℝ → ℝ := fun t => σ * smoothAbs (t / σ) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const σ))
  have hgl : ∀ t, t ≤ -(σ / 2) → g t = -t := fun t ht => by
    simp only [hgdef, smoothAbs_of_le (show t / σ ≤ -(1 / 2) by rw [div_le_iff₀ hσ0]; linarith)]
    field_simp
  have hgr : ∀ t, σ / 2 ≤ t → g t = t := fun t ht => by
    simp only [hgdef, smoothAbs_of_ge (show 1 / 2 ≤ t / σ by rw [le_div_iff₀ hσ0]; linarith)]
    field_simp
  have hgerr : ∀ t, |g t - (|t|)| < σ := fun t => by
    rcases le_or_gt t (-(σ / 2)) with h1 | h1
    · rw [hgl t h1, abs_of_neg (show t < 0 by linarith)]; simpa
    rcases le_or_gt (σ / 2) t with h2 | h2
    · rw [hgr t h2, abs_of_pos (show 0 < t by linarith)]; simpa
    have h3 : |t| < σ / 2 := abs_lt.2 ⟨h1, h2⟩
    have h4 : g t ≤ |t| := by
      have := mul_le_mul_of_nonneg_left (smoothAbs_le_abs (t / σ)) hσ0.le
      rwa [abs_div, abs_of_pos hσ0, mul_div_cancel₀ _ hσ0.ne'] at this
    have h5 : 0 ≤ g t := mul_nonneg hσ0.le (smoothAbs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.2 h4)]
    linarith
  set G : ℂ × ℂ → M := fun q => K (shearMap g q)
  have hnear : ∀ (x : ℝ) (v : ℂ), ‖v‖ < 1 → |((x : ℂ) + r • v).re - x| ≤ r := fun x v hv => by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.smul_re, smul_eq_mul, add_sub_cancel_left,
      abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ((Complex.abs_re_le_norm v).trans hv.le)
  obtain ⟨δ', hδ'⟩ := exists_pipe_meridian (a := -d) (b := d) (G := G) hr (by linarith)
    (fun t ht w hw1 hw2 => by
      rw [uIcc_of_le (by linarith)] at ht
      have htd : |t| ≤ d := abs_le.2 ⟨ht.1, ht.2⟩
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsh : shearMap g ((t : ℂ), w) = ((t : ℂ), w + (g t : ℂ)) := by simp [shearMap]
      have hgt : |g t| < d + σ := by
        have h1 := abs_lt.1 (hgerr t)
        have := abs_nonneg t
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have hU : shearMap g ((t : ℂ), w) ∈ U := by
        refine hεU ?_
        rw [mem_ball, hsh, dist_eq_norm, Prod.norm_def]
        simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Complex.norm_real, Real.norm_eq_abs]
        refine max_lt (by linarith) ((norm_add_le _ _).trans_lt ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
        nlinarith
      refine ⟨IsLocalDiffeomorphAt.comp (f := shearMap g) (g := K) _ _
        (isLocalDiffeomorphAt_shearMap hg _) (h.isLocalDiffeomorphAt _ hU), ?_⟩
      show K (shearMap g ((t : ℂ), w)) ∈ O
      rw [h.mem_iff _ hU, hsh, Complex.ofReal_re, ne_eq, ← eq_sub_iff_add_eq,
        ← Complex.ofReal_sub]
      intro hw
      rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hw1
      linarith [hgerr t])
    (hδ.congr ⟨1, one_pos, fun y v _ hv => congrArg K (Prod.ext rfl (by
      have h1 := abs_le.1 (hnear (-d) v hv)
      simp only [shearMap, hgl _ (show (((-d : ℝ) : ℂ) + r • v).re ≤ -(σ / 2) by linarith)]))⟩)
  exact ⟨δ', hδ'.congr ⟨1, one_pos, fun y v _ hv => congrArg K (Prod.ext rfl (by
    have h1 := abs_le.1 (hnear d v hv)
    simp only [shearMap, id, hgr _ (show σ / 2 ≤ ((d : ℂ) + r • v).re by linarith)]))⟩⟩

/-- The annuli of all small radii about a segment of the sheet lie in `O`. -/
theorem IsSheetChart.eventually_annuli {a b : ℝ} (h : IsSheetChart J O C U)
    (hseg : ∀ t ∈ uIcc a b, ((t : ℂ), (0 : ℂ)) ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ uIcc a b, ∀ w : ℂ, r * Real.exp (-1) ≤ ‖w‖ →
      ‖w‖ ≤ r * Real.exp 1 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ C ((t : ℂ), w) ∧ C ((t : ℂ), w) ∈ O := by
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ uIcc a b, ((t : ℂ), w) ∈ U :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
      ((by fun_prop : Continuous fun q : ℂ × ℝ => ((q.2 : ℂ), q.1)).continuousAt
        (x := ((0 : ℂ), t))).eventually_mem (h.isOpen.mem_nhds (hseg t ht))
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / Real.exp 1 from div_pos hε (Real.exp_pos _))]
    with r ⟨hr, hr'⟩ t ht w hw1 hw2
  have hU : ((t : ℂ), w) ∈ U :=
    hεU (by rw [dist_zero_right]; exact hw2.trans_lt ((lt_div_iff₀ (Real.exp_pos _)).1 hr')) t ht
  refine ⟨h.isLocalDiffeomorphAt _ hU, (h.mem_iff _ hU).2 fun h0 => ?_⟩
  have : (0 : ℝ) < r * Real.exp (-1) := mul_pos hr (Real.exp_pos _)
  rw [show w = 0 from h0, norm_zero] at hw1
  linarith

/-- **Turning along a flat sheet.**  Meridian discs at one end of a segment of the sheet give dual
discs at the other. -/
theorem HasMeridianDiscs.turn {a b : ℝ} (hab : a ≠ b) (h : IsSheetChart J O C U)
    (hseg : ∀ t ∈ uIcc a b, ((t : ℂ), (0 : ℂ)) ∈ U) (hd : HasMeridianDiscs J O C (a : ℂ)) :
    HasDualDiscs J O C (b : ℂ) := by
  filter_upwards [hd, h.eventually_annuli hseg, self_mem_nhdsWithin] with r ⟨δ, hδ⟩ hann hr
  exact exists_pipe_dual hr hab hann hδ

/-- Dual discs at one end of a segment of the sheet give meridian discs at the other. -/
theorem HasDualDiscs.turn {a b : ℝ} (hab : a ≠ b) (h : IsSheetChart J O C U)
    (hseg : ∀ t ∈ uIcc a b, ((t : ℂ), (0 : ℂ)) ∈ U) (hd : HasDualDiscs J O C (a : ℂ)) :
    HasMeridianDiscs J O C (b : ℂ) := by
  filter_upwards [hd, h.eventually_annuli hseg, self_mem_nhdsWithin] with r ⟨δ, hδ⟩ hann hr
  exact exists_pipe_meridian hr hab hann hδ

/-- Dual discs at a point of a sheet give meridian discs there. -/
theorem HasDualDiscs.hasMeridianDiscs [T2Space M] {z : ℂ} (hd : HasDualDiscs J O C z)
    (h : IsSheetChart J O C U) (hz : (z, (0 : ℂ)) ∈ U) : HasMeridianDiscs J O C z := by
  set L : ℂ × ℂ → ℂ × ℂ := fun q => (z + q.1, q.2) with hL
  have hLd : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L q := fun q =>
    isLocalDiffeomorphAt_of_leftInverse (g := fun p => (p.1 - z, p.2))
      (Eventually.of_forall fun _ => ((contDiff_const.add contDiff_fst).prodMk
        contDiff_snd).contDiffAt) (by fun_prop) (Eventually.of_forall fun p => by simp [hL])
  have hLc : Continuous L := by fun_prop
  have h' : IsSheetChart J O (C ∘ L) (L ⁻¹' U) := ⟨h.isOpen.preimage hLc,
    fun p hp => IsLocalDiffeomorphAt.comp (f := L) (g := C) _ _ (hLd p)
      (h.isLocalDiffeomorphAt _ hp),
    fun p hp q hq he => by simpa [hL, Prod.ext_iff] using h.injOn hp hq he,
    fun p hp => h.mem_interior _ hp, fun p hp => h.mem_iff _ hp⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 h.isOpen _ hz
  have hN : ∀ y ∈ ball (0 : ℂ) ε, (y, (0 : ℂ)) ∈ L ⁻¹' U := fun y hy =>
    hεU (by simpa [hL, dist_eq_norm, Prod.norm_def] using hy)
  have hd' : HasDualDiscs J O (C ∘ L) ((0 : ℝ) : ℂ) := by
    filter_upwards [hd] with c ⟨δ, hδ⟩
    exact ⟨δ, hδ.congr ⟨1, one_pos, fun y v _ _ => by simp [dualGerm, hL]⟩⟩
  have hb : ∀ t ∈ uIcc (0 : ℝ) (ε / 2), (t : ℂ) ∈ ball (0 : ℂ) ε := fun t ht => by
    rw [uIcc_of_le (by positivity)] at ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  have hm := (hd'.turn (by positivity) h' fun t ht => hN _ (hb t ht)).slide h' isOpen_ball
    (convex_ball _ _).isPreconnected hN (hb _ right_mem_uIcc) (mem_ball_self hε)
  filter_upwards [hm] with c ⟨δ, hδ⟩
  exact ⟨δ, hδ.congr ⟨1, one_pos, fun y v _ _ => by simp [meridianGerm, hL]⟩⟩

end DiscEmbedding
