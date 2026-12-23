/-
The strings of a stretched window are the string link with the heights changed.
-/
import Canon.Lemmas.Aarhus.Closure.Behind.Collar
import Canon.Lemmas.Aarhus.Closure.Behind.Window
import Canon.Lemmas.Aarhus.Closure.Unique

/-!
# The strings in a stretched window

The window `[-1/5, 1/5]` of a closure behind the strings is stretched to the box of the string
link. There the strings are those of the link with the heights changed, and their heights fall
near both faces, so that they form a fixed-end isotopic string link.

* `Aarhus.Closure.stretched`: the change of height.
* `Aarhus.Closure.deriv_arcHeight_neg_of_beyond`: a string falls beyond all its critical levels.
* `Aarhus.Closure.fixedEndIsotopic_of_windows`: the isotopy of string links.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

open Kontsevich Kontsevich.Milnor Kontsevich.Closing

variable {m : ℕ}

/-- The point with the height stretched from the window `[-1/5, 1/5]` to `[0, h]`. -/
def stretched (h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (q.1, q.2.1, 5 * h / 2 * (q.2.2 + 1 / 5))

/-- A string falls at the heights beyond all critical levels of its picture. -/
theorem deriv_arcHeight_neg_of_beyond {T : TangleB m 0} {M : StringPicture m} {q : Fin m → ℂ}
    {a b : Fin M.c → ℝ} (hT : M.PresentsBy T a b) (hM : M.IsMorseLike T.height q) (i : Fin m)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hz : (∀ x, M.IsTip x → M.tipLevel x < T.arcHeight i r) ∨
      ∀ x, M.IsTip x → T.arcHeight i r < M.tipLevel x) : deriv (T.arcHeight i) r < 0 := by
  obtain ⟨e, rfl, hre | ⟨he, rfl⟩⟩ := hT.exists_mem_Ioo_or_tip hM.strand_surj i hr
  · cases hu : M.up e
    · exact hT.deriv_arcHeight_neg hu hre
    exfalso
    have hal := hT.alive_arcHeight hre
    rcases hz with hz | hz
    · have := hz e (hM.isTip_of_up hu)
      rw [StringPicture.tipLevel_eq_hi M hu] at this
      exact this.not_gt hal.2
    · obtain ⟨f, hf, rfl⟩ := StringPicture.exists_isTip_of_not_isFirst (hM.not_isFirst_of_up hu)
      have hf' : M.up f = false := by
        have := hM.up_next f hf
        rw [hu] at this
        simpa using this.symm
      have := hz f hf
      rw [StringPicture.tipLevel_eq_lo M hf', ← hM.lo_next f hf hf'] at this
      exact this.not_gt hal.1
  · exfalso
    have hu := hT.up e
    have hlev : T.arcHeight (M.strand e) (b e) = M.tipLevel e := by
      cases hup : M.up e
      · rw [StringPicture.tipLevel_eq_lo M hup, hT.lo e,
          min_eq_right (not_lt.1 fun h' => Bool.false_ne_true (hup.symm.trans (hu.2 h')))]
      · rw [StringPicture.tipLevel_eq_hi M hup, hT.hi e, max_eq_right (hu.1 hup).le]
    rw [hlev] at hz
    exact hz.elim (fun h' => (h' e he).false) fun h' => (h' e he).false

/-- The window level is monotone. -/
theorem windowLevel_le_windowLevel {h y y' : ℝ} (hh : 0 < h) (hy : y ∈ Icc 0 h)
    (hy' : y' ∈ Icc 0 h) (hyy : y ≤ y') : windowLevel h y ≤ windowLevel h y' :=
  not_lt.1 fun hlt => hyy.not_gt <| by
    have := (lt_windowLevel_iff hh hy (windowLevel_mem hy')).1 hlt
    rwa [squash_windowLevel hy'] at this

/-- **The strings of the stretched windows.** Curves that run along the stretched windows of a
closure behind the strings of a string link give, between the marks of a normal picture, a string
link fixed-end isotopic to it. -/
theorem fixedEndIsotopic_of_windows {T : TangleB m 0} {p : Fin m → ℝ} {M : StringPicture m}
    {S δ : ℝ} {γ γ' : Fin m → ℝ → ℝ × ℝ × ℝ} {a b τ₁ τ₂ : Fin m → ℝ}
    (hp : T.IsStringLink p) (hMT : M.Presents T)
    (hM : M.IsMorseLike T.height fun i => (p i : ℂ))
    (hW : ∀ i, IsWindow T p M i S (γ i) (a i) (b i) (τ₁ i) (τ₂ i))
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) {φ : Fin m → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφd : ∀ i t, 0 < deriv (φ i) t) (hφa : ∀ i, φ i 0 = a i) (hφb : ∀ i, φ i π = b i)
    (hN : IsNormal p T.height δ γ')
    (he : ∀ i, EqOn (γ' i) (fun t => stretched T.height (γ i (φ i t))) (Icc 0 π)) :
    T.FixedEndIsotopic hN.picture.tangle := by
  obtain ⟨aT, bT, hT⟩ := StringPicture.presents_iff.1 hMT
  have hh := T.height_pos
  have hP := hN.picture
  have hπ := Real.pi_pos
  set c : ℝ := 5 * T.height / 2 with hc
  have hcp : 0 < c := by positivity
  obtain ⟨ρ, hρ, hsep, -⟩ := exists_spacing hP.inj hP.mem
  -- the collars
  obtain ⟨e, ⟨⟨he2, hetip⟩, henear⟩, he0⟩ : ∃ e : ℝ, ((2 * e < T.height ∧
      ∀ x, M.IsTip x → e < M.tipLevel x ∧ M.tipLevel x < T.height - e) ∧
      ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, T.arcHeight i r ∈ Ioo e (T.height - e) ∨
        |(T.arc i r).1 - p i| < ρ) ∧ 0 < e := by
    have hev : ∀ᶠ e in 𝓝 (0 : ℝ), (2 * e < T.height ∧
        ∀ x, M.IsTip x → e < M.tipLevel x ∧ M.tipLevel x < T.height - e) ∧
        ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, T.arcHeight i r ∈ Ioo e (T.height - e) ∨
          |(T.arc i r).1 - p i| < ρ := by
      refine (((continuous_const.mul continuous_id).continuousAt.eventually_lt_const
        (by simpa using hh)).and (eventually_all.2 fun x => ?_)).and (eventually_all.2 fun i =>
          isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_)
      · by_cases hx : M.IsTip x
        · have := hM.tipLevel_mem x hx
          filter_upwards [eventually_lt_nhds this.1, eventually_lt_nhds (sub_pos.2 this.2)]
            with e h1 h2 _
          exact ⟨h1, by linarith⟩
        · exact Eventually.of_forall fun _ h' => absurd h' hx
      · have hx := continuous_fst.comp (T.arc_contDiff i).continuous
        have hz : Continuous (T.arcHeight i) :=
          continuous_snd.comp (continuous_snd.comp (T.arc_contDiff i).continuous)
        have hopen : IsOpen {q : ℝ × ℝ | T.arcHeight i q.2 ∈ Ioo q.1 (T.height - q.1) ∨
            |(T.arc i q.2).1 - p i| < ρ} :=
          ((isOpen_lt continuous_fst (hz.comp continuous_snd)).inter
            (isOpen_lt (hz.comp continuous_snd) (continuous_const.sub continuous_fst))).union
            (isOpen_lt ((hx.comp continuous_snd).sub continuous_const).abs continuous_const)
        refine hopen.mem_nhds (show _ ∨ _ from ?_)
        rcases hr.1.eq_or_lt with rfl | h0
        · exact Or.inr (by simpa [(hp.2 i).1] using hρ)
        rcases hr.2.eq_or_lt with rfl | h1
        · exact Or.inr (by simpa [(hp.2 i).2] using hρ)
        obtain ⟨-, -, -, -, h5, h6⟩ := T.arc_mem_openBox i r ⟨h0, h1⟩
        exact Or.inl ⟨h5, by simpa [TangleB.arcHeight] using h6⟩
    exact ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      self_mem_nhdsWithin).exists
  have hlo : e ∈ Ioo 0 T.height := ⟨he0, by linarith⟩
  have hhi : T.height - e ∈ Ioo 0 T.height := ⟨by linarith, by linarith⟩
  -- the change of height
  set u : ℝ → ℝ := fun y => c * (windowLevel T.height y + 1 / 5) with hu
  have hwl : ∀ {y}, y ∈ Icc e (T.height - e) → windowLevel T.height y ∈
      Icc (windowLevel T.height e) (windowLevel T.height (T.height - e)) := fun {y} hy =>
    have hy' : y ∈ Icc 0 T.height := ⟨he0.le.trans hy.1, by linarith [hy.2]⟩
    ⟨windowLevel_le_windowLevel hh (Ioo_subset_Icc_self hlo) hy' hy.1,
      windowLevel_le_windowLevel hh hy' (Ioo_subset_Icc_self hhi) hy.2⟩
  have huI : u e ≤ u (T.height - e) := mul_le_mul_of_nonneg_left
    (by linarith [(hwl ⟨le_rfl, by linarith⟩).2]) hcp.le
  obtain ⟨g, hg, hge⟩ := TangleB.IsIncrDiffeo.exists_extension huI isOpen_univ (subset_univ _)
    (f := fun z => squash T.height (z / c - 1 / 5))
    ((contDiff_squash _).comp ((contDiff_id.div_const c).sub contDiff_const)).contDiffOn
    fun z hz => by
      have hmem : z / c - 1 / 5 ∈ Ioo (-1 / 6 : ℝ) (1 / 6) := by
        simp only [hu] at hz
        have h1 := (windowLevel_mem_Ioo hlo).1
        have h2 := (windowLevel_mem_Ioo hhi).2
        have h3 : windowLevel T.height e + 1 / 5 ≤ z / c := by
          rw [le_div_iff₀ hcp]; linarith [hz.1]
        have h4 : z / c ≤ windowLevel T.height (T.height - e) + 1 / 5 := by
          rw [div_le_iff₀ hcp]; linarith [hz.2]
        constructor <;> linarith
      have hd : HasDerivAt (fun z => squash T.height (z / c - 1 / 5))
          (deriv (squash T.height) (z / c - 1 / 5) * (1 / c)) z :=
        (((contDiff_squash _).differentiable (by simp)) _).hasDerivAt.comp z
          (((hasDerivAt_id' z).div_const c).sub_const _)
      rw [hd.deriv]
      exact mul_pos (deriv_squash_pos hh hmem) (one_div_pos.2 hcp)
  set W : ℝ → ℝ := invFun g with hWdef
  have hWu : ∀ {y}, y ∈ Icc e (T.height - e) → W y = u y := fun {y} hy => by
    have hmem : u y ∈ Icc (u e) (u (T.height - e)) :=
      ⟨mul_le_mul_of_nonneg_left (by linarith [(hwl hy).1]) hcp.le,
        mul_le_mul_of_nonneg_left (by linarith [(hwl hy).2]) hcp.le⟩
    have e1 : g (u y) = y := by
      rw [hge hmem]
      show squash T.height (u y / c - 1 / 5) = y
      rw [show u y / c - 1 / 5 = windowLevel T.height y by simp only [hu]; field_simp; ring,
        squash_windowLevel ⟨he0.le.trans hy.1, by linarith [hy.2]⟩]
    rw [hWdef]
    conv_lhs => rw [← e1]
    exact hg.invFun_apply _
  -- the strings of the picture
  have harc : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1,
      hN.picture.tangle.arc i r = stretched T.height (γ i (φ i (π * r))) := fun i r hr => by
    rw [hN.tangle_arc]
    exact he i ⟨mul_nonneg hπ.le hr.1, mul_le_of_le_one_right hπ.le hr.2⟩
  have hmap : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, φ i (π * r) ∈ Icc (a i) (b i) := fun i r hr =>
    have hm := (strictMono_of_deriv_pos (hφd i)).monotone
    ⟨hφa i ▸ hm (mul_nonneg hπ.le hr.1), hφb i ▸ hm (mul_le_of_le_one_right hπ.le hr.2)⟩
  have hbeyond : ∀ i, ∀ t ∈ Icc (a i) (b i),
      W (T.height - e) ≤ c * (height (γ i) t + 1 / 5) ∨
        c * (height (γ i) t + 1 / 5) ≤ W e →
      (T.height - e ≤ squash T.height (height (γ i) t) ∨
        squash T.height (height (γ i) t) ≤ e) := by
    intro i t _ hcase
    rw [hWu ⟨by linarith, le_rfl⟩, hWu ⟨le_rfl, by linarith⟩] at hcase
    rcases hcase with h' | h'
    · refine Or.inl ?_
      have := monotone_squash hh.le
        (show windowLevel T.height (T.height - e) ≤ height (γ i) t by
          linarith [le_of_mul_le_mul_left h' hcp])
      rwa [squash_windowLevel (Ioo_subset_Icc_self hhi)] at this
    · refine Or.inr ?_
      have := monotone_squash hh.le
        (show height (γ i) t ≤ windowLevel T.height e by
          linarith [le_of_mul_le_mul_left h' hcp])
      rwa [squash_windowLevel (Ioo_subset_Icc_self hlo)] at this
  have hheight : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, hN.picture.tangle.arcHeight i r =
      c * (height (γ i) (φ i (π * r)) + 1 / 5) := fun i r hr => by
    rw [TangleB.arcHeight, harc i r hr]
    rfl
  refine fixedEndIsotopic_of_collars (lo := e) (hi := T.height - e) (ρ := ρ) (W := W) hp
    hp.1.symm rfl (fun i => (hP.tangle_arc_zero i).trans (hp.2 i).1.symm)
    (fun i => (hP.tangle_arc_one i).trans (hp.2 i).2.symm) he0 (by linarith) hhi.2 hg.invFun
    ?_ ?_ (fun i r hr hz => deriv_arcHeight_neg_of_beyond hT hM i hr (hz.imp
      (fun h' x hx => (hetip x hx).2.trans_le h') fun h' x hx => h'.trans_lt (hetip x hx).1))
    (fun i r hr hz => ?_) (fun i r hr hz => ?_) hsep
    (fun i r hr hz => ((henear i r hr).resolve_left fun h' => by
      rcases hz with hz | hz <;> linarith [h'.1, h'.2]).le)
    fun i r hr hz => ?_
  · rw [hWu ⟨le_rfl, by linarith⟩]
    exact mul_pos hcp (by linarith [(windowLevel_mem_Ioo hlo).1])
  · rw [hWu ⟨by linarith, le_rfl⟩]
    have := mul_lt_mul_of_pos_left
      (show windowLevel T.height (T.height - e) + 1 / 5 < 2 / 5 by
        linarith [(windowLevel_mem_Ioo hhi).2]) hcp
    simp only [hu]
    linarith
  · rw [hheight i r hr] at hz
    have hneg : deriv (height (γ i)) (φ i (π * r)) < 0 := by
      refine (hW i).steep _ (hmap i r hr) ?_
      exact (hbeyond i _ (hmap i r hr) hz).imp (fun h' x hx => (hetip x hx).2.trans_le h')
        fun h' x hx => h'.trans_lt (hetip x hx).1
    have hd : HasDerivAt (fun r => c * (height (γ i) (φ i (π * r)) + 1 / 5))
        (c * (deriv (height (γ i)) (φ i (π * r)) * (deriv (φ i) (π * r) * π))) r :=
      (((((contDiff_height (hγ i)).differentiable (by simp)) _).hasDerivAt.comp r
        ((((hφ i).differentiable (by simp)) _).hasDerivAt.comp r
          (((hasDerivAt_id' r).const_mul π).congr_deriv (mul_one _)))).add_const _).const_mul c
    rw [deriv_eq_of_eqOn_Icc zero_lt_one hr
      ((TangleB.contDiff_arcHeight hN.picture.tangle i).differentiable (by simp) r)
      hd.differentiableAt (hheight i), hd.deriv]
    exact mul_neg_of_pos_of_neg hcp (mul_neg_of_neg_of_pos hneg (mul_pos (hφd i _) hπ))
  · obtain ⟨t, ht, het⟩ := (hW i).image.symm.subset (mem_image_of_mem _ hr)
    have hzt : squash T.height (height (γ i) t) = T.arcHeight i r :=
      congrArg (fun q => q.2.2) het
    have hI : height (γ i) t ∈ Ioo (-1 / 6 : ℝ) (1 / 6) := by
      constructor <;> refine not_le.1 fun h' => ?_
      · rw [squash_of_le _ h'] at hzt; linarith [hz.1]
      · rw [squash_of_ge _ h'] at hzt; linarith [hz.2]
    have hwt : windowLevel T.height (T.arcHeight i r) = height (γ i) t := by
      have hmem : T.arcHeight i r ∈ Icc 0 T.height :=
        ⟨he0.le.trans hz.1, by linarith [hz.2]⟩
      exact (strictMonoOn_squash hh).injOn (windowLevel_mem hmem) (Ioo_subset_Icc_self hI)
        ((squash_windowLevel hmem).trans hzt.symm)
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hπ.le (hφ i).continuous.continuousOn
      (show t ∈ Icc (φ i 0) (φ i π) by rw [hφa, hφb]; exact ht)
    have hs' : s / π ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hπ.le, (div_le_one hπ).2 hs.2⟩
    refine ⟨s / π, hs', ?_⟩
    rw [harc i _ hs', mul_div_cancel₀ _ hπ.ne', hst, hWu hz]
    simp only [hu, hwt, stretched]
    rw [← het]
    rfl
  · rw [hheight i r hr] at hz
    obtain ⟨r', hr', her⟩ := (hW i).image.subset (mem_image_of_mem _ (hmap i r hr))
    have hx : (T.arc i r').1 = (hN.picture.tangle.arc i r).1 := by rw [her, harc i r hr]; rfl
    have hzr : T.arcHeight i r' = squash T.height (height (γ i) (φ i (π * r))) :=
      congrArg (fun q => q.2.2) her
    rw [← hx]
    refine ((henear i r' hr').resolve_left fun h' => ?_).le
    rw [hzr] at h'
    rcases hbeyond i _ (hmap i r hr) hz with h'' | h'' <;> linarith [h'.1, h'.2]

end Aarhus.Closure

end
