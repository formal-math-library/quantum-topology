/-
Plane sets that diffeomorphisms with small support squeeze into a small disc.
-/
import Canon.Other.Proofs.Lemmas.Analysis.CircleCollar
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscTheorem
import Canon.Lemmas.Schoenflies.Smooth.Presented
import Canon.Lemmas.Schoenflies.Smooth.Push
import Canon.Lemmas.Skein.BandLevelSlide

/-!
# Squeezing plane sets inside an open set

A subset `M` of an open set `N` of the plane is squeezable in `N` when a diffeomorphism of the
plane with compact support in `N` carries it into a round disc whose double lies in `N`.  An
embedding of `N` into the plane then agrees near `M` with a diffeomorphism of the plane: the disc
theorem gives this for the small disc, and the squeeze, carried along the embedding, takes it
back to `M`.  A square attached along its bottom edge keeps a set squeezable: it is pushed down
into a neighbourhood of the edge.

## Main definitions

* `Standardisation.IsSqueezable N M`.

## Main results

* `Standardisation.IsSqueezable.attach_square`: attaching a square along an edge.
* `Standardisation.IsSqueezable.exists_diffeomorph_eventuallyEq`: the embedding extends.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Topology ContDiff Manifold

namespace Standardisation

/-- A compact set of the plane off which a diffeomorphism is the identity. -/
def IsSupported (h : ℂ ≃ₘ[ℝ] ℂ) (N : Set ℂ) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ z ∉ K, h z = z

/-- The set `M` is squeezable in `N`: a diffeomorphism with compact support in `N` carries it
into a round disc whose double lies in `N`. -/
def IsSqueezable (N M : Set ℂ) : Prop :=
  ∃ c ρ, 0 < ρ ∧ ball c (2 * ρ) ⊆ N ∧
    ∃ h : ℂ ≃ₘ[ℝ] ℂ, IsSupported h N ∧ h '' M ⊆ ball c ρ

/-- The real part and the imaginary part give back a point. -/
theorem re_add_im_mul (z : ℂ) : ((z.re : ℝ) : ℂ) + (z.im : ℝ) * I = z := Complex.re_add_im z

/-- A smooth function of the line with positive derivative that is the identity off an interval,
made a motion of the vertical lines that meet a given interval. -/
theorem exists_diffeomorph_vertical {g χ : ℝ → ℝ} {lo hi x₀ x₁ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) (hgid : ∀ t ∉ Icc lo hi, g t = t) (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ t ∉ Icc x₀ x₁, χ t = 0) :
    ∃ h : ℂ ≃ₘ[ℝ] ℂ, (∀ z, (h z).re = z.re) ∧
      (∀ z, (h z).im = z.im + χ z.re * (g z.im - z.im)) ∧
      ∀ z ∉ Icc x₀ x₁ ×ℂ Icc lo hi, h z = z := by
  classical
  set d : ℂ → ℝ := fun z => χ z.re * (g z.im - z.im) with hd
  set f : ℂ → ℂ := fun z => z + (d z : ℂ) * I with hf
  have hdc : ContDiff ℝ ∞ d :=
    (hχ.comp reCLM.contDiff).mul ((hg.comp imCLM.contDiff).sub imCLM.contDiff)
  have hfc : ContDiff ℝ ∞ f :=
    contDiff_id.add ((ofRealCLM.contDiff.comp hdc).mul contDiff_const)
  have hout : ∀ z ∉ Icc x₀ x₁ ×ℂ Icc lo hi, f z = z := by
    intro z hz
    rw [mem_reProdIm, not_and_or] at hz
    rcases hz with hz | hz
    · simp [hf, hd, hχ0 _ hz]
    · simp [hf, hd, hgid _ hz]
  have hinj : ∀ z, Injective (fderiv ℝ f z) := by
    intro z
    set e := fderiv ℝ d z
    have hed : HasFDerivAt f (ContinuousLinearMap.id ℝ ℂ + e.smulRight I) z := by
      have h1 : HasFDerivAt (fun z => ((d z : ℝ) : ℂ) * I) (e.smulRight I) z := by
        simpa only [Complex.real_smul] using
          ((hdc.differentiable (by simp)) z).hasFDerivAt.smul_const I
      exact (hasFDerivAt_id z).add h1
    rw [hed.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp at hre him
    have hv' : v = (v.im : ℝ) • (I : ℂ) := by
      apply Complex.ext <;> simp [hre]
    have heI : e I = χ z.re * (deriv g z.im - 1) := by
      have hline : HasDerivAt (fun t : ℝ => d (z + t • I)) (e I) 0 := by
        have hp : HasDerivAt (fun t : ℝ => z + t • I) I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const I).const_add z
        have hdz : HasFDerivAt d e (z + (0 : ℝ) • I) := by
          simpa using ((hdc.differentiable (by simp)) z).hasFDerivAt
        exact hdz.comp_hasDerivAt (0 : ℝ) hp
      have hgd : HasDerivAt g (deriv g z.im) (z.im + 0) := by
        simpa using (hg.differentiable (by simp) z.im).hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ => χ z.re * (g (z.im + t) - (z.im + t)))
          (χ z.re * (deriv g z.im - 1)) 0 := by
        have h2 := (hasDerivAt_id (0 : ℝ)).const_add z.im
        simpa using ((hgd.comp (0 : ℝ) h2).sub h2).const_mul (χ z.re)
      have h3 : (fun t : ℝ => d (z + t • I)) = fun t : ℝ => χ z.re * (g (z.im + t) - (z.im + t)) :=
        funext fun t => by simp [hd]
      exact hline.unique (h3 ▸ h1)
    have hev : e v = v.im * e I := by
      conv_lhs => rw [hv', map_smul]
      rfl
    rw [hev, heI] at him
    have hpos : 0 < 1 + χ z.re * (deriv g z.im - 1) := by
      obtain ⟨h0, h1⟩ := hχ01 z.re
      rcases h0.lt_or_eq with h0 | h0
      · nlinarith [hg' z.im, mul_pos h0 (hg' z.im)]
      · rw [← h0]
        simp
    have hv0 : v.im = 0 := by
      have hm : v.im * (1 + χ z.re * (deriv g z.im - 1)) = 0 := by linarith
      exact (mul_eq_zero.1 hm).resolve_right hpos.ne'
    exact Complex.ext hre hv0
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := x₀) (b := x₁)).reProdIm
    (isCompact_Icc (a := lo) (b := hi))).isBounded.subset_closedBall 0
  have hbij : Bijective f := Canon.bijective_of_eq_id_outside hfc hinj (R := R) fun z hz =>
    hout z fun h => (not_le.2 hz) (mem_closedBall_zero_iff.1 (hR h))
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_bijective hfc hbij hinj
  exact ⟨Φ, fun z => by simp [hΦ, hf], fun z => by simp [hΦ, hf, hd],
    fun z hz => by rw [hΦ]; exact hout z hz⟩

/-- A diffeomorphism supported in an open set is carried along an embedding of that set. -/
theorem exists_diffeomorph_conj {N : Set ℂ} (hN : IsOpen N) {Φ : ℂ → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ N) (hinj : InjOn Φ N) (hd : ∀ z ∈ N, (fderiv ℝ Φ z).det ≠ 0)
    (h : ℂ ≃ₘ[ℝ] ℂ) (hsupp : IsSupported h N) :
    ∃ h' : ℂ ≃ₘ[ℝ] ℂ, IsSupported h' (Φ '' N) ∧ ∀ z ∈ N, h' (Φ z) = Φ (h z) := by
  obtain ⟨K, hK, hKN, hid⟩ := hsupp
  obtain ⟨Ψ, hΨs, hΨf, hΨ⟩ :=
    Schoenflies.exists_openPartialHomeomorph_of_contDiffOn hN hΦ hinj hd
  set e := Schoenflies.conjChart Ψ h.toHomeomorph with he
  have hes := Schoenflies.isSmoothPartial_conjChart Ψ h.toHomeomorph hΨ
    h.contDiff h.symm.contDiff
  have hmaps : ∀ z ∈ K, h z ∈ K := fun z hz => by
    by_contra hn
    have e : h z = z := h.injective (hid _ hn)
    rw [e] at hn
    exact hn hz
  have hmem : ∀ z ∈ N, h z ∈ N := fun z hz => by
    by_cases hzK : z ∈ K
    · exact hKN (hmaps z hzK)
    · rwa [hid z hzK]
  have himg : IsCompact (Φ '' K) := hK.image_of_continuousOn (hΦ.continuousOn.mono hKN)
  have hsrc : ∀ z ∈ N, Φ z ∈ e.source ∧ e (Φ z) = Φ (h z) := by
    intro z hz
    have hz' : z ∈ Ψ.source := hΨs ▸ hz
    have hl : Ψ.symm (Φ z) = z := hΨf ▸ Ψ.left_inv hz'
    refine ⟨Schoenflies.mem_conjChart_source _ _ |>.2 ⟨hΨf ▸ Ψ.map_source hz', ?_⟩, ?_⟩
    · rw [hl, hΨs]
      exact hmem z hz
    · rw [he, Schoenflies.conjChart_apply, hl, hΨf]
      rfl
  have hpre : ∀ z ∈ N, h.symm z ∈ N := fun z hz => by
    by_cases hzK : h.symm z ∈ K
    · exact hKN hzK
    · rwa [show h.symm z = z by simpa using (hid _ hzK).symm]
  have htgt : Φ '' K ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hs, hv⟩ := hsrc (h.symm z) (hpre z (hKN hz))
    have := e.map_source hs
    rwa [hv, h.apply_symm_apply] at this
  obtain ⟨σ, hσ, hσ', hσe, hσid, -⟩ := Schoenflies.exists_diffeo_of_eq_id_off e hes
    himg.isClosed (by rintro _ ⟨z, hz, rfl⟩; exact (hsrc z (hKN hz)).1) htgt
    (by rintro _ ⟨z, hz, rfl⟩
        exact ⟨h z, hmaps z hz, ((hsrc z (hKN hz)).2).symm⟩)
    fun y hy hyK => by
      obtain ⟨hyt, -⟩ := (Schoenflies.mem_conjChart_source _ _).1 hy
      have hzs : Ψ.symm y ∈ N := hΨs ▸ Ψ.map_target hyt
      have hzy : Φ (Ψ.symm y) = y := hΨf ▸ Ψ.right_inv hyt
      rw [← hzy, (hsrc _ hzs).2, hid _ fun hk => hyK ⟨_, hk, hzy⟩]
  refine ⟨⟨σ.toEquiv, hσ.contMDiff, hσ'.contMDiff⟩,
    ⟨Φ '' K, himg, image_mono hKN, hσid⟩, fun z hz => ?_⟩
  exact (hσe _ (hsrc z hz).1).trans (hsrc z hz).2

/-- A composite of supported diffeomorphisms is supported. -/
theorem IsSupported.trans {h₁ h₂ : ℂ ≃ₘ[ℝ] ℂ} {N : Set ℂ} (h1 : IsSupported h₁ N)
    (h2 : IsSupported h₂ N) : IsSupported (h₁.trans h₂) N := by
  obtain ⟨K₁, hK₁, hKN₁, hid₁⟩ := h1
  obtain ⟨K₂, hK₂, hKN₂, hid₂⟩ := h2
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset hKN₁ hKN₂, fun z hz => ?_⟩
  simp only [mem_union, not_or] at hz
  simp [hid₁ z hz.1, hid₂ z hz.2]

/-- A diffeomorphism supported in a set is supported in a larger one. -/
theorem IsSupported.mono {h : ℂ ≃ₘ[ℝ] ℂ} {N N' : Set ℂ} (h1 : IsSupported h N) (hN : N ⊆ N') :
    IsSupported h N' :=
  let ⟨K, hK, hKN, hid⟩ := h1
  ⟨K, hK, hKN.trans hN, hid⟩

/-- A diffeomorphism that squeezes `M` first and then moves it inside gives a squeeze. -/
theorem IsSqueezable.of_image {N M M' : Set ℂ} (hM : IsSqueezable N M)
    (h : ℂ ≃ₘ[ℝ] ℂ) (hh : IsSupported h N)
    (himg : ∀ V, IsOpen V → M ⊆ V → h '' M' ⊆ V) : IsSqueezable N M' := by
  obtain ⟨c, ρ, hρ, hball, h₀, hh₀, hM₀⟩ := hM
  refine ⟨c, ρ, hρ, hball, h.trans h₀, hh.trans hh₀, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact himg (h₀ ⁻¹' ball c ρ) (isOpen_ball.preimage h₀.continuous)
    (fun w hw => hM₀ ⟨w, hw, rfl⟩) ⟨z, hz, rfl⟩

/-- **Attaching a square.**  A chart of a neighbourhood of the square `[-1, 1]²` in which a
squeezable set contains the bottom edge and lies below it keeps it squeezable with the square. -/
theorem IsSqueezable.attach_square {N M : Set ℂ} (hM : IsSqueezable N M) {O : Set ℂ}
    (hO : IsOpen O) (hQ : Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 ⊆ O) {c : ℂ → ℂ}
    (hc : ContDiffOn ℝ ∞ c O) (hci : InjOn c O) (hcd : ∀ z ∈ O, (fderiv ℝ c z).det ≠ 0)
    (hcN : c '' O ⊆ N) (hbot : ∀ x ∈ Icc (-1 : ℝ) 1, c (x + ((-1 : ℝ) : ℂ) * I) ∈ M)
    (hbelow : ∀ z ∈ O, c z ∈ M → z.im ≤ -1) :
    IsSqueezable N (M ∪ c '' (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1)) := by
  obtain ⟨cc, ρ, hρ, hball, h₀, hh₀, hM₀⟩ := hM
  set V := h₀ ⁻¹' ball cc ρ with hV
  have hVo : IsOpen V := isOpen_ball.preimage h₀.continuous
  have hMV : M ⊆ V := fun w hw => hM₀ ⟨w, hw, rfl⟩
  obtain ⟨ν, hν, hνO⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_thickening_subset_open hO hQ
  have hbox : Icc (-1 - ν / 4) (1 + ν / 4) ×ℂ Icc (-1 - ν / 4) (1 + ν / 4) ⊆ O := by
    intro z hz
    rw [mem_reProdIm] at hz
    have hcl : ∀ t ∈ Icc (-1 - ν / 4) (1 + ν / 4),
        ∃ t' ∈ Icc (-1 : ℝ) 1, |t - t'| ≤ ν / 4 := fun t ⟨h1, h2⟩ => by
      rcases le_total t (-1) with h | h
      · exact ⟨-1, by norm_num, by rw [abs_le]; constructor <;> linarith⟩
      rcases le_total t 1 with h' | h'
      · exact ⟨t, ⟨h, h'⟩, by rw [sub_self, abs_zero]; linarith⟩
      · exact ⟨1, by norm_num, by rw [abs_le]; constructor <;> linarith⟩
    obtain ⟨x, hx, hx'⟩ := hcl _ hz.1
    obtain ⟨y, hy, hy'⟩ := hcl _ hz.2
    refine hνO (mem_thickening_iff.2 ⟨(x : ℂ) + (y : ℂ) * I, ?_, ?_⟩)
    · rw [mem_reProdIm]
      simpa using ⟨hx, hy⟩
    · rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp
      linarith
  set e : Set ℂ := O ∩ c ⁻¹' V with he
  have heo : IsOpen e := hc.continuousOn.isOpen_inter_preimage hO hVo
  have hedge : Icc (-1 : ℝ) 1 ×ℂ ({-1} : Set ℝ) ⊆ e := by
    intro z hz
    rw [mem_reProdIm, mem_singleton_iff] at hz
    have hzO : z ∈ O := hQ (mem_reProdIm.2 ⟨hz.1, by rw [hz.2]; norm_num⟩)
    refine ⟨hzO, hMV ?_⟩
    have := hbot _ hz.1
    rwa [← hz.2, re_add_im_mul] at this
  obtain ⟨δ, hδ, hδe⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).reProdIm
    isCompact_singleton).exists_thickening_subset_open heo hedge
  set δ₁ := min (δ / 2) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (half_pos hδ) one_pos
  -- push the lines down
  obtain ⟨m, hm⟩ : ∃ m, m = ν / 8 := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀, hg₀d, hg₀id, hg₀v⟩ := Skein.LevelSlide.exists_contDiff_deriv_pos_eq_id
    (a := 1 - m) (c := -1 + δ₁ - m) (r := 1 + ν / 8) (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith [min_le_right (δ / 2) (1 : ℝ)])
  set g : ℝ → ℝ := fun t => m + g₀ (t - m)
  obtain ⟨χ, hχ, hχ1, hχ0, hχ01⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, χ t = 1) ∧ (∀ t ∉ Icc (-1 - ν / 4) (1 + ν / 4), χ t = 0) ∧
      ∀ t, χ t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨fun t => Real.smoothTransition ((t + (1 + ν / 4)) / (ν / 4)) *
      Real.smoothTransition (((1 + ν / 4) - t) / (ν / 4)), ?_, fun t ht => ?_, fun t ht => ?_,
      fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)⟩⟩
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
    · dsimp only
      rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
        rw [le_div_iff₀ (by positivity)] <;> linarith [ht.1, ht.2]
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      dsimp only
      rcases ht with ht | ht
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (a := 1 + ν / 4 - t) (by linarith) (by positivity)),
          mul_zero]
  have hgsm : ContDiff ℝ ∞ g := contDiff_const.add (hg₀.comp (contDiff_id.sub contDiff_const))
  have hgd : ∀ t, HasDerivAt g (deriv g₀ (t - m)) t := fun t => by
    simpa [g] using ((hg₀.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const m)).const_add m
  have hgid : ∀ t, t ≤ -1 ∨ 1 + ν / 4 ≤ t → g t = t := fun t ht => by
    have : g₀ (t - m) = t - m := hg₀id _ (by
      rcases ht with ht | ht
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith)))
    simp [g, this]
  obtain ⟨h, hre, him, hid⟩ := exists_diffeomorph_vertical (lo := -1) (hi := 1 + ν / 4) hgsm
    (fun t => (hgd t).deriv ▸ hg₀d _)
    (fun t ht => hgid t (by rw [mem_Icc, not_and_or, not_le, not_le] at ht
                            rcases ht with ht | ht
                            · exact Or.inl ht.le
                            · exact Or.inr ht.le))
    hχ hχ01 hχ0
  have hsupp : IsSupported h O := ⟨_, isCompact_Icc.reProdIm isCompact_Icc,
    (reProdIm_subset_iff.2 (prod_mono le_rfl (Icc_subset_Icc (by linarith) le_rfl))).trans hbox,
    hid⟩
  obtain ⟨h', hh', hconj⟩ := exists_diffeomorph_conj hO hc hci hcd h hsupp
  obtain ⟨K', hK', hK'O, hid'⟩ := hh'
  refine ⟨cc, ρ, hρ, hball, h'.trans h₀,
    IsSupported.trans ⟨K', hK', hK'O.trans hcN, hid'⟩ hh₀, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  show h' w ∈ V
  rcases hw with hw | ⟨z, hz, rfl⟩
  · by_cases hwO : w ∈ c '' O
    · obtain ⟨z, hz, rfl⟩ := hwO
      rw [hconj z hz, show h z = z from Complex.ext (hre z)
        (by rw [him, hgid _ (Or.inl (hbelow z hz hw))]; ring)]
      exact hMV hw
    · rw [hid' w fun hk => hwO (hK'O hk)]
      exact hMV hw
  · have hzO : z ∈ O := hQ hz
    rw [mem_reProdIm] at hz
    rw [hconj z hzO]
    have hgle : g z.im ≤ -1 + δ₁ := by
      have hmono : StrictMono g := strictMono_of_deriv_pos fun t => (hgd t).deriv ▸ hg₀d _
      have h1 : g 1 = -1 + δ₁ := by simp [g, hg₀v]
      exact h1 ▸ hmono.monotone hz.2.2
    have hgge : -1 ≤ g z.im := by
      have hmono : StrictMono g := strictMono_of_deriv_pos fun t => (hgd t).deriv ▸ hg₀d _
      exact (hgid _ (Or.inl le_rfl)) ▸ hmono.monotone hz.2.1
    refine (hδe (mem_thickening_iff.2 ⟨z.re + ((-1 : ℝ) : ℂ) * I, ?_, ?_⟩)).2
    · rw [mem_reProdIm]
      simpa using hz.1
    · have e1 : (h z).im = g z.im := by
        rw [him, hχ1 _ hz.1]
        ring
      have e2 : h z - (z.re + ((-1 : ℝ) : ℂ) * I) = ((g z.im + 1 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hre, e1]
      rw [Complex.dist_eq, e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith [min_le_left (δ / 2) (1 : ℝ)]

/-- **An embedding extends from a squeezable set.**  An embedding of an open set `N` agrees near
a squeezable subset with a diffeomorphism of the plane. -/
theorem IsSqueezable.exists_diffeomorph_eventuallyEq {N M : Set ℂ} (hM : IsSqueezable N M)
    (hN : IsOpen N) (hMN : M ⊆ N) {Φ : ℂ → ℂ} (hΦ : ContDiffOn ℝ ∞ Φ N) (hinj : InjOn Φ N)
    (hd : ∀ z ∈ N, (fderiv ℝ Φ z).det ≠ 0) :
    ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, ∃ O, IsOpen O ∧ M ⊆ O ∧ EqOn Ψ Φ O := by
  obtain ⟨c, ρ, hρ, hball, h, hh, hhM⟩ := hM
  obtain ⟨h', -, hconj⟩ := exists_diffeomorph_conj hN hΦ hinj hd h hh
  have hmap : ∀ v ∈ ball (0 : ℂ) (2 * ρ), v + c ∈ N := fun v hv =>
    hball (by simpa [mem_ball, dist_eq_norm] using hv)
  have hdiff : ∀ v ∈ ball (0 : ℂ) (2 * ρ), HasFDerivAt (fun v => Φ (v + c))
      (fderiv ℝ Φ (v + c)) v := fun v hv => by
    exact ((hΦ.contDiffAt (hN.mem_nhds (hmap v hv))).differentiableAt
      (by simp)).hasFDerivAt.comp v ((hasFDerivAt_id v).add_const c)
  obtain ⟨J, hJ⟩ := Canon.PlaneCurves.exists_diffeomorph_eqOn_disc (g := fun v => Φ (v + c))
    (r := ρ) (R := 2 * ρ) hρ (by linarith)
    (hΦ.comp (contDiff_id.add contDiff_const).contDiffOn hmap)
    (fun v hv v' hv' he => add_right_cancel (hinj (hmap v hv) (hmap v' hv') he))
    (fun v hv => by
      rw [(hdiff v hv).fderiv]
      exact ((fderiv ℝ Φ (v + c)).toContinuousLinearEquivOfDetNeZero
        (hd _ (hmap v hv))).injective)
  let τ : ℂ ≃ₘ[ℝ] ℂ :=
    ⟨Equiv.addRight (-c), (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  refine ⟨((h.trans τ).trans J).trans h'.symm, N ∩ h ⁻¹' ball c ρ,
    hN.inter (isOpen_ball.preimage h.continuous),
    fun z hz => ⟨hMN hz, hhM ⟨z, hz, rfl⟩⟩, fun z hz => ?_⟩
  obtain ⟨hzN, hzb⟩ := hz
  have hτ : τ (h z) = h z - c := (sub_eq_add_neg _ _).symm
  show h'.symm (J (τ (h z))) = Φ z
  rw [hτ, hJ (by simpa [mem_ball, mem_closedBall, dist_eq_norm] using (mem_ball.1 hzb).le)]
  simp only [sub_add_cancel]
  rw [← hconj z hzN, h'.symm_apply_apply]

/-- A round disc whose double lies in the open set is squeezable. -/
theorem isSqueezable_ball {N : Set ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball c (2 * ρ) ⊆ N) :
    IsSqueezable N (ball c ρ) :=
  ⟨c, ρ, hρ, hball, Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞,
    ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, by simp⟩

/-- A part of a squeezable set is squeezable. -/
theorem IsSqueezable.mono {N M M' : Set ℂ} (hM : IsSqueezable N M) (hsub : M' ⊆ M) :
    IsSqueezable N M' :=
  let ⟨c, ρ, hρ, hball, h, hh, hhM⟩ := hM
  ⟨c, ρ, hρ, hball, h, hh, (image_mono hsub).trans hhM⟩

end Standardisation
