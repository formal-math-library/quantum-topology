import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Operations

/-!
# Products of labelled tangles in the standard box

Jones multiplies labelled planar tangles by putting one above the other. For tangles that belong to
lists of slices these are put one after the other.

## Main results

* `Checks.BoxTangle.IsProduct.isotopic`: products of isotopic tangles are isotopic.
* `Checks.BoxTangle.HasWord.product`: the list of slices of a product.
-/

open Set Metric Filter Topology PlanarAlgebra LabelledBoxTangle FurtherNotions.PlanarIsotopy
open ShadedPlanar (discs Slice)
open Checks.LabelledTangle
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T₁ T₂ T T₁' T₂' T' : LabelledBoxTangle L k} {ι ι₁ ι₂ : Type}
  {f₁ : ι₁ → Sigma L} {f₂ : ι₂ → Sigma L} {c₁ : ι₁ → ℂ ≃ₜ ℂ} {c₂ : ι₂ → ℂ ≃ₜ ℂ} {A₁ A₂ : Set ℂ}
  {p q ψ : ℂ ≃ₜ ℂ} {m : ι → ℕ} {S : Set ℂ} {v : ι → ℂ} {x : List (Slice ι)} {a b s t : ℝ}
  {w₁ w₂ : List (PlanarAlgebraB.Slice L)}

/-! ### The two halves of the standard box -/

/-- The plane is made half as high. -/
theorem exists_halve (b : ℝ) :
    ∃ p : ℂ ≃ₜ ℂ, IsOrientedDiffeo p ∧ ∀ z, p z = ⟨z.re, (z.im + b) / 2⟩ := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (⟨z.re, (z.im + b) / 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk
      ((Complex.imCLM.contDiff.add contDiff_const).div_const 2))
  refine exists_isOrientedDiffeo_of_bijective h1 ⟨fun z w h => ?_, fun w => ?_⟩ fun z => ?_
  · obtain ⟨h2, h3⟩ := Complex.mk.inj h
    exact Complex.ext h2 (by linarith)
  · exact ⟨⟨w.re, 2 * w.im - b⟩, Complex.ext rfl (by simp)⟩
  · have h2 : HasFDerivAt (fun z : ℂ => (⟨z.re, (z.im + b) / 2⟩ : ℂ))
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
          (Complex.reCLM.prod ((2⁻¹ : ℝ) • Complex.imCLM))) z := by
      refine (Complex.equivRealProdCLM.symm.hasFDerivAt).comp z
        (Complex.reCLM.hasFDerivAt.prodMk ?_)
      exact ((Complex.imCLM.hasFDerivAt.add_const b).const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
        (.of_forall fun w => by simp [div_eq_inv_mul])
    rw [h2.fderiv, det_complex]
    simp

/-- The map to the upper half is a diffeomorphism. -/
theorem exists_toUpper : ∃ p : ℂ ≃ₜ ℂ, IsOrientedDiffeo p ∧ ⇑p = toUpper :=
  let ⟨p, h1, h2⟩ := exists_halve 1
  ⟨p, h1, funext h2⟩

/-- The map to the lower half is a diffeomorphism. -/
theorem exists_toLower : ∃ p : ℂ ≃ₜ ℂ, IsOrientedDiffeo p ∧ ⇑p = toLower :=
  let ⟨p, h1, h2⟩ := exists_halve 0
  ⟨p, h1, funext fun z => by rw [h2, add_zero, toLower]⟩

/-- Homeomorphisms of the two halves of the standard box are put together. -/
theorem exists_homeomorph_halves {φ₁ φ₂ : ℂ ≃ₜ ℂ} (h₁ : ∀ z ∈ frontier (standardBox k), φ₁ z = z)
    (h₂ : ∀ z ∈ frontier (standardBox k), φ₂ z = z) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z ∈ frontier (standardBox k), φ z = z) ∧
      ∀ z ∈ standardBox k, φ (toUpper z) = toUpper (φ₁ z) ∧ φ (toLower z) = toLower (φ₂ z) := by
  obtain ⟨ψ₁, h1, h2⟩ := exists_eqOn_standardBox h₁
  obtain ⟨ψ₂, h3, h4⟩ := exists_eqOn_standardBox h₂
  obtain ⟨p, -, hp⟩ := exists_toUpper
  obtain ⟨q, -, hq⟩ := exists_toLower
  -- the map of one half moves only points inside this half
  have h5 : ∀ z : ℂ, z ∉ interior (standardBox k) ∨ z.im ≤ 1 / 2 → p (ψ₁ (p.symm z)) = z := by
    intro z hz
    obtain ⟨z, rfl⟩ := p.surjective z
    rw [p.symm_apply_apply, h2 z fun h => ?_]
    rw [mem_interior_standardBox] at hz h
    rw [hp] at hz
    simp only [toUpper] at hz
    rcases hz with hz | hz
    · exact hz ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    · linarith [h.2.1]
  have h6 : ∀ z : ℂ, z ∉ interior (standardBox k) ∨ 1 / 2 ≤ z.im → q (ψ₂ (q.symm z)) = z := by
    intro z hz
    obtain ⟨z, rfl⟩ := q.surjective z
    rw [q.symm_apply_apply, h4 z fun h => ?_]
    rw [mem_interior_standardBox] at hz h
    rw [hq] at hz
    simp only [toLower] at hz
    rcases hz with hz | hz
    · exact hz ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    · linarith [h.2.2]
  refine ⟨((q.symm.trans ψ₂).trans q).trans ((p.symm.trans ψ₁).trans p), fun z hz => ?_,
    fun z hz => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun z => p (ψ₁ (p.symm z))) (h6 z (.inl hz.2))).trans (h5 z (.inl hz.2))
  · refine (congrArg (fun z => p (ψ₁ (p.symm z))) (h6 _ (.inr ?_))).trans ?_
    · simp only [toUpper]
      linarith [hz.2.1]
    · rw [← hp, p.symm_apply_apply, h1 hz]
  · have h7 : (φ₂ z).im ≤ 1 := ((image_standardBox h₂).le ⟨z, hz, rfl⟩).2.2
    refine (congrArg (fun z => p (ψ₁ (p.symm (q (ψ₂ z))))) ((congrArg q.symm
      (congrFun hq z).symm).trans (q.symm_apply_apply z))).trans ?_
    rw [h3 hz, hq]
    refine h5 _ (.inr ?_)
    simp only [toLower]
    linarith

/-- A set in the standard box is known from its two halves. -/
theorem eq_union_of_halves {C C₁ C₂ : Set ℂ} (hC : C ⊆ standardBox k) (hC₁ : C₁ ⊆ standardBox k)
    (hC₂ : C₂ ⊆ standardBox k) (h₁ : ∀ z ∈ standardBox k, toUpper z ∈ C ↔ z ∈ C₁)
    (h₂ : ∀ z ∈ standardBox k, toLower z ∈ C ↔ z ∈ C₂) : C = toUpper '' C₁ ∪ toLower '' C₂ := by
  ext z
  constructor
  · intro hz
    obtain ⟨h3, h4, h5⟩ := hC hz
    rcases le_total (1 / 2) z.im with h | h
    · have h6 : toUpper ⟨z.re, 2 * z.im - 1⟩ = z := by
        apply Complex.ext <;> simp [toUpper]
      have h7 : (⟨z.re, 2 * z.im - 1⟩ : ℂ) ∈ standardBox k :=
        ⟨h3, by simp only; linarith, by simp only; linarith⟩
      exact .inl ⟨_, (h₁ _ h7).1 (h6.symm ▸ hz), h6⟩
    · have h6 : toLower ⟨z.re, 2 * z.im⟩ = z := by
        apply Complex.ext <;> simp [toLower]
      have h7 : (⟨z.re, 2 * z.im⟩ : ℂ) ∈ standardBox k :=
        ⟨h3, by simp only; linarith, by simp only; linarith⟩
      exact .inr ⟨_, (h₂ _ h7).1 (h6.symm ▸ hz), h6⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    exacts [(h₁ z (hC₁ hz)).2 hz, (h₂ z (hC₂ hz)).2 hz]

/-! ### Products and isotopies -/

/-- The product consists of the parts of the factors, put into the two halves. -/
theorem IsProduct.consistsOf_iff (h₁ : ConsistsOf T₁ f₁ c₁ A₁) (h₂ : ConsistsOf T₂ f₂ c₂ A₂)
    (hp : ⇑p = toUpper) (hq : ⇑q = toLower) : T₁.IsProduct T₂ T ↔
    ConsistsOf T (Sum.elim f₁ f₂) (Sum.elim (fun i => (c₁ i).trans p) fun i => (c₂ i).trans q)
      (p '' A₁ ∪ q '' A₂) := by
  obtain ⟨rfl, τ₁, hτ₁⟩ := h₁
  obtain ⟨rfl, τ₂, hτ₂⟩ := h₂
  constructor
  · rintro ⟨h1, σ, h2, h3⟩
    refine ⟨by rw [h1, hp, hq], (τ₁.sumCongr τ₂).trans σ, ?_⟩
    rintro (i | i)
    · exact (IsBoxOf.isImageBox_iff (hτ₁ i)).1 (hp ▸ h2 (τ₁ i))
    · exact (IsBoxOf.isImageBox_iff (hτ₂ i)).1 (hq ▸ h3 (τ₂ i))
  · rintro ⟨h1, σ, hσ⟩
    refine ⟨by rw [h1, hp, hq], (τ₁.sumCongr τ₂).symm.trans σ, fun i => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ := τ₁.surjective i
      have := (IsBoxOf.isImageBox_iff (hτ₁ i)).2 (hσ (.inl i))
      rw [hp] at this
      simpa using this
    · obtain ⟨i, rfl⟩ := τ₂.surjective i
      have := (IsBoxOf.isImageBox_iff (hτ₂ i)).2 (hσ (.inr i))
      rw [hq] at this
      simpa using this

/-- **Products of isotopic tangles are isotopic.** -/
theorem IsProduct.isotopic [IsEmpty (L 0)] (h : T₁.IsProduct T₂ T) (h' : T₁'.IsProduct T₂' T')
    (h₁ : T₁.Isotopic T₁') (h₂ : T₂.Isotopic T₂') : T.Isotopic T' := by
  obtain ⟨p, hp, hpU⟩ := exists_toUpper
  obtain ⟨q, hq, hqL⟩ := exists_toLower
  obtain ⟨Φ₁, hΦ₁, h1⟩ := (ConsistsOf.self T₁).exists_of_isotopic h₁
  obtain ⟨Φ₂, hΦ₂, h2⟩ := (ConsistsOf.self T₂).exists_of_isotopic h₂
  obtain ⟨φ, hφ, hφU⟩ := exists_homeomorph_halves (hΦ₁.boundary 1) (hΦ₂.boundary 1)
  refine (((IsProduct.consistsOf_iff (.self T₁) (.self T₂) hpU hqL).1 h).isHomeomorphic
    ((IsProduct.consistsOf_iff h1 h2 hpU hqL).1 h') ?_ ?_ hφ ?_ ?_).isotopic
  · rintro (i | i)
    exacts [isOrientedDiffeo_trans (T₁.chart_diffeo _) hp,
      isOrientedDiffeo_trans (T₂.chart_diffeo _) hq]
  · rintro (i | i)
    exacts [isOrientedDiffeo_trans (isOrientedDiffeo_trans (T₁.chart_diffeo _) (hΦ₁.diffeo 1)) hp,
      isOrientedDiffeo_trans (isOrientedDiffeo_trans (T₂.chart_diffeo _) (hΦ₂.diffeo 1)) hq]
  · rw [image_union, image_image, image_image, image_image, image_image, hpU, hqL]
    exact congrArg₂ _ (image_congr fun z hz => (hφU z hz.2).1)
      (image_congr fun z hz => (hφU z hz.2).2)
  · rintro (i | i) z hz
    · exact (congrArg φ (congrFun hpU _)).trans ((hφU _ (i.2 ⟨z, hz, rfl⟩)).1.trans
        (congrFun hpU _).symm)
    · exact (congrArg φ (congrFun hqL _)).trans ((hφU _ (i.2 ⟨z, hz, rfl⟩)).2.trans
        (congrFun hqL _).symm)

/-! ### The drawing of a product -/

/-- Between the heights `1 / 4` and `3 / 4` the middle of a strip is squeezed by the factor `l`. -/
theorem exists_squeeze {l r₀ r₁ : ℝ} (hl : 0 < l) (h0 : 0 ≤ r₀) (hr : r₀ < r₁) (hlr : l * r₀ < r₁) :
    ∃ ψ : ℂ ≃ₜ ℂ, IsOrientedDiffeo ψ ∧ (∀ z, (ψ z).im = z.im) ∧
      (∀ y, StrictMono fun x : ℝ => (ψ ⟨x, y⟩).re) ∧
      (∀ z : ℂ, r₁ ≤ |z.re| ∨ z.im ≤ 1 / 8 ∨ 7 / 8 ≤ z.im → ψ z = z) ∧
      ∀ z : ℂ, |z.re| ≤ r₀ → z.im ∈ Icc (1 / 4 : ℝ) (3 / 4) → ψ z = ⟨l * z.re, z.im⟩ := by
  have hid : ∀ t : ℝ, 0 < deriv (fun x : ℝ => x) t := fun t => by simp
  have hlm : ∀ t : ℝ, 0 < deriv (fun x : ℝ => l * x) t := fun t => by simpa using hl
  obtain ⟨f, h1, h2, h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id
    (contDiff_const.mul contDiff_id) hid hlm (neg_lt_neg hr) (by simpa using hlr)
  obtain ⟨g, h5, h6, h7, h8⟩ := RibbonGraphB.exists_smooth_increasing_glue h1 contDiff_id h2 hid
    hr ((h4 r₀ (by linarith)).trans_lt hlr)
  have hg : IsSlide r₁ fun z => g z.re := by
    have hgs : ContDiff ℝ ∞ fun z : ℂ => g z.re := h5.comp Complex.reCLM.contDiff
    refine ⟨hgs, fun z => ?_, fun z hz => ?_⟩
    · exact (h6 z.re).trans_eq (hasDerivAt_mk_left (hgs.differentiable (by simp)) z.re z.im).deriv
    · rcases le_abs.1 hz with h | h
      · exact h8 _ h
      · exact (h7 _ (by linarith)).trans (h3 _ (by linarith))
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  have hF := (isSlide_re r₁).mix hg β.contDiff (fun _ => β.nonneg) fun _ => β.le_one
  obtain ⟨ψ, hψ, hψF⟩ := hF.exists_isOrientedDiffeo
  refine ⟨ψ, hψ, fun z => by rw [hψF], fun y => ?_, fun z hz => ?_, fun z hz hz' => ?_⟩
  · simpa only [hψF] using hF.strictMono y
  · rw [hψF]
    refine Complex.ext ?_ rfl
    rcases hz with h | h
    · exact hF.eq_re z h
    · refine mix_of_eq_zero (F := fun z => z.re) (G := fun z => g z.re) (β.zero_of_le_dist ?_)
      rw [Real.dist_eq]
      change 3 / 8 ≤ _
      rcases h with h | h
      · exact le_abs.2 (.inr (by linarith))
      · exact le_abs.2 (.inl (by linarith))
  · rw [hψF]
    refine Complex.ext ?_ rfl
    have h9 := abs_le.1 hz
    refine (mix_of_eq_one (F := fun z => z.re) (G := fun z => g z.re)
      (β.one_of_mem_closedBall ?_)).trans ((h7 _ h9.2).trans (h4 _ h9.1))
    rw [mem_closedBall, Real.dist_eq]
    change _ ≤ 1 / 4
    exact abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩

/-- The map `ψ` squeezes the middle of the strip `|re| < a` by the factor `1 / 2`. -/
structure IsSqueeze (a : ℝ) (ψ : ℂ ≃ₜ ℂ) : Prop where
  diffeo : IsOrientedDiffeo ψ
  im_eq : ∀ z, (ψ z).im = z.im
  strictMono : ∀ y, StrictMono fun x : ℝ => (ψ ⟨x, y⟩).re
  outer : ∀ z : ℂ, a - 1 / 8 ≤ |z.re| ∨ z.im ≤ 1 / 8 ∨ 7 / 8 ≤ z.im → ψ z = z
  inner : ∀ z : ℂ, |z.re| ≤ a - 1 / 4 → z.im ∈ Icc (1 / 4 : ℝ) (3 / 4) → ψ z = ⟨z.re / 2, z.im⟩

/-- The strip is preserved. -/
theorem IsSqueeze.abs_re_lt (h : IsSqueeze a ψ) {z : ℂ} (hz : |z.re| < a) : |(ψ z).re| < a := by
  have h0 := (abs_nonneg _).trans_lt hz
  have h1 : ∀ x : ℝ, |x| = a → (ψ ⟨x, z.im⟩).re = x := fun x hx =>
    congrArg Complex.re (h.outer ⟨x, z.im⟩ (.inl (by simp only [hx]; linarith)))
  have h2 := abs_lt.1 hz
  have h3 := h.strictMono z.im h2.1
  have h4 := h.strictMono z.im h2.2
  simp only at h3 h4
  rw [h1 _ (by rw [abs_neg, abs_of_pos h0])] at h3
  rw [h1 _ (abs_of_pos h0)] at h4
  exact abs_lt.2 ⟨h3, h4⟩

/-- A storey is squeezed and made half as high. -/
theorem IsStorey.half {A B : Set ℝ} (h : IsStorey m v (1 / 4) (3 / 4) (a - 1 / 4) A x B S)
    (hψ : IsSqueeze a ψ) (hp : IsOrientedDiffeo p) (hpb : ∀ z, p z = ⟨z.re, (z.im + b) / 2⟩)
    (hs : s ≤ 1 / 8) (ht : 7 / 8 ≤ t) :
    IsStorey m (fun i => ⟨(v i).re / 2, ((v i).im + b) / 2⟩) ((s + b) / 2) ((t + b) / 2) a A x B
      (ψ.trans p '' S) := by
  have hq : ∀ z, ψ.trans p z = ⟨(ψ z).re, (z.im + b) / 2⟩ := fun z => by
    rw [Homeomorph.trans_apply, hpb, hψ.im_eq]
  have hqs : IsStretch (b / 2) (1 / 2) (ψ.trans p) := ⟨hp.1.comp hψ.diffeo.1,
    fun z => by rw [hq]; ring, fun y => by simpa only [hq] using hψ.strictMono y⟩
  have h1 : IsStorey m (fun i => ⟨(v i).re / 2, ((v i).im + b) / 2⟩) (b / 2 + 1 / 2 * s)
      (b / 2 + 1 / 2 * t) a (id '' A) x (id '' B) (ψ.trans p '' S) := by
    refine h.image (b := ⟨0, b / 2⟩) (by norm_num) hqs (fun z hz hz1 hz2 => ?_) (by linarith)
      (by linarith) (fun z hz => ?_) (fun z _ hz => ?_) (fun z _ hz => ?_) fun i _ => ?_
    · rw [hq, hψ.inner z hz.le ⟨hz1.le, hz2.le⟩]
      apply Complex.ext <;> simp <;> ring
    · rw [hq]
      exact hψ.abs_re_lt ((h.abs_re_lt z hz).trans (by linarith))
    · rw [hq, hψ.outer z (.inr (.inl (hz.trans hs)))]
      rfl
    · rw [hq, hψ.outer z (.inr (.inr (ht.trans hz)))]
      rfl
    · apply Complex.ext <;> simp <;> ring
  rw [image_id, image_id] at h1
  convert h1 using 1 <;> ring

/-- The squeeze of the middle of the standard box. -/
theorem IsSqueeze.exists_isInside {ψ : ℂ ≃ₜ ℂ} (hψ : IsSqueeze (((k : ℝ) + 1) / 2) ψ) :
    ∃ ψ' : ℂ ≃ₜ ℂ, IsOrientedDiffeo ψ' ∧ IsInside k ψ' ∧
      ∀ z, ψ' z = ψ (z - (((k : ℝ) + 1) / 2 : ℝ)) + (((k : ℝ) + 1) / 2 : ℝ) := by
  set a : ℝ := ((k : ℝ) + 1) / 2 with ha
  obtain ⟨τ, hτ, hτa⟩ := exists_similarity (-a : ℂ) one_pos
  obtain ⟨σ, hσ, hσa⟩ := exists_similarity (a : ℂ) one_pos
  have h1 : ∀ z, ((τ.trans ψ).trans σ) z = ψ (z - a) + a := fun z => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hσa, hτa, Complex.ofReal_one, one_mul,
      one_mul, neg_add_eq_sub, add_comm]
  refine ⟨(τ.trans ψ).trans σ, isOrientedDiffeo_trans (isOrientedDiffeo_trans hτ hψ.diffeo) hσ,
    ⟨Icc (1 / 8) (2 * a - 1 / 8) ×ℂ Icc (1 / 8) (7 / 8), ?_, isCompact_Icc.reProdIm isCompact_Icc,
      fun z hz => ?_⟩, h1⟩
  · rintro z ⟨h2, h3⟩
    exact mem_interior_standardBox.2 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith [h3.1],
      by linarith [h3.2]⟩
  · rw [h1, hψ.outer, sub_add_cancel]
    by_contra! h2
    obtain ⟨h2, h3, h4⟩ := h2
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3 h4
    exact hz ⟨⟨by linarith, by linarith⟩, h3.le, h4.le⟩

/-- **Every two lists of slices have drawings with a product.** -/
theorem exists_isProduct (hw₁ : PlanarAlgebraB.Valid false k w₁ k)
    (hw₂ : PlanarAlgebraB.Valid false k w₂ k) :
    ∃ T₁ T₂ T : LabelledBoxTangle L k,
      HasWord T₁ w₁ ∧ HasWord T₂ w₂ ∧ HasWord T (w₁ ++ w₂) ∧ T₁.IsProduct T₂ T := by
  obtain ⟨n₁, f₁, x₁, v₁, S₁, rfl, hd₁, hm₁, h₁, hl₁⟩ := exists_isStorey_middle hw₁
  obtain ⟨n₂, f₂, x₂, v₂, S₂, rfl, hd₂, hm₂, h₂, hl₂⟩ := exists_isStorey_middle hw₂
  set a : ℝ := ((k : ℝ) + 1) / 2 with ha
  have ha0 : 0 ≤ a - 1 / 4 := by linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsSqueeze a ψ := by
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_squeeze (l := 1 / 2) (by norm_num) ha0
      (by linarith : a - 1 / 4 < a - 1 / 8) (by linarith)
    exact ⟨ψ, h1, h2, h3, h4, fun z hz hz' => by rw [h5 z hz hz', one_div_mul_eq_div]⟩
  obtain ⟨p, hp, hpU⟩ := exists_toUpper
  obtain ⟨q, hq, hqL⟩ := exists_toLower
  -- the two storeys on top of each other
  have hE₁ := h₁.half (s := 0) (t := 7 / 8) hψ hp (fun z => congrFun hpU z) (by norm_num) le_rfl
  have hE₂ := h₂.half (s := 1 / 8) (t := 1) hψ hq (b := 0) (fun z => by rw [hqL, add_zero, toLower])
    le_rfl (by norm_num)
  rw [zero_add] at hE₁
  rw [add_zero, add_zero] at hE₂
  set f : Fin n₁ ⊕ Fin n₂ → Sigma L := Sum.elim f₁ f₂ with hf
  set v : Fin n₁ ⊕ Fin n₂ → ℂ := Sum.elim (fun i => ⟨(v₁ i).re / 2, ((v₁ i).im + 1) / 2⟩)
    fun i => ⟨(v₂ i).re / 2, ((v₂ i).im + 0) / 2⟩ with hv
  have hE := (IsStorey.map (m := fun i => (f i).1) (v := v) Sum.inr hE₂).stack
    (IsStorey.map (m := fun i => (f i).1) (v := v) Sum.inl hE₁) (by norm_num) (by norm_num)
  have hx : label f (x₁.map (Slice.map Sum.inl) ++ x₂.map (Slice.map Sum.inr)) =
      label f₁ x₁ ++ label f₂ x₂ := by
    rw [label_append, label_map_comp, label_map_comp]
    rfl
  have hd : discs (x₁.map (Slice.map (Sum.inl : _ → Fin n₁ ⊕ Fin n₂)) ++
      x₂.map (Slice.map Sum.inr)) = (discs x₁).map Sum.inl ++ (discs x₂).map Sum.inr := by
    rw [ShadedPlanar.discs_append, discs_map, discs_map]
  have key := hE.eventually_exists_hasWord (f := f) (by norm_num) (by norm_num)
    (hx ▸ hw₁.append hw₂) (by
      rw [hd]
      refine List.nodup_append.2 ⟨hd₁.map Sum.inl_injective, hd₂.map Sum.inr_injective, ?_⟩
      simp) (by
      rw [hd]
      rintro (i | i)
      · simp [hm₁ i]
      · simp [hm₂ i])
  rw [hx] at key
  have hhalf : Tendsto (fun l : ℝ => l / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with l hl
    exact half_pos (mem_Ioi.1 hl)
  obtain ⟨l, ⟨hl, hz₁, hT₁⟩, ⟨-, hz₂, hT₂⟩, hT⟩ :=
    (hl₁.and (hl₂.and (hhalf.eventually key))).exists
  choose c₁ hc₁ hc₁' using fun i => exists_box (v₁ i + a) hl (f₁ i).1
  choose c₂ hc₂ hc₂' using fun i => exists_box (v₂ i + a) hl (f₂ i).1
  choose c hc hc' using fun i => exists_box (v i + a) (half_pos hl) (f i).1
  obtain ⟨T₁, hTw₁, hT₁⟩ := hT₁ c₁ hc₁'
  obtain ⟨T₂, hTw₂, hT₂⟩ := hT₂ c₂ hc₂'
  obtain ⟨T, hTw, hT⟩ := hT c hc'
  -- the factors are squeezed
  obtain ⟨ψ', hψ', hψk, hψ'a⟩ := hψ.exists_isInside
  replace hψ'a : ∀ z, ψ' z = ψ (z - a) + a := hψ'a
  obtain ⟨Φ, hΦ, hΦψ⟩ := exists_isBoxIsotopy hψ' hψk
  obtain rfl : Φ 1 = ψ' := Homeomorph.ext hΦψ
  obtain ⟨T₁', hTT₁, hT₁'⟩ := hT₁.exists_isotopic hΦ
  obtain ⟨T₂', hTT₂, hT₂'⟩ := hT₂.exists_isotopic hΦ
  refine ⟨T₁', T₂', T, hTw₁.of_isotopic hTT₁.symm, hTw₂.of_isotopic hTT₂.symm, hTw,
    (IsProduct.consistsOf_iff hT₁' hT₂' hpU hqL).2 ?_⟩
  have h1 : ∀ i, ∀ z ∈ standardBox (f₁ i).1, p (Φ 1 (c₁ i z)) = c (.inl i) z := fun i z hz => by
    obtain ⟨h1, h2⟩ := hz₁ i z hz
    rw [hψ'a, hc₁', add_right_comm, add_sub_cancel_right, hψ.inner _ h1.le ⟨h2.1.le, h2.2.le⟩, hpU]
    refine Eq.trans ?_ (hc' (.inl i) z).symm
    apply Complex.ext <;> simp [toUpper, hv, hf] <;> ring
  have h2 : ∀ i, ∀ z ∈ standardBox (f₂ i).1, q (Φ 1 (c₂ i z)) = c (.inr i) z := fun i z hz => by
    obtain ⟨h1, h2⟩ := hz₂ i z hz
    rw [hψ'a, hc₂', add_right_comm, add_sub_cancel_right, hψ.inner _ h1.le ⟨h2.1.le, h2.2.le⟩, hqL]
    refine Eq.trans ?_ (hc' (.inr i) z).symm
    apply Complex.ext <;> simp [toLower, hv, hf] <;> ring
  have h3 : ∀ i, ∀ z ∈ standardBox (f i).1, Sum.elim (fun i => ((c₁ i).trans (Φ 1)).trans p)
      (fun i => ((c₂ i).trans (Φ 1)).trans q) i z = c i z := by
    rintro (i | i) z hz
    exacts [h1 i z hz, h2 i z hz]
  have h4 := hT.congr (fun i => image_congr (h3 i)) fun i j => h3 i _ (standardBoxMark_mem j)
  convert h4 using 1
  have h5 := image_standardBox (hΦ.boundary 1)
  have h6 : ∀ {C : Set ℂ}, C ⊆ standardBox k → Φ 1 '' C ⊆ standardBox k := fun h =>
    (image_mono h).trans h5.le
  rw [hpU, hqL]
  refine (eq_union_of_halves (fun z hz => hz.1.2) (h6 fun z hz => hz.1.2) (h6 fun z hz => hz.1.2)
    (fun z hz => ?_) fun z hz => ?_).symm
  · obtain ⟨z, hz', rfl⟩ := h5.ge hz
    rw [(Φ 1).injective.mem_set_image, ← hpU]
    refine mem_cut_iff (q := (Φ 1).trans p) Sum.inl hz' ?_ ?_ (fun _ => rfl)
      (fun i w hw => (h1 i w (interior_subset hw)).symm) ?_
    · exact ⟨by simpa [hpU, toUpper] using hz.1, by
        simp only [Homeomorph.trans_apply, hpU, toUpper]
        exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    · have h7 : p (Φ 1 z) - a = ψ.trans p (z - a) := by
        rw [hψ'a, Homeomorph.trans_apply, hpU]
        apply Complex.ext <;> simp [toUpper]
      have h8 : 1 / 2 ≤ (ψ.trans p (z - a)).im := by
        rw [← h7, hpU]
        simpa [toUpper] using by linarith [hz.2.1]
      rw [mem_preimage, Homeomorph.trans_apply, h7, mem_stack_of_ge hE₂.above hE₁.below h8,
        (ψ.trans p).injective.mem_set_image, mem_preimage]
    · rintro (i | i) hi ⟨w, hw, h7⟩
      · exact hi ⟨i, rfl⟩
      · have h8 := (hz₂ i w (interior_subset hw)).2.2
        rw [← h2 i w (interior_subset hw), hψ'a, hc₂', add_right_comm, add_sub_cancel_right,
          Homeomorph.trans_apply, hpU, hqL] at h7
        have h9 := congrArg Complex.im h7
        simp [toLower, toUpper, hψ.im_eq] at h9 h8
        linarith [hz.2.1]
  · obtain ⟨z, hz', rfl⟩ := h5.ge hz
    rw [(Φ 1).injective.mem_set_image, ← hqL]
    refine mem_cut_iff (q := (Φ 1).trans q) Sum.inr hz' ?_ ?_ (fun _ => rfl)
      (fun i w hw => (h2 i w (interior_subset hw)).symm) ?_
    · exact ⟨by simpa [hqL, toLower] using hz.1, by
        simp only [Homeomorph.trans_apply, hqL, toLower]
        exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    · have h7 : q (Φ 1 z) - a = ψ.trans q (z - a) := by
        rw [hψ'a, Homeomorph.trans_apply, hqL]
        apply Complex.ext <;> simp [toLower]
      have h8 : (ψ.trans q (z - a)).im ≤ 1 / 2 := by
        rw [← h7, hqL]
        simpa [toLower] using by linarith [hz.2.2]
      rw [mem_preimage, Homeomorph.trans_apply, h7, mem_stack_of_le hE₂.above hE₁.below h8,
        (ψ.trans q).injective.mem_set_image, mem_preimage]
    · rintro (i | i) hi ⟨w, hw, h7⟩
      · have h8 := (hz₁ i w (interior_subset hw)).2.1
        rw [← h1 i w (interior_subset hw), hψ'a, hc₁', add_right_comm, add_sub_cancel_right,
          Homeomorph.trans_apply, hpU, hqL] at h7
        have h9 := congrArg Complex.im h7
        simp [toLower, toUpper, hψ.im_eq] at h9 h8
        linarith [hz.2.2]
      · exact hi ⟨i, rfl⟩

/-- **The product of tangles belongs to the product of their lists of slices.** -/
theorem HasWord.product [IsEmpty (L 0)] (h₁ : HasWord T₁ w₁) (h₂ : HasWord T₂ w₂)
    (hw₁ : PlanarAlgebraB.Valid false k w₁ k) (hw₂ : PlanarAlgebraB.Valid false k w₂ k)
    (h : T₁.IsProduct T₂ T) : HasWord T (w₁ ++ w₂) :=
  let ⟨_, _, _, h3, h4, h5, h6⟩ := exists_isProduct hw₁ hw₂
  h5.of_isotopic (IsProduct.isotopic h h6 (h₁.isotopic h3 hw₁) (h₂.isotopic h4 hw₂))

end Checks.BoxTangle

end
