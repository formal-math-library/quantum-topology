/-
Maps of the half plane continued by straight lines.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology

/-!
# Continuing a map across the line by straight lines

A smooth map of the plane which fixes the line `u = 0` and moves it to the side it came from is
changed on `u < 0`, in a band of any small width, to a map which is embedded there and is the
straight map `(u, v) ↦ (u / (2 τ), v)` away from the line.

## Main results

* `DefectTQFT.FRS.exists_foldPlane`: the changed map.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The derivative of a function along a segment of the plane, by its two partial derivatives. -/
theorem exists_eq_fderiv_segment {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (p q : ℝ × ℝ) :
    ∃ ξ ∈ segment ℝ p q, f q - f p =
      fderiv ℝ f ξ (1, 0) * (q.1 - p.1) + fderiv ℝ f ξ (0, 1) * (q.2 - p.2) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => f (p + s • (q - p)))
      (fderiv ℝ f (p + s • (q - p)) (q - p)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => p + s • (q - p)) (q - p) s := by
      simpa using ((hasDerivAt_id s).smul_const (q - p)).const_add p
    exact (hf _).hasFDerivAt.comp_hasDerivAt s h1
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s _ => hd s
  have he' : fderiv ℝ f (p + s • (q - p)) (q - p) = f q - f p := by simpa using he
  refine ⟨p + s • (q - p), ?_, ?_⟩
  · rw [segment_eq_image']
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hs)
  · generalize p + s • (q - p) = ξ at he' ⊢
    have hdec : q - p = (q.1 - p.1) • ((1, 0) : ℝ × ℝ) + (q.2 - p.2) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [← he', hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- A continuous function that vanishes on a segment of the line is small near it. -/
theorem exists_small_near_line {f : ℝ × ℝ → ℝ} (hf : Continuous f) {c R : ℝ}
    (h : ∀ v, |v - c| ≤ R → f (0, v) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ p : ℝ × ℝ, |p.1| ≤ ρ → |p.2 - c| ≤ R → |f p| < ε := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ v ∈ Icc (c - R) (c + R), |f (u, v)| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => ?_
    have h0 : f (0, v) = 0 := h v (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    refine Tendsto.eventually ?_ (Iio_mem_nhds hε)
    have := (hf.abs.tendsto ((0 : ℝ), v))
    rwa [h0, abs_zero] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ρ / 2, half_pos hρ, fun p hp hp2 => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hp2
  exact hball p.1 (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith) p.2
    ⟨by linarith, by linarith⟩

/-- The partial derivatives of a function blended with a linear one along the first coordinate. -/
theorem fderiv_blend {f : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {p : ℝ × ℝ} {s' : ℝ}
    (hf : DifferentiableAt ℝ f p) (hσ : HasDerivAt σ s' p.1) (A B : ℝ) :
    fderiv ℝ (fun q => f q + σ q.1 * (A * q.1 + B * q.2 - f q)) p (1, 0) =
        (1 - σ p.1) * fderiv ℝ f p (1, 0) + σ p.1 * A + s' * (A * p.1 + B * p.2 - f p) ∧
      fderiv ℝ (fun q => f q + σ q.1 * (A * q.1 + B * q.2 - f q)) p (0, 1) =
        (1 - σ p.1) * fderiv ℝ f p (0, 1) + σ p.1 * B := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => σ q.1) (s' • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hσ.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have h2 := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul A).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul B)).fun_sub hf.hasFDerivAt
  rw [(hf.hasFDerivAt.fun_add (h1.fun_mul h2)).fderiv]
  constructor <;> simp <;> ring

/-- A matrix with dominating diagonal kills only zero. -/
theorem eq_zero_of_dominant {au av bu bv m δ Bu x y : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (hdom : δ * (2 * Bu) ≤ m / 2) (h1 : m ≤ au) (h2 : |av| ≤ δ) (h3 : 1 / 2 ≤ bv)
    (h4 : |bu| ≤ Bu) (e1 : au * x + av * y = 0) (e2 : bu * x + bv * y = 0) : x = 0 ∧ y = 0 := by
  have hy : |y| ≤ 2 * Bu * |x| := by
    have e : bv * |y| = |bu| * |x| := by
      rw [← abs_of_pos (lt_of_lt_of_le one_half_pos h3), ← abs_mul, ← abs_mul,
        eq_neg_of_add_eq_zero_right e2, abs_neg]
    have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg y)
    have h6 := mul_le_mul_of_nonneg_right h4 (abs_nonneg x)
    linarith
  have hx : m * |x| ≤ δ * |y| := by
    have e : au * |x| = |av| * |y| := by
      rw [← abs_of_pos (hm.trans_le h1), ← abs_mul, ← abs_mul,
        eq_neg_of_add_eq_zero_left e1, abs_neg]
    have h5 := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
    have h6 := mul_le_mul_of_nonneg_right h2 (abs_nonneg y)
    linarith
  have h7 := mul_le_mul_of_nonneg_left hy hδ
  have h8 := mul_le_mul_of_nonneg_right hdom (abs_nonneg x)
  have hx0 : |x| = 0 := le_antisymm (by nlinarith) (abs_nonneg x)
  rw [hx0, mul_zero] at hy
  exact ⟨abs_eq_zero.1 hx0, abs_eq_zero.1 (le_antisymm hy (abs_nonneg y))⟩

/-- A map with dominating diagonal has injective differential. -/
theorem injective_fderiv_of_dominant {a b : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {m δ Bu : ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hdom : δ * (2 * Bu) ≤ m / 2) (h1 : m ≤ fderiv ℝ a p (1, 0))
    (h2 : |fderiv ℝ a p (0, 1)| ≤ δ) (h3 : 1 / 2 ≤ fderiv ℝ b p (0, 1))
    (h4 : |fderiv ℝ b p (1, 0)| ≤ Bu) :
    Function.Injective (fderiv ℝ (fun q => (a q, b q)) p) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hdec : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hlin : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L w = L (1, 0) * w.1 + L (0, 1) * w.2 := fun L => by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [ha.fderiv_prodMk hb, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, hlin, hlin] at hw
  obtain ⟨hx, hy⟩ := eq_zero_of_dominant hm hδ hdom h1 h2 h3 h4 hw.1 hw.2
  exact Prod.ext hx hy

/-- A map with dominating diagonal is injective on a convex set. -/
theorem injOn_of_dominant {a b : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {m δ Bu : ℝ} (hS : Convex ℝ S)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hdom : δ * (2 * Bu) ≤ m / 2)
    (h : ∀ p ∈ S, m ≤ fderiv ℝ a p (1, 0) ∧ |fderiv ℝ a p (0, 1)| ≤ δ ∧
      1 / 2 ≤ fderiv ℝ b p (0, 1) ∧ |fderiv ℝ b p (1, 0)| ≤ Bu) :
    InjOn (fun q => (a q, b q)) S := fun p hp q hq e => by
  obtain ⟨ξ, hξ, e1⟩ := exists_eq_fderiv_segment ha p q
  obtain ⟨ζ, hζ, e2⟩ := exists_eq_fderiv_segment hb p q
  rw [show a q = a p from (congrArg Prod.fst e).symm, sub_self] at e1
  rw [show b q = b p from (congrArg Prod.snd e).symm, sub_self] at e2
  obtain ⟨h1, h2, -, -⟩ := h ξ (hS.segment_subset hp hq hξ)
  obtain ⟨-, -, h3, h4⟩ := h ζ (hS.segment_subset hp hq hζ)
  obtain ⟨hx, hy⟩ := eq_zero_of_dominant hm hδ hdom h1 h2 h3 h4 e1.symm e2.symm
  exact Prod.ext (by linarith) (by linarith)

/-- An open map of the interior of a compact set covers a connected set which it meets and which
the image of the rest misses. -/
theorem subset_image_of_isPreconnected {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    {O S T : Set (ℝ × ℝ)} (hO : IsOpen O) (hOS : O ⊆ S) (hS : IsCompact S)
    (hinj : ∀ p ∈ O, Function.Injective (fderiv ℝ g p)) (hT : IsPreconnected T)
    (hsub : ∀ p ∈ S, g p ∈ T → p ∈ O) (hne : (T ∩ g '' O).Nonempty) : T ⊆ g '' O := by
  have hgo : IsOpen (g '' O) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
        (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ g p :=
      ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ g p).toLinearMap (hinj p hp)
        ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
    have hs : HasStrictFDerivAt g (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p :=
      hL ▸ hg.contDiffAt.hasStrictFDerivAt (by simp)
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (hO.mem_nhds hp)
  refine hT.subset_left_of_subset_union hgo (hS.image hg.continuous).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hOS)) (fun x hx => ?_) hne
  by_cases h : x ∈ g '' S
  · obtain ⟨p, hp, rfl⟩ := h
    exact Or.inl (mem_image_of_mem g (hsub p hp hx))
  · exact Or.inr h

/-- A map that fixes the line, is straight on the outer edge and moves points little along the
line covers a band. -/
theorem exists_band_preimage {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) {c R τ θ rb ε : ℝ}
    (hτ : 0 < τ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hrb : 0 < rb) (hR : rb + ε < R) (hε : 0 < ε)
    (hinj : ∀ p ∈ Icc (-τ) 0 ×ˢ Icc (c - R) (c + R), Function.Injective (fderiv ℝ g p))
    (hfar : ∀ p : ℝ × ℝ, p.1 ≤ -(θ * τ) → g p = (p.1 / (2 * τ), p.2))
    (hline : ∀ v, |v - c| ≤ R → (g (0, v)).1 = 0)
    (hclose : ∀ p ∈ Icc (-τ) 0 ×ˢ Icc (c - R) (c + R), |(g p).2 - p.2| ≤ ε) (q : ℝ × ℝ)
    (hq1 : q.1 ∈ Ioo (-(1 / 2) : ℝ) 0) (hq2 : |q.2 - c| ≤ rb) :
    ∃ p ∈ Ioo (-τ) 0 ×ˢ Ioo (c - R) (c + R), g p = q := by
  have hTsub : Ioo (-(1 / 2) : ℝ) 0 ×ˢ Icc (c - rb) (c + rb) ⊆
      g '' (Ioo (-τ) 0 ×ˢ Ioo (c - R) (c + R)) := by
    refine subset_image_of_isPreconnected hg (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) (isCompact_Icc.prod isCompact_Icc)
      (fun p hp => hinj p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp))
      ((convex_Ioo _ _).prod (convex_Icc _ _)).isPreconnected ?_ ?_
    · intro p hp hpT
      obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ : ((g p).1 ∈ Ioo (-(1 / 2) : ℝ) 0) ∧
        (g p).2 ∈ Icc (c - rb) (c + rb) := hpT
      have hne : p.1 ≠ -τ := fun e => by
        have h : g p = (p.1 / (2 * τ), p.2) := hfar p (by rw [e]; nlinarith [hθ.2])
        rw [h, e, show -τ / (2 * τ) = -(1 / 2) by field_simp] at ha1
        exact lt_irrefl _ ha1
      have hne0 : p.1 ≠ 0 := fun e => by
        rw [show p = (0, p.2) from Prod.ext e rfl, hline _ (abs_le.2
          ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)] at ha2
        exact lt_irrefl (0 : ℝ) ha2
      obtain ⟨hc1, hc2⟩ := abs_le.1 (hclose p hp)
      exact ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hne), lt_of_le_of_ne hp.1.2 hne0⟩,
        by linarith, by linarith⟩
    · have h1 : -τ < -((1 + θ) / 2) * τ := by nlinarith [hθ.2]
      have h2 : -((1 + θ) / 2) * τ < 0 := by nlinarith [hθ.1]
      refine ⟨g (-((1 + θ) / 2) * τ, c), ?_, mem_image_of_mem g
        ⟨⟨h1, h2⟩, by linarith, by linarith⟩⟩
      rw [hfar _ (show -((1 + θ) / 2) * τ ≤ -(θ * τ) by nlinarith [hθ.2])]
      refine ⟨⟨?_, div_neg_of_neg_of_pos h2 (by positivity)⟩, by linarith, by linarith⟩
      show -(1 / 2) < -((1 + θ) / 2) * τ / (2 * τ)
      rw [lt_div_iff₀ (by positivity)]
      linarith [h1]
  exact hTsub ⟨hq1, by linarith [(abs_le.1 hq2).1], by linarith [(abs_le.1 hq2).2]⟩

/-- The bounds on the differential of a blended map at a point. -/
theorem blend_bounds {s A m δ B au av bu bv e e' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hmA : m ≤ A)
    (hB : 0 ≤ B) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h : (s = 1 ∧ e = 0 ∧ e' = 0) ∨
      (m ≤ au ∧ |av| ≤ δ ∧ |bv - 1| ≤ δ ∧ |bu| ≤ B ∧ 0 ≤ e ∧ |e'| ≤ 15 * B)) :
    m ≤ (1 - s) * au + s * A + e ∧ |(1 - s) * av| ≤ δ ∧ 1 / 2 ≤ (1 - s) * bv + s ∧
      |(1 - s) * bu + e'| ≤ B * 16 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · refine ⟨by linarith, ?_, by norm_num, ?_⟩ <;> simp [hδ0, hB]
  have hs0 : 0 ≤ 1 - s := by linarith [hs.2]
  refine ⟨?_, ?_, ?_, (abs_add_le _ _).trans ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 hs0, mul_le_mul_of_nonneg_left hmA hs.1]
  · rw [abs_mul, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans h2
  · nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 h3).1 hs0,
      mul_le_mul_of_nonneg_left hδ hs0, hs.1]
  · rw [abs_mul, abs_of_nonneg hs0]
    nlinarith [mul_le_of_le_one_left (abs_nonneg bu) (show 1 - s ≤ 1 by linarith [hs.1])]

/-- **The changed map.**  A map `(a₀, b₀)` fixing the line with `a₀` increasing across it is
changed on `u < 0` to an embedding of a band which is straight away from the line. -/
theorem exists_foldPlane {a₀ b₀ : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a₀) (hb : ContDiff ℝ ∞ b₀)
    {c R R' : ℝ} (hR : 0 < R) (hR' : R < R') (ha0 : ∀ v, |v - c| ≤ R' → a₀ (0, v) = 0)
    (hb0 : ∀ v, |v - c| ≤ R' → b₀ (0, v) = v)
    (hpos : ∀ v, |v - c| ≤ R → 0 < fderiv ℝ a₀ (0, v) (1, 0)) :
    ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ rb ε : ℝ, 0 < rb → 0 < ε → rb + ε < R →
      ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ (∀ p, 0 ≤ p.1 → g p = (a₀ p, b₀ p)) ∧
        (∀ p ∈ Icc (-τ) 0 ×ˢ Icc (c - R) (c + R), Function.Injective (fderiv ℝ g p)) ∧
        InjOn g (Icc (-τ) 0 ×ˢ Icc (c - R) (c + R)) ∧
        (∀ p ∈ Icc (-τ) 0 ×ˢ Icc (c - R) (c + R), |(g p).2 - p.2| ≤ ε ∧
          (p.1 < 0 → (g p).1 < 0) ∧ (-τ < p.1 → -(1 / 2) < (g p).1) ∧
          (p.1 ≤ -(θ * τ) → g p = (p.1 / (2 * τ), p.2)) ∧
          (-(θ * τ) < p.1 → -(θ / 2) < (g p).1)) ∧
        ∀ q : ℝ × ℝ, q.1 ∈ Ioo (-(1 / 2) : ℝ) 0 → |q.2 - c| ≤ rb →
          ∃ p ∈ Ioo (-τ) 0 ×ˢ Ioo (c - R) (c + R), g p = q := by
  classical
  set K : Set (ℝ × ℝ) := Icc (-1) 0 ×ˢ Icc (c - R) (c + R) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmemI : ∀ v, v ∈ Icc (c - R) (c + R) ↔ |v - c| ≤ R := fun v => by
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hDa : ∀ w : ℝ × ℝ, Continuous fun p => fderiv ℝ a₀ p w := fun w =>
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDb : ∀ w : ℝ × ℝ, Continuous fun p => fderiv ℝ b₀ p w := fun w =>
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  -- along the line
  have hline : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ {e : ℝ → ℝ} {e' v : ℝ},
      |v - c| ≤ R → (∀ w, |w - c| ≤ R' → f (0, w) = e w) → HasDerivAt e e' v →
        fderiv ℝ f (0, v) (0, 1) = e' := by
    intro f hf e e' v hv he hed
    have h1 := ((hf.differentiable (by simp)) (0, v)).hasFDerivAt.comp_hasDerivAt v
      (f := fun w => ((0 : ℝ), w)) (HasDerivAt.prodMk (hasDerivAt_const v (0 : ℝ)) (hasDerivAt_id v))
    refine (h1.congr_of_eventuallyEq ?_).unique hed
    filter_upwards [Ioo_mem_nhds (show c - R' < v by linarith [(abs_le.1 hv).1])
      (show v < c + R' by linarith [(abs_le.1 hv).2])] with w hw
    exact (he w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)).symm
  -- constants
  obtain ⟨M, hM⟩ := (hKc.image ((hDa (1, 0)).max (continuous_const (y := (1 : ℝ))))).bddAbove
  have hMle : ∀ p ∈ K, fderiv ℝ a₀ p (1, 0) ≤ M := fun p hp =>
    (le_max_left _ _).trans (hM (mem_image_of_mem _ hp))
  have hM1 : 1 ≤ M := (le_max_right _ _).trans
    (hM (mem_image_of_mem _ (show ((0 : ℝ), c) ∈ K from
      ⟨⟨by norm_num, le_rfl⟩, (hmemI c).2 (by simpa using hR.le)⟩)))
  obtain ⟨B, hB⟩ := (hKc.image (hDb (1, 0)).abs).bddAbove
  have hBle : ∀ p ∈ K, |fderiv ℝ b₀ p (1, 0)| ≤ B := fun p hp => hB (mem_image_of_mem _ hp)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBle (0, c)
    ⟨⟨by norm_num, le_rfl⟩, (hmemI c).2 (by simpa using hR.le)⟩)
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : c - R ≤ c + R))
    ((hDa (1, 0)).comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (c - R) (c + R))
  set m : ℝ := min (fderiv ℝ a₀ (0, v₀) (1, 0) / 2) 1 with hm
  have hm0 : 0 < m := lt_min (half_pos (hpos _ ((hmemI _).1 hv₀))) one_pos
  obtain ⟨ρ₁, hρ₁, hau⟩ : ∃ ρ > 0, ∀ p : ℝ × ℝ, |p.1| ≤ ρ → |p.2 - c| ≤ R →
      m ≤ fderiv ℝ a₀ p (1, 0) := by
    obtain ⟨ρ, hρ, h⟩ := exists_small_near_line (c := c) (R := R)
      (f := fun p => fderiv ℝ a₀ p (1, 0) - fderiv ℝ a₀ (0, p.2) (1, 0))
      ((hDa _).sub ((hDa _).comp (continuous_const.prodMk continuous_snd))) (fun v _ => sub_self _)
      hm0
    refine ⟨ρ, hρ, fun p h1 h2 => ?_⟩
    have h3 : fderiv ℝ a₀ (0, v₀) (1, 0) ≤ fderiv ℝ a₀ (0, p.2) (1, 0) := hmin ((hmemI _).2 h2)
    have h4 := (abs_lt.1 (h p h1 h2)).1
    linarith [min_le_left (fderiv ℝ a₀ (0, v₀) (1, 0) / 2) 1]
  set Bu : ℝ := B * 16 with hBu
  set δ : ℝ := min (m / (4 * (Bu + 1))) (1 / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨ρ₂, hρ₂, hav⟩ := exists_small_near_line (hDa (0, 1))
    (fun v hv => hline ha hv ha0 (hasDerivAt_const v (0 : ℝ))) hδ0
  obtain ⟨ρ₃, hρ₃, hbv⟩ := exists_small_near_line ((hDb (0, 1)).sub continuous_const)
    (fun v hv => sub_eq_zero.2 (hline hb hv hb0 (hasDerivAt_id v))) hδ0
  refine ⟨min 1 (1 / (2 * M)), by positivity, fun τ ⟨hτ, hτ1⟩ θ ⟨hθ, hθ1⟩ rb ε hrb hε hrbR => ?_⟩
  have hτle : τ ≤ 1 := (hτ1.trans_le (min_le_left _ _)).le
  set A : ℝ := 1 / (2 * τ) with hA
  have hAM : M ≤ A := by
    have h1 := hτ1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [hA, le_div_iff₀ (by positivity)]
    linarith
  set η : ℝ := min (min (θ * τ) ρ₁) (min (min ρ₂ ρ₃) (ε / (Bu + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hηθ : η ≤ θ * τ := (min_le_left _ _).trans (min_le_left _ _)
  have hητ : η ≤ τ := hηθ.trans (mul_le_of_le_one_left hτ.le hθ1.le)
  set σ : ℝ → ℝ := fun u => Real.smoothTransition (-u / η) with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp
    (contDiff_neg.div_const η)
  have hσd : ∀ u, HasDerivAt σ (deriv Real.smoothTransition (-u / η) * (-1 / η)) u := fun u =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp u
      ((hasDerivAt_neg u).div_const η)
  have hσ0 : ∀ u, 0 ≤ u → σ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)
  have hσ1 : ∀ u, u ≤ -η → σ u = 1 ∧ deriv Real.smoothTransition (-u / η) = 0 := fun u hu =>
    have h : 1 ≤ -u / η := by rw [le_div_iff₀ hη0]; linarith
    ⟨Real.smoothTransition.one_of_one_le h, Real.deriv_smoothTransition_of_one_le h⟩
  have hσI : ∀ u, 0 ≤ σ u ∧ σ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set a : ℝ × ℝ → ℝ := fun p => a₀ p + σ p.1 * (A * p.1 + 0 * p.2 - a₀ p) with haeq
  set b : ℝ × ℝ → ℝ := fun p => b₀ p + σ p.1 * (0 * p.1 + 1 * p.2 - b₀ p) with hbeq
  have has : ContDiff ℝ ∞ a :=
    ha.add ((hσs.comp contDiff_fst).mul
      (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).sub ha))
  have hbs : ContDiff ℝ ∞ b := hb.add ((hσs.comp contDiff_fst).mul
    (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).sub hb))
  set S : Set (ℝ × ℝ) := Icc (-τ) 0 ×ˢ Icc (c - R) (c + R) with hS
  have hSK : S ⊆ K := prod_mono (Icc_subset_Icc (by linarith) le_rfl) Subset.rfl
  -- values before the change
  have hb₀v : ∀ p ∈ S, |b₀ p - p.2| ≤ B * |p.1| := fun p hp => by
    obtain ⟨ξ, hξ, he⟩ := exists_eq_fderiv_segment (hb.differentiable (by simp)) (0, p.2) p
    have hξK : ξ ∈ K := ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset
      (show ((0 : ℝ), p.2) ∈ K from ⟨⟨by norm_num, le_rfl⟩, hp.2⟩) (hSK hp) hξ
    rw [hb0 _ (((hmemI _).1 hp.2).trans hR'.le), sub_self, mul_zero, add_zero, sub_zero] at he
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hBle ξ hξK) (abs_nonneg _)
  have ha₀v : ∀ p ∈ S, A * p.1 ≤ a₀ p := fun p hp => by
    obtain ⟨ξ, hξ, he⟩ := exists_eq_fderiv_segment (ha.differentiable (by simp)) (0, p.2) p
    have hξK : ξ ∈ K := ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset
      (show ((0 : ℝ), p.2) ∈ K from ⟨⟨by norm_num, le_rfl⟩, hp.2⟩) (hSK hp) hξ
    rw [ha0 _ (((hmemI _).1 hp.2).trans hR'.le), sub_self, mul_zero, add_zero, sub_zero,
      sub_zero] at he
    rw [he]
    exact mul_le_mul_of_nonpos_right ((hMle ξ hξK).trans hAM) hp.1.2
  -- the partial derivatives
  have hpart : ∀ p ∈ S, m ≤ fderiv ℝ a p (1, 0) ∧ |fderiv ℝ a p (0, 1)| ≤ δ ∧
      1 / 2 ≤ fderiv ℝ b p (0, 1) ∧ |fderiv ℝ b p (1, 0)| ≤ Bu := by
    intro p hp
    set s := σ p.1
    set s' := deriv Real.smoothTransition (-p.1 / η) * (-1 / η) with hs'
    obtain ⟨eau, eav⟩ := fderiv_blend (ha.differentiable (by simp) p) (hσd p.1) A 0
    obtain ⟨ebu, ebv⟩ := fderiv_blend (hb.differentiable (by simp) p) (hσd p.1) 0 1
    change fderiv ℝ a p (1, 0) = _ at eau
    change fderiv ℝ a p (0, 1) = _ at eav
    change fderiv ℝ b p (1, 0) = _ at ebu
    change fderiv ℝ b p (0, 1) = _ at ebv
    simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero, mul_one] at eau eav ebu ebv
    rw [eau, eav, ebu, ebv]
    refine blend_bounds (hσI p.1) ((min_le_right _ _).trans (hM1.trans hAM)) hB0 hδ0.le
      (min_le_right _ _) ?_
    rcases le_or_gt p.1 (-η) with hfar | hnear
    · obtain ⟨e1, e2⟩ := hσ1 p.1 hfar
      exact Or.inl ⟨e1, by simp [e2], by simp [e2]⟩
    · have hp1 : |p.1| ≤ η := abs_le.2 ⟨hnear.le, hp.1.2.trans hη0.le⟩
      have hp2 := (hmemI p.2).1 hp.2
      have hs'0 : s' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (Real.deriv_smoothTransition_nonneg _) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hη0.le)
      have hs'b : |s'| * |p.1| ≤ 15 := by
        rw [hs', abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hη0,
          abs_of_nonneg (Real.deriv_smoothTransition_nonneg _), mul_assoc]
        refine (mul_le_mul (Real.deriv_smoothTransition_le _) ?_ (by positivity)
          (by norm_num)).trans_eq (mul_one (15 : ℝ))
        rw [one_div_mul_eq_div, div_le_one hη0]
        exact hp1
      refine Or.inr ⟨hau p (hp1.trans ((min_le_left _ _).trans (min_le_right _ _))) hp2,
        (hav p (hp1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
          (min_le_left _ _)))) hp2).le,
        (hbv p (hp1.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
          (min_le_right _ _)))) hp2).le, hBle p (hSK hp),
        mul_nonneg_of_nonpos_of_nonpos hs'0 (sub_nonpos.2 (ha₀v p hp)), ?_⟩
      rw [abs_mul, abs_sub_comm]
      calc |s'| * |b₀ p - p.2| ≤ |s'| * (B * |p.1|) :=
            mul_le_mul_of_nonneg_left (hb₀v p hp) (abs_nonneg _)
        _ = |s'| * |p.1| * B := by ring
        _ ≤ 15 * B := mul_le_mul_of_nonneg_right hs'b hB0
  have hδm : δ * (2 * Bu) ≤ m / 2 := by
    have h := min_le_left (m / (4 * (Bu + 1))) (1 / 4)
    rw [← hδ, le_div_iff₀ (by positivity)] at h
    nlinarith [hδ0]
  have hBu0 : 0 ≤ Bu := by positivity
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (a p, b p) with hg
  have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hdg : ∀ p ∈ S, Function.Injective (fderiv ℝ g p) := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hpart p hp
    exact injective_fderiv_of_dominant (has.differentiable (by simp) p)
      (hbs.differentiable (by simp) p) hm0 hδ0.le hδm h1 h2 h3 h4
  have hinj : InjOn g S := injOn_of_dominant hconv (has.differentiable (by simp))
    (hbs.differentiable (by simp)) hm0 hδ0.le hδm hpart
  -- along horizontal segments
  have hlineS : ∀ p ∈ S, ((0 : ℝ), p.2) ∈ S := fun p hp =>
    ⟨⟨by linarith, le_rfl⟩, hp.2⟩
  have hzeroline : ∀ v, |v - c| ≤ R → a (0, v) = 0 ∧ b (0, v) = v := fun v hv => by
    simp [haeq, hbeq, hσ0 0 le_rfl, ha0 v (hv.trans hR'.le), hb0 v (hv.trans hR'.le)]
  have hfar : ∀ p : ℝ × ℝ, p.1 ≤ -η → g p = (p.1 / (2 * τ), p.2) := fun p hp => by
    simp [hg, haeq, hbeq, (hσ1 _ hp).1, hA, div_eq_inv_mul]
  have hmono : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 < q.1 → a p < a q := fun p hp q hq e hlt => by
    obtain ⟨ξ, hξ, e1⟩ := exists_eq_fderiv_segment (has.differentiable (by simp)) p q
    rw [e, sub_self, mul_zero, add_zero] at e1
    nlinarith [(hpart ξ (hconv.segment_subset hp hq hξ)).1]
  have hclose : ∀ p ∈ S, |b p - p.2| ≤ ε := fun p hp => by
    rcases le_or_gt p.1 (-η) with hf | hn
    · rw [show b p = p.2 from congrArg Prod.snd (hfar p hf), sub_self, abs_zero]
      exact hε.le
    · obtain ⟨ξ, hξ, e1⟩ := exists_eq_fderiv_segment (hbs.differentiable (by simp)) (0, p.2) p
      rw [(hzeroline _ ((hmemI _).1 hp.2)).2, sub_self, mul_zero, add_zero, sub_zero] at e1
      rw [e1, abs_mul]
      have h4 := (hpart ξ (hconv.segment_subset (hlineS p hp) hp hξ)).2.2.2
      have hη' : η ≤ ε / (Bu + 1) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at hη'
      have hp1 : |p.1| ≤ η := abs_le.2 ⟨hn.le, hp.1.2.trans hη0.le⟩
      nlinarith [abs_nonneg p.1, abs_nonneg (fderiv ℝ b ξ (1, 0))]
  have hval : ∀ p ∈ S, (p.1 < 0 → a p < 0) ∧ (-τ < p.1 → -(1 / 2) < a p) ∧
      (-(θ * τ) < p.1 → -(θ / 2) < a p) := fun p hp => by
    have hat : ∀ u, u ≤ -η → a (u, p.2) = u / (2 * τ) := fun u hu =>
      congrArg Prod.fst (hfar (u, p.2) hu)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (hzeroline _ ((hmemI _).1 hp.2)).1 ▸ hmono p hp _ (hlineS p hp) rfl h
    · have h' := hmono (-τ, p.2) ⟨⟨le_rfl, by linarith⟩, hp.2⟩ p hp rfl h
      rw [hat _ (by linarith)] at h'
      convert h' using 1
      field_simp
    · have h' := hmono (-(θ * τ), p.2) ⟨⟨by nlinarith, by nlinarith⟩, hp.2⟩ p hp rfl h
      rw [hat _ (by linarith)] at h'
      convert h' using 1
      field_simp
  refine ⟨g, has.prodMk hbs, fun p hp => by simp [hg, haeq, hbeq, hσ0 _ hp], hdg, hinj,
    fun p hp => ⟨hclose p hp, (hval p hp).1, (hval p hp).2.1, fun h => hfar p (by linarith),
      (hval p hp).2.2⟩, ?_⟩
  -- the image of the open band
  exact exists_band_preimage (has.prodMk hbs) hτ ⟨hθ, hθ1⟩ hrb hrbR hε hdg
    (fun p h => hfar p (by linarith)) (fun v hv => (hzeroline v hv).1) hclose

end DefectTQFT.FRS

end
