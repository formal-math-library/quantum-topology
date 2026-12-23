/-
Lines before and behind a sheet of a surface.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.EndBox
import Canon.Lemmas.BarNatan.EmbeddedLocal.TeeWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.ThreeSheets

/-!
# Moving a line across a sheet

Let a line join two sheets of a surface, and pass a third one without meeting it.  The line sum does
not change when the line is moved so that it meets the third sheet.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_of_touch`: the line sums agree.
-/

open Set Function Filter Metric Topology FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {l : ℂ × ℝ →L[ℝ] ℝ} {a b c d e r : ℝ} {p q : ℂ × ℝ}
  {γ γ' : ℝ → ℂ × ℝ} {Φ Ψ : ℂ × ℝ → ℂ × ℝ}

namespace IsSheetChart

/-- The coordinates near a sheet, seen from the other side. -/
theorem neg (h : IsSheetChart Ω U l e r Φ Ψ) :
    IsSheetChart Ω U l e r (fun q => Φ (q.1, -q.2)) fun p => ((Ψ p).1, -(Ψ p).2) where
  contDiff := h.contDiff.comp (contDiff_fst.prodMk contDiff_snd.neg)
  contDiff_inv := h.contDiff_inv.fst.prodMk h.contDiff_inv.snd.neg
  leftInverse q := by simp [h.leftInverse _]
  rightInverse p := by simp [h.rightInverse _]
  apply_eq q := h.apply_eq _
  mem q hq := h.mem _ (by simpa [Prod.norm_def] using hq)
  mem_iff q hq := (h.mem_iff _ (by simpa [Prod.norm_def] using hq)).trans neg_eq_zero

/-- A line whose height over a sheet is changed. -/
theorem isLine (h : IsSheetChart Ω U l e r Φ Ψ) (hγ : IsLine U Ω l a b p q γ) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (h' : ∀ t ∈ Icc a' b', (k =ᶠ[𝓝 t] fun t => (Ψ (γ t)).2) ∨
      (((Ψ (γ t)).1, k t) ∈ ball (0 : ℂ × ℝ) r ∧ (k t = 0 → deriv k t ≠ 0))) {p' q' : ℂ × ℝ}
    (hp : Φ ((Ψ (γ a')).1, k a') = p') (hq : Φ ((Ψ (γ b')).1, k b') = q') :
    IsLine U Ω l a' b' p' q' fun t => Φ ((Ψ (γ t)).1, k t) := by
  have hc : ContDiff ℝ ∞ fun t => Φ ((Ψ (γ t)).1, k t) :=
    h.contDiff.comp ((h.contDiff_inv.comp hγ.contDiff).fst.prodMk hk)
  have heq : ∀ {t}, (k =ᶠ[𝓝 t] fun t => (Ψ (γ t)).2) →
      (fun t => Φ ((Ψ (γ t)).1, k t)) =ᶠ[𝓝 t] γ := fun {t} ht => by
    filter_upwards [ht] with s hs
    rw [hs, h.rightInverse]
  refine ⟨hc, fun t => ?_, hp, hq, fun t ht => ?_, fun t ht htU => ?_⟩
  · rw [h.apply_eq, h.im_inv, hγ.apply_apply, add_sub_cancel]
  · rcases h' t ht with h1 | h1
    · rw [(heq h1).eq_of_nhds]
      exact hγ.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩
    · exact h.mem _ h1.1
  · rcases h' t ht with h1 | ⟨h1, h2⟩
    · rw [(heq h1).eq_of_nhds] at htU ⊢
      rw [(heq h1).deriv_eq]
      exact hγ.crossesAt t ⟨ha.trans ht.1, ht.2.trans hb⟩ htU
    · have h3 : (Ψ (Φ ((Ψ (γ t)).1, k t))).2 = 0 := by
        rw [h.leftInverse]
        exact (h.mem_iff _ h1).1 htU
      refine (h.crossesAt_iff (γ := fun t => Φ ((Ψ (γ t)).1, k t))
        (hc.differentiable (by simp) t) (by rwa [h.leftInverse]) h3).2 ?_
      simp only [h.leftInverse _] at h3 ⊢
      exact h2 h3

end IsSheetChart

/-- A part of a line is a line. -/
theorem IsLine.part {a' b' : ℝ} (h : IsLine U Ω l a b p q γ) (ha : a ≤ a') (hb : b' ≤ b) :
    IsLine U Ω l a' b' (γ a') (γ b') γ :=
  ⟨h.contDiff, h.apply_apply, rfl, rfl, fun t ht => h.mem t ⟨ha.trans ht.1, ht.2.trans hb⟩,
    fun t ht => h.crossesAt t ⟨ha.trans ht.1, ht.2.trans hb⟩⟩

variable {V : Type*} [AddCommGroup V] {F F' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}

/-- **Moving a line to a sheet beneath it.**  Two lines agree except near one sheet of the surface.
The one line meets this sheet, the other one passes above it and meets the surface only at its ends.
Then they have the same line sum. -/
theorem TubeTheory.lineSum_eq_of_above (L : TubeTheory Ω V) (hU : L.IsSurface U)
    (hS : IsSheetChart Ω U l e r Φ Ψ) (hr : 0 < r) (hγ : IsLine U Ω l a b p q γ)
    (hγ' : IsLine U Ω l a b p q γ') (hac : a < c) (hcd : c < d) (hdb : d < b)
    (h : ∀ t ∈ Icc a b, t ∉ Ioo c d → γ t = γ' t)
    (hN : ∀ t ∈ Icc c d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hN' : ∀ t ∈ Icc c d, Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) (r / 2)) (ht : ∃ t ∈ Icc c d, γ t ∈ U)
    (hoff : ∀ t ∈ Ioo a b, γ' t ∉ U) (hpos : ∀ t ∈ Icc c d, 0 < (Ψ (γ' t)).2)
    (hF : AlongOn Ω U γ a b F m) (hF' : AlongOn Ω U γ' a b F' m') :
    L.lineSum F U m = L.lineSum F' U m' := by
  obtain ⟨t₀, ht₀, ht₀U⟩ := ht
  have hUo : IsOpen (Ω \ U) := L.isOpen.sdiff (L.isClosed hU)
  set g : ℝ → ℂ := fun t => (Ψ (γ' t)).1 with hg
  set k : ℝ → ℝ := fun t => (Ψ (γ' t)).2
  have hgc : ContDiff ℝ ∞ g := (hS.contDiff_inv.comp hγ'.contDiff).fst
  have hkc : ContDiff ℝ ∞ k := (hS.contDiff_inv.comp hγ'.contDiff).snd
  have him : ∀ t, (g t).im = t - e := fun t => by rw [hg, hS.im_inv, hγ'.apply_apply]
  have hgk : ∀ t, Φ (g t, k t) = γ' t := fun t => hS.rightInverse _
  have hN2 : ∀ t ∈ Icc c d, ‖g t‖ < r / 2 ∧ k t < r / 2 := fun t ht => by
    have h1 := hN' t ht
    rw [mem_ball_zero_iff, Prod.norm_def, sup_lt_iff] at h1
    exact ⟨h1.1, (le_abs_self _).trans_lt h1.2⟩
  -- a bump
  obtain ⟨x₁, χ, hcx, hxd, hχ, hχI, hχ1, hχ0⟩ : ∃ (x₁ : ℝ) (χ : ℝ → ℝ), c < x₁ ∧ x₁ < d ∧
      ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ t in 𝓝 x₁, χ t = 1) ∧
        ∀ t, t ∉ Ioo c d → ∀ᶠ s in 𝓝 t, χ s = 0 := by
    let χ : ContDiffBump ((c + d) / 2) :=
      ⟨(d - c) / 8, (d - c) / 4, by linarith, by linarith⟩
    refine ⟨(c + d) / 2, χ, by linarith, by linarith, χ.contDiff, fun t => ⟨χ.nonneg, χ.le_one⟩,
      χ.eventuallyEq_one, fun t ht => ?_⟩
    have h1 : (d - c) / 4 < dist t ((c + d) / 2) := by
      rw [Real.dist_eq, lt_abs]
      rcases not_and_or.1 ht with h2 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds h1)] with s hs using χ.zero_of_le_dist (le_of_lt hs)
  -- the lines with the height `u` near the time `x₁`
  let κ : (ℝ → ℝ) → ℝ → ℝ := fun u t => k t + χ t * (u t - k t)
  have hκc : ∀ {u}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ (κ u) := fun hu =>
    hkc.add (hχ.mul (hu.sub hkc))
  have hκk : ∀ u t, t ∉ Ioo c d → κ u =ᶠ[𝓝 t] k := fun u t ht => by
    filter_upwards [hχ0 t ht] with s hs
    simp only [κ, hs, zero_mul, add_zero]
  have hκu : ∀ u, κ u =ᶠ[𝓝 x₁] u := fun u => by
    filter_upwards [hχ1] with s hs
    simp only [κ, hs, one_mul, add_sub_cancel]
  have hκ : ∀ u t, κ u t = (1 - χ t) * k t + χ t * u t := fun u t => by
    simp only [κ]
    ring
  have hκI : ∀ {u : ℝ → ℝ} {t : ℝ}, t ∈ Icc c d → 0 ≤ u t → u t < r / 2 →
      (g t, κ u t) ∈ ball (0 : ℂ × ℝ) (r / 2) ∧ 0 ≤ κ u t ∧ (κ u t = 0 → u t = 0) :=
    fun {u t} ht h1 h2 => by
      have h3 := hpos t ht
      have h4 := hN2 t ht
      have h5 := mul_nonneg (sub_nonneg.2 (hχI t).2) h3.le
      have h6 := mul_nonneg (hχI t).1 h1
      rw [mem_ball_zero_iff, Prod.norm_def, sup_lt_iff, hκ, Real.norm_of_nonneg (add_nonneg h5 h6)]
      refine ⟨⟨h4.1, convex_Iio (r / 2) h4.2 h2 (sub_nonneg.2 (hχI t).2) (hχI t).1
        (sub_add_cancel _ _)⟩, add_nonneg h5 h6, fun h0 => ?_⟩
      rw [add_eq_zero_iff_of_nonneg h5 h6, mul_eq_zero, or_iff_left h3.ne', sub_eq_zero] at h0
      rw [← one_mul (u t), h0.1]
      exact h0.2
  have hΦk : ∀ u t, t ∉ Ioo c d → (fun t => Φ (g t, κ u t)) =ᶠ[𝓝 t] γ' := fun u t ht => by
    filter_upwards [hκk u t ht] with s hs
    rw [hs, hgk]
  have hline : ∀ {u : ℝ → ℝ} {a' b' : ℝ} {p' q' : ℂ × ℝ}, ContDiff ℝ ∞ u → a ≤ a' → b' ≤ b →
      (∀ t ∈ Icc a' b', t ∈ Ioo c d →
        0 ≤ u t ∧ u t < r / 2 ∧ (u t = 0 → t = x₁ ∧ deriv u x₁ ≠ 0)) →
      Φ (g a', κ u a') = p' → Φ (g b', κ u b') = q' →
      IsLine U Ω l a' b' p' q' fun t => Φ (g t, κ u t) := by
    intro u a' b' p' q' hu ha hb h1 hp hq
    refine hS.isLine hγ' (hκc hu) ha hb (fun t ht => ?_) hp hq
    by_cases htc : t ∈ Ioo c d
    · obtain ⟨h2, h3, h4⟩ := h1 t ht htc
      have h5 := hκI (Ioo_subset_Icc_self htc) h2 h3
      refine Or.inr ⟨ball_subset_ball (half_le_self hr.le) h5.1, fun h0 => ?_⟩
      obtain ⟨rfl, h6⟩ := h4 (h5.2.2 h0)
      rwa [(hκu u).deriv_eq]
    · exact Or.inl (hκk u t htc)
  -- coordinates near the second line, pushed to the sheet at the time `x₁`
  let h₀ : ℝ → ℝ := κ 0
  have hh₀ : ContDiff ℝ ∞ h₀ := hκc contDiff_const
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have hh0 : ∀ t ∈ Icc c d, 0 ≤ h₀ t ∧ h₀ t < r / 2 := fun t ht => by
    obtain ⟨h1, h2, -⟩ := hκI (u := 0) ht le_rfl (half_pos hr)
    rw [mem_ball_zero_iff, Prod.norm_def, sup_lt_iff] at h1
    exact ⟨h2, (le_abs_self _).trans_lt h1.2⟩
  let G : ℂ × ℝ → ℂ × ℝ := fun q => Φ (g q.1.re + q.2, h₀ q.1.re + q.1.im)
  have hG : IsWindow univ G := by
    have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him' : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have hx : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im + e := him'.add contDiff_const
    refine (isWindow_id.comp_of_inverse hS.contDiff hS.contDiff_inv hS.leftInverse
      hS.rightInverse).comp_of_inverse
        (f := fun q => (g q.1.re + q.2, h₀ q.1.re + q.1.im))
        (g := fun q => ((q.1.im + e : ℝ) + (q.2 - h₀ (q.1.im + e) : ℝ) * Complex.I,
          q.1.re - (g (q.1.im + e)).re))
        (((hgc.comp hre).add (hof.comp contDiff_snd)).prodMk ((hh₀.comp hre).add him'))
        (((hof.comp hx).add ((hof.comp (contDiff_snd.sub (hh₀.comp hx))).mul contDiff_const)).prodMk
          (hre.sub (Complex.reCLM.contDiff.comp (hgc.comp hx)))) (fun q => ?_) fun q => ?_
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [him]
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [him]
  have hG0 : ∀ x : ℝ, G ((x : ℂ), (0 : ℝ)) = Φ (g x, h₀ x) := fun x => by simp [G]
  have hGγ : ∀ x, x ∉ Ioo c d → (fun x : ℝ => G ((x : ℂ), (0 : ℝ))) =ᶠ[𝓝 x] γ' := fun x hx => by
    simpa only [hG0] using hΦk 0 x hx
  have hGd : ∀ x : ℝ, x ∉ Ioo c d → fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0) = deriv γ' x :=
    fun x hx => by
      have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) (1, 0) x :=
        (hasDerivAt_id x).ofReal_comp.prodMk (hasDerivAt_const x 0)
      rw [← (hGγ x hx).deriv_eq]
      exact ((hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hnc : ∀ {t}, t ≤ c → t ∉ Ioo c d := fun h1 h2 => h2.1.not_ge h1
  have hnd : ∀ {t}, d ≤ t → t ∉ Ioo c d := fun h1 h2 => h2.2.not_ge h1
  have hend : ∀ x ∈ Icc a b, x ∉ Ioo c d → γ' x ∈ U → G ((x : ℂ), (0 : ℝ)) ∈ U ∧
      CrossesAt U (fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0)) (G ((x : ℂ), (0 : ℝ))) :=
    fun x hx hxc hxU => by
      rw [hGd x hxc, (hGγ x hxc).eq_of_nhds]
      exact ⟨hxU, hγ'.crossesAt x hx hxU⟩
  have ha := hend a ⟨le_rfl, hab.le⟩ (hnc hac.le) hF'.apply_mem.1
  have hb := hend b ⟨hab.le, le_rfl⟩ (hnd hdb.le) hF'.apply_mem.2
  have hball : ∀ x ∈ Icc c d, ∀ y z : ℝ, |y| < r / 2 → |z| < r / 2 →
      (g x + y, h₀ x + z) ∈ ball (0 : ℂ × ℝ) r := fun x hx y z hy hz => by
    rw [mem_ball_zero_iff, Prod.norm_def, sup_lt_iff]
    have h1 := hh0 x hx
    refine ⟨(norm_add_le _ _).trans_lt ?_, (norm_add_le _ _).trans_lt ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [(hN2 x hx).1]
    · rw [Real.norm_of_nonneg h1.1, Real.norm_eq_abs]
      linarith [h1.2]
  have hGΩ : ∀ x ∈ Icc a b, G ((x : ℂ), (0 : ℝ)) ∈ Ω := fun x hx => by
    by_cases hxc : x ∈ Ioo c d
    · rw [hG0]
      exact hS.mem _ (by simpa using hball x (Ioo_subset_Icc_self hxc) 0 0 (by simpa) (by simpa))
    · rw [(hGγ x hxc).eq_of_nhds]
      exact hγ'.mem x hx
  have hGU : ∀ x ∈ Ioc a c ∪ Ico d b, G ((x : ℂ), (0 : ℝ)) ∉ U := fun x hx => by
    have h1 : x ∈ Ioo a b ∧ x ∉ Ioo c d := by
      rcases hx with hx | hx
      · exact ⟨⟨hx.1, hx.2.trans_lt (hcd.trans hdb)⟩, hnc hx.2⟩
      · exact ⟨⟨(hac.trans hcd).trans_le hx.1, hx.2⟩, hnd hx.1⟩
    rw [(hGγ x h1.2).eq_of_nhds]
    exact hoff x h1.1
  obtain ⟨W, ψ, δ, ρ, hW, hδ, hρ, hψ, hψ', hψa, hψx, hψb, hW0, hWb, hWT, hWT'⟩ :=
    exists_teeWindow (h₀ := h₀) hG L.isOpen hUo hac hcx hxd hdb hGΩ ha.1 hb.1 ha.2 hb.2 hGU
      (half_pos hr) (fun q hq h1 h2 => hS.mem_iff _ (hball _ hq _ _ h2 h1))
      (fun x hx => (hh0 x hx).1) (hκu 0)
  have hWu : ∀ u : ℝ → ℝ, (∀ t ∈ Ioo c d, |u t| ≤ δ) → ∀ x : ℝ,
      W (x + (χ (ψ x) * u (ψ x) / δ : ℝ) * Complex.I, 0) = Φ (g (ψ x), κ u (ψ x)) := by
    intro u hu x
    have h1 : h₀ (ψ x) + χ (ψ x) * u (ψ x) = κ u (ψ x) := by simp [h₀, hκ]
    by_cases hx : ψ x ∈ Ioo c d
    · have h2 : |χ (ψ x) * u (ψ x) / δ| ≤ 1 := by
        rw [abs_div, abs_of_pos hδ, div_le_one hδ, abs_mul, abs_of_nonneg (hχI _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχI _).2).trans (hu _ hx)
      rw [hWb x _ (Ioo_subset_Icc_self hx) h2, mul_div_cancel₀ _ hδ.ne', ← h1]
      simp [G]
    · have h2 := (hχ0 _ hx).self_of_nhds
      rw [h2, zero_mul, zero_div, Complex.ofReal_zero, zero_mul, add_zero, hW0, hG0, ← h1, h2,
        zero_mul, add_zero]
  -- how far the lines leave the sheet
  obtain ⟨ε, hε, hεr, hεδ⟩ : ∃ ε > 0, ε * (1 + (d - c)) < r / 2 ∧ ε * (1 + (d - c)) < δ := by
    have h1 : 0 < 1 + (d - c) := by linarith
    have h2 : 0 < min (r / 2) δ := lt_min (half_pos hr) hδ
    refine ⟨min (r / 2) δ / 2 / (1 + (d - c)), by positivity, ?_⟩
    rw [div_mul_cancel₀ _ h1.ne']
    exact ⟨(half_lt_self h2).trans_le (min_le_left _ _),
      (half_lt_self h2).trans_le (min_le_right _ _)⟩
  have hεt : ∀ t ∈ Icc c d, |ε * (t - x₁)| ≤ ε * (1 + (d - c)) := fun t ht => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩) hε.le
  have hε1 : ε ≤ ε * (1 + (d - c)) := le_mul_of_one_le_right hε.le (by linarith)
  -- the lines that cross the sheet at the time `x₁`
  let u : ℝ → ℝ → ℝ := fun σ t => σ * (ε * (t - x₁))
  have huc : ∀ σ, ContDiff ℝ ∞ (u σ) := fun σ =>
    contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hud : ∀ σ t, HasDerivAt (u σ) (σ * ε) t := fun σ t => by
    simpa using (((hasDerivAt_id t).sub_const x₁).const_mul ε).const_mul σ
  have huI : ∀ {σ t : ℝ}, |σ| = 1 → t ∈ Icc c d → |u σ t| ≤ ε * (1 + (d - c)) := by
    intro σ t hσ ht
    rw [abs_mul, hσ, one_mul]
    exact hεt t ht
  have hux : ∀ σ, κ (u σ) x₁ = 0 := fun σ => by
    rw [(hκu _).eq_of_nhds]
    simp [u]
  have hxU : Φ (g x₁, 0) ∈ U := by
    refine (hS.mem_iff _ ?_).2 rfl
    simpa [Prod.norm_def, hr] using (hN2 x₁ ⟨hcx.le, hxd.le⟩).1.trans (half_lt_self hr)
  have hul : ∀ {σ a' b' : ℝ} {p' q' : ℂ × ℝ}, |σ| = 1 → a ≤ a' → b' ≤ b →
      (∀ t ∈ Icc a' b', 0 ≤ σ * (t - x₁)) → Φ (g a', κ (u σ) a') = p' →
      Φ (g b', κ (u σ) b') = q' → IsLine U Ω l a' b' p' q' fun t => Φ (g t, κ (u σ) t) :=
    fun {σ a' b' p' q'} hσ ha hb h1 => hline (huc σ) ha hb fun t ht htc => by
      have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
      refine ⟨?_, (le_abs_self _).trans_lt ((huI hσ (Ioo_subset_Icc_self htc)).trans_lt hεr),
        fun h2 => ⟨?_, ?_⟩⟩
      · exact (mul_nonneg hε.le (h1 t ht)).trans_eq (mul_left_comm _ _ _)
      · simpa [u, hσ0, hε.ne', sub_eq_zero] using h2
      · rw [(hud σ x₁).deriv]
        exact mul_ne_zero hσ0 hε.ne'
  have hka : ∀ u, Φ (g a, κ u a) = γ a := fun u => by
    rw [(hΦk u a (hnc hac.le)).eq_of_nhds, hγ.apply_left, hγ'.apply_left]
  have hkb : ∀ u, Φ (g b, κ u b) = γ b := fun u => by
    rw [(hΦk u b (hnd hdb.le)).eq_of_nhds, hγ.apply_right, hγ'.apply_right]
  have hl₁ := hul (σ := -1) (by simp) le_rfl (hxd.trans hdb).le (b' := x₁)
    (fun t ht => by linarith [ht.2]) (hka _) (congrArg (fun s => Φ (g x₁, s)) (hux _))
  have hl₂ := hul (σ := 1) (by simp) (hac.trans hcx).le le_rfl (a' := x₁)
    (fun t ht => by linarith [ht.1]) (congrArg (fun s => Φ (g x₁, s)) (hux _)) (hkb _)
  have hl₃ := hline (u := fun _ => ε) contDiff_const le_rfl le_rfl
    (fun t _ _ => ⟨hε.le, hε1.trans_lt hεr, fun h => absurd h hε.ne'⟩) (hka fun _ => ε)
      (hkb fun _ => ε)
  obtain ⟨f₁, m₁, hf₁⟩ := hl₁.exists_alongOn L.isOpen hUo (hac.trans hcx).le hF.apply_mem.1 hxU
  obtain ⟨f₂, m₂, hf₂⟩ := hl₂.exists_alongOn L.isOpen hUo (hxd.trans hdb).le hxU hF.apply_mem.2
  obtain ⟨f₃, m₃, hf₃⟩ := hl₃.exists_alongOn L.isOpen hUo hab.le hF.apply_mem.1 hF.apply_mem.2
  have h₃ : L.lineSum f₃ U m₃ = L.lineSum f₁ U m₁ + L.lineSum f₂ U m₂ := by
    let β : ℝ → ℝ := fun x => χ (ψ x) * u 1 (ψ x) / δ
    have hm : StrictMono ψ := strictMono_of_deriv_pos hψ'
    have hβ : ContDiff ℝ ∞ β := ((hχ.comp hψ).mul ((huc 1).comp hψ)).div_const δ
    have hsupp : ∀ x, ψ x ∉ Ioo c d → β x = 0 := fun x hx => by
      simp [β, (hχ0 _ hx).self_of_nhds]
    obtain ⟨C, hC⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
        fun x hx => by
          by_contra h1
          refine hx (hsupp x fun h2 => h1 ⟨?_, ?_⟩)
          · exact hm.le_iff_le.1 (hψa.trans_le (hac.trans h2.1).le)
          · exact hm.le_iff_le.1 ((h2.2.trans hdb).le.trans_eq hψb.symm)).deriv
    have hWσ : ∀ σ : ℝ, |σ| = 1 → ∀ x : ℝ,
        W (x + (σ * β x : ℝ) * Complex.I, 0) = Φ (g (ψ x), κ (u σ) (ψ x)) := fun σ hσ x => by
      rw [← hWu (u σ) (fun t ht => (huI hσ (Ioo_subset_Icc_self ht)).trans hεδ.le)]
      congr 5
      simp only [β, u]
      ring
    refine L.lineSum_eq_add_of_tee hU hW hρ ⟨hWT, hWT'⟩ (β := β) (β' := fun x => χ (ψ x) * ε / δ) hβ
      hC ?_ ?_ (fun x _ => ⟨?_, ?_⟩) (((hχ.comp hψ).mul contDiff_const).div_const δ)
      (fun x _ => ⟨?_, ?_⟩) ?_ ?_ ?_
    · simp [β, u, hψx]
    · have h1 : β =ᶠ[𝓝 (3 / 2)] fun x => u 1 (ψ x) / δ := by
        filter_upwards [hψ.continuous.continuousAt.eventually (hψx ▸ hχ1)] with x hx
        simp only [β, hx, one_mul]
      have h2 : HasDerivAt (fun x => u 1 (ψ x) / δ) (1 * ε * deriv ψ (3 / 2) / δ) (3 / 2) :=
        ((hud 1 _).comp _ (hψ.differentiable (by simp) (3 / 2)).hasDerivAt).div_const δ
      rw [h1.deriv_eq, h2.deriv]
      have := hψ' (3 / 2)
      positivity
    · have h1 : 0 ≤ (x - 3 / 2) * (ψ x - x₁) := by
        rw [← hψx]
        rcases le_total x (3 / 2) with h2 | h2
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h2) (sub_nonpos.2 (hm.monotone h2))
        · exact mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hm.monotone h2))
      refine (mul_nonneg (div_nonneg (mul_nonneg (hχI (ψ x)).1 hε.le) hδ.le) h1).trans_eq ?_
      simp only [β, u]
      ring
    · by_cases hx : ψ x ∈ Ioo c d
      · rw [abs_div, abs_of_pos hδ, div_lt_one hδ, abs_mul, abs_of_nonneg (hχI _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχI _).2).trans_lt
          ((huI (by simp) (Ioo_subset_Icc_self hx)).trans_lt hεδ)
      · simp [hsupp x hx]
    · exact div_nonneg (mul_nonneg (hχI _).1 hε.le) hδ.le
    · rw [div_lt_one hδ]
      exact (mul_le_of_le_one_left hε.le (hχI _).2).trans_lt (hε1.trans_lt hεδ)
    · have h1 : (fun x : ℝ => W (x - β x * Complex.I, 0)) =
          fun x => Φ (g (ψ x), κ (u (-1)) (ψ x)) := funext fun x => by
        rw [← hWσ (-1) (by simp)]
        simp [sub_eq_add_neg]
      rw [h1]
      exact AlongOn.comp_of_continuous hm hψ.continuous hl₁.apply_apply (by rwa [hψa, hψx])
    · have h1 : (fun x : ℝ => W (x + β x * Complex.I, 0)) =
          fun x => Φ (g (ψ x), κ (u 1) (ψ x)) := funext fun x => by
        rw [← hWσ 1 (by simp), one_mul]
      rw [h1]
      exact AlongOn.comp_of_continuous hm hψ.continuous hl₂.apply_apply (by rwa [hψb, hψx])
    · simp only [hWu (fun _ => ε) fun t _ => (abs_of_pos hε).trans_le (hε1.trans hεδ.le)]
      exact AlongOn.comp_of_continuous hm hψ.continuous hl₃.apply_apply (by rwa [hψa, hψb])
  obtain ⟨G₁, n₁, G₂, n₂, hG₁, hG₂, hsum⟩ := hF.exists_lineSum_eq_add L hγ.apply_apply
    ⟨hac.le.trans ht₀.1, ht₀.2.trans hdb.le⟩ ht₀U
  have hball' : ∀ {u : ℝ → ℝ} {t : ℝ}, t ∈ Icc c d → 0 ≤ u t → u t < r / 2 →
      Ψ (Φ (g t, κ u t)) ∈ ball (0 : ℂ × ℝ) (r / 2) := fun {u t} ht h1 h2 => by
    rw [hS.leftInverse]
    exact (hκI ht h1 h2).1
  have e₁ : L.lineSum G₁ U n₁ = L.lineSum f₁ U m₁ := by
    refine L.lineSum_eq_of_lastBox hU hS hr (hγ.part le_rfl (ht₀.2.trans hdb.le)) hl₁ ht₀.1 hcx.le
      hac.le (fun t ht => ?_) (fun t ht => hN t ⟨ht.1, ht.2.trans ht₀.2⟩) (fun t ht => ?_) hG₁ hf₁
    · exact (h t ⟨ht.1, ht.2.trans (hcd.trans hdb).le⟩ (hnc ht.2)).trans
        (hΦk _ t (hnc ht.2)).eq_of_nhds.symm
    · have h1 : t ∈ Icc c d := ⟨ht.1, ht.2.trans hxd.le⟩
      exact hball' h1 (by simp only [u]; nlinarith [ht.2])
        ((le_abs_self _).trans_lt ((huI (by simp) h1).trans_lt hεr))
  have e₂ : L.lineSum G₂ U n₂ = L.lineSum f₂ U m₂ := by
    refine L.lineSum_eq_of_firstBox hU hS hr (hγ.part (hac.le.trans ht₀.1) le_rfl) hl₂ ht₀.2 hxd.le
      hdb.le (fun t ht => ?_) (fun t ht => hN t ⟨ht₀.1.trans ht.1, ht.2⟩) (fun t ht => ?_) hG₂ hf₂
    · exact (h t ⟨(hac.trans hcd).le.trans ht.1, ht.2⟩ (hnd ht.1)).trans
        (hΦk _ t (hnd ht.1)).eq_of_nhds.symm
    · have h1 : t ∈ Icc c d := ⟨hcx.le.trans ht.1, ht.2⟩
      exact hball' h1 (by simp only [u]; nlinarith [ht.1])
        ((le_abs_self _).trans_lt ((huI (by simp) h1).trans_lt hεr))
  have e₃ : L.lineSum F' U m' = L.lineSum f₃ U m₃ := by
    refine L.lineSum_eq_of_sheetChart hU hS hγ'.contDiff hγ'.apply_apply hl₃.contDiff
      hl₃.apply_apply contDiff_id (fun t => by simp) surjective_id hab.le (fun t ht => ?_) hF' hf₃
    by_cases htc : t ∈ Ioo c d
    · have h1 := Ioo_subset_Icc_self htc
      have h2 := hκI (u := fun _ => ε) h1 hε.le (hε1.trans_lt hεr)
      have hsub : ball (0 : ℂ × ℝ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
      rw [id, hS.leftInverse]
      exact Or.inr ⟨hsub (hN' t h1), hsub h2.1, Or.inl (mul_pos (hpos t h1)
        (h2.2.1.lt_of_ne fun h0 => hε.ne' (h2.2.2 h0.symm)))⟩
    · have h1 := hΦk (fun _ => ε) t htc
      exact Or.inl ⟨hγ'.mem t ht, hγ'.crossesAt t ht, h1.eq_of_nhds, h1.deriv_eq⟩
  rw [hsum, e₁, e₂, e₃, h₃]

/-- **Moving a line across a sheet.**  Two lines agree except near one sheet of the surface.  The
one line meets this sheet, the other one meets the surface only at its ends.  Then they have the
same line sum. -/
theorem TubeTheory.lineSum_eq_of_touch (L : TubeTheory Ω V) (hU : L.IsSurface U)
    (hS : IsSheetChart Ω U l e r Φ Ψ) (hr : 0 < r) (hγ : IsLine U Ω l a b p q γ)
    (hγ' : IsLine U Ω l a b p q γ') (hac : a < c) (hcd : c < d) (hdb : d < b)
    (h : ∀ t ∈ Icc a b, t ∉ Ioo c d → γ t = γ' t)
    (hN : ∀ t ∈ Icc c d, Ψ (γ t) ∈ ball (0 : ℂ × ℝ) (r / 2))
    (hN' : ∀ t ∈ Icc c d, Ψ (γ' t) ∈ ball (0 : ℂ × ℝ) (r / 2)) (ht : ∃ t ∈ Icc c d, γ t ∈ U)
    (hoff : ∀ t ∈ Ioo a b, γ' t ∉ U) (hF : AlongOn Ω U γ a b F m)
    (hF' : AlongOn Ω U γ' a b F' m') : L.lineSum F U m = L.lineSum F' U m' := by
  have hk : Continuous fun t => (Ψ (γ' t)).2 := (hS.contDiff_inv.comp hγ'.contDiff).continuous.snd
  have h0 : ∀ t ∈ Icc c d, (Ψ (γ' t)).2 ≠ 0 := fun t ht h0 =>
    hoff t ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
      ((hS.mem_iff_inv (ball_subset_ball (half_le_self hr.le) (hN' t ht))).2 h0)
  rcases (h0 c ⟨le_rfl, hcd.le⟩).lt_or_gt with h1 | h1
  · refine L.lineSum_eq_of_above hU hS.neg hr hγ hγ' hac hcd hdb h
      (fun t ht => by simpa [Prod.norm_def] using hN t ht)
      (fun t ht => by simpa [Prod.norm_def] using hN' t ht) ht hoff (fun t ht => ?_) hF hF'
    by_contra! h2
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hk.continuousOn ⟨h1.le, neg_nonpos.1 h2⟩
    exact h0 s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  · refine L.lineSum_eq_of_above hU hS hr hγ hγ' hac hcd hdb h hN hN' ht hoff (fun t ht => ?_)
      hF hF'
    by_contra! h2
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hk.continuousOn ⟨h2, h1.le⟩
    exact h0 s ⟨hs.1, hs.2.trans ht.2⟩ hs0

end RefinedNotions.EmbeddedLocal
