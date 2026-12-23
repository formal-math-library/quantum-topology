/-
Solutions of linear Cauchy-Riemann systems on the triangle are smooth up to the edges and have
bounded derivatives at the ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Fold
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.Transverse.LinearRegularity

/-!
# Regularity on the triangle

A continuous solution of a linear Cauchy-Riemann system on the triangle with values in `ℝ^d` on
the edges is smooth up to the edges.  If it is bounded near an end, where the coefficients and
the right-hand side have bounded derivatives, so does it: cut off before that end it solves such
a system on the strip, with the coefficients folded into that end.

## Main results

* `FarFloer.Signs.contDiffOn_triangleStrip_of_equation`: smoothness up to the edges.
* `FarFloer.Signs.hasBoundedDerivs_of_equation`: bounded derivatives at an end.
-/

open Set Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip openStrip
  isOpen_openStrip openStrip_subset_strip)
open FarFloer.ContactIndependence (triangleStrip)
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- **Smoothness at a point of an edge.**  The point is read by a translation of the half plane,
reflected for the edge `s = 1`. -/
theorem contDiffWithinAt_edge {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {g u : ℝ × ℝ → Fin d → ℂ} (hA : ContDiffOn ℝ ∞ A triangleStrip)
    (hB : ContDiffOn ℝ ∞ B triangleStrip) (hg : ContDiffOn ℝ ∞ g triangleStrip)
    (hsq : ∀ x ∈ triangleStrip, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContinuousOn u triangleStrip) (hsm : ContDiffOn ℝ ∞ u openStrip)
    (heq : ∀ z ∈ openStrip, fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0)
    {c t₀ : ℝ} (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hL : ∀ z, L (L z) = z) {η : ℝ} (hη : η * η = 1)
    (hL₁ : L (1, 0) = (η, 0)) (hL₂ : L (0, 1) = (0, 1)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmaps : ∀ z ∈ closedRect r₀ r₀, (c, t₀) + L z ∈ triangleStrip)
    (hopen : ∀ z ∈ openRect r₀ r₀, (c, t₀) + L z ∈ openStrip)
    (hback : ∀ y ∈ strip, 0 ≤ (L (y - (c, t₀))).1) (hc : c = 0 ∨ c = 1) :
    ContDiffWithinAt ℝ ∞ u triangleStrip (c, t₀) := by
  set e : ℝ × ℝ → ℝ × ℝ := fun z => (c, t₀) + L z with he
  have hes : ContDiff ℝ ∞ e := contDiff_const.add L.contDiff
  have hw : ∀ z : ℝ × ℝ, L z = z.1 • (η, (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := fun z => by
    rw [← hL₁, ← hL₂, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hR : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => e q.1) (closedRect r₀ r₀ ×ˢ univ)
      triangleStrip := fun q hq => hmaps q.1 hq.1
  have hAe := hA.comp ((hes.comp contDiff_fst).contDiffOn) hR
  have hBe := hB.comp ((hes.comp contDiff_fst).contDiffOn) hR
  have hge := hg.comp ((hes.comp contDiff_fst).contDiffOn) hR
  have h00 : e (0, 0) = (c, t₀) := by simp [he, Prod.mk_zero_zero]
  obtain ⟨r, hr, hsmooth⟩ := exists_contDiffOn_closedRect (P := TorusChart.coordIm d)
    (A := fun q => η • A (e q.1)) (B := fun q => η • (g (e q.1) - B (e q.1) q.2))
    (u := u ∘ e) isOpen_univ hr₀ hr₀ (hAe.const_smul η)
    ((hge.sub (hBe.clm_apply contDiffOn_snd)).const_smul η)
    (fun q hq v => by
      simp only [smul_apply, map_smul, smul_smul, hη, one_smul]
      exact hsq _ (hR hq) v)
    (fun v h₁ h₂ => by
      have hx : (c, t₀) ∈ triangleStrip := h00 ▸ hmaps (0, 0) ⟨⟨le_rfl, hr₀.le⟩, by
        constructor <;> linarith⟩
      have h₃ : TorusChart.coordIm d (A (c, t₀) v) = 0 := by
        rw [show η • A (e (0, 0)) = η • A (c, t₀) by rw [h00], smul_apply, map_smul] at h₂
        exact (smul_eq_zero.1 h₂).resolve_left fun h => by simp [h] at hη
      have h := hinj _ hx hc v
      simp only [h₁, h₃, norm_zero, add_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h)
    (hu.comp hes.continuous.continuousOn fun z hz => hmaps z hz) (mapsTo_univ _ _)
    (hsm.comp hes.contDiffOn fun z hz => hopen z hz)
    (fun z hz => by
      have hd : DifferentiableAt ℝ u (e z) := (hsm.differentiableOn (by simp)).differentiableAt
        (isOpen_openStrip.mem_nhds (hopen z hz))
      have hf := hd.hasFDerivAt.comp z ((L.hasFDerivAt).const_add (c, t₀))
      have h1 : fderiv ℝ (u ∘ e) z = (fderiv ℝ u (e z)).comp L := hf.fderiv
      have hη' : ((η, 0) : ℝ × ℝ) = η • ((1 : ℝ), (0 : ℝ)) := by simp
      simp only [dirDeriv, h1, ContinuousLinearMap.comp_apply, hL₁, hL₂, Function.comp_apply,
        hη', map_smul, smul_apply]
      rw [← heq (e z) (hopen z hz), add_sub_cancel_right, smul_add])
    (fun t ht => by
      have hz : ((0 : ℝ), t) ∈ closedRect r₀ r₀ := ⟨⟨le_rfl, hr₀.le⟩, ht⟩
      refine hedge _ (hmaps _ hz) ?_
      simp [he, hw]
      exact hc)
  -- back at the point
  set e' : ℝ × ℝ → ℝ × ℝ := fun y => L (y - (c, t₀)) with he'
  have hes' : ContDiff ℝ ∞ e' := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0' : e' (c, t₀) = 0 := by simp [he']
  have hnhds : e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∈ 𝓝 (c, t₀) :=
    hes'.continuous.continuousAt.preimage_mem_nhds (by
      rw [h0']
      exact prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
        (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
  have hfin : ContDiffWithinAt ℝ ∞ ((u ∘ e) ∘ e')
      (e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∩ triangleStrip) (c, t₀) :=
    (hsmooth (e' (c, t₀)) (by rw [h0']; exact ⟨⟨le_rfl, hr.le⟩, by simp [hr.le]⟩)).comp
      (c, t₀) hes'.contDiffAt.contDiffWithinAt fun y hy =>
        ⟨⟨hback y hy.2.1, hy.1.1.2.le⟩, hy.1.2.1.le, hy.1.2.2.le⟩
  refine (hfin.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hnhds)
    self_mem_nhdsWithin)).congr (fun y _ => ?_) ?_ <;> simp [he, he', hL]

/-- **Smoothness up to the edges.** -/
theorem contDiffOn_triangleStrip_of_equation {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {g u : ℝ × ℝ → Fin d → ℂ} (hA : ContDiffOn ℝ ∞ A triangleStrip)
    (hB : ContDiffOn ℝ ∞ B triangleStrip) (hg : ContDiffOn ℝ ∞ g triangleStrip)
    (hsq : ∀ x ∈ triangleStrip, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContinuousOn u triangleStrip) (hsm : ContDiffOn ℝ ∞ u openStrip)
    (heq : ∀ z ∈ openStrip, fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ triangleStrip, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0) :
    ContDiffOn ℝ ∞ u triangleStrip := by
  rintro ⟨s, t₀⟩ hx
  rcases hx.1.1.1.eq_or_lt with h0 | h0
  · obtain rfl : 0 = s := h0
    have ht : t₀ ≠ 0 := fun h => hx.2 (by simp [h, Prod.mk_zero_zero])
    set r₀ := min (1 / 2) (|t₀| / 2) with hr₀
    have hr : 0 < r₀ := lt_min (by norm_num) (by positivity)
    have h12 : r₀ ≤ 1 / 2 := min_le_left _ _
    have ht2 : r₀ ≤ |t₀| / 2 := min_le_right _ _
    refine contDiffWithinAt_edge hA hB hg hsq hinj hu hsm heq hedge
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (fun z => rfl) (η := 1) (one_mul 1) rfl rfl hr
      (fun z hz => ⟨⟨?_, mem_univ _⟩, fun h => ?_⟩) (fun z hz => ⟨?_, mem_univ _⟩)
      (fun y hy => by simpa using hy.1.1) (Or.inl rfl)
    · simp
      exact ⟨hz.1.1, hz.1.2.trans (by linarith)⟩
    · have h' := congrArg Prod.snd (mem_singleton_iff.1 h)
      simp at h'
      have : |t₀| ≤ r₀ := by
        rw [show t₀ = -z.2 by linarith, abs_neg]
        exact abs_le.2 hz.2
      linarith [abs_pos.2 ht]
    · simp
      exact ⟨hz.1.1, hz.1.2.trans (by linarith)⟩
  rcases hx.1.1.2.eq_or_lt with h1 | h1
  · obtain rfl : s = 1 := h1
    refine contDiffWithinAt_edge hA hB hg hsq hinj hu hsm heq hedge flipS
      (fun z => by simp [flipS_apply]) (η := -1) (by norm_num) (by simp [flipS_apply])
      (by simp [flipS_apply]) (show (0 : ℝ) < 1 / 2 by norm_num)
      (fun z hz => ⟨⟨?_, mem_univ _⟩, fun h => ?_⟩) (fun z hz => ⟨?_, mem_univ _⟩)
      (fun y hy => by simpa [flipS_apply] using hy.1.2) (Or.inr rfl)
    · simp [flipS_apply]
      constructor <;> linarith [hz.1.1, hz.1.2]
    · have h' := congrArg Prod.fst (mem_singleton_iff.1 h)
      simp [flipS_apply] at h'
      linarith [hz.1.2]
    · simp [flipS_apply]
      constructor <;> linarith [hz.1.1, hz.1.2]
  · exact (hsm.contDiffAt (isOpen_openStrip.mem_nhds ⟨⟨h0, h1⟩, mem_univ _⟩)).contDiffWithinAt

/-- The fold of the strip into the end `σ`. -/
theorem exists_endFold (σ : ℤˣ) : ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ F ∧
    MapsTo F strip (endRegion σ 0) ∧ (∀ p, (F p).1 = p.1) ∧
    (∀ p : ℝ × ℝ, 2 ≤ ((σ : ℤ) : ℝ) * p.2 → F p = p) ∧
    ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * p.2 ≤ -2 → F p = endMap (-1) p := by
  refine ⟨fun p => endMap (-σ) (cornerFold (endMap (-σ) p)), ?_, fun p hp => ?_, fun p => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · exact (endMap (-σ)).toContinuousLinearEquiv.contDiff.comp ((contDiff_fst.prodMk
      ((contDiff_foldTime 1).comp contDiff_snd)).comp
        (endMap (-σ)).toContinuousLinearEquiv.contDiff)
  · obtain ⟨h₁, h₂⟩ := cornerFold_mem (endMap_mem_strip (-σ) hp)
    refine ⟨endMap_mem_strip (-σ) h₁, ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [endMap_apply] using h₂
  · simp [endMap_apply, cornerFold]
  · have : foldTime 1 (endMap (-σ) p).2 = (endMap (-σ) p).2 := foldTime_of_le one_pos (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply] at hp ⊢ <;> linarith)
    show endMap (-σ) ((endMap (-σ) p).1, foldTime 1 (endMap (-σ) p).2) = p
    rw [this]
    exact endMap_endMap _ p
  · have : foldTime 1 (endMap (-σ) p).2 = -(endMap (-σ) p).2 := foldTime_of_ge one_pos (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply] at hp ⊢ <;> linarith)
    show endMap (-σ) ((endMap (-σ) p).1, foldTime 1 (endMap (-σ) p).2) = endMap (-1) p
    rw [this]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function of the strip with bounded derivatives at both ends, in any order. -/
theorem hasUniformDerivBounds_of_endMaps {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f strip) {σ : ℤˣ}
    {T T' : ℝ} (h : HasBoundedDerivs (f ∘ endMap σ) T)
    (h' : HasBoundedDerivs (f ∘ endMap (-σ)) T') :
    HasUniformDerivBounds ⊤ (fun _ : Unit => f) strip := by
  have h₁ := Transverse.hasBoundedDerivs_mono (le_max_left T T') h
  have h₂ := Transverse.hasBoundedDerivs_mono (le_max_right T T') h'
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact Transverse.hasUniformDerivBounds_strip_of_ends hf
      (by simpa [endMap] using h₁) (by simpa [endMap] using h₂)
  · exact Transverse.hasUniformDerivBounds_strip_of_ends hf
      (by simpa [endMap] using h₂) (by simpa [endMap] using h₁)

/-- A function smooth near the end `σ` that vanishes before it is smooth on the strip. -/
theorem contDiffOn_strip_of_eq_zero {f : ℝ × ℝ → F} {σ : ℤˣ}
    (hf : ContDiffOn ℝ ∞ f (endRegion σ 0))
    (h0 : ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * p.2 < 3 → f p = 0) : ContDiffOn ℝ ∞ f strip := by
  intro p hp
  rcases lt_or_ge (((σ : ℤ) : ℝ) * p.2) 2 with h | h
  · have hopen : IsOpen {y : ℝ × ℝ | ((σ : ℤ) : ℝ) * y.2 < 3} :=
      isOpen_lt (continuous_const.mul continuous_snd) continuous_const
    exact ((contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      (mem_of_superset (hopen.mem_nhds (by simp; linarith)) fun y hy => h0 y hy)).contDiffWithinAt
  · exact (hf p ⟨hp, by show (0 : ℝ) < _; linarith⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((isOpen_end σ 0).mem_nhds (by
        show (0 : ℝ) < _
        linarith))))

/-- **Bounded derivatives at an end.**  A solution that is smooth and bounded near an end, with
values in `ℝ^d` on the edges, has bounded derivatives there when the coefficients and the
right-hand side do. -/
theorem hasBoundedDerivs_of_equation {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {g u : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ} (hA : ContDiffOn ℝ ∞ A (endRegion σ 0))
    (hB : ContDiffOn ℝ ∞ B (endRegion σ 0)) (hg : ContDiffOn ℝ ∞ g (endRegion σ 0)) {T : ℝ}
    (hAb : HasBoundedDerivs (A ∘ endMap σ) T) (hBb : HasBoundedDerivs (B ∘ endMap σ) T)
    (hgb : HasBoundedDerivs (g ∘ endMap σ) T)
    (hsq : ∀ x ∈ endRegion σ 0, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ endRegion σ 0, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContDiffOn ℝ ∞ u (endRegion σ 0)) {M : ℝ}
    (hM : ∀ x ∈ endRegion σ 0, ‖u x‖ ≤ M)
    (heq : ∀ z ∈ openStrip ∩ endRegion σ 0,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ endRegion σ 0, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0) :
    HasBoundedDerivs (u ∘ endMap σ) (max T 5) := by
  set ε : ℝ := ((σ : ℤ) : ℝ) with hε
  have hεε : ε * ε = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hε]
  obtain ⟨Φ, hΦ, hΦm, hΦ1, hΦid, hΦflip⟩ := exists_endFold σ
  set T' := max T 5
  have hT5 : 5 ≤ T' := le_max_right _ _
  have hfar : ∀ p ∈ halfStrip T', T' ≤ ε * (endMap σ p).2 := fun p hp => by
    rw [endMap_apply, ← mul_assoc, hεε, one_mul]
    exact hp.2
  have hnear : ∀ p ∈ halfStrip T', ε * (endMap (-σ) p).2 ≤ -5 := fun p hp => by
    have h5 : 5 ≤ p.2 := hT5.trans hp.2
    rw [endMap_apply, ← mul_assoc]
    simp only [Units.val_neg, Int.cast_neg, mul_neg, ← hε, hεε]
    linarith
  -- the folded fields
  have hfold : ∀ {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ K (endRegion σ 0) → HasBoundedDerivs (K ∘ endMap σ) T →
      HasUniformDerivBounds ⊤ (fun _ : Unit => K ∘ Φ) strip := by
    intro K hK hKb
    have hKb' := Transverse.hasBoundedDerivs_mono (le_max_left T 5) hKb
    refine hasUniformDerivBounds_of_endMaps (hK.comp hΦ.contDiffOn hΦm) (σ := σ)
      (T := T') (T' := T')
      (Transverse.hasBoundedDerivs_congr hKb' fun p hp => ?_)
      (Transverse.hasBoundedDerivs_congr hKb' fun p hp => ?_)
    · simp only [Function.comp_apply]
      rw [hΦid _ (by linarith [hfar p hp])]
    · simp only [Function.comp_apply]
      rw [hΦflip _ (by linarith [hnear p hp])]
      congr 1
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
  have hA' := hfold hA hAb
  have hB' := hfold hB hBb
  -- the cut off solution
  set χ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (ε * p.2 - 3) with hχ
  set χ' : ℝ × ℝ → ℝ := fun p => ε * deriv Real.smoothTransition (ε * p.2 - 3) with hχ'
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hχs' : ContDiff ℝ ∞ χ' :=
    contDiff_const.mul (((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2).comp
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hχ0 : ∀ p : ℝ × ℝ, ε * p.2 < 3 → χ p = 0 ∧ χ' p = 0 := fun p hp => by
    refine ⟨Real.smoothTransition.zero_of_nonpos (by linarith), ?_⟩
    have h : Real.smoothTransition =ᶠ[𝓝 (ε * p.2 - 3)] fun _ => (0 : ℝ) :=
      mem_of_superset (Iio_mem_nhds (show ε * p.2 - 3 < 0 by linarith))
        fun t ht => Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
    simp [hχ', h.deriv_eq]
  have hχ1 : ∀ p : ℝ × ℝ, 4 < ε * p.2 → χ p = 1 ∧ χ' p = 0 := fun p hp => by
    refine ⟨Real.smoothTransition.one_of_one_le (by linarith), ?_⟩
    have h : Real.smoothTransition =ᶠ[𝓝 (ε * p.2 - 3)] fun _ => (1 : ℝ) :=
      mem_of_superset (Ioi_mem_nhds (show 1 < ε * p.2 - 3 by linarith))
        fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht)
    simp [hχ', h.deriv_eq]
  set v : ℝ × ℝ → Fin d → ℂ := fun p => χ p • u p with hv
  set g' : ℝ × ℝ → Fin d → ℂ := fun p => χ p • g p + χ' p • A p (u p) with hg'
  have hvs : ContDiffOn ℝ ∞ v strip := contDiffOn_strip_of_eq_zero (hχs.contDiffOn.smul hu)
    fun p hp => by simp [hv, (hχ0 p hp).1]
  have hgs : ContDiffOn ℝ ∞ g' strip := contDiffOn_strip_of_eq_zero
    ((hχs.contDiffOn.smul hg).add (hχs'.contDiffOn.smul (hA.clm_apply hu)))
    fun p hp => by simp [hg', hχ0 p hp]
  have hgb' : HasUniformDerivBounds ⊤ (fun _ : Unit => g') strip := by
    refine hasUniformDerivBounds_of_endMaps hgs (σ := σ) (T := T') (T' := T')
      (Transverse.hasBoundedDerivs_congr
        (Transverse.hasBoundedDerivs_mono (le_max_left T 5) hgb) fun p hp => ?_) ?_
    · simp [hg', hχ1 _ (by linarith [hfar p hp] : 4 < ε * (endMap σ p).2)]
    · refine Transverse.hasBoundedDerivs_congr (f := fun _ => (0 : Fin d → ℂ))
        ⟨contDiffOn_const, fun n => ⟨0, fun p hp => by simp⟩⟩ fun p hp => ?_
      simp [hg', hχ0 _ (by linarith [hnear p hp] : ε * (endMap (-σ) p).2 < 3)]
  have hMv : ∀ p ∈ strip, ‖v p‖ ≤ |M| := fun p hp => by
    rcases lt_or_ge (ε * p.2) 3 with h | h
    · simp [hv, (hχ0 p h).1]
    · rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        ((hM p ⟨hp, show (0 : ℝ) < ε * p.2 by linarith⟩).trans (le_abs_self M))
  have heqv : ∀ z ∈ openStrip, fderiv ℝ v z (1, 0) + (A ∘ Φ) z (fderiv ℝ v z (0, 1)) +
      (B ∘ Φ) z (v z) = g' z := by
    intro z hz
    rcases lt_or_ge (ε * z.2) 3 with h | h
    · have hopen : IsOpen {y : ℝ × ℝ | ε * y.2 < 3} :=
        isOpen_lt (continuous_const.mul continuous_snd) continuous_const
      have hev : v =ᶠ[𝓝 z] fun _ => 0 :=
        mem_of_superset (hopen.mem_nhds h) fun y hy => by simp [hv, (hχ0 y hy).1]
      rw [hev.fderiv_eq]
      simp [hv, hg', hχ0 z h]
    · have hzD : z ∈ endRegion σ 0 :=
        ⟨openStrip_subset_strip hz, show (0 : ℝ) < ε * z.2 by linarith⟩
      have hzi : endRegion σ 0 ∈ 𝓝 z := inter_mem (mem_of_superset
        (isOpen_openStrip.mem_nhds hz) openStrip_subset_strip) ((isOpen_end σ 0).mem_nhds hzD.2)
      have hdu : DifferentiableAt ℝ u z := (hu.contDiffAt hzi).differentiableAt (by simp)
      have hdχ : HasFDerivAt χ (χ' z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        refine ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
          (ε * z.2 - 3)).hasDerivAt.comp_hasFDerivAt z
          (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul ε).sub_const 3) |>.congr_fderiv ?_
        ext <;> simp [hχ', mul_comm]
      rw [show fderiv ℝ v z = _ from (hdχ.smul hdu.hasFDerivAt).fderiv]
      simp only [Function.comp_apply, hΦid z (by linarith : 2 ≤ ε * z.2), add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
        zero_smul, add_zero, mul_one, map_add, map_smul, hv, hg']
      rw [← heq z ⟨hz, hzD⟩]
      module
  have hedgev : ∀ t : ℝ, TorusChart.coordIm d (v (0, t)) = 0 ∧
      TorusChart.coordIm d (v (1, t)) = 0 := by
    have key : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t : ℝ, TorusChart.coordIm d (v (c, t)) = 0 := by
      intro c hc t
      rcases lt_or_ge (ε * t) 3 with h | h
      · simp [hv, (hχ0 (c, t) h).1]
      · have hcs : (c, t) ∈ strip := ⟨by rcases hc with rfl | rfl <;> simp, mem_univ _⟩
        rw [hv, map_smul, hedge (c, t) ⟨hcs, show (0 : ℝ) < ε * t by linarith⟩ hc, smul_zero]
    exact fun t => ⟨key 0 (Or.inl rfl) t, key 1 (Or.inr rfl) t⟩
  have hvb := Transverse.hasUniformDerivBounds_of_linear_equation (TorusChart.coordIm d)
    hA' hB' hgb' (fun p hp w => hsq _ (hΦm hp) w)
    (fun p hp he w => hinj _ (hΦm hp) (by rwa [hΦ1]) w)
    hMv hvs.continuousOn (hvs.mono openStrip_subset_strip) heqv hedgev
  refine Transverse.hasBoundedDerivs_congr (Transverse.hasBoundedDerivs_end hvb σ T') fun p hp => ?_
  simp [hv, hχ1 _ (by linarith [hfar p hp] : 4 < ε * (endMap σ p).2)]

end FarFloer.Signs
