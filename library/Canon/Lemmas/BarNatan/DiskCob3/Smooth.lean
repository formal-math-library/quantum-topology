/-
The functor from smooth to locally flat cobordisms in the cylinder.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Family
import Canon.Lemmas.BarNatan.DiskCob3.Flat
import Canon.Lemmas.BarNatan.DiskCob3.Rays
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.WallSlide

/-!
# From smooth cobordisms to locally flat ones

A smooth curve in the disc becomes radial near the circle when it is shrunk to half its size and
continued along the rays, and a smooth surface in the cylinder becomes vertical near the wall in the
same way.  This respects stacks, and so it is a functor from the category of smoothings and smooth
cobordisms to the one with locally flat curves and surfaces.

## Main definitions

* `BarNatan.DiskCob3.ofEmbedded B`: the functor.
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt)

noncomputable section

namespace BarNatan

open CylinderCobordism (solidCylinder)

/-- The curve `S`, shrunk to half its size and continued along the rays through the points of
`B`. -/
def withRays (B S : Set ℂ) : Set ℂ :=
  {z | 2 * z ∈ S ∨ z ∈ rays B ∧ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- The surface `C`, shrunk to half its radius and continued by the strips over the rays through the
points of `B`. -/
def withStrips (B : Set ℂ) (C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {p | (2 * p.1, p.2) ∈ C ∨ (p.1 ∈ rays B ∧ 1 / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1) ∧ p.2 ∈ Icc (0 : ℝ) 1}

variable {B T₀ T₁ S : Set ℂ} {C D : Set (ℂ × ℝ)}

/-- The levels of the continued surface. -/
theorem mem_withStrips {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (z, t) ∈ withStrips B C ↔ z ∈ withRays B {w | (w, t) ∈ C} :=
  or_congr Iff.rfl (and_iff_left ht)

theorem withStrips_subset (hC : C ⊆ solidCylinder) : withStrips B C ⊆ solidCylinder := by
  rintro ⟨z, t⟩ (h | ⟨h, ht⟩)
  · obtain ⟨h1, h2⟩ := EmbeddedCob3.mem_solidCylinder.1 (hC h)
    rw [norm_mul, Complex.norm_ofNat] at h1
    exact EmbeddedCob3.mem_solidCylinder.2 ⟨by linarith [norm_nonneg z], h2⟩
  · exact EmbeddedCob3.mem_solidCylinder.2 ⟨h.2.2, ht⟩

/-- **Straightening a surface near the wall.**  Homeomorphisms of the levels carry the continued
surface to the rays near the wall. -/
theorem exists_family_of_isCobordism (hC : CylinderCobordism.IsCobordism B T₀ T₁ C) :
    ∃ (f : ℂ → ℝ → ℂ) (r : ℝ), 0 < r ∧ r < 1 / 2 ∧ Continuous (fun p : ℂ × ℝ => f p.1 p.2) ∧
      (∀ t, Function.Bijective fun z => f z t) ∧ (∀ t z, 1 / 2 ≤ ‖z‖ → f z t = z) ∧
      (∀ z t, ‖f z t‖ = ‖z‖) ∧ ∀ z t, r < ‖z‖ → ‖z‖ ≤ 1 → t ∈ Icc (0 : ℝ) 1 →
        ((z, t) ∈ withStrips B C ↔ f z t ∈ rays B) := by
  obtain ⟨σ, δ, hδ, hδ1, hσc, hσb, hσ, hσw, hσC⟩ :=
    ComparisonTheorems.WehrliEmbedded.exists_bijOn_straight hC
  have hsub := hC.2.2.2.1
  let c : ℝ → ℝ := fun t => max 0 (min t 1)
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc' : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  have h2 : ∀ z : ℂ, ‖2 * z‖ = 2 * ‖z‖ := fun z => by rw [norm_mul, Complex.norm_ofNat]
  let f : ℂ → ℝ → ℂ := fun z t => if ‖z‖ ≤ 1 / 2 then (σ (2 * z, c t)).1 / 2 else z
  have hf1 : ∀ {z} t, ‖z‖ ≤ 1 / 2 → f z t = (σ (2 * z, c t)).1 / 2 := fun t h => if_pos h
  have hcyl : ∀ {z} t, ‖z‖ ≤ 1 / 2 → (2 * z, c t) ∈ solidCylinder := fun {z} t h =>
    EmbeddedCob3.mem_solidCylinder.2 ⟨by rw [h2]; linarith, hc t⟩
  have hf2 : ∀ t z, 1 / 2 ≤ ‖z‖ → f z t = z := fun t z h => by
    rcases h.eq_or_lt with h | h
    · rw [hf1 t h.ge, hσw _ (hcyl t h.ge) (by dsimp only; rw [h2, ← h]; norm_num)]
      exact mul_div_cancel_left₀ z two_ne_zero
    · exact if_neg h.not_ge
  have hn : ∀ z t, ‖f z t‖ = ‖z‖ := fun z t => by
    rcases le_total ‖z‖ (1 / 2) with h | h
    · rw [hf1 t h, norm_div, (hσ _).1, h2, Complex.norm_ofNat]
      linarith
    · rw [hf2 t z h]
  refine ⟨f, (1 - δ) / 2, by linarith, by linarith, ?_, fun t => ⟨fun z w h => ?_, fun y => ?_⟩,
    hf2, hn, fun z t hz hz1 ht => ?_⟩
  · have hcc : Continuous c := by fun_prop
    refine Continuous.if_le ?_ continuous_fst continuous_fst.norm continuous_const fun p hp => ?_
    · exact (continuous_fst.comp (hσc.comp (((continuous_const.mul continuous_fst)).prodMk
        (hcc.comp continuous_snd)))).div_const 2
    · exact (hf1 p.2 hp.le).symm.trans (hf2 p.2 p.1 hp.ge)
  · have hzw : ‖z‖ = ‖w‖ := by rw [← hn z t, ← hn w t]; exact congrArg norm h
    rcases le_total ‖z‖ (1 / 2) with h1 | h1
    · have h' : f z t = f w t := h
      rw [hf1 t h1, hf1 t (hzw ▸ h1)] at h'
      have h3 : σ (2 * z, c t) = σ (2 * w, c t) :=
        Prod.ext ((div_left_inj' two_ne_zero).1 h') (by rw [(hσ _).2, (hσ _).2])
      exact mul_left_cancel₀ two_ne_zero
        (congrArg Prod.fst (hσb.injOn (hcyl t h1) (hcyl t (hzw ▸ h1)) h3))
    · have h' : f z t = f w t := h
      rwa [hf2 t z h1, hf2 t w (hzw ▸ h1)] at h'
  · rcases le_total ‖y‖ (1 / 2) with h1 | h1
    · obtain ⟨⟨x, s⟩, hx, hxy⟩ := hσb.surjOn (hcyl t h1)
      obtain rfl : c t = s := by
        have := (hσ (x, s)).2
        rwa [hxy] at this
      have hx1 : ‖x / 2‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        linarith [(EmbeddedCob3.mem_solidCylinder.1 hx).1]
      refine ⟨x / 2, ?_⟩
      change f (x / 2) t = y
      rw [hf1 t hx1, mul_div_cancel₀ _ two_ne_zero, hxy]
      exact mul_div_cancel_left₀ y two_ne_zero
    · exact ⟨y, hf2 t y h1⟩
  · have hz0 : 0 < ‖z‖ := by linarith
    have key : ‖z‖ ≤ 1 / 2 → ((2 * z, t) ∈ C ↔ f z t ∈ rays B) := fun h => by
      have h3 := hσC (2 * z, t) (hc' t ht ▸ hcyl t h) (by dsimp only; rw [h2]; linarith)
      rw [h3, hf1 t h, hc' t ht]
      refine exists_congr fun p => and_congr_right fun _ => ?_
      rw [norm_div, (hσ _).1, h2, Complex.norm_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
        div_eq_iff two_ne_zero]
      push_cast
      ring_nf
    rw [mem_withStrips ht]
    rcases lt_trichotomy ‖z‖ (1 / 2) with h | h | h
    · rw [← key h.le]
      exact or_iff_left fun h' => h.not_ge h'.2.1
    · have h4 := key h.le
      rw [hf2 t z h.ge] at h4 ⊢
      exact ⟨fun h' => h'.elim h4.1 And.left, fun h' => Or.inl (h4.2 h')⟩
    · rw [hf2 t z h.le]
      refine ⟨fun h' => h'.elim (fun h' => ?_) And.left, fun h' => Or.inr ⟨h', h.le, hz1⟩⟩
      have := (EmbeddedCob3.mem_solidCylinder.1 (hsub h')).1
      rw [h2] at this
      linarith

/-! ### The continued curves and surfaces are locally flat -/

/-- A smooth curve is locally flat inside the disc. -/
theorem hasFlatChartAt_of_isNeatCurve (hS : CylinderCobordism.IsNeatCurve S) {z : ℂ} (hz : z ∈ S)
    (hz1 : ‖z‖ < 1) : HasFlatChartAt 2 1 S z := by
  obtain ⟨U, g, hU, hzU, hg, hv, h⟩ := hS z hz
  obtain ⟨v, -, hv⟩ := hv z hzU
  refine TopManifold.hasFlatChartAt_of_fderiv_ne_zero Complex.finrank_real_complex
    (hg.contDiffAt.of_le (by simp)) (fun h' => hv (by rw [h']; rfl)) ?_
  filter_upwards [hU.mem_nhds hzU, (isOpen_lt continuous_norm continuous_const).mem_nhds hz1]
    with w hw hw1
  have := Set.ext_iff.1 h w
  exact ⟨fun hwS => (this.1 ⟨hwS, hw⟩).2.2,
    fun h0 => (this.2 ⟨hw, mem_closedBall_zero_iff.2 (le_of_lt hw1), h0⟩).1⟩

/-- A smooth surface is locally flat inside the cylinder. -/
theorem hasFlatChartAt_of_isNeatSurface (hC : CylinderCobordism.IsNeatSurface C) {p : ℂ × ℝ}
    (hp : p ∈ C) (hp1 : p ∈ DiskCob3.openCylinder) : HasFlatChartAt 3 2 C p := by
  obtain ⟨U, g, hU, hpU, hg, hv, h⟩ := hC p hp
  obtain ⟨v, -, hv⟩ := hv p hpU
  refine TopManifold.hasFlatChartAt_of_fderiv_ne_zero
    (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
    (hg.contDiffAt.of_le (by simp)) (fun h' => hv (by rw [h']; rfl)) ?_
  filter_upwards [hU.mem_nhds hpU, DiskCob3.isOpen_openCylinder.mem_nhds hp1] with q hq hq1
  have := Set.ext_iff.1 h q
  exact ⟨fun hqC => (this.1 ⟨hqC, hq⟩).2.2,
    fun h0 => (this.2 ⟨hq, DiskCob3.openCylinder_subset hq1, h0⟩).1⟩

theorem finite_of_isSmoothing (hS : CylinderCobordism.IsSmoothing B S) :
    B.Finite ∧ ∀ b ∈ B, ‖b‖ = 1 :=
  ⟨hS.1, fun _ hb => mem_sphere_zero_iff_norm.1 (hS.2.2.2.2.symm.subset hb).2⟩

/-- The continued curve is locally flat inside the disc. -/
theorem hasFlatChartAt_withRays (hS : CylinderCobordism.IsSmoothing B S) {z : ℂ}
    (hz : z ∈ withRays B S) (hz1 : ‖z‖ < 1) : HasFlatChartAt 2 1 (withRays B S) z := by
  obtain ⟨hB, hB1⟩ := finite_of_isSmoothing hS
  obtain ⟨f, r, hr0, hr, hfc, hfb, hf, hfn, h⟩ :=
    exists_family_of_isCobordism (EmbeddedCob3.isCobordism_curtain hS)
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h' : ∀ w, r < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ withRays B S ↔ f w 0 ∈ rays B) := fun w hw hw1 => by
    rw [← h w 0 hw hw1 hI, mem_withStrips hI]
    simp [EmbeddedCob3.curtain]
  rcases lt_or_ge r ‖z‖ with hzr | hzr
  · obtain ⟨e, he⟩ : ∃ e : ℂ ≃ₜ ℂ, ∀ w, e w = f w 0 :=
      ⟨(IsHomeomorph.of_eq_off_isCompact (hfc.comp (continuous_id.prodMk continuous_const)) (hfb 0)
        (isCompact_closedBall (0 : ℂ) (1 / 2)) fun w hw => hf 0 w (by
          rw [mem_closedBall_zero_iff, not_le] at hw
          exact hw.le)).homeomorph, fun _ => rfl⟩
    have h1 := (hasFlatChartAt_rays hB hB1 ((h' z hzr hz1.le).1 hz)
      (norm_pos_iff.1 (by rw [hfn]; linarith))).image_homeomorph e.symm
    rw [← he, e.symm_apply_apply] at h1
    refine h1.of_inter_eq (W := {w | r < ‖w‖ ∧ ‖w‖ < 1}) ((isOpen_lt continuous_const
      continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) ⟨hzr, hz1⟩ ?_
    ext w
    rw [e.image_symm]
    refine and_congr_left fun hw => ?_
    rw [mem_preimage, he, h' w hw.1 hw.2.le]
  · have hz2 : 2 * z ∈ S := hz.resolve_right fun h' => by linarith [h'.2.1]
    have h1 := (hasFlatChartAt_of_isNeatCurve hS.2.2.2.1 hz2 (by
      rw [norm_mul, Complex.norm_ofNat]
      linarith)).image_homeomorph (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).symm
    have h2 : (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).symm (2 * z) = z :=
      (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).symm_apply_apply z
    rw [h2] at h1
    refine h1.of_inter_eq (W := {w | ‖w‖ < 1 / 2}) (isOpen_lt continuous_norm continuous_const)
      (by change ‖z‖ < 1 / 2; linarith) ?_
    ext w
    rw [Homeomorph.image_symm]
    refine and_congr_left fun hw => ?_
    exact (or_iff_left fun h' => (h'.2.1.trans_lt hw).false).symm

/-- The continued surface is locally flat inside the cylinder. -/
theorem hasFlatChartAt_withStrips (hC : CylinderCobordism.IsCobordism B T₀ T₁ C) {p : ℂ × ℝ}
    (hp : p ∈ withStrips B C) (hp1 : p ∈ DiskCob3.openCylinder) :
    HasFlatChartAt 3 2 (withStrips B C) p := by
  obtain ⟨hB, hB1⟩ := finite_of_isSmoothing hC.1
  obtain ⟨f, r, hr0, hr, hfc, hfb, hf, hfn, h⟩ := exists_family_of_isCobordism hC
  obtain ⟨z, t⟩ := p
  obtain ⟨hz1, ht0, ht1⟩ := DiskCob3.mem_openCylinder.1 hp1
  rcases lt_or_ge r ‖z‖ with hzr | hzr
  · obtain ⟨e, he⟩ := exists_homeomorph_of_family (X := ℂ) (T := ℝ) isOpen_ball
      (isCompact_closedBall (0 : ℂ) (1 / 2)) ball_subset_closedBall hfc hfb fun s w hw => hf s w (by
        rwa [mem_ball_zero_iff, not_lt] at hw)
    have h1 := ((hasFlatChartAt_rays hB hB1 ((h z t hzr hz1.le ⟨ht0.le, ht1.le⟩).1 hp)
      (norm_pos_iff.1 (by rw [hfn]; linarith))).preimage_fst t).image_homeomorph e.symm
    rw [← he, e.symm_apply_apply] at h1
    refine h1.of_inter_eq (W := {w | r < ‖w‖ ∧ ‖w‖ < 1} ×ˢ Ioo 0 1) (((isOpen_lt continuous_const
      continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).prod isOpen_Ioo)
      ⟨⟨hzr, hz1⟩, ht0, ht1⟩ ?_
    ext ⟨w, s⟩
    rw [e.image_symm]
    refine and_congr_left fun hw => ?_
    rw [mem_preimage, he, h w s hw.1.1 hw.1.2.le (Ioo_subset_Icc_self hw.2)]
    rfl
  · have hz2 : (2 * z, t) ∈ C := hp.resolve_right fun h' => by
      have := h'.1.2.1
      dsimp only at this
      linarith
    let e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
      (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).prodCongr (Homeomorph.refl ℝ)
    have h1 := (hasFlatChartAt_of_isNeatSurface hC.2.2.2.2.1 hz2
      (DiskCob3.mem_openCylinder.2 ⟨by
        rw [norm_mul, Complex.norm_ofNat]
        linarith, ht0, ht1⟩)).image_homeomorph e.symm
    have h2 : e.symm (2 * z, t) = (z, t) := e.symm_apply_apply (z, t)
    rw [h2] at h1
    refine h1.of_inter_eq (W := {q | ‖q.1‖ < 1 / 2})
      (isOpen_lt continuous_fst.norm continuous_const) (by change ‖z‖ < 1 / 2; linarith) ?_
    ext w
    rw [Homeomorph.image_symm]
    refine and_congr_left fun hw => ?_
    exact (or_iff_left fun h' => (h'.1.2.1.trans_lt hw).false).symm

namespace DiskCob3

/-! ### Isotopies -/

/-- A homeomorphism of the closed cylinder that fixes the points of its boundary is continued by the
identity. -/
theorem exists_homeomorph_of_bijOn {k : ℂ × ℝ → ℂ × ℝ} (hk : ContinuousOn k solidCylinder)
    (hb : BijOn k solidCylinder solidCylinder)
    (hfix : ∀ p ∈ solidCylinder, p ∉ openCylinder → k p = p) :
    ∃ e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ p ∈ solidCylinder, e p = k p) ∧ ∀ p ∉ openCylinder, e p = p := by
  classical
  have hc : IsClosed solidCylinder := isClosed_closedBall.prod isClosed_Icc
  let f : ℂ × ℝ → ℂ × ℝ := solidCylinder.piecewise k id
  have h1 : ∀ p ∈ solidCylinder, f p = k p := fun p hp => piecewise_eq_of_mem _ _ _ hp
  have h2 : ∀ p ∉ openCylinder, f p = p := fun p hp => by
    by_cases h : p ∈ solidCylinder
    · rw [h1 p h, hfix p h hp]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hf : Continuous f := by
    have h3 : ContinuousOn f openCylinderᶜ := continuousOn_id.congr fun p hp => h2 p hp
    have h4 := (hk.congr h1).union_of_isClosed h3 hc isOpen_openCylinder.isClosed_compl
    rwa [show solidCylinder ∪ openCylinderᶜ = univ from eq_univ_of_forall fun p =>
      (em (p ∈ openCylinder)).imp (fun h => openCylinder_subset h) id, continuousOn_univ] at h4
  have hmem : ∀ p, f p ∈ solidCylinder ↔ p ∈ solidCylinder := fun p => by
    by_cases h : p ∈ solidCylinder
    · exact iff_of_true (h1 p h ▸ hb.mapsTo h) h
    · rw [h2 p fun h' => h (openCylinder_subset h')]
  have hbij : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · by_cases hp : p ∈ solidCylinder
      · have hq : q ∈ solidCylinder := (hmem q).1 (h ▸ (hmem p).2 hp)
        exact hb.injOn hp hq (by rw [← h1 p hp, h, h1 q hq])
      · have hq : q ∉ solidCylinder := fun hq => hp ((hmem p).1 (h ▸ (hmem q).2 hq))
        rwa [h2 p fun h' => hp (openCylinder_subset h'),
          h2 q fun h' => hq (openCylinder_subset h')] at h
    · by_cases hq : q ∈ solidCylinder
      · obtain ⟨p, hp, rfl⟩ := hb.surjOn hq
        exact ⟨p, h1 p hp⟩
      · exact ⟨q, h2 q fun h' => hq (openCylinder_subset h')⟩
  exact ⟨(IsHomeomorph.of_eq_off_isCompact hf hbij
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun p hp => h2 p fun hp' => hp (openCylinder_subset hp')).homeomorph, h1, h2⟩

/-- Smooth surfaces that are isotopic have isotopic continuations. -/
theorem isotopic_withStrips (hC : CylinderCobordism.IsCobordism B T₀ T₁ C)
    (h : EmbeddedCob3.BoundaryIsotopic C D) : Isotopic (withStrips B C) (withStrips B D) := by
  obtain ⟨H, ε, hε, hH, hs, -, rfl⟩ := h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, -, hm, hm', hG⟩ := hs 1 one
  obtain ⟨k, hk, hkb, hkfix, hkC, -⟩ := ComparisonTheorems.WehrliEmbedded.exists_bijOn_of_wall hC
    (D := ∅) (g := H 1) finite_empty (fun _ h => h.elim)
    (hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨one, hp⟩)
    ⟨hm, fun p hp q hq e => by rw [← (hG p hp).1, e, (hG q hq).1],
      fun p hp => ⟨G p, hm' hp, (hG p hp).2.1⟩⟩
    (fun p hp hp' => (hG p hp).2.2.2 (hp'.imp (fun h => by rwa [h]) fun h => by rw [h]; linarith))
    fun p hp hp' => ((hG p hp).2.2.1 hp').1
  obtain ⟨e, he, he'⟩ := exists_homeomorph_of_bijOn hk hkb fun p hp hp' => hkfix p hp (by
    obtain ⟨z, t⟩ := p
    obtain ⟨h1, h2, h3⟩ := EmbeddedCob3.mem_solidCylinder.1 hp
    by_contra hn
    simp only [not_or] at hn
    exact hp' (mem_openCylinder.2 ⟨h1.lt_of_ne hn.1, h2.lt_of_ne' hn.2.1, h3.lt_of_ne hn.2.2⟩))
  have hsub : C ⊆ solidCylinder := hC.2.2.2.1
  have hCD : ∀ p, e p ∈ H 1 '' C ↔ p ∈ C := fun p => by
    rw [← hkC, ← image_congr fun q hq => he q (hsub hq), e.injective.mem_set_image]
  let s : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).prodCongr (Homeomorph.refl ℝ)
  have hs0 : ∀ p : ℂ × ℝ, 1 / 2 ≤ ‖p.1‖ → e (s p) = s p := fun p hp => he' _ fun h => by
    have h1 : ‖2 * p.1‖ < 1 := (mem_openCylinder (z := 2 * p.1) (t := p.2)).1 h |>.1
    rw [norm_mul, Complex.norm_ofNat] at h1
    linarith
  refine isotopic_iff.2 ⟨s.trans (e.trans s.symm), fun p hp => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, he', s.symm_apply_apply]
    refine fun h => hp ?_
    obtain ⟨h1, h2⟩ := (mem_openCylinder (z := 2 * p.1) (t := p.2)).1 h
    rw [norm_mul, Complex.norm_ofNat] at h1
    exact (mem_openCylinder (z := p.1) (t := p.2)).2 ⟨by linarith [norm_nonneg p.1], h2⟩
  · ext p
    obtain ⟨q, rfl⟩ := (s.trans (e.trans s.symm)).surjective p
    rw [(s.trans (e.trans s.symm)).injective.mem_set_image]
    set q' := (s.trans (e.trans s.symm)) q with hq'
    have h1 : e (s q) = s q' := by simp [hq']
    have h2 : s q' ∈ H 1 '' C ↔ s q ∈ C := h1 ▸ hCD (s q)
    refine or_congr h2.symm ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← s.injective ((hs0 q h.1.2.1).symm.trans h1)]
    · rwa [← s.injective (e.injective (h1.trans (hs0 q' h.1.2.1).symm))] at h

/-! ### The functor -/

/-- A smooth curve, shrunk and continued along the rays. -/
def ofSmoothing (S : EmbeddedCob3 B) : DiskCob3 B :=
  ⟨withRays B (EmbeddedCob3.curve S), by
    have hS : CylinderCobordism.IsSmoothing B (EmbeddedCob3.curve S) := S.2
    refine isSmoothing_of_radial hS.1 (fun _ hb => (hS.2.2.2.2.symm.subset hb).2)
      ((hS.2.1.isClosed.preimage (continuous_const.mul continuous_id)).union
        ((isClosed_rays hS.1).inter ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)))) ?_ ?_
      fun _ hz hz1 => hasFlatChartAt_withRays hS hz hz1
    · rintro z (h | h)
      · have := mem_closedBall_zero_iff.1 (hS.2.2.1 h)
        rw [norm_mul, Complex.norm_ofNat] at this
        exact mem_closedBall_zero_iff.2 (by linarith [norm_nonneg z])
      · exact mem_closedBall_zero_iff.2 h.2.2
    · refine ⟨1 / 2, by norm_num, fun z hz hz1 => ⟨fun h => ?_, fun h => Or.inr ⟨h, hz.le, hz1⟩⟩⟩
      refine (h.resolve_left fun h => ?_).1
      have := mem_closedBall_zero_iff.1 (hS.2.2.1 h)
      rw [norm_mul, Complex.norm_ofNat] at this
      linarith⟩

/-- A smooth cobordism, shrunk and continued by the strips, is a locally flat cobordism. -/
theorem isCobordism_withStrips {S S' : EmbeddedCob3 B}
    (hC : CylinderCobordism.IsCobordism B (EmbeddedCob3.curve S') (EmbeddedCob3.curve S) C)
    (hv : EmbeddedCob3.IsVertical C) :
    IsCobordism (ofSmoothing S) (ofSmoothing S') (withStrips B C) := by
  obtain ⟨hS', hS, hc, hsub, -, h0, h1, -⟩ := id hC
  obtain ⟨ε, hε, hv⟩ := hv
  have hlevel : ∀ {T : Set ℂ} {z : ℂ} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (∀ w, (w, t) ∈ C ↔ w ∈ T) →
      ((z, t) ∈ withStrips B C ↔ z ∈ withRays B T) := fun ht h => by
    rw [mem_withStrips ht]
    exact or_congr (h _) Iff.rfl
  refine .of_radial ?_ (withStrips_subset hsub) ⟨min ε 1, lt_min hε one_pos, fun z t ht ht' => ?_⟩
    ⟨min ε 1, lt_min hε one_pos, fun z t ht ht' => ?_⟩
    ⟨1 / 2, by norm_num, fun z t hz hz1 ht ht' => ?_⟩ fun p hp hp1 =>
      hasFlatChartAt_withStrips hC hp hp1
  · have hR := (isClosed_rays hS.1).inter ((isClosed_le (continuous_const (y := (1 / 2 : ℝ)))
      continuous_norm).inter (isClosed_le continuous_norm (continuous_const (y := (1 : ℝ)))))
    exact (hc.isClosed.preimage (by fun_prop : Continuous fun p : ℂ × ℝ => (2 * p.1, p.2))).union
      (hR.prod isClosed_Icc)
  · exact hlevel ⟨by linarith [min_le_right ε 1], ht'⟩ fun w =>
      ((hv w t).2 (by linarith [min_le_left ε 1]) ht').trans (h1 w)
  · exact hlevel ⟨ht, by linarith [min_le_right ε 1]⟩ fun w =>
      ((hv w t).1 ht (by linarith [min_le_left ε 1])).trans (h0 w)
  · refine ⟨fun h => ?_, fun h => Or.inr ⟨⟨h, hz.le, hz1⟩, ht, ht'⟩⟩
    refine (h.resolve_left fun h => ?_).1.1
    have := (EmbeddedCob3.mem_solidCylinder.1 (hsub h)).1
    rw [norm_mul, Complex.norm_ofNat] at this
    linarith

/-- **From smooth cobordisms to locally flat ones**: the functor that shrinks curves and surfaces to
half the radius and continues them along the rays through the points of `B`. -/
def ofEmbedded (B : Set ℂ) : EmbeddedCob3 B ⥤ DiskCob3 B where
  obj := ofSmoothing
  map {S S'} := Quotient.lift
    (fun C : {C : Set (ℂ × ℝ) // CylinderCobordism.IsCobordism B (EmbeddedCob3.curve S')
        (EmbeddedCob3.curve S) C ∧ EmbeddedCob3.IsVertical C} =>
      homMk (withStrips B C.1) (isCobordism_withStrips C.2.1 C.2.2))
    fun C _ h => homMk_eq_homMk.2 (isotopic_withStrips C.2.1 h)
  map_id S := by
    have : withStrips B (EmbeddedCob3.curtain (EmbeddedCob3.curve S)) =
        EmbeddedCob3.curtain (ofSmoothing S).curve := by
      ext ⟨z, t⟩
      exact or_and_right.symm
    exact homMk_eq_homMk.2 (this ▸ Isotopic.refl _)
  map_comp := by
    rintro S S' S'' ⟨C⟩ ⟨D⟩
    have : withStrips B (EmbeddedCob3.stack C.1 D.1) =
        EmbeddedCob3.stack (withStrips B C.1) (withStrips B D.1) := by
      ext ⟨z, t⟩
      have ht : t ∈ Icc (0 : ℝ) 1 ↔ 2 * t ∈ Icc (0 : ℝ) 1 ∨ 2 * t - 1 ∈ Icc (0 : ℝ) 1 := by
        simp only [mem_Icc]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases le_total t (1 / 2) with h' | h'
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rcases h with h | h <;> constructor <;> linarith
      change (_ ∨ _) ∨ _ ∧ t ∈ Icc (0 : ℝ) 1 ↔ (_ ∨ _) ∨ _ ∨ _
      rw [ht, and_or_left]
      exact or_or_or_comm
    exact homMk_eq_homMk.2 (this ▸ Isotopic.refl _)

end DiskCob3

end BarNatan
