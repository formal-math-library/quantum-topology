/-
Two functions with the same zero end, blended without critical points near that end.
-/
import Canon.Lemmas.DefectTQFT.Manifold.HalfLineRate
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.HalfLineBottom
import Canon.Lemmas.Manifold.MorsePostcomp
import Canon.Lemmas.Analysis.SmoothWave
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Blending two functions near an end

Let `f` and `g` be non-negative, vanish on an end of a collar and be regular there.  After an
increasing change `φ` of the value `φ ∘ g` dominates `f` near the end, and then the blend
`(1 - b λ) φ ∘ g + b λ f` increases along the collar for a cutoff `λ` decreasing in the collar
coordinate and every `b` in the unit interval.  So it has no critical point in the support of `λ`.

## Main results

* `Manifold.exists_endBlend`: the blend near an end where the functions are zero.
* `Manifold.exists_endBlend_one`: the blend near an end where they are one.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N]

variable [T2Space M] [CompactSpace N] {c : EuclideanHalfSpace 1 × N → M}
  (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
include hc hinj

/-- After an increasing change of the value one function can be blended with another near a
common zero end of both without a critical point in the support of the cutoff. -/
theorem exists_endBlend {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfe : ∀ y, f (c (halfLineMk 0, y)) = 0) (hge : ∀ y, g (c (halfLineMk 0, y)) = 0)
    (hfr : ∀ y, ¬ IsCriticalPoint I f (c (halfLineMk 0, y)))
    (hgr : ∀ y, ¬ IsCriticalPoint I g (c (halfLineMk 0, y))) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, 0 < deriv φ z) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ U : Set M, IsOpen U → (∀ y, c (halfLineMk 0, y) ∈ U) →
        ∃ cut : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ cut ∧ (∀ x, cut x ∈ Icc (0 : ℝ) 1) ∧
          (∀ y, ∀ᶠ x in 𝓝 (c (halfLineMk 0, y)), cut x = 1) ∧ tsupport cut ⊆ U ∧
          ∀ b ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport cut,
            ¬ IsCriticalPoint I (fun z => (1 - b * cut z) * φ (g z) + b * cut z * f z) x := by
  set Rf := halfLineRate (I := J) (f ∘ c)
  set Rg := halfLineRate (I := J) (g ∘ c)
  have hfs : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ (f ∘ c) := hf.comp hc.contMDiff
  have hgs : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ (g ∘ c) := hg.comp hc.contMDiff
  have hRf : Continuous Rf := continuous_halfLineRate hfs
  have hRg : Continuous Rg := continuous_halfLineRate hgs
  have hcrit : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ u → ∀ q,
      IsCriticalPoint ((𝓡∂ 1).prod J) (u ∘ c) q → IsCriticalPoint I u (c q) := fun {u} hu q hq => by
    refine ⟨hu.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun w => ?_⟩
    obtain ⟨v, rfl⟩ := ((hc q).mfderivToContinuousLinearEquiv (by simp)).surjective w
    have h := mfderiv_comp q (hu.mdifferentiableAt (x := c q) (by simp))
      (((hc q).contMDiffAt).mdifferentiableAt (by simp))
    rw [hq.2] at h
    exact (DFunLike.congr_fun h.symm v :)
  obtain ⟨η₀, hη₀, hpos⟩ := exists_forall_halfLineCoord_lt_mem
    (O := {q | 0 < Rf q} ∩ {q | 0 < Rg q})
    ((isOpen_lt continuous_const hRf).inter (isOpen_lt continuous_const hRg)) fun y =>
      ⟨halfLineRate_pos_of_bottom hfs (fun q => hf0 _) hfe fun h =>
          hfr y (hcrit hf _ h),
        halfLineRate_pos_of_bottom hgs (fun q => hg0 _) hge fun h =>
          hgr y (hcrit hg _ h)⟩
  set η₁ := η₀ / 2 with hη₁
  have hη₁0 : 0 < η₁ := half_pos hη₀
  set S : Set (EuclideanHalfSpace 1 × N) := (halfLineMk '' Icc 0 η₁) ×ˢ univ with hS
  have hSc : IsCompact S := (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
  have hSpos : ∀ q ∈ S, 0 < Rf q ∧ 0 < Rg q := by
    rintro ⟨p, y⟩ ⟨⟨t, ht, rfl⟩, -⟩
    refine hpos _ ?_
    show halfLineCoord (halfLineMk t) < η₀
    rw [halfLineCoord_mk_of_nonneg ht.1]
    linarith [ht.2, hη₁]
  have hmk : ∀ t ∈ Icc 0 η₁, ∀ y : N, ((halfLineMk t, y) : EuclideanHalfSpace 1 × N) ∈ S :=
    fun t ht y => ⟨⟨t, ht, rfl⟩, mem_univ y⟩
  obtain ⟨m, hm, hmle⟩ := hSc.exists_forall_le' hRg.continuousOn fun q hq => (hSpos q hq).2
  obtain ⟨B, hB⟩ := hSc.exists_bound_of_continuousOn hRf.continuousOn
  set M' : ℝ := max B 0 + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hcont : ∀ {h : EuclideanHalfSpace 1 × N → ℝ},
      ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ h → ∀ y,
        ContinuousOn (fun t => h (halfLineMk t, y)) (Icc 0 η₁) := fun hh y t ht =>
    ((hasDerivWithinAt_halfLine hh ht.1 y).continuousWithinAt).mono Icc_subset_Ici_self
  have hder : ∀ {h : EuclideanHalfSpace 1 × N → ℝ},
      ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ h → ∀ y, ∀ t ∈ interior (Icc 0 η₁),
        HasDerivAt (fun t => h (halfLineMk t, y)) (halfLineRate (I := J) h (halfLineMk t, y)) t :=
    fun hh y t ht => by
      rw [interior_Icc] at ht
      exact (hasDerivWithinAt_halfLine hh ht.1.le y).hasDerivAt (Ici_mem_nhds ht.1)
  have hgle : ∀ t ∈ Icc 0 η₁, ∀ y, m * t ≤ g (c (halfLineMk t, y)) := fun t ht y => by
    have h := (convex_Icc 0 η₁).mul_sub_le_image_sub_of_le_deriv (hcont hgs y)
      (fun s hs => ((hder hgs y s hs).differentiableAt).differentiableWithinAt)
      (C := m) (fun s hs => by
        rw [(hder hgs y s hs).deriv]
        exact hmle _ (hmk s (interior_subset hs) y)) 0 (left_mem_Icc.2 hη₁0.le) t ht ht.1
    simp only [comp_apply, sub_zero, hge] at h
    exact h
  have hfle : ∀ t ∈ Icc 0 η₁, ∀ y, f (c (halfLineMk t, y)) ≤ M' * t := fun t ht y => by
    have h := (convex_Icc 0 η₁).image_sub_le_mul_sub_of_deriv_le (hcont hfs y)
      (fun s hs => ((hder hfs y s hs).differentiableAt).differentiableWithinAt)
      (C := M') (fun s hs => by
        rw [(hder hfs y s hs).deriv]
        have h1 := (le_abs_self _).trans
          ((Real.norm_eq_abs _).ge.trans (hB _ (hmk s (interior_subset hs) y)))
        linarith [le_max_left B 0, hM']) 0 (left_mem_Icc.2 hη₁0.le) t ht ht.1
    simp only [comp_apply, sub_zero, hfe] at h
    exact h
  set K : ℝ := 2 * M' / m with hK
  have hK0 : 0 < K := by positivity
  have hden : 0 < 1 - Real.exp (-K) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hK0))
  set φ : ℝ → ℝ := fun z => (1 - Real.exp (-K * z)) / (1 - Real.exp (-K)) with hφ
  have hφs : ContDiff ℝ ∞ φ := by fun_prop
  have hφd : ∀ z, HasDerivAt φ (K * Real.exp (-K * z) / (1 - Real.exp (-K))) z := fun z => by
    have h := ((((hasDerivAt_id z).const_mul (-K)).exp).const_sub 1).div_const
      (1 - Real.exp (-K))
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hφp : ∀ z, 0 < deriv φ z := fun z => by
    rw [(hφd z).deriv]
    positivity
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 1 := by simp [hφ, div_self hden.ne']
  refine ⟨φ, hφs, hφp, hφ0, hφ1, fun U hU hUe => ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := exists_forall_halfLineCoord_lt_mem (O := c ⁻¹' U)
    (hU.preimage hc.contMDiff.continuous) hUe
  set η := min δ (min η₁ (1 / (2 * M'))) with hη
  have hη0 : 0 < η := lt_min hδ (lt_min hη₁0 (by positivity))
  set χ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((4 / η) * t - 1) with hχ
  have hχmem : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχd : ∀ t, ∃ d ≤ (0 : ℝ), HasDerivAt χ d t := fun t =>
    ⟨-(deriv Real.smoothTransition (4 / η * t - 1) * (4 / η)),
      neg_nonpos.2 (mul_nonneg (Real.deriv_smoothTransition_nonneg _) (by positivity)),
      (((Real.hasDerivAt_smoothTransition _).comp t
        ((hasDerivAt_id t).const_mul (4 / η) |>.sub_const 1)).const_sub 1).congr_deriv (by simp)⟩
  have hχ0 : ∀ t, η / 2 ≤ t → χ t = 0 := fun t ht => by
    simp only [hχ]
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 / η)
    have h2 : 4 / η * (η / 2) = 2 := by field_simp; ring
    linarith
  have hχ1 : ∀ t, t ≤ η / 4 → χ t = 1 := fun t ht => by
    simp only [hχ]
    rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 / η)
    have h2 : 4 / η * (η / 4) = 1 := by field_simp
    linarith
  set cut : M → ℝ := extend c (fun q => χ (halfLineCoord q.1)) 0 with hcut
  have hcutc : ∀ q, cut (c q) = χ (halfLineCoord q.1) := fun q => hinj.extend_apply _ _ _
  have hKc : IsCompact {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 ≤ η / 2} := by
    have h := (isCompact_halfLineCoord_le (η / 2)).prod (isCompact_univ (X := N))
    convert h using 1
    ext q
    simp
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ cut :=
    contMDiff_extend_zero hc hinj
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).contMDiff.comp
        (contMDiff_halfLineCoord.comp contMDiff_fst)) hKc
      fun q hq => hχ0 _ (not_le.1 hq).le
  have hts : tsupport cut ⊆ c '' {q | halfLineCoord q.1 ≤ η / 2} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_image_halfLineCoord_le hc.contMDiff.continuous _)
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      refine ⟨q, show halfLineCoord q.1 ≤ η / 2 from not_lt.1 fun hlt => hx ?_, rfl⟩
      rw [hcutc, hχ0 _ hlt.le]
    · exact absurd (extend_apply' _ _ _ h) hx
  refine ⟨cut, hsm, fun x => ?_, fun y => ?_, fun x hx => ?_, fun b hb x hx => ?_⟩
  · by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [hcutc]
      exact hχmem _
    · rw [hcut, extend_apply' _ _ _ h]
      exact ⟨le_rfl, zero_le_one⟩
  · have hopen : IsOpen (c '' {q | halfLineCoord q.1 < η / 4}) :=
      hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    refine eventually_of_mem (hopen.mem_nhds ⟨(halfLineMk 0, y), ?_, rfl⟩) ?_
    · show halfLineCoord (halfLineMk 0) < η / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      positivity
    · rintro _ ⟨q, hq, rfl⟩
      rw [hcutc]
      exact hχ1 _ (le_of_lt hq)
  · obtain ⟨q, hq, rfl⟩ := hts hx
    have hq' : halfLineCoord q.1 ≤ η / 2 := hq
    exact hδU q (by linarith [min_le_left δ (min η₁ (1 / (2 * M'))), hη])
  · obtain ⟨⟨p, y⟩, hq, rfl⟩ := hts hx
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ halfLineMk t = p :=
      ⟨_, halfLineCoord_nonneg p, halfLineMk_coord p⟩
    have hq' : t ≤ η / 2 := by simpa [halfLineCoord_mk_of_nonneg ht] using hq
    have htη₁ : t ∈ Icc 0 η₁ := ⟨ht, by
      linarith [(min_le_right δ _).trans (min_le_left η₁ (1 / (2 * M'))), hη]⟩
    have htM : t ≤ 1 / (2 * M') := by
      linarith [(min_le_right δ _).trans (min_le_right η₁ (1 / (2 * M'))), hη]
    intro hcr
    set h : M → ℝ := fun z => (1 - b * cut z) * φ (g z) + b * cut z * f z with hh
    have hsh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h :=
      ((contMDiff_const.sub (contMDiff_const.mul hsm)).mul (hφs.contMDiff.comp hg)).add
        ((contMDiff_const.mul hsm).mul hf)
    have hz : halfLineRate (I := J) (h ∘ c) (halfLineMk t, y) = 0 := by
      show mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (h ∘ c) (halfLineMk t, y) _ = 0
      rw [mfderiv_comp _ hcr.1 ((hc (halfLineMk t, y)).contMDiffAt.mdifferentiableAt (by simp)),
        hcr.2]
      rfl
    obtain ⟨d, hd0, hd⟩ := hχd t
    have hw := hasDerivWithinAt_halfLine (hsh.comp hc.contMDiff) ht y
    have hwf := hasDerivWithinAt_halfLine hfs ht y
    have hwg := hasDerivWithinAt_halfLine hgs ht y
    have hexpl := ((((hd.const_mul b).hasDerivWithinAt (s := Ici 0)).const_sub 1).mul
      ((hφd _).comp_hasDerivWithinAt t hwg)).add
        (((hd.const_mul b).hasDerivWithinAt (s := Ici 0)).mul hwf)
    have heq : EqOn (fun s => (h ∘ c) (halfLineMk s, y))
        (fun s => (1 - b * χ s) * φ ((g ∘ c) (halfLineMk s, y)) +
          b * χ s * (f ∘ c) (halfLineMk s, y)) (Ici 0) := fun s hs => by
      simp only [comp_apply, hh, hcutc, halfLineCoord_mk_of_nonneg (mem_Ici.1 hs)]
    have huniq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _
      (hw.congr (fun s hs => (heq hs).symm) (heq ht).symm) hexpl
    rw [hz] at huniq
    set u := g (c (halfLineMk t, y)) with hu
    have hfu : f (c (halfLineMk t, y)) ≤ φ u := by
      have hu0 : 0 ≤ u := hg0 _
      have h1 : Real.exp (-K * u) ≤ 1 / (1 + K * u) := by
        rw [show -K * u = -(K * u) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (K * u)])
      have h2 : 1 - Real.exp (-K * u) ≤ φ u := by
        rw [hφ, le_div_iff₀ hden]
        nlinarith [Real.exp_pos (-K), Real.exp_le_one_iff.2
          (show -K * u ≤ 0 by nlinarith)]
      have h3 : 2 * M' * t ≤ K * u := by
        have h4 : m * (K * t) = 2 * M' * t := by rw [hK]; field_simp
        nlinarith [hgle t htη₁ y]
      have h5 : 2 * M' * t ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M')).1 htM
        linarith
      have h6 : M' * t * (1 + K * u) ≤ K * u := by
        nlinarith [mul_nonneg hK0.le hu0]
      have h7 : M' * t ≤ 1 - 1 / (1 + K * u) := by
        rw [one_sub_div (by positivity), le_div_iff₀ (by positivity)]
        linarith
      linarith [hfle t htη₁ y]
    obtain ⟨hRft, hRgt⟩ := hSpos _ (hmk t htη₁ y)
    have hbχ : b * χ t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hb.1 (hχmem t).1, mul_le_one₀ hb.2 (hχmem t).1 (hχmem t).2⟩
    have hA : 0 < K * Real.exp (-K * u) / (1 - Real.exp (-K)) * Rg (halfLineMk t, y) := by
      positivity
    have hlast : 0 < (1 - b * χ t) *
        (K * Real.exp (-K * u) / (1 - Real.exp (-K)) * Rg (halfLineMk t, y)) +
          b * χ t * Rf (halfLineMk t, y) + (b * d) * (f (c (halfLineMk t, y)) - φ u) := by
      have h8 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.1 hd0)
        (sub_nonpos.2 hfu)
      rcases hbχ.2.eq_or_lt with h9 | h9
      · rw [h9]
        linarith
      · nlinarith [mul_pos (sub_pos.2 h9) hA, mul_nonneg hbχ.1 hRft.le]
    simp only [comp_apply] at huniq
    linarith

/-- The same at a common end where both functions are one. -/
theorem exists_endBlend_one {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfe : ∀ y, f (c (halfLineMk 0, y)) = 1) (hge : ∀ y, g (c (halfLineMk 0, y)) = 1)
    (hfr : ∀ y, ¬ IsCriticalPoint I f (c (halfLineMk 0, y)))
    (hgr : ∀ y, ¬ IsCriticalPoint I g (c (halfLineMk 0, y))) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, 0 < deriv φ z) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ U : Set M, IsOpen U → (∀ y, c (halfLineMk 0, y) ∈ U) →
        ∃ cut : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ cut ∧ (∀ x, cut x ∈ Icc (0 : ℝ) 1) ∧
          (∀ y, ∀ᶠ x in 𝓝 (c (halfLineMk 0, y)), cut x = 1) ∧ tsupport cut ⊆ U ∧
          ∀ b ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport cut,
            ¬ IsCriticalPoint I (fun z => (1 - b * cut z) * φ (g z) + b * cut z * f z) x := by
  have hr : ∀ {h : M → ℝ} {x : M}, MDifferentiableAt I 𝓘(ℝ, ℝ) h x →
      (IsCriticalPoint I (fun z => 1 - h z) x ↔ IsCriticalPoint I h x) := fun hh =>
    isCriticalPoint_postcomp_iff (g := fun z : ℝ => 1 - z) hh
      (differentiableAt_id.const_sub 1) (by simp)
  obtain ⟨φ, hφs, hφd, hφ0, hφ1, hU⟩ := exists_endBlend hc hinj
    (f := fun z => 1 - f z) (g := fun z => 1 - g z) (contMDiff_const.sub hf)
    (contMDiff_const.sub hg) (fun x => sub_nonneg.2 (hf1 x)) (fun x => sub_nonneg.2 (hg1 x))
    (fun y => by simp [hfe]) (fun y => by simp [hge])
    (fun y h => hfr y ((hr (hf.mdifferentiableAt (by simp))).1 h))
    (fun y h => hgr y ((hr (hg.mdifferentiableAt (by simp))).1 h))
  refine ⟨fun z => 1 - φ (1 - z), contDiff_const.sub (hφs.comp (contDiff_const.sub contDiff_id)),
    fun z => ?_, by simp [hφ1], by simp [hφ0], fun U ho he => ?_⟩
  · have h := (((hφs.differentiable (by simp) (1 - z)).hasDerivAt).comp z
      ((hasDerivAt_id z).const_sub 1)).const_sub 1
    rw [show deriv (fun z => 1 - φ (1 - z)) z = _ from h.deriv]
    simpa using hφd (1 - z)
  · obtain ⟨cut, hcs, hcm, hce, hct, hcc⟩ := hU U ho he
    refine ⟨cut, hcs, hcm, hce, hct, fun b hb x hx h => hcc b hb x hx ?_⟩
    have h' := (hr h.1).2 h
    convert h' using 2 with z
    ring

end Manifold
