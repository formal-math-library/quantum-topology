/-
A circle at two punctures of the plane model of a piece has the piece on both sides.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily

/-!
# Both sides of a circle in one piece

When one circle is at two punctures of a plane model of a piece, the two ends are on different
sides of it, so the piece together with the circle is open.

## Main results

* `FloerAnalysis.INV.IsPieceModel.isOpen_union_range`.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- Different points of the axis of a plane model are at distance at least one. -/
theorem one_le_norm_axisPoint_sub {l l' : ℕ} (h : l ≠ l') :
    1 ≤ ‖axisPoint l - axisPoint l'‖ := by
  suffices key : ∀ a b : ℕ, a < b → (1 : ℝ) ≤ ‖axisPoint b - axisPoint a‖ by
    rcases h.lt_or_gt with h | h
    · rw [norm_sub_rev]; exact key _ _ h
    · exact key _ _ h
  intro a b hab
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h1 := norm_sub_norm_le (axisPoint (c + 1)) (axisPoint a)
  rw [norm_axisPoint_succ, pow_succ] at h1
  have h12 : (1 : ℝ) ≤ 12 ^ c := one_le_pow₀ (by norm_num)
  rcases a with _ | a
  · rw [show axisPoint 0 = 0 from if_pos rfl, norm_zero] at h1
    rw [show axisPoint 0 = 0 from if_pos rfl]
    linarith
  · rw [norm_axisPoint_succ] at h1
    have : (12 : ℝ) ^ (a + 1) ≤ 12 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {k d : ℕ} {w : Fin k → X} {γ : Fin d → Circle → X} {j : Fin k}
  {N : ℕ} {f : ℂ → X} {idx : ℕ → Fin d}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- An end is injective near its circle. -/
theorem exists_injOn_end {g : ℂ → X} {p : ℂ} {A : ℂ → X} {ε : ℝ}
    (hA : IsSmoothEnd 𝓘(ℝ, ℂ) g p 0 A ε) :
    ∃ δ > 0, δ ≤ ε ∧ δ ≤ 1 / 4 ∧ InjOn A {ζ | |‖ζ‖ - 1| < δ} := by
  have hsphA : sphere (0 : ℂ) 1 ⊆ unitAnnulus ε := fun ζ hζ => by
    show |‖ζ‖ - 1| < ε
    rw [mem_sphere_zero_iff_norm.1 hζ, sub_self, abs_zero]
    exact hA.pos
  have hAc : ∀ ζ ∈ unitAnnulus ε, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A ζ := fun ζ hζ =>
    hA.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus ε).mem_nhds hζ)
  obtain ⟨t, hto, hsph, htinj⟩ := hA.injOn.exists_isOpen_superset (isCompact_sphere (0 : ℂ) 1)
    (fun ζ hζ => (hAc ζ (hsphA hζ)).continuousAt)
    (fun ζ hζ => Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hAc ζ (hsphA hζ)).of_le (by simp)) (hA.injective_mfderiv ζ (hsphA hζ)))
  obtain ⟨δ₁, hδ₁, hδ₁t⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hto hsph
  refine ⟨min δ₁ (min ε (1 / 4)), lt_min hδ₁ (lt_min hA.pos (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    htinj.mono fun ζ hζ => hδ₁t (mem_thickening_sphere (hζ.trans_le (min_le_left _ _))
      (norm_pos_iff.1 ?_))⟩
  have h1 := (abs_lt.1 (show |‖ζ‖ - 1| < _ from hζ)).1
  have h2 : min δ₁ (min ε (1 / 4)) ≤ (1 / 4 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- If one circle is at two punctures of a model of a piece, the piece and this circle together
are open. -/
theorem IsPieceModel.isOpen_union_range (h : IsPieceModel w γ j N f idx)
    (hγ : IsPointedFamily w γ) {l l' : ℕ} (hl : l ≤ N) (hl' : l' ≤ N) (hll : l ≠ l')
    (he : idx l = idx l') :
    IsOpen (connectedComponentIn (⋃ i, range (γ i))ᶜ (w j) ∪ range (γ (idx l))) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set T := connectedComponentIn (⋃ i, range (γ i))ᶜ (w j)
  obtain ⟨A, ε, hA, hAi⟩ := h.exists_end l hl
  obtain ⟨A', ε', hA', hAi'⟩ := h.exists_end l' hl'
  rw [← he] at hAi'
  set K := range (γ (idx l))
  obtain ⟨δ, hδ, hδε, hδ4, hinj⟩ := exists_injOn_end hA
  obtain ⟨δ', hδ', hδε', hδ4', hinj'⟩ := exists_injOn_end hA'
  have houter : ∀ {B : ℂ → X} {η e : ℝ} {q : ℕ}, q ≤ N →
      IsSmoothEnd 𝓘(ℝ, ℂ) f (axisPoint q) 0 B e → η ≤ e → η ≤ 1 / 4 →
      ∀ ζ : ℂ, |‖ζ‖ - 1| < η → 1 < ‖ζ‖ → ∃ z, z ∉ axisPoint '' Iic N ∧
        ‖z - axisPoint q‖ < 1 / 4 ∧ B ζ = f z := by
    intro B η e q hq hB hηe hη4 ζ hζ h1
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hn : ‖radialMap (fun r => (r - 1 + 0) / r) ζ‖ = ‖ζ‖ - 1 + 0 :=
      norm_radialMap_div (h := fun r => r - 1 + 0) hζ0 (by linarith)
    have hd : ‖axisPoint q + radialMap (fun r => (r - 1 + 0) / r) ζ - axisPoint q‖ =
        ‖ζ‖ - 1 := by rw [add_sub_cancel_left, hn, add_zero]
    refine ⟨_, ?_, ?_, hB.eq ζ (hζ.trans_le hηe) h1⟩
    · rintro ⟨q', -, e'⟩
      rcases eq_or_ne q' q with rfl | hne
      · rw [← e', sub_self, norm_zero] at hd
        linarith
      · have := one_le_norm_axisPoint_sub hne
        rw [e', hd] at this
        linarith [(abs_lt.1 hζ).2]
    · rw [hd]
      linarith [(abs_lt.1 hζ).2]
  have hsphK : ∀ {B : ℂ → X} {η : ℝ}, 0 < η → B '' sphere 0 1 = K →
      InjOn B {ζ | |‖ζ‖ - 1| < η} → ∀ ζ : ℂ, |‖ζ‖ - 1| < η → B ζ ∈ K → ‖ζ‖ = 1 := by
    intro B η hη hBK hBi ζ hζ hmem
    obtain ⟨ζ', hζ', e⟩ := hBK.symm.subset hmem
    rw [mem_sphere_zero_iff_norm] at hζ'
    rw [← hBi (show |‖ζ'‖ - 1| < η by rwa [hζ', sub_self, abs_zero]) hζ e, hζ']
  -- the two images of the outer annuli are disjoint
  have hsides : ∀ ζ ξ : ℂ, |‖ζ‖ - 1| < δ → 1 < ‖ζ‖ → |‖ξ‖ - 1| < δ' → 1 < ‖ξ‖ →
      A ζ ≠ A' ξ := by
    intro ζ ξ h1 h2 h3 h4 e
    obtain ⟨z, hz, hzn, hze⟩ := houter hl hA hδε hδ4 ζ h1 h2
    obtain ⟨z', hz', hzn', hze'⟩ := houter hl' hA' hδε' hδ4' ξ h3 h4
    obtain rfl := h.injOn hz hz' (hze.symm.trans (e.trans hze'))
    have := one_le_norm_axisPoint_sub hll
    have := norm_sub_le_norm_sub_add_norm_sub (axisPoint l) z (axisPoint l')
    rw [norm_sub_rev (axisPoint l) z] at this
    linarith
  set ann : ℝ → Set ℂ := fun η => {ζ | |‖ζ‖ - 1| < η}
  have hanno : ∀ η, IsOpen (ann η) := fun η =>
    isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
  have hA'o : ∀ W : Set ℂ, IsOpen W → W ⊆ ann δ' → IsOpen (A' '' W) := fun W hW hsub =>
    isOpen_image_of_injective_mfderiv (isOpen_unitAnnulus ε') hA'.contMDiffOn
      hA'.injective_mfderiv hW fun ζ hζ => (hsub hζ).trans_le hδε'
  have hsph1 : ∀ {η : ℝ}, 0 < η → sphere (0 : ℂ) 1 ⊆ ann η := fun hη ζ hζ => by
    show |‖ζ‖ - 1| < _
    rw [mem_sphere_zero_iff_norm.1 hζ, sub_self, abs_zero]
    exact hη
  -- a collar of the circle inside the second one
  obtain ⟨η, hη, hηsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (((hA.contMDiffOn.continuousOn.mono fun ζ (hζ : ζ ∈ ann δ) => hζ.trans_le hδε)
      ).isOpen_inter_preimage (hanno δ) (hA'o _ (hanno δ') subset_rfl))
    (fun ζ hζ => ⟨hsph1 hδ hζ, (image_mono (hsph1 hδ')) (hAi'.symm.subset (hAi.subset
      ⟨ζ, hζ, rfl⟩))⟩)
  set η₀ : ℝ := min η δ
  have hη₀ : 0 < η₀ := lt_min hη hδ
  have hcol : ∀ ζ : ℂ, |‖ζ‖ - 1| < η₀ → |‖ζ‖ - 1| < δ ∧ ∃ ξ, |‖ξ‖ - 1| < δ' ∧ A' ξ = A ζ :=
    fun ζ hζ => hηsub (mem_thickening_sphere (hζ.trans_le (min_le_left _ _)) (norm_pos_iff.1 (by
      linarith [(abs_lt.1 hζ).1, min_le_right η δ])))
  set V := A '' ann η₀
  have hVo : IsOpen V := isOpen_image_of_injective_mfderiv (isOpen_unitAnnulus ε) hA.contMDiffOn
    hA.injective_mfderiv (hanno η₀) fun ζ hζ => (hcol ζ hζ).1.trans_le hδε
  set inn : Set ℂ := {ξ | |‖ξ‖ - 1| < δ' ∧ ‖ξ‖ < 1}
  set out : Set ℂ := {ξ | |‖ξ‖ - 1| < δ' ∧ 1 < ‖ξ‖}
  have hout : ∀ ζ : ℂ, |‖ζ‖ - 1| < η₀ → 1 < ‖ζ‖ → A ζ ∈ A' '' inn := by
    intro ζ hζ h1
    obtain ⟨hζδ, ξ, hξ, e⟩ := hcol ζ hζ
    rcases lt_trichotomy ‖ξ‖ 1 with h2 | h2 | h2
    · exact ⟨ξ, ⟨hξ, h2⟩, e⟩
    · have := hsphK hδ hAi hinj ζ hζδ (e ▸ hAi'.subset ⟨ξ, mem_sphere_zero_iff_norm.2 h2, rfl⟩)
      linarith
    · exact absurd e.symm (hsides ζ ξ hζδ h1 hξ h2)
  have hin : ∀ ζ : ℂ, |‖ζ‖ - 1| < η₀ → ‖ζ‖ < 1 → A ζ ∈ A' '' out := by
    set inn₀ : Set ℂ := {ζ | 1 - η₀ < ‖ζ‖ ∧ ‖ζ‖ < 1}
    have hinn₀ : IsPreconnected inn₀ := by
      convert BP.isPreconnected_ball_diff_closedBall (0 : ℂ) (R := 1)
        (show (0 : ℝ) ≤ 1 - η₀ by linarith [min_le_right η δ]) using 1
      ext z
      simp [inn₀, and_comm]
    have hsub₀ : ∀ ζ ∈ inn₀, |‖ζ‖ - 1| < η₀ := fun ζ hζ =>
      abs_lt.2 ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    have hcover : A '' inn₀ ⊆ A' '' inn ∪ A' '' out := by
      rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨hζδ, ξ, hξ, e⟩ := hcol ζ (hsub₀ ζ hζ)
      rcases lt_trichotomy ‖ξ‖ 1 with h2 | h2 | h2
      · exact Or.inl ⟨ξ, ⟨hξ, h2⟩, e⟩
      · have := hsphK hδ hAi hinj ζ hζδ (e ▸ hAi'.subset ⟨ξ, mem_sphere_zero_iff_norm.2 h2, rfl⟩)
        linarith [hζ.2]
      · exact Or.inr ⟨ξ, ⟨hξ, h2⟩, e⟩
    have hopen : IsOpen inn ∧ IsOpen out :=
      ⟨(hanno δ').inter (isOpen_lt continuous_norm continuous_const),
        (hanno δ').inter (isOpen_lt continuous_const continuous_norm)⟩
    have hdisj : Disjoint (A' '' inn) (A' '' out) := disjoint_left.2 fun y ⟨ξ, hξ, e⟩ ⟨ξ', hξ', e'⟩ => by
      have := congrArg norm (hinj' hξ.1 hξ'.1 (e.trans e'.symm))
      linarith [hξ.2, hξ'.2]
    have hpre : IsPreconnected (A '' inn₀) :=
      hinn₀.image A (hA.contMDiffOn.continuousOn.mono fun ζ hζ =>
        (hcol ζ (hsub₀ ζ hζ)).1.trans_le hδε)
    intro ζ hζ h1
    have hmem : ζ ∈ inn₀ := ⟨by linarith [(abs_lt.1 hζ).1], h1⟩
    by_contra hne
    -- then the image of the collar misses the outer part of the second one
    have hall : A '' inn₀ ⊆ A' '' inn := hpre.subset_left_of_subset_union
      (hA'o _ hopen.1 fun ξ hξ => hξ.1) (hA'o _ hopen.2 fun ξ hξ => hξ.1) hdisj hcover
      ⟨A ζ, ⟨ζ, hmem, rfl⟩, (hcover ⟨ζ, hmem, rfl⟩).resolve_right hne⟩
    obtain ⟨ξ₀, hξ₀, e₀⟩ := hAi'.symm.subset (hAi.subset
      ⟨1, mem_sphere_zero_iff_norm.2 norm_one, rfl⟩)
    rw [mem_sphere_zero_iff_norm] at hξ₀
    have hcl : ξ₀ ∈ closure out := by
      refine mem_closure_of_tendsto (f := fun s : ℝ => ((1 + s : ℝ) : ℂ) * ξ₀) (b := 𝓝[>] 0)
        (((by fun_prop : Continuous fun s : ℝ => ((1 + s : ℝ) : ℂ) * ξ₀).tendsto' 0 ξ₀
          (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ'] with s hs
      show |‖_‖ - 1| < δ' ∧ 1 < ‖_‖
      rw [norm_mul, hξ₀, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1]),
        add_sub_cancel_left, abs_of_pos hs.1]
      exact ⟨hs.2, by linarith [hs.1]⟩
    have hWo : IsOpen (ann δ' ∩ A' ⁻¹' V) :=
      ((hA'.contMDiffOn.continuousOn.mono fun ξ (hξ : ξ ∈ ann δ') => hξ.trans_le hδε')
        ).isOpen_inter_preimage (hanno δ') hVo
    obtain ⟨ξ, ⟨hξW, ζ', hζ', e⟩, hξ⟩ := mem_closure_iff.1 hcl _ hWo
      ⟨hsph1 hδ' (mem_sphere_zero_iff_norm.2 hξ₀), 1, hsph1 hη₀
        (mem_sphere_zero_iff_norm.2 norm_one), e₀.symm⟩
    have hnot : ∀ y ∈ A' '' inn, y ≠ A' ξ := fun y hy e' =>
      disjoint_left.1 hdisj hy (e' ▸ mem_image_of_mem A' hξ)
    rcases lt_trichotomy ‖ζ'‖ 1 with h2 | h2 | h2
    · exact hnot _ (hall ⟨ζ', ⟨by linarith [(abs_lt.1 (show |‖ζ'‖ - 1| < η₀ from hζ')).1], h2⟩, rfl⟩) e
    · have := hsphK hδ' hAi' hinj' ξ hξW (e ▸ hAi.subset ⟨ζ', mem_sphere_zero_iff_norm.2 h2, rfl⟩)
      linarith [hξ.2]
    · exact hnot _ (hout ζ' hζ' h2) e
  have hVsub : V ⊆ T ∪ K := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rcases lt_trichotomy ‖ζ‖ 1 with h1 | h1 | h1
    · obtain ⟨ξ, hξ, e⟩ := hin ζ hζ h1
      obtain ⟨z, hz, -, hze⟩ := houter hl' hA' hδε' hδ4' ξ hξ.1 hξ.2
      rw [← e, hze]
      exact Or.inl (h.image_eq.subset ⟨z, hz, rfl⟩).1
    · exact Or.inr (hAi.subset ⟨ζ, mem_sphere_zero_iff_norm.2 h1, rfl⟩)
    · obtain ⟨z, hz, -, hze⟩ := houter hl hA hδε hδ4 ζ (hcol ζ hζ).1 h1
      rw [hze]
      exact Or.inl (h.image_eq.subset ⟨z, hz, rfl⟩).1
  have hKV : K ⊆ V := fun y hy => image_mono (hsph1 hη₀) (hAi.symm.subset hy)
  have hTo : IsOpen T := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous).isClosed
      ).isOpen_compl.connectedComponentIn
  rw [show T ∪ K = T ∪ V from Subset.antisymm (union_subset_union_right _ hKV)
    (union_subset subset_union_left hVsub)]
  exact hTo.union hVo

end FloerAnalysis.INV
