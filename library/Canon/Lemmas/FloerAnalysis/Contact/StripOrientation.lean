/-
The orientation of the coordinates of a strip of an arc basis.
-/
import Canon.Lemmas.FloerAnalysis.Contact.StripQuarters
import Canon.Lemmas.FloerAnalysis.Contact.TubeOrientation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The orientation of a strip

A topological strip in a page at the angle `π`, with the end `s = 1` running with the binding,
has local degree one in the coordinates `s + i u`: near a point of that end where the binding
parameter is continuous the strip, reflected across the binding, is compared with the coordinates
of the tube, and the degree is constant on the open strip.

## Main results

* `FloerAnalysis.Contact.hasLocalDegree_stripMap`
-/

open Set Function Filter Metric Complex HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Contact

/-- The strip `F`, as a map of `s + i u` into the surface `S` included by `ι`. -/
def stripMap {M S : Type*} [Nonempty S] (ι : S → M) (F : ℝ × ℝ → M) (z : ℂ) : S :=
  invFun ι (F (z.re, z.im))

/-- The open strip. -/
def openStrip : Set ℂ := re ⁻¹' Ioo 0 1 ∩ im ⁻¹' Ioo (-1) 1

/-- The closed strip. -/
def closedStrip : Set ℂ := re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-1) 1

/-- The open strip is open. -/
theorem isOpen_openStrip : IsOpen openStrip :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

/-- The open strip is preconnected. -/
theorem isPreconnected_openStrip : IsPreconnected openStrip :=
  (((convex_Ioo 0 1).linear_preimage reLm).inter
    ((convex_Ioo (-1) 1).linear_preimage imLm)).isPreconnected

/-- The open strip lies in the closed one. -/
theorem openStrip_subset_closedStrip : openStrip ⊆ closedStrip :=
  inter_subset_inter (preimage_mono Ioo_subset_Icc_self) (preimage_mono Ioo_subset_Icc_self)

/-- An increasing function on an interval is continuous somewhere inside it. -/
theorem exists_continuousAt_of_strictMonoOn {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc (-1) 1)) :
    ∃ u ∈ Ioo (-1 : ℝ) 1, ContinuousAt φ u := by
  obtain ⟨u, hu, hu'⟩ :=
    (Set.Countable.dense_compl ℝ hφ.monotoneOn.countable_not_continuousWithinAt).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 (by norm_num : (-1 : ℝ) < 1))
  have h : u ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hu'
  refine ⟨u, hu', ?_⟩
  by_contra hc
  exact hu ⟨h, fun hw => hc (hw.continuousAt (Icc_mem_nhds hu'.1 hu'.2))⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold (𝓡 3) ∞ M] in
/-- The strip map is a lift of the strip. -/
theorem comp_stripMap {ι : S → M} {F : ℝ × ℝ → M}
    (hF : MapsTo F (Icc 0 1 ×ˢ Icc (-1) 1) (range ι)) {z : ℂ} (hz : z ∈ closedStrip) :
    ι (stripMap ι F z) = F (z.re, z.im) :=
  invFun_eq (mem_range.1 (hF ⟨hz.1, hz.2⟩))

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace ℂ S] in
/-- The strip map is continuous. -/
theorem continuousOn_stripMap {ι : S → M} (hι : Topology.IsEmbedding ι) {F : ℝ × ℝ → M}
    (hF : MapsTo F (Icc 0 1 ×ˢ Icc (-1) 1) (range ι))
    (hc : ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1)) : ContinuousOn (stripMap ι F) closedStrip :=
  hι.isInducing.continuousOn_iff.2
    ((hc.comp (f := fun z : ℂ => (z.re, z.im)) (by fun_prop) fun z hz => ⟨hz.1, hz.2⟩).congr
      fun z hz => comp_stripMap hF hz)

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold (𝓡 3) ∞ M] in
/-- The strip map is injective. -/
theorem injOn_stripMap {ι : S → M} {F : ℝ × ℝ → M}
    (hF : MapsTo F (Icc 0 1 ×ˢ Icc (-1) 1) (range ι))
    (hi : InjOn F (Icc 0 1 ×ˢ Icc (-1) 1)) : InjOn (stripMap ι F) closedStrip := by
  intro z hz w hw h
  have h1 := congrArg ι h
  rw [comp_stripMap hF hz, comp_stripMap hF hw] at h1
  have h2 := hi (show (z.re, z.im) ∈ _ from ⟨hz.1, hz.2⟩)
    (show (w.re, w.im) ∈ _ from ⟨hw.1, hw.2⟩) h1
  exact Complex.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}
  {T : Knot.Tube L} [RiemannSurface S] {g : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- **Strips have degree one.**  A strip whose open part lies in the page of angle `π` and whose
end `s = 1` runs with the binding keeps the orientation of the surface in the coordinates
`s + i u`. -/
theorem hasLocalDegree_stripMap (hT : T.PreservesOrientation o)
    (hS : HeegaardFloer.IsSurfaceComplexStructure (-o) g H₁ H₂ ι) {π : M → ℂ}
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (h₁ : ∀ i t w, T i (t, w) ∈ H₁ ↔ w.im ≤ 0) (h₂ : ∀ i t w, T i (t, w) ∈ H₂ ↔ 0 ≤ w.im)
    {F : ℝ × ℝ → M} (hF : MapsTo F (Icc 0 1 ×ˢ Icc (-1) 1) (range ι))
    (hc : ContinuousOn F (Icc 0 1 ×ˢ Icc (-1) 1)) (hi : InjOn F (Icc 0 1 ×ˢ Icc (-1) 1))
    (hP : F '' (Ioo 0 1 ×ˢ Icc (-1) 1) ⊆ {q | π q = -1} \ ⋃ i, range (L i))
    {j : Fin n} {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc (-1) 1))
    (hend : ∀ u ∈ Icc (-1 : ℝ) 1, F (1, u) = L j (φ u)) :
    HasLocalDegree (stripMap ι F) (1 / 2) 1 := by
  obtain ⟨u₀, hu₀, hu₀c⟩ := exists_continuousAt_of_strictMonoOn hφ
  set t₀ := φ u₀ with ht₀
  set G := stripMap ι F with hG
  set γ := tubeCoord ι T j t₀ with hγ
  have hγι : ∀ ζ, ι (γ ζ) = T j (planeMap t₀ ζ) :=
    comp_tubeCoord hS.range_eq (h₁ j) (h₂ j) t₀
  have hγc : Continuous γ := (contMDiff_tubeCoord hS (h₁ j) (h₂ j) t₀).continuous
  have hγi : InjOn γ (ball 0 1) :=
    (injOn_tubeCoord hS.range_eq (h₁ j) (h₂ j) t₀).mono fun ζ hζ =>
      (abs_im_le_norm ζ).trans (mem_ball_zero_iff.1 hζ).le
  -- the inverse of the coordinates of the tube
  set V := γ '' ball 0 1 with hV
  set κ := invFunOn γ (ball 0 1) with hκ
  have hVo : IsOpen V := isOpen_image_plane isOpen_ball hγc.continuousOn hγi
  have hκγ : ∀ ζ ∈ ball (0 : ℂ) 1, κ (γ ζ) = ζ := fun ζ hζ => hγi.leftInvOn_invFunOn hζ
  have hγκ : ∀ x ∈ V, κ x ∈ ball (0 : ℂ) 1 ∧ γ (κ x) = x := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [hκγ ζ hζ]
    exact ⟨hζ, rfl⟩
  have hκc : ContinuousOn κ V := by
    rw [continuousOn_open_iff hVo]
    intro W hW
    have : V ∩ κ ⁻¹' W = γ '' (ball 0 1 ∩ W) := by
      ext x
      constructor
      · exact fun ⟨hx, hxW⟩ => ⟨κ x, ⟨(hγκ x hx).1, hxW⟩, (hγκ x hx).2⟩
      · rintro ⟨ζ, ⟨hζ, hζW⟩, rfl⟩
        exact ⟨⟨ζ, hζ, rfl⟩, by rwa [mem_preimage, hκγ ζ hζ]⟩
    rw [this]
    exact isOpen_image_plane (isOpen_ball.inter hW) hγc.continuousOn (hγi.mono inter_subset_left)
  -- a half disc at the point of the binding
  set c : ℂ := ⟨1, u₀⟩ with hcdef
  have hcmem : c ∈ closedStrip := ⟨by simp [hcdef], Ioo_subset_Icc_self hu₀⟩
  have hGc : G c = γ 0 := by
    refine hS.isEmbedding.injective ?_
    rw [comp_stripMap hF hcmem, hγι, hcdef, hend u₀ (Ioo_subset_Icc_self hu₀)]
    simp [planeMap, T.core', ht₀]
  have hGcont := continuousOn_stripMap hS.isEmbedding hF hc
  obtain ⟨r, hr, hball⟩ : ∃ r, 0 < r ∧ ∀ z ∈ ball c r,
      z.im ∈ Icc (-1 : ℝ) 1 ∧ 0 < z.re ∧ |φ z.im - t₀| < 1 ∧
        (z.re ≤ 1 → z ∈ closedStrip ∧ G z ∈ V) := by
    have h1 : ∀ᶠ z in 𝓝 c, z.im ∈ Ioo (-1 : ℝ) 1 ∧ 0 < z.re :=
      (continuous_im.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hu₀)).and
        (continuous_re.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (show (0 : ℝ) < c.re by
          simp [hcdef])))
    have h2 : ∀ᶠ z in 𝓝 c, |φ z.im - t₀| < 1 := by
      have hcomp : ContinuousAt (fun z : ℂ => φ z.im) c :=
        ContinuousAt.comp (g := φ) (f := fun z : ℂ => z.im) hu₀c continuous_im.continuousAt
      refine (hcomp.eventually_mem (ball_mem_nhds _ one_pos)).mono fun z hz => ?_
      rw [← Real.dist_eq]
      exact hz
    have h3 : ∀ᶠ z in 𝓝 c, z ∈ closedStrip → G z ∈ V :=
      eventually_nhdsWithin_iff.1 ((hGcont c hcmem).eventually_mem
        (hVo.mem_nhds (show G c ∈ V by rw [hGc]; exact ⟨0, mem_ball_self one_pos, rfl⟩)))
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
    exact ⟨r, hr, fun z hz => ⟨Ioo_subset_Icc_self (hsub hz).1.1, (hsub hz).1.2, (hsub hz).2.1,
      fun hle => ⟨⟨⟨(hsub hz).1.2.le, hle⟩, Ioo_subset_Icc_self (hsub hz).1.1⟩,
        (hsub hz).2.2 ⟨⟨(hsub hz).1.2.le, hle⟩, Ioo_subset_Icc_self (hsub hz).1.1⟩⟩⟩⟩
  -- the half disc in the coordinates of the tube
  set h₀ := fun z => κ (G z) with hh₀
  have hend₀ : ∀ z ∈ ball c r, z.re = 1 → (h₀ z).re = 0 ∧ (h₀ z).im = φ z.im - t₀ := by
    intro z hz hz1
    obtain ⟨hzi, -, hzφ, hzV⟩ := hball z hz
    obtain ⟨hzs, -⟩ := hzV hz1.le
    have h1 : G z = γ ⟨0, φ z.im - t₀⟩ := by
      refine hS.isEmbedding.injective ?_
      rw [comp_stripMap hF hzs, hγι, hz1, hend _ hzi]
      simp [planeMap, T.core']
    have h2 : (⟨0, φ z.im - t₀⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simpa using hzφ
    simp only [hh₀, h1, hκγ _ h2, and_self]
  have hneg : ∀ z ∈ ball c r, z.re < 1 → (h₀ z).re < 0 := by
    intro z hz hz1
    obtain ⟨hzi, hz0, -, hzV⟩ := hball z hz
    obtain ⟨hzs, hzV⟩ := hzV hz1.le
    have h1 := hP (mem_image_of_mem F (show (z.re, z.im) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
      ⟨⟨hz0, hz1⟩, hzi⟩))
    rw [← comp_stripMap hF hzs, ← hG, ← (hγκ _ hzV).2, hγι] at h1
    obtain ⟨h1, h2⟩ := h1
    simp only [planeMap, mem_ofPred_eq] at h1 h2
    rcases lt_trichotomy (κ (G z)).re 0 with h | h | h
    · exact h
    · refine absurd (mem_iUnion.2 ⟨j, ?_⟩) h2
      exact ⟨_, by rw [h, ofReal_zero, T.core']⟩
    · rw [hπ _ _ _ (by exact_mod_cast h.ne'), Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
        div_self (by exact_mod_cast h.ne')] at h1
      norm_num at h1
  -- reflection in the binding
  set σ := fun z : ℂ => (⟨2 - z.re, z.im⟩ : ℂ) with hσ
  set flip := fun w : ℂ => (⟨-w.re, w.im⟩ : ℂ) with hflip
  set h := fun z : ℂ => if z.re ≤ 1 then h₀ z else flip (h₀ (σ z)) with hh
  have hσball : ∀ z ∈ ball c r, σ z ∈ ball c r := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    refine lt_of_eq_of_lt ?_ hz
    rw [Complex.norm_def, Complex.norm_def]
    simp [hσ, hcdef, Complex.normSq_apply]
    congr 1
    ring
  have hh₀c : ContinuousOn h₀ (ball c r ∩ {z | z.re ≤ 1}) :=
    hκc.comp (hGcont.mono fun z hz => ((hball z hz.1).2.2.2 hz.2).1)
      fun z hz => ((hball z hz.1).2.2.2 hz.2).2
  have hhc : ContinuousOn h (ball c r) := by
    have hfc : Continuous flip := by
      have : flip = fun w : ℂ => ((-w.re : ℝ) : ℂ) + (w.im : ℂ) * I :=
        funext fun w => by apply Complex.ext <;> simp [hflip]
      rw [this]
      fun_prop
    have hσc : Continuous σ := by
      have : σ = fun w : ℂ => ((2 - w.re : ℝ) : ℂ) + (w.im : ℂ) * I :=
        funext fun w => by apply Complex.ext <;> simp [hσ]
      rw [this]
      fun_prop
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro z ⟨hz, hzf⟩
      rw [Complex.frontier_setOfPred_re_le, mem_ofPred_eq] at hzf
      have hσz : σ z = z := Complex.ext (by simp [hσ, hzf]; norm_num) rfl
      rw [hσz]
      exact Complex.ext (by simp [hflip, (hend₀ z hz hzf).1]) rfl
    · rw [IsClosed.closure_eq (isClosed_le continuous_re continuous_const)]
      exact hh₀c
    · refine hfc.comp_continuousOn (hh₀c.comp hσc.continuousOn ?_)
      rintro z ⟨hz, hzc⟩
      simp only [not_le] at hzc
      rw [Complex.closure_setOfPred_lt_re, mem_ofPred_eq] at hzc
      exact ⟨hσball z hz, by simp [hσ]; linarith⟩
  have hsign : ∀ z ∈ ball c r, (z.re < 1 → (h z).re < 0) ∧ (1 < z.re → 0 < (h z).re) := by
    refine fun z hz => ⟨fun hz1 => ?_, fun hz1 => ?_⟩
    · simp only [hh, if_pos hz1.le]
      exact hneg z hz hz1
    · simp only [hh, if_neg hz1.not_ge, hflip]
      have := hneg _ (hσball z hz) (by simp [hσ]; linarith)
      linarith
  have hhball : MapsTo h (ball c r) (ball 0 1) := by
    intro z hz
    simp only [hh]
    split_ifs with hz1
    · exact (hγκ _ ((hball z hz).2.2.2 hz1).2).1
    · have h1 := (hγκ _ ((hball _ (hσball z hz)).2.2.2 (by simp [hσ]; linarith)).2).1
      rw [mem_ball_zero_iff] at h1 ⊢
      refine lt_of_eq_of_lt ?_ h1
      simp [hflip, Complex.norm_def, Complex.normSq_apply, hh₀]
  have hh₀i : InjOn h₀ (ball c r ∩ {z | z.re ≤ 1}) := fun z hz w hw he =>
    injOn_stripMap hF hi ((hball z hz.1).2.2.2 hz.2).1 ((hball w hw.1).2.2.2 hw.2).1
      (((hγκ _ ((hball z hz.1).2.2.2 hz.2).2).2.symm.trans (congrArg γ he)).trans
        (hγκ _ ((hball w hw.1).2.2.2 hw.2).2).2)
  have hhi : InjOn h (ball c r) := by
    intro z hz w hw he
    by_cases hz1 : z.re ≤ 1 <;> by_cases hw1 : w.re ≤ 1
    · simp only [hh, if_pos hz1, if_pos hw1] at he
      exact hh₀i ⟨hz, hz1⟩ ⟨hw, hw1⟩ he
    · have h1 := (hsign w hw).2 (not_le.1 hw1)
      rw [← he] at h1
      rcases hz1.lt_or_eq with hlt | heq
      · linarith [(hsign z hz).1 hlt]
      · simp only [hh, if_pos hz1, (hend₀ z hz heq).1] at h1
        exact absurd h1 (lt_irrefl _)
    · have h1 := (hsign z hz).2 (not_le.1 hz1)
      rw [he] at h1
      rcases hw1.lt_or_eq with hlt | heq
      · linarith [(hsign w hw).1 hlt]
      · simp only [hh, if_pos hw1, (hend₀ w hw heq).1] at h1
        exact absurd h1 (lt_irrefl _)
    · simp only [hh, if_neg hz1, if_neg hw1, hflip, Complex.mk.injEq, neg_inj] at he
      have h1 := hh₀i ⟨hσball z hz, by simp [hσ]; linarith⟩
        ⟨hσball w hw, by simp [hσ]; linarith⟩ (Complex.ext he.1 he.2)
      simp only [hσ, Complex.mk.injEq] at h1
      exact Complex.ext (by linarith [h1.1]) h1.2
  have hcball : c ∈ ball c r := mem_ball_self hr
  have hhc0 : h c = 0 := by
    have := hend₀ c hcball (by simp [hcdef])
    simp only [hh, hcdef, le_refl, if_true] at this ⊢
    exact Complex.ext this.1 (by rw [this.2, ← ht₀, sub_self]; rfl)
  set G' := fun z => γ (h z) with hG'
  have hG'c : ContinuousOn G' (ball c r) := hγc.comp_continuousOn hhc
  have hG'i : InjOn G' (ball c r) := hγi.comp hhi hhball
  obtain ⟨D, hD, hDd⟩ := exists_hasFDerivAt_tubeCoord hT hS (h₁ j) (h₂ j) t₀
  have hdeg : HasLocalDegree G' c 1 := by
    refine hasLocalDegree_of_eq_comp (γ := γ) (h := h) (L := D) ?_ hD hhc0 ?_ ?_
    · simpa only [hG', hhc0] using hDd
    · filter_upwards [ball_mem_nhds c hr] with z hz
      exact ⟨hG'c.continuousAt (isOpen_ball.mem_nhds hz),
        hhc.continuousAt (isOpen_ball.mem_nhds hz), rfl⟩
    · filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
      have hm : ∀ z : ℂ, ‖z‖ = 1 → c + ρ * z ∈ ball c r := fun z hz => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hρ.1]
        exact hρ.2
      refine hasWinding_of_signs (L := ContinuousLinearMap.id ℝ ℂ) (Or.inl rfl)
        (by simp [ContinuousLinearMap.det]) (hhc.comp (f := fun z : ℂ => c + ρ * z)
          (by fun_prop) fun z hz => hm z (mem_sphere_zero_iff_norm.1 hz)) ?_ ?_
      · intro z hz hne
        simp only [ContinuousLinearMap.id_apply] at hne ⊢
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact mul_pos_of_neg_of_neg hlt ((hsign _ (hm z hz)).1
            (by simp [hcdef]; exact mul_neg_of_pos_of_neg hρ.1 hlt))
        · exact mul_pos hgt ((hsign _ (hm z hz)).2 (by simp [hcdef]; exact mul_pos hρ.1 hgt))
      · intro z hz h0
        simp only [ContinuousLinearMap.id_apply] at h0 ⊢
        have hre1 : (c + ρ * z).re = 1 := by simp [hcdef, h0]
        have hval := hend₀ _ (hm z hz) hre1
        simp only [hh, hre1, le_refl, if_true, hval.2]
        have hI := (hball _ (hm z hz)).1
        have hu := Ioo_subset_Icc_self hu₀
        have him : (c + ρ * z).im = u₀ + ρ * z.im := by simp [hcdef]
        rw [him] at hI ⊢
        have hne : z.im ≠ 0 := fun h => by
          rw [show z = 0 from Complex.ext h0 h, norm_zero] at hz
          exact zero_ne_one hz
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact mul_pos_of_neg_of_neg hlt (sub_neg.2
            (hφ hI hu (by nlinarith [hρ.1])))
        · exact mul_pos hgt (sub_pos.2 (hφ hu hI (by nlinarith [hρ.1])))
  -- an interior point near the end
  set a : ℂ := ⟨1 - min r 1 / 2, u₀⟩ with hadef
  have hmin : 0 < min r 1 := lt_min hr one_pos
  have haball : a ∈ ball c r := by
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have : |-(min r 1 / 2)| < r := by
      rw [abs_neg, abs_of_pos (half_pos hmin)]
      linarith [min_le_left r 1]
    simpa [hadef, hcdef] using this
  have hastrip : a ∈ openStrip :=
    ⟨⟨by simp [hadef]; linarith [min_le_right r 1], by simp [hadef]; linarith⟩,
      by simpa [hadef] using hu₀⟩
  have hopen := isOpen_openStrip
  have hGo : ContinuousOn G openStrip := hGcont.mono openStrip_subset_closedStrip
  have hGi : InjOn G openStrip := (injOn_stripMap hF hi).mono openStrip_subset_closedStrip
  obtain ⟨m, hm⟩ := exists_hasLocalDegree isOpen_ball hG'c hG'i haball
  have hm1 : m = 1 := hasLocalDegree_eq_of_isPreconnected isOpen_ball
    (convex_ball c r).isPreconnected hG'c hG'i haball hcball hm hdeg
  subst hm1
  have heq : G' =ᶠ[𝓝 a] G := by
    filter_upwards [isOpen_ball.mem_nhds haball, hopen.mem_nhds hastrip] with z hz hz'
    simp only [hG', hh, if_pos hz'.1.2.le, hh₀]
    exact (hγκ _ ((hball z hz).2.2.2 hz'.1.2.le).2).2
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  obtain ⟨k, hk⟩ := exists_hasLocalDegree hopen hGo hGi hhalf
  exact hasLocalDegree_eq_of_isPreconnected hopen isPreconnected_openStrip hGo hGi hhalf hastrip
    hk (hm.congr heq) ▸ hk

end FloerAnalysis.Contact
