/-
Two blocks joined into one with a spare hole between them.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockComplement
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockMatch
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockPinch

/-!
# Joining two blocks

Two blocks with disjoint rectangles, off a compact set with connected complement, are the germs at
the ends of one block with one hole more, still off the compact set.  Both are stretched into the
middle column.  A diffeomorphism supported off the compact set and both rectangles carries the one
stretched map to the other near the centre, and the middle column is then pinched into the tubes
about two segments with disjoint images.

## Main results

* `FieldTheoryResults.Orbifold.IsBlock.exists_join`: **the joined block**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M}

/-- **The joined block.**  Two blocks with disjoint rectangles, off a compact `K` with connected
complement, are the germs of one block with a spare hole between them, off `K`. -/
theorem IsBlock.exists_join {g₁ g₂ : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin 3) → M}
    (h₁ : IsBlock o g₁ e₁)
    (h₂ : IsBlock o g₂ e₂) {K : Set M} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    (h12 : Disjoint (e₁ '' holedRect g₁) (e₂ '' holedRect g₂))
    (h1K : Disjoint (e₁ '' holedRect g₁) K) (h2K : Disjoint (e₂ '' holedRect g₂) K) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → M, IsBlock o (g₁ + 1 + g₂) e ∧ Disjoint
        (e '' holedRect (g₁ + 1 + g₂)) K ∧
      (∀ x ∈ holedRect g₁, e =ᶠ[𝓝 x] e₁) ∧
      ∀ x ∈ holedRect g₂,
        (fun y => e (y + EuclideanSpace.single 0 ((g₁ : ℝ) + 1))) =ᶠ[𝓝 x] e₂ := by
  set R₁ := holedRect g₁
  set R₂ := holedRect g₂
  set m : ℝ := (g₁ : ℝ) with hm
  have hm0 : (0 : ℝ) ≤ m := g₁.cast_nonneg
  -- the two stretched maps
  obtain ⟨O₁, O₂, hO₁, hO₂, hsub₁, hsub₂, hOO⟩ :=
    SeparatedNhds.of_isCompact_isCompact h₁.isCompact_image h₂.isCompact_image h12
  obtain ⟨δ₁, V₁, Q₁, hδ₁, hδ₁8, hV₁o, hRV₁, hslab₁, hQ₁i, hQ₁, hQ₁e⟩ :=
    h₁.exists_stretch (hO₁.inter hK.isClosed.isOpen_compl)
      (fun x hx => ⟨hsub₁ ⟨x, hx, rfl⟩, disjoint_left.1 h1K ⟨x, hx, rfl⟩⟩)
      (A := -1 / 2) (B := g₁ + 1 / 2) le_rfl (by linarith)
  obtain ⟨δ₂, V, Q, hδ₂, -, hVo, hRV, hslab, hQi, hQ, hQe⟩ :=
    h₂.exists_stretch (hO₂.inter hK.isClosed.isOpen_compl)
      (fun x hx => ⟨hsub₂ ⟨x, hx, rfl⟩, disjoint_left.1 h2K ⟨x, hx, rfl⟩⟩)
      (A := -3 / 2) (B := g₂ - 1 / 2) (by norm_num) le_rfl
  -- the second in the coordinates of the joined block
  set sft : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (m + 1) with hsft
  obtain ⟨hTs, hTi, hTl⟩ := blockShear_spec (φ := fun t => t - (m + 1)) (α := fun _ => (0 : ℝ))
    (β := fun _ => (0 : ℝ)) (μ := fun _ => (1 : ℝ)) (contDiff_id.sub contDiff_const)
    contDiff_const contDiff_const contDiff_const (fun t => by simp) fun _ => one_pos
  set T := blockShear (fun t => t - (m + 1)) (fun _ => (0 : ℝ)) (fun _ => 0) fun _ => (1 : ℝ)
    with hT
  have hTx : ∀ x, T x = x - sft := fun x => by
    ext j
    fin_cases j <;> simp [hT, hsft, blockShear]
  set V₂ := T ⁻¹' V with hV₂
  have hV₂o : IsOpen V₂ := hVo.preimage hTs.continuous
  set Q₂ := Q ∘ T with hQ₂def
  have hQ₂i : InjOn Q₂ V₂ := fun x hx y hy h => hTi (hQi hx hy h)
  have hQ₂ : ∀ x ∈ V₂, Q₂ x ∈ O₂ ∩ Kᶜ ∧ IsLocalDiffeomorphAt (𝓡 3) I ∞ Q₂ x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o Q₂ x := fun x hx => by
    obtain ⟨hO, hl, hp⟩ := hQ _ hx
    exact ⟨hO, IsLocalDiffeomorphAt.comp (hf := (hTl x).1) (hg := hl),
      hp.comp (hTl x).2 (hl.mdifferentiableAt (by simp))
        ((hTl x).1.mdifferentiableAt (by simp))⟩
  have hQ₂c : ContinuousOn Q₂ V₂ := fun x hx =>
    (hQ₂ x hx).2.1.contMDiffAt.continuousAt.continuousWithinAt
  have hQ₁c : ContinuousOn Q₁ V₁ := fun x hx =>
    (hQ₁ x hx).2.1.contMDiffAt.continuousAt.continuousWithinAt
  -- the middle column
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ8 : δ ≤ 1 / 8 := (min_le_left _ _).trans hδ₁8
  have hmid : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ∈ Icc (m - 1 / 2) (m + 1 / 2) → |x 1| ≤ δ → |x 2|
      ≤ 1 / 2 →
      x ∈ V₁ ∧ x ∈ V₂ := fun x h0 h1 h2 => by
    refine ⟨hslab₁ x ⟨by linarith [h0.1], h0.2⟩ (fun h => by linarith [h.2, h0.1])
      (h1.trans (min_le_left _ _)) h2, ?_⟩
    rw [hV₂, mem_preimage, hTx]
    refine hslab _ ?_ ?_ ?_ ?_
    · simp only [hsft, PiLp.sub_apply, PiLp.single_apply, if_true, mem_Icc]
      constructor <;> linarith [h0.1, h0.2, (Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
    · simp only [hsft, PiLp.sub_apply, PiLp.single_apply, if_true, mem_Ioo]
      intro h
      linarith [h.1, h0.2]
    · simpa [hsft] using h1.trans (min_le_right _ _)
    · simpa [hsft] using h2
  set c : EuclideanSpace ℝ (Fin 3) := !₂[m, 0, 0] with hcdef
  have hcoord : ∀ x ∈ ball c δ, |x 0 - m| < δ ∧ x ∈ V₁ ∧ x ∈ V₂ := fun x hx => by
    have h : ∀ j, |x j - c j| < δ := fun j =>
      lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (p := 2) (x - c) j) (mem_ball_iff_norm.1 hx)
    have h0 : |x 0 - m| < δ := by simpa [hcdef] using h 0
    obtain ⟨a, b⟩ := abs_lt.1 h0
    refine ⟨h0, hmid _ ⟨by linarith, by linarith⟩ (by simpa [hcdef] using (h 1).le) ?_⟩
    have := (h 2).le
    simp [hcdef] at this
    linarith
  -- the matching diffeomorphism
  set W : Set M := (Kᶜ \ e₁ '' R₁) \ e₂ '' R₂
  have hW₁o : IsOpen (Kᶜ \ e₁ '' R₁) :=
    hK.isClosed.isOpen_compl.sdiff h₁.isCompact_image.isClosed
  have hWo : IsOpen W := hW₁o.sdiff h₂.isCompact_image.isClosed
  have hW : IsPreconnected W := h₂.isPreconnected_sdiff hW₁o
    (h₁.isPreconnected_sdiff hK.isClosed.isOpen_compl hKc
      fun x hx => disjoint_left.1 h1K ⟨x, hx, rfl⟩)
    fun x hx => ⟨disjoint_left.1 h2K ⟨x, hx, rfl⟩, fun h => disjoint_left.1 h12 h ⟨x, hx, rfl⟩⟩
  obtain ⟨h, C, ρ, ho, hC, hCW, hfix, hρ, hρδ, hball⟩ := exists_matching (o := o) hWo hW
    (c := c) hδ (hQ₁i.mono fun x hx => (hcoord x hx).2.1)
    (hQ₂i.mono fun x hx => (hcoord x hx).2.2)
    (fun x hx => by
      obtain ⟨hx0, hxV, -⟩ := hcoord x hx
      obtain ⟨⟨hO, hnK⟩, hgood⟩ := hQ₁ x hxV
      refine ⟨⟨⟨hnK, ?_⟩, fun h => disjoint_left.1 hOO hO (hsub₂ h)⟩, hgood⟩
      rintro ⟨y, hy, hye⟩
      rw [← hQ₁i (hRV₁ hy) hxV ((hQ₁e y hy).self_of_nhds.trans hye)] at hx0
      linarith [hy.2.1.2, (abs_lt.1 hx0).1])
    (fun x hx => by
      obtain ⟨hx0, -, hxV⟩ := hcoord x hx
      obtain ⟨⟨hO, hnK⟩, hgood⟩ := hQ₂ x hxV
      refine ⟨⟨⟨hnK, fun h => disjoint_left.1 hOO (hsub₁ h) hO⟩, ?_⟩, hgood⟩
      rintro ⟨y, hy, hye⟩
      rw [hQi (hRV hy) hxV ((hQe y hy).self_of_nhds.trans hye), hTx] at hy
      have := hy.2.1.1
      simp [hsft] at this
      linarith [(abs_lt.1 hx0).2])
  have hρc : ∀ {x}, x ∈ ball c ρ → x ∈ V₁ ∧ x ∈ V₂ := fun hx =>
    (hcoord _ (ball_subset_ball hρδ hx)).2
  -- where the diffeomorphism is the identity
  obtain ⟨r₁, hr₁, hN₁⟩ := (isCompact_holedRect g₁).exists_thickening_subset_open
    (hQ₁c.isOpen_inter_preimage hV₁o hC.isClosed.isOpen_compl) fun x hx => ⟨hRV₁ hx, fun h => by
      rw [(hQ₁e x hx).self_of_nhds] at h
      exact (hCW h).1.2 ⟨x, hx, rfl⟩⟩
  have hQc : ContinuousOn Q V := fun x hx =>
    (hQ x hx).2.1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨r₂, hr₂, hN₂⟩ := (isCompact_holedRect g₂).exists_thickening_subset_open
    (hQc.isOpen_inter_preimage hVo hC.isClosed.isOpen_compl) fun x hx => ⟨hRV hx, fun h => by
      rw [(hQe x hx).self_of_nhds] at h
      exact (hCW h).2 ⟨x, hx, rfl⟩⟩
  obtain ⟨η, hη, hηρ, hη₁, hη₂⟩ : ∃ η, 0 < η ∧ η ≤ ρ ∧ 2 * η ≤ r₁ ∧ 2 * η ≤ r₂ := by
    refine ⟨min (min (r₁ / 2) (r₂ / 2)) ρ, lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) hρ,
      min_le_right _ _, ?_, ?_⟩
    all_goals linarith [min_le_left (min (r₁ / 2) (r₂ / 2)) ρ, min_le_left (r₁ / 2) (r₂ / 2),
      min_le_right (r₁ / 2) (r₂ / 2)]
  -- two segments with disjoint images
  obtain ⟨v, w, hv, hw, havoid⟩ := exists_parallel_avoiding (P := h ∘ Q₁) (Q := Q₂) hV₁o hV₂o
    (fun x hx => IsLocalDiffeomorphAt.comp (hf := (hQ₁ x hx).2.1)
      (hg := h.isLocalDiffeomorph _))
    (fun x hx => (hQ₂ x hx).2.1) hQ₂i (η := η / 8) (by linarith)
  set A₁ := (fun t : ℝ => (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3))) '' Icc (m - 1 / 2) m
  set A₂ := (fun t : ℝ => (!₂[t, v, w] : EuclideanSpace ℝ (Fin 3))) '' Icc m (m + 1 / 2)
  have hA₁ : IsCompact A₁ := isCompact_Icc.image (by fun_prop)
  have hA₂ : IsCompact A₂ := isCompact_Icc.image (by fun_prop)
  have hA₁V : A₁ ⊆ V₁ := image_subset_iff.2 fun t ht =>
    (hmid _ ⟨by simpa using ht.1, by simp; linarith [ht.2]⟩ (by simpa using hδ.le) (by simp)).1
  have hA₂V : A₂ ⊆ V₂ := image_subset_iff.2 fun t ht =>
    (hmid _ ⟨by simp; linarith [ht.1], by simpa using ht.2⟩
      (by simp; linarith) (by simp; linarith)).2
  have hhQ₁c : ContinuousOn (h ∘ Q₁) V₁ := h.continuous.comp_continuousOn hQ₁c
  obtain ⟨U₁, U₂, hU₁, hU₂, hAU₁, hAU₂, hUU⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA₁.image_of_continuousOn (hhQ₁c.mono hA₁V)) (hA₂.image_of_continuousOn (hQ₂c.mono hA₂V))
    (disjoint_left.2 fun _ ⟨_, hx, e⟩ ⟨_, hy, e'⟩ => by
      have hx' := hA₁V hx
      have hy' := hA₂V hy
      obtain ⟨t, -, rfl⟩ := hx
      obtain ⟨s, -, rfl⟩ := hy
      exact havoid t s hx' hy' (e.trans e'.symm))
  obtain ⟨ε₁, hε₁, hT₁⟩ := hA₁.exists_thickening_subset_open
    (hhQ₁c.isOpen_inter_preimage hV₁o hU₁) fun x hx => ⟨hA₁V hx, hAU₁ ⟨x, hx, rfl⟩⟩
  obtain ⟨ε₂, hε₂, hT₂⟩ := hA₂.exists_thickening_subset_open
    (hQ₂c.isOpen_inter_preimage hV₂o hU₂) fun x hx => ⟨hA₂V hx, hAU₂ ⟨x, hx, rfl⟩⟩
  obtain ⟨ε, hε, hεη, hεε₁, hεε₂⟩ : ∃ ε, 0 < ε ∧ 8 * ε ≤ η ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ := by
    refine ⟨min (min ε₁ ε₂) (η / 8), lt_min (lt_min hε₁ hε₂) (by linarith), ?_,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
    linarith [min_le_right (min ε₁ ε₂) (η / 8)]
  -- the pinch
  obtain ⟨σ, hσs, hσi, hσl, hσid, hleft, hright, hmiddle⟩ :=
    exists_pinch g₁ g₂ hη hηρ (hρδ.trans hδ8) hε hεη hv hw
  set R := holedRect (g₁ + 1 + g₂)
  have hL : ∀ x ∈ R, x 0 ≤ m → σ x ∈ V₁ := fun x hx hxm => by
    rcases hleft x hx hxm with h | h | h
    · exact (hN₁ (thickening_mono hη₁ _ h)).1
    · exact (hρc h).1
    · exact (hT₁ (thickening_mono hεε₁ _ h)).1
  have hR : ∀ x ∈ R, m ≤ x 0 → σ x ∈ V₂ := fun x hx hxm => by
    rcases hright x hx hxm with h | h | h
    · rw [hV₂, mem_preimage, hTx]
      exact (hN₂ (thickening_mono hη₂ _ h)).1
    · exact (hρc h).2
    · exact (hT₂ (thickening_mono hεε₂ _ h)).1
  -- the joined block
  set e : EuclideanSpace ℝ (Fin 3) → M := fun x => if x 0 ≤ m then h (Q₁ (σ x)) else Q₂ (σ x) with
      he
  have hel : ∀ {x : EuclideanSpace ℝ (Fin 3)}, x 0 ≤ m → e x = h (Q₁ (σ x)) := fun h' => if_pos h'
  have her : ∀ {x : EuclideanSpace ℝ (Fin 3)}, m < x 0 → e x = Q₂ (σ x) := fun h' => if_neg
      (not_le.2 h')
  have cross : ∀ x ∈ R, ∀ y ∈ R, x 0 ≤ m → m < y 0 → e x ≠ e y := fun x hx y hy hxm hym hxy => by
    rw [hel hxm, her hym] at hxy
    have hno : Q₁ (σ x) ≠ Q₂ (σ y) := fun h' =>
      disjoint_left.1 hOO (hQ₁ _ (hL x hx hxm)).1.1 (h' ▸ (hQ₂ _ (hR y hy hym.le)).1.1)
    have hne : σ x ≠ σ y := fun h' => by
      rw [hσi h'] at hxm
      linarith
    rcases hright y hy hym.le with h' | h' | h'
    · have hC' := (hN₂ (thickening_mono hη₂ _ h')).2
      rw [← hTx] at hC'
      exact hno (h.injective (hxy.trans (hfix _ hC').symm))
    · exact hne (hQ₁i (hL x hx hxm) (hρc h').1 (h.injective (hxy.trans (hball _ h').symm)))
    · rcases hleft x hx hxm with h'' | h'' | h''
      · rw [hfix _ (hN₁ (thickening_mono hη₁ _ h'')).2] at hxy
        exact hno hxy
      · exact hne (hQ₂i (hρc h'').2 (hR y hy hym.le) ((hball _ h'').symm.trans hxy))
      · exact disjoint_left.1 hUU (hT₁ (thickening_mono hεε₁ _ h'')).2
          (show h (Q₁ (σ x)) ∈ U₂ from hxy ▸ (hT₂ (thickening_mono hεε₂ _ h')).2)
  have hc0 : Continuous fun x : (EuclideanSpace ℝ (Fin 3)) => x 0 := PiLp.continuous_apply 2 _
      (0 : Fin 3)
  refine ⟨e, isBlock_of_injOn (fun x hx y hy hxy => ?_) (fun x hx => ?_), ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases le_or_gt (x 0) m with hxm | hxm <;> rcases le_or_gt (y 0) m with hym | hym
    · rw [hel hxm, hel hym] at hxy
      exact hσi (hQ₁i (hL x hx hxm) (hL y hy hym) (h.injective hxy))
    · exact absurd hxy (cross x hx y hy hxm hym)
    · exact absurd hxy.symm (cross y hy x hx hym hxm)
    · rw [her hxm, her hym] at hxy
      exact hσi (hQ₂i (hR x hx hxm.le) (hR y hy hym.le) hxy)
  · have good₁ : σ x ∈ V₁ → e =ᶠ[𝓝 x] h ∘ Q₁ ∘ σ → IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt o e x := fun hx' hev => by
      obtain ⟨-, hl, hp⟩ := hQ₁ _ hx'
      have hQl := IsLocalDiffeomorphAt.comp (hf := (hσl x).1) (hg := hl)
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (hf := hQl) (hg := h.isLocalDiffeomorph _)) hev.symm,
        ((ho _).comp (hp.comp (hσl x).2 (hl.mdifferentiableAt (by simp))
          ((hσl x).1.mdifferentiableAt (by simp)))
          (h.contMDiff.mdifferentiable (by simp) _)
          (hQl.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm⟩
    rcases lt_trichotomy (x 0) m with hxm | hxm | hxm
    · refine good₁ (hL x hx hxm.le) ?_
      filter_upwards [hc0.continuousAt.preimage_mem_nhds (Iio_mem_nhds hxm)] with y hy
      exact hel (show y 0 < m from hy).le
    · refine good₁ (hρc (hmiddle x hx hxm)).1 ?_
      filter_upwards [hσs.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (hmiddle x hx hxm))] with y hy
      rcases le_or_gt (y 0) m with hym | hym
      · exact hel hym
      · exact (her hym).trans (hball _ hy).symm
    · obtain ⟨-, hl, hp⟩ := hQ₂ _ (hR x hx hxm.le)
      have hev : e =ᶠ[𝓝 x] Q₂ ∘ σ := by
        filter_upwards [hc0.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hxm)] with y hy
        exact her hy
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (hf := (hσl x).1) (hg := hl)) hev.symm,
        (hp.comp (hσl x).2 (hl.mdifferentiableAt (by simp))
          ((hσl x).1.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxK
    rcases le_or_gt (x 0) m with hxm | hxm
    · rw [hel hxm] at hxK
      have hnC : h (Q₁ (σ x)) ∉ C := fun h' => (hCW h').1.1 hxK
      exact (hQ₁ _ (hL x hx hxm)).1.2 (h.injective (hfix _ hnC) ▸ hxK)
    · rw [her hxm] at hxK
      exact (hQ₂ _ (hR x hx hxm.le)).1.2 hxK
  · have hx0 : x 0 ≤ m - 1 / 2 := hx.2.1.2
    filter_upwards [hc0.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show x 0 < m - 1 / 2 + η / 2 by linarith)), hQ₁e x hx,
      (hQ₁c.continuousAt (hV₁o.mem_nhds (hRV₁ hx))).preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds (by
          rw [(hQ₁e x hx).self_of_nhds]
          exact fun h' => (hCW h').1.2 ⟨x, hx, rfl⟩))] with y hy hye hyC
    have hy' : y 0 < m - 1 / 2 + η / 2 := hy
    rw [hel (by linarith), hσid y (Or.inl hy'), hfix _ hyC, hye]
  · have hx0 : (-1 / 2 : ℝ) ≤ x 0 := hx.2.1.1
    filter_upwards [hc0.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show -1 / 2 - η / 2 < x 0 by linarith)), hQe x hx] with y hy hye
    have hy' : -1 / 2 - η / 2 < y 0 := hy
    have hy0 : (y + sft) 0 = y 0 + (m + 1) := by simp [hsft]
    rw [her (by rw [hy0]; linarith), hσid (y + sft) (Or.inr (by rw [hy0]; linarith))]
    simp [hQ₂def, hTx, hye]

end FieldTheoryResults.Orbifold

end
