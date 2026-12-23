/-
Green's functions of one window are stable, uniformly in the pole.
-/
import Canon.Lemmas.BareCurves.Sheets.Kernel

/-!
# Green's functions with all poles

## Main results

* `BareCurves.Sheets.continuousOn_inv_green`, `BareCurves.Sheets.continuousOn_ratio`: continuity in
  both variables.
* `BareCurves.Sheets.IsWindow.exists_forall_forall_abs_sub_le`: Green's functions are stable,
  uniformly in the pole.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {A : S → ℝ}

/-- The inverse of Green's function is continuous in both variables. -/
theorem continuousOn_inv_green (hA : IsWindow A) :
    ContinuousOn (fun x : S × S => (green A x.2 x.1)⁻¹) (univ ×ˢ {q | A q < -1}) := by
  rintro ⟨p₀, q₀⟩ ⟨-, hq₀ : A q₀ < -1⟩
  have hV := isGreen_green hA hq₀
  have h1 := ((hV.continuous_inv (hA.mem_interior (by linarith))).comp
    continuous_fst).continuousAt (x := (p₀, q₀))
  rw [Metric.continuousAt_iff'] at h1
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨W, -, -, δ, hδ, U, hU, h2⟩ := hA.exists_forall_abs_inv_sub_le (P := ∅) (by simp)
    (by linarith) hV isOpen_empty (by simp) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (h1 _ (half_pos hε)),
    nhdsWithin_le_nhds ((continuous_snd.tendsto (p₀, q₀)).eventually_mem hU),
    eventually_mem_nhdsWithin] with x h3 h4 h5
  have h6 := (isNear_id (A := A)).mono (empty_subset W) hδ.le
  have h7 := h2 h6.isPieceOff hA h6.abs_sub_le h4 (isGreen_green hA h5.2) x.1 (notMem_empty _)
  rw [← Real.dist_eq] at h7
  exact (dist_triangle _ (green A q₀ x.1)⁻¹ _).trans_lt (by
    simp only [id, Function.comp_apply] at h7 h3
    linarith)

/-- The function `ratio` is continuous in both variables. -/
theorem continuousOn_ratio (hA : IsWindow A) :
    ContinuousOn (fun x : S × S => ratio A x.2 x.1) (univ ×ˢ {q | A q < -1}) := by
  rintro ⟨p₀, q₀⟩ ⟨-, hq₀ : A q₀ < -1⟩
  have h1 := ((continuous_ratio hA hq₀).comp continuous_fst).continuousAt (x := (p₀, q₀))
  rw [Metric.continuousAt_iff'] at h1
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨W, -, -, δ, hδ, U, hU, h2⟩ := hA.exists_forall_abs_ratio_sub_le (P := ∅) (by simp)
    hq₀ isOpen_empty (by simp) (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds (h1 _ (half_pos hε)),
    nhdsWithin_le_nhds ((continuous_snd.tendsto (p₀, q₀)).eventually_mem hU),
    eventually_mem_nhdsWithin] with x h3 h4 h5
  have h7 := h2 ((isNear_id (A := A)).mono (empty_subset W) hδ.le) hA h5.2 h4 x.1 (notMem_empty _)
  rw [← Real.dist_eq] at h7
  exact (dist_triangle _ (ratio A q₀ x.1) _).trans_lt (by
    simp only [id, Function.comp_apply] at h7 h3
    linarith)

/-- Green's functions are stable, uniformly in the pole. -/
theorem IsWindow.exists_forall_forall_abs_sub_le (hA : IsWindow A) {P : Finset S} {O : Set S}
    (hO : IsOpen O) (hPO : ↑P ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ ∃ δ > 0, ∀ {T : Type} [TopologicalSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T]
      {ψ : S → T} {A' : T → ℝ}, IsNear W δ ψ A A' → IsWindow A' → ∀ q ∉ O, A q ≤ -2 →
        ∀ p ∉ O, |(green A' (ψ q) (ψ p))⁻¹ - (green A q p)⁻¹| ≤ ε ∧
          |ratio A' (ψ q) (ψ p) - ratio A q p| ≤ ε := by
  let Q : Set S → Prop := fun U => ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ ∃ δ > 0, ∀ {T : Type}
    [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T]
    [CompactSpace T] {ψ : S → T} {A' : T → ℝ}, IsNear W δ ψ A A' → IsWindow A' → ∀ q ∈ U,
      ∀ p ∉ O, |(green A' (ψ q) (ψ p))⁻¹ - (green A q p)⁻¹| ≤ ε ∧
        |ratio A' (ψ q) (ψ p) - ratio A q p| ≤ ε
  have hK : IsCompact (Oᶜ ∩ {q | A q ≤ -2}) :=
    (hO.isClosed_compl.inter (isClosed_le hA.continuous continuous_const)).isCompact
  suffices h : Q (Oᶜ ∩ {q | A q ≤ -2}) by
    obtain ⟨W, hW, hPW, δ, hδ, h⟩ := h
    exact ⟨W, hW, hPW, δ, hδ, fun h1 h2 q hq hqA => h h1 h2 q ⟨hq, hqA⟩⟩
  refine hK.induction_on ?_ ?_ ?_ fun q₀ hq₀ => ?_
  · exact ⟨univ, isOpen_univ, subset_univ _, 1, one_pos, fun _ _ _ h => h.elim⟩
  · rintro U U' hU ⟨W, hW, hPW, δ, hδ, h⟩
    exact ⟨W, hW, hPW, δ, hδ, fun h1 h2 q hq => h h1 h2 q (hU hq)⟩
  · rintro U U' ⟨W, hW, hPW, δ, hδ, h⟩ ⟨W', hW', hPW', δ', hδ', h'⟩
    refine ⟨W ∩ W', hW.inter hW', subset_inter hPW hPW', min δ δ', lt_min hδ hδ', ?_⟩
    rintro T _ _ _ _ ψ A' h1 h2 q (hq | hq)
    · exact h (h1.mono inter_subset_left (min_le_left _ _)) h2 q hq
    · exact h' (h1.mono inter_subset_right (min_le_right _ _)) h2 q hq
  · have hq₀A : A q₀ < -1 := hq₀.2.trans_lt (by norm_num)
    have hq₀P : q₀ ∉ P := fun h => hq₀.1 (hPO h)
    have hV := isGreen_green hA hq₀A
    obtain ⟨W₁, hW₁, hPW₁, δ₁, hδ₁, U₁, hU₁, h1⟩ :=
      hA.exists_forall_abs_inv_sub_le hq₀P (by linarith) hV hO hPO (half_pos hε)
    obtain ⟨W₂, hW₂, hPW₂, δ₂, hδ₂, U₂, hU₂, h2⟩ :=
      hA.exists_forall_abs_ratio_sub_le hq₀P hq₀A hO hPO (half_pos hε)
    refine ⟨Oᶜ ∩ {q | A q ≤ -2} ∩ (U₁ ∩ U₂), inter_mem_nhdsWithin _ (inter_mem hU₁ hU₂),
      W₁ ∩ W₂ ∩ O, (hW₁.inter hW₂).inter hO, subset_inter (subset_inter hPW₁ hPW₂) hPO,
      min (min δ₁ δ₂) (1 / 2), by positivity, ?_⟩
    rintro T _ _ _ _ ψ A' h3 h4 q ⟨⟨hqO, hqA⟩, hqU₁, hqU₂⟩
    have hn := h3.mono inter_subset_left (min_le_left _ _)
    have hn1 := hn.mono inter_subset_left (min_le_left _ _)
    have hn2 := hn.mono inter_subset_right (min_le_right _ _)
    have hqA' : A q < -1 := hqA.trans_lt (by norm_num)
    have h5 : A' (ψ q) < -1 := by
      have h6 := h3.abs_sub_le q fun h => hqO h.2
      have h7 : A q ≤ -2 := hqA
      linarith [(abs_le.1 h6).2, min_le_right (min δ₁ δ₂) (1 / 2)]
    have hid1 := (isNear_id (A := A)).mono (empty_subset W₁) hδ₁.le
    have hid2 := (isNear_id (A := A)).mono (empty_subset W₂) hδ₂.le
    refine fun p hp => ⟨?_, ?_⟩
    · have h6 := h1 hn1.isPieceOff h4 hn1.abs_sub_le hqU₁ (isGreen_green h4 h5) p hp
      have h7 := h1 hid1.isPieceOff hA hid1.abs_sub_le hqU₁ (isGreen_green hA hqA') p hp
      rw [abs_sub_comm] at h7
      simp only [id] at h7
      linarith [abs_sub_le (green A' (ψ q) (ψ p))⁻¹ (green A q₀ p)⁻¹ (green A q p)⁻¹]
    · have h6 := h2 hn2 h4 h5 hqU₂ p hp
      have h7 := h2 hid2 hA hqA' hqU₂ p hp
      rw [abs_sub_comm] at h7
      simp only [id] at h7
      linarith [abs_sub_le (ratio A' (ψ q) (ψ p)) (ratio A q₀ p) (ratio A q p)]

end BareCurves.Sheets
