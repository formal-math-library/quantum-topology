/-
Continuous dependence of flow lines on their ends and durations.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Reverse

/-!
# Continuity of the flow of a slab up to the two faces

If the starting point and the duration of a flow line in a slab depend continuously on a
parameter, so does the end point, also when the line starts on the bottom face or ends on the top
face; likewise with start and end exchanged.

## Main results

* `BordismPresentation.Handle.IsSlab.continuousAt_end`,
  `BordismPresentation.Handle.IsSlab.continuousAt_start`: the two statements.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace BordismPresentation.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {f : W → ℝ} {X : (x : W) → TangentSpace I x} {p : W} {a b : ℝ}
  {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}
  {K : Type*} [TopologicalSpace K] {g y : K → W} {τ : K → ℝ} {k₀ : K}

namespace IsSlab

omit [T2Space W] in
/-- Near the bottom face the coordinates of the collar depend continuously on the point. -/
theorem exists_bottom_coord (h : IsSlab I J f X p a b e₀ e₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, f x < a + ε → ∃ Q : W → EuclideanHalfSpace 1 × F,
      ContinuousAt Q x ∧ ∀ᶠ z in 𝓝 x, e₀ (Q z) = z ∧ (Q z).1.1 0 = f z - a := by
  obtain ⟨ε, hε, hinj, hval, hcov, -⟩ := h.bottom
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hcov x hx
  have hx0 : 0 ≤ f x - a := by linarith [(h.mem_Icc x).1]
  set q₀ : EuclideanHalfSpace 1 × F := (halfLineMk (f x - a), y) with hq₀
  have hq : q₀.1.1 0 < ε := by
    show halfLineCoord (halfLineMk (f x - a)) < ε
    rw [halfLineCoord_mk_of_nonneg hx0]; linarith
  obtain ⟨Φ, hmem, heq⟩ := (hval q₀ hq).1
  have hxΦ : x = Φ q₀ := by rw [← heq hmem]; exact hy.symm
  have htar : x ∈ Φ.target := hxΦ ▸ Φ.map_source hmem
  have hback : Φ.symm x = q₀ := by rw [hxΦ]; exact Φ.left_inv hmem
  have hcont : ContinuousAt Φ.symm x :=
    (Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds htar))
  refine ⟨Φ.symm, hcont, ?_⟩
  have hzone : ∀ᶠ z in 𝓝 x, (Φ.symm z).1.1 0 < ε :=
    ((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.comp hcont).eventually
      (isOpen_Iio.mem_nhds (by rw [Function.comp_apply, Function.comp_apply, hback]; exact hq))
  filter_upwards [hzone, Φ.open_target.mem_nhds htar] with z hz hzt
  have e : e₀ (Φ.symm z) = z := (heq (Φ.map_target hzt)).trans (Φ.right_inv hzt)
  refine ⟨e, ?_⟩
  have := (hval (Φ.symm z) hz).2
  rw [e] at this
  linarith

omit [T2Space W] in
/-- Near the top face the coordinates of the collar depend continuously on the point. -/
theorem exists_top_coord (h : IsSlab I J f X p a b e₀ e₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, b - ε < f x → ∃ Q : W → EuclideanHalfSpace 1 × G,
      ContinuousAt Q x ∧ ∀ᶠ z in 𝓝 x, e₁ (Q z) = z ∧ (Q z).1.1 0 = b - f z := by
  obtain ⟨ε, hε, hQ⟩ := h.reverse.exists_bottom_coord
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨Q, hc, hev⟩ := hQ x (by linarith)
  exact ⟨Q, hc, hev.mono fun z hz => ⟨hz.1, by rw [hz.2]; ring⟩⟩

/-- Lines which end in the zone of the bottom collar depend continuously on their start. -/
theorem exists_continuousAt_end_bottom (h : IsSlab I J f X p a b e₀ e₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g y : K → W} {τ : K → ℝ} {k₀ : K}, ContinuousAt g k₀ →
      ContinuousAt τ k₀ → (∀ k, FlowLine I X p (τ k) (g k) (y k)) → f (y k₀) < a + ε →
      ContinuousAt y k₀ := by
  obtain ⟨ε₁, hε₁, hinj, hval, -, hfl⟩ := h.bottom
  obtain ⟨ε₂, hε₂, hQ⟩ := h.exists_bottom_coord
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {g y τ k₀} hg hτ hf hlow => ?_⟩
  have e := h.apply_eq (hf k₀)
  have h0 := (hf k₀).nonneg
  obtain ⟨Q, hQc, hev⟩ := hQ (g k₀) (by linarith [min_le_right ε₁ ε₂])
  have hsum : ContinuousAt (fun k => f (g k) + τ k) k₀ :=
    (h.continuous.continuousAt.comp hg).add hτ
  have hy : ∀ᶠ k in 𝓝 k₀,
      y k = e₀ (halfLineMk ((Q (g k)).1.1 0 + τ k), (Q (g k)).2) := by
    filter_upwards [hg.eventually hev,
      hsum.eventually (isOpen_Iio.mem_nhds (show f (g k₀) + τ k₀ < a + ε₁ by
        linarith [min_le_left ε₁ ε₂]))] with k hk hk'
    have hnn : 0 ≤ (Q (g k)).1.1 0 := (Q (g k)).1.2
    have hline := hfl ((Q (g k)).1.1 0) ((Q (g k)).1.1 0 + τ k) (Q (g k)).2 hnn
      (by linarith [(hf k).nonneg]) (by
        rw [hk.2]
        have : f (g k) + τ k < a + ε₁ := hk'
        linarith)
    have hmk : halfLineMk ((Q (g k)).1.1 0) = (Q (g k)).1 := halfLineMk_coord _
    rw [add_sub_cancel_left, hmk, hk.1] at hline
    exact h.unique_right (hf k) hline
  have hnn : 0 ≤ (Q (g k₀)).1.1 0 := (Q (g k₀)).1.2
  have hQg : ContinuousAt (fun k => Q (g k)) k₀ := hQc.comp hg
  have hc : ContinuousAt
      (fun k => (halfLineMk ((Q (g k)).1.1 0 + τ k), (Q (g k)).2)) k₀ :=
    (Manifold.continuous_halfLineMk.continuousAt.comp
      (((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.comp hQg).add
        hτ)).prodMk
      (continuous_snd.continuousAt.comp hQg)
  refine ContinuousAt.congr ?_ (hy.mono fun k hk => hk.symm)
  refine ContinuousAt.comp ?_ hc
  refine (hval _ ?_).1.contMDiffAt.continuousAt
  show halfLineCoord (halfLineMk ((Q (g k₀)).1.1 0 + τ k₀)) < ε₁
  rw [halfLineCoord_mk_of_nonneg (add_nonneg hnn h0), hev.self_of_nhds.2]
  linarith [min_le_left ε₁ ε₂]

/-- Lines which start in the zone of the top collar depend continuously on their start. -/
theorem exists_continuousAt_end_top (h : IsSlab I J f X p a b e₀ e₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g y : K → W} {τ : K → ℝ} {k₀ : K}, ContinuousAt g k₀ →
      ContinuousAt τ k₀ → (∀ k, FlowLine I X p (τ k) (g k) (y k)) → b - ε < f (g k₀) →
      ContinuousAt y k₀ := by
  obtain ⟨ε₁, hε₁, hinj, hval, -, hfl⟩ := h.top
  obtain ⟨ε₂, hε₂, hQ⟩ := h.exists_top_coord
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {g y τ k₀} hg hτ hf hhigh => ?_⟩
  obtain ⟨Q, hQc, hev⟩ := hQ (g k₀) (by linarith [min_le_right ε₁ ε₂])
  have hy : ∀ᶠ k in 𝓝 k₀,
      y k = e₁ (halfLineMk ((Q (g k)).1.1 0 - τ k), (Q (g k)).2) := by
    filter_upwards [hg.eventually hev,
      (h.continuous.continuousAt.comp hg).eventually (isOpen_Ioi.mem_nhds
        (show b - ε₁ < f (g k₀) by linarith [min_le_left ε₁ ε₂]))] with k hk hk'
    have hk'' : b - ε₁ < f (g k) := hk'
    have e := h.apply_eq (hf k)
    have hline := hfl ((Q (g k)).1.1 0) ((Q (g k)).1.1 0 - τ k) (Q (g k)).2
      (by rw [hk.2]; linarith [(h.mem_Icc (y k)).2]) (by linarith [(hf k).nonneg])
      (by rw [hk.2]; linarith)
    have hmk : halfLineMk ((Q (g k)).1.1 0) = (Q (g k)).1 := halfLineMk_coord _
    rw [sub_sub_cancel, hmk, hk.1] at hline
    exact h.unique_right (hf k) hline
  have e := h.apply_eq (hf k₀)
  have hQg : ContinuousAt (fun k => Q (g k)) k₀ := hQc.comp hg
  have hc : ContinuousAt
      (fun k => (halfLineMk ((Q (g k)).1.1 0 - τ k), (Q (g k)).2)) k₀ :=
    (Manifold.continuous_halfLineMk.continuousAt.comp
      (((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.comp hQg).sub
        hτ)).prodMk
      (continuous_snd.continuousAt.comp hQg)
  refine ContinuousAt.congr ?_ (hy.mono fun k hk => hk.symm)
  refine ContinuousAt.comp ?_ hc
  refine (hval _ ?_).1.contMDiffAt.continuousAt
  show halfLineCoord (halfLineMk ((Q (g k₀)).1.1 0 - τ k₀)) < ε₁
  rw [hev.self_of_nhds.2, halfLineCoord_mk_of_nonneg (by linarith [(h.mem_Icc (y k₀)).2])]
  linarith [min_le_left ε₁ ε₂, (hf k₀).nonneg]

/-- The end of a flow line which stays between the faces depends continuously on its start and
its duration. -/
theorem continuousAt_end_of_lt (h : IsSlab I J f X p a b e₀ e₁) (hg : ContinuousAt g k₀)
    (hτ : ContinuousAt τ k₀) (hf : ∀ k, FlowLine I X p (τ k) (g k) (y k)) (h0 : a < f (g k₀))
    (h1 : f (y k₀) < b) : ContinuousAt y k₀ := by
  obtain ⟨Θ, U, δ, hΘ, -, -, hUo, hU, hδ, hflow⟩ := h.exists_flow (hf k₀) h0 h1
  have hy : ∀ᶠ k in 𝓝 k₀, y k = Θ (τ k) (g k) := by
    filter_upwards [hg.eventually (hUo.mem_nhds hU),
      hτ.eventually (isOpen_Iio.mem_nhds (lt_add_of_pos_right (τ k₀) hδ))] with k hk hk'
    exact h.unique_right (hf k) (hflow (g k) hk (τ k) (hf k).nonneg hk')
  refine ContinuousAt.congr ?_ (hy.mono fun k hk => hk.symm)
  exact hΘ.continuous.continuousAt.comp (hτ.prodMk hg)

/-- The end of a flow line which starts above the bottom face depends continuously on its start
and its duration. -/
theorem continuousAt_end_of_gt (h : IsSlab I J f X p a b e₀ e₁) (hg : ContinuousAt g k₀)
    (hτ : ContinuousAt τ k₀) (hf : ∀ k, FlowLine I X p (τ k) (g k) (y k))
    (h0 : a < f (g k₀)) : ContinuousAt y k₀ := by
  obtain ⟨ε, hε, htop⟩ := h.exists_continuousAt_end_top (K := K)
  by_cases h1 : f (y k₀) < b
  · exact h.continuousAt_end_of_lt hg hτ hf h0 h1
  by_cases h2 : b - ε < f (g k₀)
  · exact htop hg hτ hf h2
  -- stop shortly below the top
  have hσ : ∀ k, max 0 (τ k - ε / 2) ∈ Icc 0 (τ k) := fun k =>
    ⟨le_max_left _ _, max_le (hf k).nonneg (by linarith)⟩
  choose w hw hwy using fun k => (hf k).exists_split (hσ k)
  have e := h.apply_eq (hf k₀)
  have hσ₀ : max 0 (τ k₀ - ε / 2) = τ k₀ - ε / 2 :=
    max_eq_right (by linarith [not_lt.1 h1, not_lt.1 h2])
  have hwval : f (w k₀) = f (g k₀) + (τ k₀ - ε / 2) := by rw [h.apply_eq (hw k₀), hσ₀]
  have hσc : ContinuousAt (fun k => max 0 (τ k - ε / 2)) k₀ :=
    continuousAt_const.max (hτ.sub continuousAt_const)
  have hwc : ContinuousAt w k₀ :=
    h.continuousAt_end_of_lt hg hσc hw h0 (by linarith [(h.mem_Icc (y k₀)).2])
  exact htop hwc (hτ.sub hσc) hwy (by linarith [not_lt.1 h1])

/-- **Continuity of the ends.**  If the start and the duration of a flow line depend continuously
on a parameter, so does its end. -/
theorem continuousAt_end (h : IsSlab I J f X p a b e₀ e₁) (hg : ContinuousAt g k₀)
    (hτ : ContinuousAt τ k₀) (hf : ∀ k, FlowLine I X p (τ k) (g k) (y k)) :
    ContinuousAt y k₀ := by
  by_cases h0 : a < f (g k₀)
  · exact h.continuousAt_end_of_gt hg hτ hf h0
  obtain ⟨ε, hε, hbot⟩ := h.exists_continuousAt_end_bottom (K := K)
  have hga : f (g k₀) = a := le_antisymm (not_lt.1 h0) (h.mem_Icc _).1
  by_cases h1 : f (y k₀) < a + ε
  · exact hbot hg hτ hf h1
  -- stop shortly above the bottom
  have hσ : ∀ k, min (τ k) (ε / 2) ∈ Icc 0 (τ k) := fun k =>
    ⟨le_min (hf k).nonneg (by linarith), min_le_left _ _⟩
  choose w hw hwy using fun k => (hf k).exists_split (hσ k)
  have e := h.apply_eq (hf k₀)
  have hσ₀ : min (τ k₀) (ε / 2) = ε / 2 := min_eq_right (by linarith [not_lt.1 h1])
  have hwval : f (w k₀) = a + ε / 2 := by rw [h.apply_eq (hw k₀), hσ₀, hga]
  have hσc : ContinuousAt (fun k => min (τ k) (ε / 2)) k₀ := hτ.min continuousAt_const
  have hwc : ContinuousAt w k₀ := hbot hg hσc hw (by rw [hwval]; linarith)
  exact h.continuousAt_end_of_gt hwc (hτ.sub hσc) hwy (by rw [hwval]; linarith)

/-- **Continuity of the starts.**  If the end and the duration of a flow line depend
continuously on a parameter, so does its start. -/
theorem continuousAt_start (h : IsSlab I J f X p a b e₀ e₁) (hy : ContinuousAt y k₀)
    (hτ : ContinuousAt τ k₀) (hf : ∀ k, FlowLine I X p (τ k) (g k) (y k)) :
    ContinuousAt g k₀ :=
  h.reverse.continuousAt_end hy hτ fun k => (hf k).neg

end IsSlab

end BordismPresentation.Handle
