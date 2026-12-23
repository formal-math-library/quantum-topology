/-
The largest value of Green's function off its window.
-/
import Canon.Lemmas.BareCurves.Sheets.GreenStable

/-!
# Thresholds

Where Green's function is larger than its threshold, it is harmonic.

## Main definition

* `BareCurves.Sheets.threshold A V`: the threshold of Green's function `V`.

## Main results

* `BareCurves.Sheets.IsGreen.le_threshold`: off the window Green's function is at most the
  threshold.
* `BareCurves.Sheets.IsWindow.exists_forall_abs_threshold_sub_le`: thresholds are stable.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type*} {A V : S → ℝ}

/-- The function `V`, cut off where `A ≤ -1`. -/
def outside (A V : S → ℝ) (p : S) : ℝ := (1 - level 0 A p) * V p

/-- **The threshold** of `V`: a bound for its values off the window. -/
def threshold (A V : S → ℝ) : ℝ := ⨆ p, outside A V p

theorem abs_level_sub_le {T : Type*} {A' : T → ℝ} {t : ℝ} {p : S} {q : T} :
    |level t A' q - level t A p| ≤ |A' q - A p| := by
  rw [level, level, max_comm, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_comm, min_comm 1]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left, abs_sub_comm]

theorem outside_eq_zero {p : S} (h : A p ≤ -1) : outside A V p = 0 := by
  rw [outside, level_eq_one (by linarith), sub_self, zero_mul]

theorem outside_le {p : S} (h : 0 ≤ V p) : outside A V p ≤ V p :=
  mul_le_of_le_one_left h (by linarith [level_nonneg (t := 0) (A := A) (p := p)])

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {q : S}

namespace IsGreen

variable (hV : IsGreen A q V) (hA : IsWindow A) (hq : A q < -1)

include hV hA hq

theorem continuous_outside : Continuous (outside A V) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = q
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hA.continuous.continuousAt.eventually (gt_mem_nhds (hp ▸ hq))] with y hy
    exact (outside_eq_zero hy.le).symm
  · exact (continuousAt_const.sub (hA.continuous_level 0).continuousAt).mul
      (hV.off p hp).continuousAt

variable [CompactSpace S]

theorem outside_le_threshold (p : S) : outside A V p ≤ threshold A V :=
  le_ciSup (isCompact_range (hV.continuous_outside hA hq)).bddAbove p

theorem le_threshold {p : S} (hp : 0 ≤ A p) : V p ≤ threshold A V := by
  have h := hV.outside_le_threshold hA hq p
  rwa [outside, level_eq_zero hp, sub_zero, one_mul] at h

theorem one_le_threshold : 1 ≤ threshold A V := by
  obtain ⟨p, -, hp⟩ := hA.component q
  exact (hV.off p fun h => by rw [h] at hp; linarith).one_le.trans
    (hV.le_threshold hA hq (by linarith))

end IsGreen

/-- Interior points of a surface are not isolated. -/
theorem neBot_nhdsNE [BorderedRiemannSurface S] {p : S} (hp : p ∈ (𝓡∂ 2).interior S) :
    (𝓝[≠] p).NeBot := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isDisc hp
  rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
  intro h
  obtain ⟨U, hU, hinj⟩ := hγ.1
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), γ z ∈ ({γ 0} : Set S) ∧ z ∈ U := nhdsWithin_le_nhds
    ((hγ.continuousAt.self_of_nhds.eventually_mem (h.mem_nhds rfl)).and hU)
  obtain ⟨z, ⟨h2, h3⟩, h4⟩ := (h1.and eventually_mem_nhdsWithin).exists
  exact h4 (hinj h3 (mem_of_mem_nhds hU) h2)

/-- **Thresholds are stable** under changes of the surface near finitely many points. -/
theorem IsWindow.exists_forall_abs_threshold_sub_le {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {A V : S → ℝ}
    (hA : IsWindow A) {P : Finset S} {q₀ : S} (hq₀ : q₀ ∉ P) (hq₀A : A q₀ < -1)
    (hV : IsGreen A q₀ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, IsOpen W ∧ ↑P ⊆ W ∧ ∃ δ > 0, ∃ U ∈ 𝓝 q₀, ∀ {T : Type} [TopologicalSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] [CompactSpace T]
      {ψ : S → T} {A' V' : T → ℝ} {q : S}, IsPieceOff W ψ → IsWindow A' →
        (∀ p ∉ W, |A' (ψ p) - A p| ≤ δ) → (∀ y ∉ ψ '' Wᶜ, ∃ p ∈ W, |A' y - A p| ≤ δ) → q ∈ U →
          IsGreen A' (ψ q) V' → |threshold A' V' - threshold A V| ≤ ε := by
  classical
  set a := (-1 - A q₀) / 2 with ha
  have ha0 : 0 < a := by linarith
  -- a bound off the pole
  let N₀ : Set S := {p | A p < -1 - a}
  have hN₀ : IsOpen N₀ := isOpen_lt hA.continuous continuous_const
  have hqN₀ : q₀ ∈ N₀ := show A q₀ < -1 - a by linarith
  obtain ⟨M, hM1, hM⟩ : ∃ M, 1 ≤ M ∧ ∀ p ∉ N₀, V p ≤ M := by
    have h1 : ContinuousOn V N₀ᶜ := fun p hp =>
      (hV.off p fun h => hp (h ▸ hqN₀)).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (hN₀.isClosed_compl.isCompact.image_of_continuousOn h1).bddAbove
    exact ⟨max 1 M, le_max_left _ _, fun p hp =>
      (hM (mem_image_of_mem V hp)).trans (le_max_right _ _)⟩
  -- different values at `P` have a distance
  obtain ⟨g, hg0, hg⟩ : ∃ g > 0, ∀ p ∈ P, ∀ p' ∈ P, |A p - A p'| < g → A p = A p' := by
    have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ x ∈ P ×ˢ P, |A x.1 - A x.2| < g → A x.1 = A x.2 := by
      rw [Filter.eventually_all_finset]
      intro x _
      by_cases h : A x.1 = A x.2
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 h))] with g hg hg'
        exact absurd hg' hg.2.not_gt
    obtain ⟨g, hg, hg0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨g, hg0, fun p hp p' hp' => hg (p, p') (Finset.mk_mem_product hp hp')⟩
  set σ := min (g / 9) (min (a / 6) (ε / (16 * M))) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσg : 9 * σ ≤ g := by linarith [min_le_left (g / 9) (min (a / 6) (ε / (16 * M)))]
  have hσa : 6 * σ ≤ a := by
    linarith [(min_le_right (g / 9) (min (a / 6) (ε / (16 * M)))).trans (min_le_left _ _)]
  have hσM : σ * M ≤ ε / 16 := by
    have h1 : σ ≤ ε / (16 * M) := (min_le_right _ _).trans (min_le_right _ _)
    calc σ * M ≤ ε / (16 * M) * M := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε / 16 := by field_simp
  have hσε : σ ≤ ε / 16 := (le_mul_of_one_le_right hσ0.le hM1).trans hσM
  have hcont := hV.continuous_outside hA hq₀A
  -- points next to `P`
  have hf (p : S) : ∃ p', p ∈ P → p' ∉ P ∧ (outside A V p ≤ 1 ∨
      outside A V p ≤ outside A V p' + ε / 8) := by
    by_cases hp : p ∈ P
    · rcases lt_or_ge (A p) 4 with h | h
      · have := neBot_nhdsNE (hA.mem_interior h)
        have h1 : ∀ᶠ y in 𝓝[≠] p, y ∉ P := by
          have h2 : ∀ᶠ y in 𝓝 p, y ∉ P.erase p :=
            (P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase p P)
          filter_upwards [nhdsWithin_le_nhds h2, eventually_mem_nhdsWithin] with y h3 h4 h5
          exact h3 (Finset.mem_erase.2 ⟨h4, h5⟩)
        obtain ⟨y, hy, hy'⟩ := (h1.and (nhdsWithin_le_nhds (hcont.continuousAt.eventually
          (lt_mem_nhds (sub_lt_self (outside A V p) (by positivity : 0 < ε / 8)))))).exists
        exact ⟨y, fun _ => ⟨hy, Or.inr (by linarith)⟩⟩
      · have h1 := hV.off p fun h => hq₀ (h ▸ hp)
        exact ⟨q₀, fun _ => ⟨hq₀, Or.inl ((outside_le (by linarith [h1.one_le])).trans
          (h1.le_one (by linarith)))⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose f hf using hf
  -- near `P` the functions are almost constant
  let N₁ : Set S := {p | p ≠ q₀ ∧ p ∉ P.image f ∧
    ∃ p₁ ∈ P, |A p - A p₁| ≤ σ ∧ V p ≤ V p₁ + σ ∧ outside A V p ≤ outside A V p₁ + ε / 8}
  have hN₁ : ↑P ⊆ interior N₁ := by
    intro p hp
    have hpq : p ≠ q₀ := fun h => hq₀ (h ▸ hp)
    have hpf : p ∉ P.image f := fun h => by
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 h
      exact (hf p' hp').1 hp
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [isOpen_compl_singleton.mem_nhds hpq,
      (P.image f).finite_toSet.isClosed.isOpen_compl.mem_nhds hpf,
      Metric.continuousAt_iff'.1 hA.continuous.continuousAt σ hσ0,
      (hV.off p hpq).continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ hσ0)),
      hcont.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _
        (by positivity : 0 < ε / 8)))] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, p, hp, le_of_lt h3, le_of_lt h4, le_of_lt h5⟩
  obtain ⟨O, hO, hPO, hON⟩ := normal_exists_closure_subset P.finite_toSet.isClosed
    (_root_.isOpen_interior (s := N₁)) hN₁
  replace hON {p : S} (hp : p ∈ closure O) : p ∈ N₁ := interior_subset (hON hp)
  set ε₁ := min (2 * M)⁻¹ (σ / (2 * M ^ 2)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨W, hW, hPW, δ, hδ, U, hU, hS⟩ := hA.exists_forall_abs_inv_sub_le hq₀ (by linarith) hV hO
    hPO hε₁0
  refine ⟨W ∩ O, hW.inter hO, subset_inter hPW hPO, min δ σ, lt_min hδ hσ0, U ∩ (closure O)ᶜ ∩ N₀,
    inter_mem (inter_mem hU (isClosed_closure.isOpen_compl.mem_nhds fun h => (hON h).1 rfl))
      (hN₀.mem_nhds hqN₀), ?_⟩
  intro T _ _ _ _ ψ A' V' q hψ hA' hAA' hAA'' hq hV'
  have hδσ : min δ σ ≤ σ := min_le_right _ _
  have hψ' := hψ.mono (inter_subset_left : W ∩ O ⊆ W)
  have hA'q : A' (ψ q) < -1 := by
    have h1 := (abs_le.1 (hAA' q fun h => hq.1.2 (subset_closure h.2))).2
    have h2 : A q < -1 - a := hq.2
    linarith
  have hcont' := hV'.continuous_outside hA' hA'q
  have hconv {p : S} (hp : p ∉ O) : |(V' (ψ p))⁻¹ - (V p)⁻¹| ≤ ε₁ :=
    hS hψ' hA' (fun p hp => (hAA' p fun h => hp h.1).trans (min_le_left _ _)) hq.1.1 hV' p hp
  -- off `P`
  have hV1 {p : S} (hp : p ∉ O) (hpN : p ∉ N₀) : |V' (ψ p) - V p| ≤ σ := by
    have h1 := (hV.off p fun h => hpN (h ▸ hqN₀)).one_le
    have h2 := hM p hpN
    have h3 := abs_le.1 (hconv hp)
    have h4 : M⁻¹ ≤ (V p)⁻¹ := inv_anti₀ (by linarith) h2
    have h5 : M⁻¹ = (2 * M)⁻¹ + (2 * M)⁻¹ := by
      field_simp
      norm_num
    have h6 : (2 * M)⁻¹ ≤ (V' (ψ p))⁻¹ := by linarith [min_le_left (2 * M)⁻¹ (σ / (2 * M ^ 2))]
    have h7 : 0 < V' (ψ p) := inv_pos.1 ((by positivity : 0 < (2 * M)⁻¹).trans_le h6)
    have h8 : V' (ψ p) ≤ 2 * M := (inv_le_inv₀ (by positivity) h7).1 h6
    have h9 : V' (ψ p) - V p = -((V' (ψ p))⁻¹ - (V p)⁻¹) * (V' (ψ p) * V p) := by
      field_simp
      ring
    rw [h9, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < V' (ψ p) * V p)]
    calc _ ≤ σ / (2 * M ^ 2) * (2 * M * M) := by
          refine mul_le_mul ((hconv hp).trans (min_le_right _ _)) (mul_le_mul h8 h2 (by linarith)
            (by linarith)) (by positivity) (by positivity)
      _ = σ := by field_simp
  have hout {p : S} (hp : p ∉ O) : |outside A' V' (ψ p) - outside A V p| ≤ ε / 4 := by
    have h1 := hAA' p fun h => hp h.2
    by_cases hpN : p ∈ N₀
    · have h2 : A p < -1 - a := hpN
      rw [outside_eq_zero (by linarith [(abs_le.1 h1).2]), outside_eq_zero (by linarith), sub_self,
        abs_zero]
      positivity
    · have h2 := hV1 hp hpN
      have h3 := (hV.off p fun h => hpN (h ▸ hqN₀)).one_le
      have h4 : |level 0 A p - level 0 A' (ψ p)| ≤ σ := by
        rw [abs_sub_comm]
        exact abs_level_sub_le.trans (h1.trans hδσ)
      have h5 := level_nonneg (t := 0) (A := A') (p := ψ p)
      have h6 := level_le_one (t := 0) (A := A') (p := ψ p)
      have h7 : outside A' V' (ψ p) - outside A V p = (1 - level 0 A' (ψ p)) * (V' (ψ p) - V p) +
          (level 0 A p - level 0 A' (ψ p)) * V p := by
        simp only [outside]
        ring
      have h8 : |(1 - level 0 A' (ψ p)) * (V' (ψ p) - V p)| ≤ 1 * σ := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h2 (abs_nonneg _) zero_le_one
      have h9 : |(level 0 A p - level 0 A' (ψ p)) * V p| ≤ σ * M := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ V p)]
        exact mul_le_mul h4 (hM p hpN) (by linarith) hσ0.le
      rw [h7]
      exact (abs_add_le _ _).trans (by linarith)
  have hthr := hV.one_le_threshold hA hq₀A
  have hthr' := hV'.one_le_threshold hA' hA'q
  -- from below
  have hbelow (p : S) : outside A V p ≤ threshold A' V' + ε := by
    have h1 {p : S} (hp : p ∉ O) : outside A V p ≤ threshold A' V' + ε / 4 := by
      linarith [(abs_le.1 (hout hp)).1, hV'.outside_le_threshold hA' hA'q (ψ p)]
    by_cases hp : p ∈ O
    · obtain ⟨-, -, p₁, hp₁, -, -, h2⟩ := hON (subset_closure hp)
      rcases (hf p₁ hp₁).2 with h3 | h3
      · linarith
      · have h4 := h1 (p := f p₁) fun h => (hON (subset_closure h)).2.1
          (Finset.mem_image_of_mem f hp₁)
        linarith
    · linarith [h1 hp]
  -- from above
  have habove (y : T) : outside A' V' y ≤ threshold A V + ε := by
    by_cases hy : y ∈ ψ '' Oᶜ
    · obtain ⟨p, hp, rfl⟩ := hy
      linarith [(abs_le.1 (hout hp)).2, hV.outside_le_threshold hA hq₀A p]
    rcases le_or_gt (A' y) (-1) with hy1 | hy1
    · rw [outside_eq_zero hy1]
      linarith
    have hψc : ContinuousOn ψ Oᶜ := fun p hp => ContinuousAt.continuousWithinAt
      (hψ.map_nhds fun h => hp h.2).le
    have hE : IsOpen (ψ '' Oᶜ)ᶜ :=
      (hO.isClosed_compl.isCompact.image_of_continuousOn hψc).isClosed.isOpen_compl
    have hE1 {x : T} (hx : x ∉ ψ '' Oᶜ) : ∃ p ∈ P, |A' x - A p| ≤ 2 * σ := by
      obtain ⟨p, hp, h1⟩ : ∃ p ∈ O, |A' x - A p| ≤ σ := by
        by_cases h : x ∈ ψ '' (W ∩ O)ᶜ
        · obtain ⟨p, hp, rfl⟩ := h
          exact ⟨p, not_not.1 fun h => hx ⟨p, h, rfl⟩, (hAA' p hp).trans hδσ⟩
        · obtain ⟨p, hp, h1⟩ := hAA'' x h
          exact ⟨p, hp.2, h1.trans hδσ⟩
      obtain ⟨-, -, p₁, hp₁, h2, -⟩ := hON (subset_closure hp)
      exact ⟨p₁, hp₁, (abs_sub_le _ (A p) _).trans (by linarith)⟩
    obtain ⟨p₀, hp₀, h0⟩ := hE1 hy
    have h0' := abs_le.1 h0
    obtain ⟨p₂, hp₂, hmax⟩ := (P.filter fun p => A p = A p₀).exists_max_image V
      ⟨p₀, Finset.mem_filter.2 ⟨hp₀, rfl⟩⟩
    rw [Finset.mem_filter] at hp₂
    have hp₂N : p₂ ∉ N₀ := fun h => by
      have h1 : A p₂ < -1 - a := h
      linarith [hp₂.2]
    have hp₂V := (hV.off p₂ fun h => hp₂N (h ▸ hqN₀)).one_le
    let N : Set T := (ψ '' Oᶜ)ᶜ ∩ {x | |A' x - A p₀| < 4 * σ}
    have hN : IsOpen N := hE.inter (isOpen_lt (hA'.continuous.sub continuous_const).abs
      continuous_const)
    have hNσ {x : T} (hx : x ∈ closure N) : |A' x - A p₀| ≤ 2 * σ := by
      refine closure_minimal (t := {x | |A' x - A p₀| ≤ 2 * σ}) (fun x hx => ?_)
        (isClosed_le (hA'.continuous.sub continuous_const).abs continuous_const) hx
      obtain ⟨p₁, hp₁, h1⟩ := hE1 hx.1
      have h2 : |A' x - A p₀| < 4 * σ := hx.2
      rwa [hg p₁ hp₁ p₀ hp₀ (by
        have := abs_sub_le (A p₁) (A' x) (A p₀)
        rw [abs_sub_comm (A p₁) (A' x)] at this
        linarith)] at h1
    have hVy : V' y ≤ V p₂ + 2 * σ := by
      refine hV'.le_of_frontier hA' hN (fun h => ?_) (by linarith) (fun x hx => ?_)
        (subset_closure ⟨hy, by rw [mem_ofPred_eq]; linarith⟩)
      · have h1 := (abs_le.1 (hNσ h)).1
        have h2 := (abs_le.1 (hAA' q fun h => hq.1.2 (subset_closure h.2))).2
        have h3 : A q < -1 - a := hq.2
        linarith
      · have h1 := hNσ hx.1
        have h2 : x ∈ ψ '' Oᶜ := by
          by_contra h
          exact hx.2 (interior_maximal subset_rfl hN ⟨h, by rw [mem_ofPred_eq]; linarith⟩)
        obtain ⟨p, hp, rfl⟩ := h2
        have h3 : p ∈ closure O := by
          by_contra h
          have h4 : ψ '' (closure O)ᶜ ∈ 𝓝 (ψ p) := by
            rw [← hψ.map_nhds fun h => hp h.2]
            exact image_mem_map (isClosed_closure.isOpen_compl.mem_nhds h)
          obtain ⟨_, ⟨p', hp', rfl⟩, h5⟩ := mem_closure_iff_nhds.1 hx.1 _ h4
          exact h5.1 ⟨p', fun h => hp' (subset_closure h), rfl⟩
        obtain ⟨-, -, p₁, hp₁, h4, h5, -⟩ := hON h3
        have h6 := abs_le.1 (hAA' p fun h => hp h.2)
        have h1' := abs_le.1 h1
        have h4' := abs_le.1 h4
        have h7 := hmax p₁ (Finset.mem_filter.2 ⟨hp₁, hg p₁ hp₁ p₀ hp₀ (abs_lt.2
          ⟨by linarith, by linarith⟩)⟩)
        have h8 := (abs_le.1 (hV1 hp fun h => by
          have h9 : A p < -1 - a := h
          linarith)).2
        linarith
    have h1 := level_nonneg (t := 0) (A := A') (p := y)
    have h2 := level_le_one (t := 0) (A := A') (p := y)
    have h3 : |level 0 A' y - level 0 A p₂| ≤ 2 * σ := abs_level_sub_le.trans (by rwa [hp₂.2])
    have h4 := hV.outside_le_threshold hA hq₀A p₂
    have h5 := hM p₂ hp₂N
    have h6 : (1 - level 0 A' y) * V' y ≤ (1 - level 0 A' y) * (V p₂ + 2 * σ) :=
      mul_le_mul_of_nonneg_left hVy (by linarith)
    have h7 : (level 0 A p₂ - level 0 A' y) * V p₂ ≤ 2 * σ * M :=
      mul_le_mul (by linarith [(abs_le.1 h3).1]) h5 (by linarith) (by linarith)
    rw [outside] at h4 ⊢
    nlinarith
  have : Nonempty S := ⟨q₀⟩
  have : Nonempty T := ⟨ψ q⟩
  rw [abs_le]
  constructor
  · linarith [ciSup_le hbelow, show threshold A V = ⨆ p, outside A V p from rfl]
  · linarith [ciSup_le habove, show threshold A' V' = ⨆ p, outside A' V' p from rfl]

end BareCurves.Sheets
