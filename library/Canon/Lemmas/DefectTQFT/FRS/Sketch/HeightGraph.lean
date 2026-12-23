/-
Rising curves as graphs over the height.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.RateInverse
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.Analysis.Seeley.Segment

/-!
# Rising curves as graphs over the height

A smooth curve of space whose third speed is positive on `[0, 1]` is there the graph over the
height of two smooth functions on the line, a depth and a place, as a sketch asks for. Where the
curve stands vertically near an end, the two functions are constant beyond that end.

## Main results

* `DefectTQFT.FRS.exists_overHeight`: one function read over the height.
* `DefectTQFT.FRS.exists_heightGraph`: the depth and the place of a rising curve.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- **A function read over the height.** Let `g` be smooth with positive rate on `[0, 1]` and `f`
smooth. Then `f` is a smooth function `u` of `g` there, with rate the quotient of the rates; if
`f` is constant near an end, so is `u` beyond that end. -/
theorem exists_overHeight {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv g s) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧
      (∀ s ∈ Icc (0 : ℝ) 1, u (g s) = f s ∧ deriv u (g s) = deriv f s / deriv g s) ∧
      ((∀ᶠ s in 𝓝[Icc 0 1] 0, f s = f 0) → ∃ ε > 0, ∀ h < g 0 + ε, u h = f 0) ∧
      ((∀ᶠ s in 𝓝[Icc 0 1] 1, f s = f 1) → ∃ ε > 0, ∀ h, g 1 - ε < h → u h = f 1) := by
  have hud : ∀ s ∈ Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s :=
    fun s hs => uniqueDiffOn_Icc zero_lt_one s hs
  obtain ⟨ψ, hψ, hψg, hψI⟩ := exists_rateInverse hg.contDiffOn fun s hs => by
    rw [(hg.differentiable (by simp) s).derivWithin (hud s hs)]
    exact hd s hs
  have hmono : StrictMonoOn g (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hg.continuous.continuousOn fun s hs => hd s (interior_subset hs)
  have hab : g 0 < g 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc (g 0) (g 1) := fun s hs =>
    ⟨hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1,
      hmono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
  obtain ⟨u, hu, huf⟩ := Skein.KRel.exists_contDiff_extension_Icc hab
    (hf.comp_contDiffOn hψ)
  have hug : ∀ s ∈ Icc (0 : ℝ) 1, u (g s) = f s := fun s hs => by
    rw [huf _ (hmem s hs), Function.comp_apply, hψg s hs]
  -- the function is made constant below the bottom end
  obtain ⟨v, hv, hvg, hv0⟩ : ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
      (∀ s ∈ Icc (0 : ℝ) 1, v (g s) = f s) ∧
      ((∀ᶠ s in 𝓝[Icc 0 1] 0, f s = f 0) → ∃ ε > 0, ∀ h < g 0 + ε, v h = f 0) := by
    by_cases hc : ∀ᶠ s in 𝓝[Icc 0 1] 0, f s = f 0
    · rw [nhdsWithin_Icc_eq_nhdsGE (zero_lt_one' ℝ)] at hc
      obtain ⟨δ, hδ, hδc⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hc
      have hδ' : min δ 1 ∈ Icc (0 : ℝ) 1 := ⟨le_min hδ.le zero_le_one, min_le_right _ _⟩
      have hlt : g 0 < g (min δ 1) := hmono ⟨le_rfl, zero_le_one⟩ hδ' (lt_min hδ zero_lt_one)
      refine ⟨fun h => f 0 + smoothStep ((g 0 + g (min δ 1)) / 2) (g (min δ 1)) h * (u h - f 0),
        contDiff_const.add ((contDiff_smoothStep _ _).mul (hu.sub contDiff_const)),
        fun s hs => ?_, fun _ => ⟨(g (min δ 1) - g 0) / 2, by linarith, fun h hh => ?_⟩⟩
      · rcases le_total (g (min δ 1)) (g s) with h' | h'
        · show _ + _ * _ = _
          rw [smoothStep_of_ge (by linarith) h', hug s hs]
          ring
        · have hfs : f s = f 0 := hδc ⟨hs.1, (le_min_iff.1 ((hmono.le_iff_le hs hδ').1 h')).1⟩
          show _ + _ * _ = _
          rw [hug s hs, hfs]
          ring
      · show _ + _ * _ = _
        rw [smoothStep_of_le (by linarith) (by linarith)]
        ring
    · exact ⟨u, hu, hug, fun h => absurd h hc⟩
  -- the function is made constant above the top end
  obtain ⟨w, hw, hwg, hw0, hw1⟩ : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧
      (∀ s ∈ Icc (0 : ℝ) 1, w (g s) = f s) ∧
      ((∀ᶠ s in 𝓝[Icc 0 1] 0, f s = f 0) → ∃ ε > 0, ∀ h < g 0 + ε, w h = f 0) ∧
      ((∀ᶠ s in 𝓝[Icc 0 1] 1, f s = f 1) → ∃ ε > 0, ∀ h, g 1 - ε < h → w h = f 1) := by
    by_cases hc : ∀ᶠ s in 𝓝[Icc 0 1] 1, f s = f 1
    · rw [nhdsWithin_Icc_eq_nhdsLE (zero_lt_one' ℝ)] at hc
      obtain ⟨δ, hδ, hδc⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hc
      set d := max δ (1 / 2)
      have hd' : d ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_max_of_lt_right one_half_pos, max_lt hδ one_half_lt_one⟩
      have hlt : g d < g 1 := hmono ⟨hd'.1.le, hd'.2.le⟩ ⟨zero_le_one, le_rfl⟩ hd'.2
      have hlt0 : g 0 < g d := hmono ⟨le_rfl, zero_le_one⟩ ⟨hd'.1.le, hd'.2.le⟩ hd'.1
      refine ⟨fun h => v h + smoothStep (g d) ((g d + g 1) / 2) h * (f 1 - v h),
        hv.add ((contDiff_smoothStep _ _).mul (contDiff_const.sub hv)), fun s hs => ?_,
        fun h0 => ?_, fun _ => ⟨(g 1 - g d) / 2, by linarith, fun h hh => ?_⟩⟩
      · rcases le_total (g s) (g d) with h' | h'
        · show _ + _ * _ = _
          rw [smoothStep_of_le (by linarith) h', hvg s hs]
          ring
        · have hfs : f s = f 1 :=
            hδc ⟨(max_le_iff.1 ((hmono.le_iff_le ⟨hd'.1.le, hd'.2.le⟩ hs).1 h')).1, hs.2⟩
          show _ + _ * _ = _
          rw [hvg s hs, hfs]
          ring
      · obtain ⟨ε, hε, hεv⟩ := hv0 h0
        refine ⟨min ε (g d - g 0), lt_min hε (by linarith), fun h hh => ?_⟩
        show _ + _ * _ = _
        rw [smoothStep_of_le (by linarith) (by linarith [min_le_right ε (g d - g 0)]),
          hεv h (by linarith [min_le_left ε (g d - g 0)])]
        ring
      · show _ + _ * _ = _
        rw [smoothStep_of_ge (by linarith) (by linarith)]
        ring
    · exact ⟨v, hv, hvg, hv0, fun h => absurd h hc⟩
  refine ⟨w, hw, fun s hs => ⟨hwg s hs, ?_⟩, hw0, hw1⟩
  have h1 : HasDerivWithinAt f (deriv w (g s) * deriv g s) (Icc 0 1) s :=
    (((hw.differentiable (by simp) (g s)).hasDerivAt.comp s
      (hg.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt).congr
      (fun t ht => (hwg t ht).symm) (hwg s hs).symm
  rw [eq_div_iff (hd s hs).ne']
  exact (hud s hs).eq_deriv _ h1 (hf.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt

/-- **A rising curve is a graph over the height.** A smooth curve of space with positive third
speed on `[0, 1]` passes each height between those of its ends once, in a depth and at a place
which are smooth functions of the height on the whole line; where the curve stands vertically
near an end, they are constant beyond that end. -/
theorem exists_heightGraph {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv γ s).2.2) :
    (γ 0).2.2 < (γ 1).2.2 ∧ BijOn (fun s => (γ s).2.2) (Icc 0 1) (Icc (γ 0).2.2 (γ 1).2.2) ∧
      ∃ depth path : ℝ → ℝ, ContDiff ℝ ∞ depth ∧ ContDiff ℝ ∞ path ∧
        (∀ s ∈ Icc (0 : ℝ) 1, γ s = (depth (γ s).2.2, path (γ s).2.2, (γ s).2.2) ∧
          deriv depth (γ s).2.2 = (deriv γ s).1 / (deriv γ s).2.2 ∧
          deriv path (γ s).2.2 = (deriv γ s).2.1 / (deriv γ s).2.2) ∧
        ((∀ᶠ s in 𝓝[Icc 0 1] 0, (γ s).1 = (γ 0).1 ∧ (γ s).2.1 = (γ 0).2.1) → ∃ ε > 0,
          ∀ h < (γ 0).2.2 + ε, depth h = (γ 0).1 ∧ path h = (γ 0).2.1) ∧
        ((∀ᶠ s in 𝓝[Icc 0 1] 1, (γ s).1 = (γ 1).1 ∧ (γ s).2.1 = (γ 1).2.1) → ∃ ε > 0,
          ∀ h, (γ 1).2.2 - ε < h → depth h = (γ 1).1 ∧ path h = (γ 1).2.1) := by
  have hD : ∀ s, HasDerivAt γ (deriv γ s) s := fun s => (hγ.differentiable (by simp) s).hasDerivAt
  have h1 : ∀ s, deriv (fun t => (γ t).1) s = (deriv γ s).1 := fun s =>
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hD s)).deriv
  have hY : ∀ s, HasDerivAt (fun t => (γ t).2) (deriv γ s).2 s := fun s =>
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hD s)
  have h2 : ∀ s, deriv (fun t => (γ t).2.1) s = (deriv γ s).2.1 := fun s =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hY s)).deriv
  have h3 : ∀ s, deriv (fun t => (γ t).2.2) s = (deriv γ s).2.2 := fun s =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hY s)).deriv
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t => (γ t).2.2) s := fun s hs =>
    (h3 s).symm ▸ hup s hs
  have hmono : StrictMonoOn (fun t => (γ t).2.2) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hγ.snd.snd.continuous.continuousOn
      fun s hs => hg s (interior_subset hs)
  obtain ⟨depth, hdc, hde, hd0, hd1⟩ := exists_overHeight hγ.fst hγ.snd.snd hg
  obtain ⟨path, hpc, hpe, hp0, hp1⟩ := exists_overHeight hγ.snd.fst hγ.snd.snd hg
  refine ⟨hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one,
    ⟨fun s hs => ⟨hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1,
      hmono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩, hmono.injOn,
      intermediate_value_Icc zero_le_one hγ.snd.snd.continuous.continuousOn⟩,
    depth, path, hdc, hpc, fun s hs => ⟨?_, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [(hde s hs).1, (hpe s hs).1]
  · rw [(hde s hs).2, h1, h3]
  · rw [(hpe s hs).2, h2, h3]
  · obtain ⟨ε, hε, hεd⟩ := hd0 (h.mono fun s hs => hs.1)
    obtain ⟨ε', hε', hεp⟩ := hp0 (h.mono fun s hs => hs.2)
    exact ⟨min ε ε', lt_min hε hε', fun x hx => ⟨hεd x (by linarith [min_le_left ε ε']),
      hεp x (by linarith [min_le_right ε ε'])⟩⟩
  · obtain ⟨ε, hε, hεd⟩ := hd1 (h.mono fun s hs => hs.1)
    obtain ⟨ε', hε', hεp⟩ := hp1 (h.mono fun s hs => hs.2)
    exact ⟨min ε ε', lt_min hε hε', fun x hx => ⟨hεd x (by linarith [min_le_left ε ε']),
      hεp x (by linarith [min_le_right ε ε'])⟩⟩

end DefectTQFT.FRS

end
