import Canon.Lemmas.Analysis.CubeExtension

/-!
# Functions that are smooth over a face of a cube, up to a wall, extend near every point

## Main results

* `exists_contDiff_extension_face`
-/

open Set Filter Topology
open scoped ContDiff

/-- Near a point a function that is smooth on one side of a hyperplane, or on the hyperplane, over a
face of a cube, agrees there with a smooth function on the whole space. -/
theorem exists_contDiff_extension_face {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : E × (ι → ℝ) → V} {S : Set (E × (ι → ℝ))} (hf : ContDiffOn ℝ ∞ f S) (l : E →L[ℝ] ℝ) {c : E}
    (hc : l c = 1) {m : Set ℝ} (hm : m ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ))) (I : Set ι)
    {z : E × (ι → ℝ)} (hS : ∀ᶠ w in 𝓝 z, l (w.1 - z.1) ∈ m → (∀ k, w.2 k ∈ Icc 0 1) →
      (∀ k ∈ I, w.2 k = 0) → w ∈ S) (hz : ∀ k ∈ I, z.2 k = 0) :
    ∃ g : E × (ι → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ᶠ w in 𝓝 z, l (w.1 - z.1) ∈ m →
      (∀ k, w.2 k ∈ Icc 0 1) → (∀ k ∈ I, w.2 k = 0) → g w = f w := by
  classical
  -- the sign of the side, and the part of the vertical coordinate that the position keeps
  obtain ⟨σ, τ, hστ, hσ, hmem⟩ : ∃ σ τ : ℝ, (∀ t ∈ m, σ * (σ * t) + τ * t = t) ∧
      (∀ t ∈ m, 0 ≤ σ * t) ∧ ∀ s t : ℝ, 0 ≤ t → σ * t + τ * s ∈ m := by
    simp only [mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨0, 1, fun t _ => by ring, fun t _ => by simp, fun s t _ => mem_univ _⟩
    · exact ⟨1, 0, fun t _ => by ring, fun t h => by simpa using h, fun s t h => by simpa using h⟩
    · exact ⟨-1, 0, fun t _ => by ring, fun t h => by simpa using h, fun s t h => by simpa using h⟩
    · exact ⟨0, 0, fun t h => by simpa using h.symm, fun t _ => by simp, fun s t _ => by simp⟩
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hS
  let T : E × (Option ι → ℝ) → E × (ι → ℝ) := fun v =>
    (z.1 + (v.1 - l v.1 • c) + (σ * v.2 none + τ * l v.1) • c,
      fun k => if k ∈ I then 0 else v.2 (some k))
  let B : E × (ι → ℝ) → E × (Option ι → ℝ) := fun w =>
    (w.1 - z.1, fun o => o.elim (σ * l (w.1 - z.1)) w.2)
  have hT : ContDiff ℝ ∞ T := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 fun k => ?_)
    split_ifs <;> fun_prop
  have hB : ContDiff ℝ ∞ B := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 fun o => ?_)
    cases o <;> simp only [Option.elim_none, Option.elim_some] <;> fun_prop
  have hTB : ∀ w : E × (ι → ℝ), l (w.1 - z.1) ∈ m → (∀ k ∈ I, w.2 k = 0) → T (B w) = w := by
    refine fun w h h' => Prod.ext ?_ (funext fun k => ?_)
    · simp only [T, B, Option.elim_none, hστ _ h]
      abel
    · simp only [T, B, Option.elim_some]
      split_ifs with hk
      exacts [(h' k hk).symm, rfl]
  have h0 : (0 : ℝ) ∈ m := by simpa using hmem 0 0 le_rfl
  have hz0 : l (z.1 - z.1) ∈ m := by rwa [sub_self, map_zero]
  have hTz : T (B z) = z := hTB z hz0 hz
  have hfT : ContDiffOn ℝ ∞ (fun v => f (T v)) (T ⁻¹' N ∩ {v | ∀ o, v.2 o ∈ Icc 0 1}) := by
    refine hf.comp hT.contDiffOn fun v hv => hN _ hv.1 ?_ (fun k => ?_) fun k hk => if_pos hk
    · have := hmem (l v.1) (v.2 none) (hv.2 none).1
      simpa [T, hc] using this
    · simp only [T]
      split_ifs
      exacts [⟨le_rfl, zero_le_one⟩, hv.2 (some k)]
  obtain ⟨G, hG, hGf⟩ := Checks.exists_contDiff_extension_cube (hNo.preimage hT.continuous) hfT
    (z := B z) ((congrArg (· ∈ N) hTz).mpr hzN)
  refine ⟨fun w => G (B w), hG.comp hB, ?_⟩
  have h1 : ∀ᶠ w in 𝓝 z, σ * l (w.1 - z.1) < 1 := by
    refine (Continuous.tendsto (by fun_prop) z).eventually_lt_const ?_
    simp
  filter_upwards [(hB.continuous.tendsto z).eventually hGf, h1] with w hw hw1 hm hw2 hwI
  refine (hw fun o => ?_).trans (congrArg f (hTB w hm hwI))
  cases o
  exacts [⟨hσ _ hm, hw1.le⟩, hw2 _]
