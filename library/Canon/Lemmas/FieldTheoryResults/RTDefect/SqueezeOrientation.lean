/-
The squeeze along a collar is smooth and keeps orientation off two levels.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.BordismPresentation.Model.CollarInset
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# The squeeze along a collar

The twist of a collar by the profile that makes room of depth one is, off the levels zero and two
of the collar, a local diffeomorphism preserving orientation, and it moves each point inside its
component.  An open set has points off both levels.

## Main results

* `FieldTheoryResults.RTDefect.preservesAt_collarTwist_insetProfile`
* `FieldTheoryResults.RTDefect.collarTwist_mem_connectedComponent`
* `FieldTheoryResults.RTDefect.exists_mem_off_levels`
-/

open Set Filter Topology Function Manifold BordismPresentation
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [IsManifold I 1 W]
  {c : EuclideanHalfSpace 1 × N → W}

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] [IsManifold I ∞ W] in
/-- **Off the levels zero and two the squeeze is smooth and keeps orientation.** -/
theorem preservesAt_collarTwist_insetProfile [T2Space W] [CompactSpace N]
    (o : Manifold.Orientation I W) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Injective c) {w : W} (h0 : w ∉ c '' {q | halfLineCoord q.1 = 0})
    (h2 : w ∉ c '' {q | halfLineCoord q.1 = 2}) :
    IsLocalDiffeomorphAt I I ∞ (collarTwist c (insetProfile 1)) w ∧
      o.PreservesAt o (collarTwist c (insetProfile 1)) w := by
  have hR : ∀ t : ℝ, 2 ≤ t → insetProfile 1 t = t := fun t ht =>
    insetProfile_of_le (by linarith)
  by_cases hw : w ∈ c '' {q | halfLineCoord q.1 ≤ 2}
  swap
  · exact ⟨isLocalDiffeomorphAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR hw,
      o.preservesAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR hw⟩
  obtain ⟨q, hq, rfl⟩ := hw
  have hlt : halfLineCoord q.1 < 2 := lt_of_le_of_ne hq fun h => h2 ⟨q, h, rfl⟩
  obtain ⟨Φ, hmono, -, hlo, hhi, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := (halfLineCoord q.1 + 2) / 2) (b := 2) (α₀ := 1 / 2) (β₀ := 1) (α₁ := 1) (β₁ := 0)
    (by linarith) (by norm_num) one_pos (by linarith)
  have hΦ0 : 0 ≤ Φ 0 := by
    rw [hlo 0 (by linarith [halfLineCoord_nonneg q.1])]
    norm_num
  have hΦR : ∀ t, 2 ≤ t → Φ t = t := fun t ht => by rw [hhi t ht]; ring
  have hev : collarTwist c Φ =ᶠ[𝓝 (c q)] collarTwist c (insetProfile 1) := by
    have hopen : IsOpen (c '' {p | halfLineCoord p.1 < (halfLineCoord q.1 + 2) / 2}) :=
      hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨q, show halfLineCoord q.1 < _ by linarith, rfl⟩] with x hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hp' : halfLineCoord p.1 < (halfLineCoord q.1 + 2) / 2 := hp
    have heq : Φ (halfLineCoord p.1) = insetProfile 1 (halfLineCoord p.1) := by
      rw [hlo _ hp'.le, insetProfile, max_eq_left (by linarith)]
      ring
    rw [collarTwist_apply hinj, collarTwist_apply hinj]
    refine congrArg c (Prod.ext (halfLine_ext ?_) rfl)
    rw [halfLineCoord_map (by rw [heq]; exact insetProfile_nonneg (halfLineCoord_nonneg _)),
      halfLineCoord_map (insetProfile_nonneg (halfLineCoord_nonneg _)), heq]
  exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorphAt_collarTwist_of_notMem_zero hc hinj Φ hmono hΦ0 hΦR h0) hev,
    (o.preservesAt_collarTwist_of_notMem_zero hc hinj Φ hmono hΦ0 hΦR h0).congr_of_eventuallyEq
      hev⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ChartedSpace G N] [IsManifold J ∞ N]
  [ChartedSpace H W] [IsManifold I ∞ W] [IsManifold I 1 W] in
/-- A twist along a collar moves every point inside its component. -/
theorem collarTwist_mem_connectedComponent (hc : Continuous c) (hinj : Injective c) (φ : ℝ → ℝ)
    (w : W) : collarTwist c φ w ∈ connectedComponent w := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply hinj]
    have huniv : {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t} = univ :=
      eq_univ_of_forall fun t =>
        lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (halfLineCoord_nonneg t)
    have hpre : IsPreconnected ((fun t => c (t, q.2)) ''
        {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t}) :=
      (isPreconnected_setOf_lt_halfLineCoord (-1)).image _
        (hc.comp (Continuous.prodMk_left q.2)).continuousOn
    rw [huniv, image_univ] at hpre
    exact hpre.subset_connectedComponent ⟨q.1, rfl⟩ ⟨_, rfl⟩
  · rw [collarTwist_of_notMem_range hw]
    exact mem_connectedComponent

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ChartedSpace G N] [IsManifold J ∞ N]
  [ChartedSpace H W] [IsManifold I ∞ W] [IsManifold I 1 W] in
/-- A non-empty open set has a point off the levels zero and two of a collar. -/
theorem exists_mem_off_levels (hc : Continuous c) (hinj : Injective c) {O : Set W}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ w ∈ O, w ∉ c '' {q | halfLineCoord q.1 = 0} ∧ w ∉ c '' {q | halfLineCoord q.1 = 2} := by
  obtain ⟨w, hw⟩ := hne
  by_cases h : w ∈ c '' {q | halfLineCoord q.1 = 0} ∨ w ∈ c '' {q | halfLineCoord q.1 = 2}
  swap
  · exact ⟨w, hw, not_or.1 h⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, (halfLineCoord q.1 = 0 ∨ halfLineCoord q.1 = 2) ∧ c q = w := by
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    exacts [⟨q, Or.inl hq, rfl⟩, ⟨q, Or.inr hq, rfl⟩]
  have hlim : Tendsto (fun s : ℝ => c (halfLineMk (halfLineCoord q.1 + s), q.2)) (𝓝 0)
      (𝓝 (c q)) := by
    have hcont : Continuous fun s : ℝ => c (halfLineMk (halfLineCoord q.1 + s), q.2) :=
      hc.comp ((continuous_halfLineMk.comp (continuous_const.add continuous_id)).prodMk
        continuous_const)
    have hval : c (halfLineMk (halfLineCoord q.1 + 0), q.2) = c q := by
      rw [add_zero]
      exact congrArg c (Prod.ext (halfLine_ext
        (halfLineCoord_mk_of_nonneg (halfLineCoord_nonneg _))) rfl)
    simpa [hval] using hcont.tendsto 0
  obtain ⟨s, ⟨hsO, hs1⟩, hs0⟩ :=
    ((((hlim.eventually (hO.mem_nhds hw)).and (gt_mem_nhds one_pos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  have hs0' : 0 < s := hs0
  have hlev : ∀ r : ℝ, (r = 0 ∨ r = 2) →
      c (halfLineMk (halfLineCoord q.1 + s), q.2) ∉ c '' {p | halfLineCoord p.1 = r} := by
    rintro r hr ⟨p, hp, he⟩
    rw [hinj he] at hp
    have hp' : halfLineCoord (halfLineMk (halfLineCoord q.1 + s)) = r := hp
    rw [halfLineCoord_mk_of_nonneg (by linarith [halfLineCoord_nonneg q.1])] at hp'
    rcases hq with h | h <;> rcases hr with rfl | rfl <;> linarith
  exact ⟨_, hsO, hlev 0 (Or.inl rfl), hlev 2 (Or.inr rfl)⟩

end FieldTheoryResults.RTDefect

end
