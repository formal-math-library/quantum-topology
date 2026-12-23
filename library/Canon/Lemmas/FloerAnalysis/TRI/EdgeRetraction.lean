/-
Retractions of the strip onto compact parts that avoid parts of the edge `s = 0`.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PunctureRetraction

/-!
# Retractions away from parts of an edge

A chart of a rectangle is defined on the closed strip off the times of the vertices on the edge
`s = 0`.  So one reads a family through a smooth map of the strip into a compact part of it that
clamps the time by a given bounded function and pushes the edge inwards at the times where a given
cutoff is not zero; at the points at a given distance from the edge and at the times where the
cutoff vanishes it keeps `s`.

## Main results

* `FloerAnalysis.exists_timeClamp_below`: clamps of the time below a given one.
* `FloerAnalysis.exists_edgeRetraction`: the map.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- A smooth bounded function with bounded derivatives of all orders and values at most `m + d`
that is the identity on `[-a, m]` and keeps the half line below `-a`. -/
theorem exists_timeClamp_below (ι : Type*) {a m d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ c : ℝ → ℝ, HasUniformDerivBounds ⊤ (fun _ : ι => c) univ ∧ (∃ R, ∀ t, |c t| ≤ R) ∧
      (∀ t, c t ≤ m + d) ∧ (∀ t, |t| ≤ a → t ≤ m → c t = t) ∧
      ∀ t, t ≤ -a → -a ≤ m → c t ≤ -a := by
  obtain ⟨c, hc, hcR, hmid, -, hlo⟩ := exists_timeClamp ι ha
  set R := 3 * (a + 1) with hR
  set g : ℝ → ℝ := fun t => t + Real.smoothTransition ((t - m) / d) * (m + d - t) with hg
  have hgd : ContDiff ℝ ∞ g := contDiff_id.add
    (((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const d)).mul
      (contDiff_const.sub contDiff_id))
  have hgle : ∀ t, g t ≤ m + d := fun t => by
    by_cases h : m + d ≤ t
    · have h1 : 1 ≤ (t - m) / d := (one_le_div hd).2 (by linarith)
      simp only [hg, Real.smoothTransition.one_of_one_le h1]
      linarith
    · simp only [hg]
      nlinarith [Real.smoothTransition.le_one ((t - m) / d), not_le.1 h]
  have hgid : ∀ t, t ≤ m → g t = t := fun t ht => by
    simp [hg, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ht) hd.le)]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hgd.continuous.continuousOn
  refine ⟨g ∘ c, ?_, ⟨B, fun t => by simpa using hB (c t) (abs_le.1 (hcR t))⟩, fun t => hgle _,
    fun t ht htm => by rw [Function.comp_apply, hmid t ht, hgid t htm],
    fun t ht ham => by rw [Function.comp_apply, hgid _ ((hlo t ht).trans ham)]; exact hlo t ht⟩
  exact (HasUniformDerivBounds.of_contDiffOn_isCompact hgd.contDiffOn uniqueDiffOn_univ
    isCompact_Icc (subset_univ _) subset_rfl (uniqueDiffOn_Icc (by rw [hR]; linarith))).comp hc
      (uniqueDiffOn_Icc (by rw [hR]; linarith)) uniqueDiffOn_univ fun _ t _ => abs_le.1 (hcR t)

/-- **The retraction.**  It clamps the time by `c` and pushes the edge `s = 0` inwards where the
cutoff `σ` is not zero; it keeps `s` from `ε` on and where the cutoff vanishes. -/
theorem exists_edgeRetraction (ι : Type*) {σ c : ℝ → ℝ} {R ε : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ01 : ∀ t, σ t ∈ Icc (0 : ℝ) 1) (hc : HasUniformDerivBounds ⊤ (fun _ : ι => c) univ)
    (hcR : ∀ t, |c t| ≤ R) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ (ρ : ℝ × ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)), IsCompact Q ∧ Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∧
      (∀ p ∈ Q, p.1 = 0 → σ p.2 = 0) ∧ (∀ p ∈ Q, p.2 ∈ closure (range c)) ∧
      MapsTo ρ (Icc (0 : ℝ) 1 ×ˢ univ) Q ∧
      HasUniformDerivBounds ⊤ (fun _ : ι => ρ) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (ρ z).2 = c z.2 ∧
        (ε ≤ z.1 ∨ σ (c z.2) = 0 → (ρ z).1 = z.1) := by
  let f : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T : Set ℝ := closure (range c)
  have hTR : T ⊆ Icc (-|R|) |R| := closure_minimal
    (range_subset_iff.2 fun t => abs_le.1 ((hcR t).trans (le_abs_self R))) isClosed_Icc
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset isClosed_closure hTR
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + 1)) (|R| + 1) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKu : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc zero_lt_one).prod
    (uniqueDiffOn_Icc (by linarith [abs_nonneg R]))
  set F : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 + (1 / 4) * (σ z.2 * f z.1), z.2) with hF
  set G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, c z.2) with hG
  have hFd : ContDiff ℝ ∞ F := (contDiff_fst.add (contDiff_const.mul
    ((hσ.comp contDiff_snd).mul (f.contDiff.comp contDiff_fst)))).prodMk contDiff_snd
  have hfz : ∀ x : ℝ, 0 ≤ x → ε ≤ x → f x = 0 := fun x hx hxe =>
    f.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg hx] using hxe)
  have hGT : MapsTo G S (Icc (0 : ℝ) 1 ×ˢ T) := fun z hz =>
    ⟨hz.1, subset_closure (mem_range_self _)⟩
  have hTK : Icc (0 : ℝ) 1 ×ˢ T ⊆ K := prod_mono subset_rfl
    (hTR.trans (Icc_subset_Icc (by linarith) (by linarith)))
  refine ⟨F ∘ G, F '' (Icc (0 : ℝ) 1 ×ˢ T), (isCompact_Icc.prod hTc).image hFd.continuous,
    ?_, ?_, ?_, fun z hz => ⟨G z, hGT hz, rfl⟩, ?_, fun z hz => ⟨rfl, fun h => ?_⟩⟩
  · rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    refine ⟨?_, mem_univ _⟩
    show z.1 + (1 / 4) * (σ z.2 * f z.1) ∈ Icc (0 : ℝ) 1
    have h0 := mul_nonneg (hσ01 z.2).1 (f.nonneg (x := z.1))
    have h1 := mul_le_one₀ (hσ01 z.2).2 (f.nonneg (x := z.1)) f.le_one
    by_cases hs : z.1 < ε
    · exact ⟨by linarith [hz.1], by linarith⟩
    · rw [hfz z.1 hz.1 (not_lt.1 hs)]
      simpa using hz
  · rintro _ ⟨z, ⟨hz, -⟩, rfl⟩ h0
    replace h0 : z.1 + (1 / 4) * (σ z.2 * f z.1) = 0 := h0
    have hpos := mul_nonneg (hσ01 z.2).1 (f.nonneg (x := z.1))
    have hs : z.1 = 0 := by linarith [hz.1]
    rw [hs, f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le)] at h0
    simpa [hF] using h0
  · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
    exact hz
  · have hSu := uniqueDiffOn_closedStrip
    have hsnd : HasUniformDerivBounds ⊤ (fun _ : ι => fun z : ℝ × ℝ => c z.2) S :=
      hc.comp_clm uniqueDiffOn_univ (ContinuousLinearMap.snd ℝ ℝ ℝ) uniqueDiffOn_univ hSu
        (subset_univ _)
    have hfst : HasUniformDerivBounds ⊤ (fun _ : ι => fun z : ℝ × ℝ => z.1) S := by
      obtain ⟨c', hc', -, hc'mid, -⟩ := exists_timeClamp ι (zero_le_one (α := ℝ))
      exact (hc'.comp_clm uniqueDiffOn_univ (ContinuousLinearMap.fst ℝ ℝ ℝ) uniqueDiffOn_univ hSu
        (subset_univ _)).congr fun _ z hz =>
        (hc'mid z.1 (abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩)).symm
    exact (HasUniformDerivBounds.of_contDiffOn_isCompact hFd.contDiffOn uniqueDiffOn_univ hKc
      (subset_univ _) subset_rfl hKu).comp (hfst.prodMk hsnd hSu) hKu hSu
        fun _ z hz => hTK (hGT hz)
  · show z.1 + (1 / 4) * (σ (c z.2) * f z.1) = z.1
    rcases h with h | h
    · rw [hfz z.1 hz.1.1 h]; ring
    · rw [h]; ring

end FloerAnalysis
