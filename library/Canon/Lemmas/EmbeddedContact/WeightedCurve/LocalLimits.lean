/-
Thick curves in a symplectisation have limits that are curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Assembly
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Diagonal
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.GraphBranches
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickGraph
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Limits of thick curves

A sequence of sets in a symplectisation that are near each point thick curves, with widths that tend
to zero and bounded mass, has a subsequence that converges to a holomorphic curve with
multiplicities.

## Main results

* `EmbeddedContact.IsThickFormAt.isThickAt`: thick forms are thick curves.
* `EmbeddedContact.exists_tendstoCurve_of_isThickAt`: thick curves have limits, for a subsequence.
-/

open Filter Function MeasureTheory Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}

/-- **Subsequences** have the same branches. -/
theorem HasBranches.comp {p : ℝ × M} {φ ψ χ : ℕ → ℕ} (h : HasBranches α X (Z ∘ φ) (c ∘ φ) p)
    (hχ : StrictMono χ) (hψ : ψ =ᶠ[atTop] φ ∘ χ) : HasBranches α X (Z ∘ ψ) (c ∘ ψ) p := by
  obtain ⟨l, ϕ, k, h1, h2, h3, h4⟩ := h
  refine ⟨l, ϕ, k, h1, h2, fun U hU => (h3 U hU).mono fun q hq h => hq fun V hV => ?_,
    fun j z hz => ⟨(h4 j z hz).1, ?_⟩⟩
  · exact hχ.tendsto_atTop.frequently (((h V hV).and_eventually hψ).mono fun n hn => by
      simpa [hn.2] using hn.1)
  · obtain ⟨-, D, hD, hD0, h5, h6⟩ := h4 j z hz
    refine ⟨D, hD, hD0, h5, h6.mono fun s hs => ?_⟩
    filter_upwards [hχ.tendsto_atTop.eventually hs, hψ] with n hn h
    simpa [h] using hn

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold (𝓡 3) ∞ M] in
/-- **Thick forms** with the numbers of intersections as integrals are thick curves. -/
theorem IsThickFormAt.isThickAt {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ} {a : ℕ → ℝ}
    {x : ℝ × M} (h : IsThickFormAt X Z τ a x) (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n)) :
    IsThickAt X Z c a x := by
  obtain ⟨K, ε, Φ, J₀, hΦ, hx, hJ, hN, hε, hε0, h1⟩ := h
  refine ⟨K, ε, Φ, J₀, fun _ => J₀, _, _, hΦ, hx, hJ, hε, hε0,
    fun u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu, h1.mono fun n hn =>
      ⟨hN, fun p _ hp => hp, hn.1, hn.2, fun D hD hD1 D' hD' hDD' h0 => ?_⟩⟩
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (raise (a n) : ℝ × M → ℝ × M) := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => t + a n := contDiff_id.add contDiff_const
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => p.1 + a n :=
      h2.contMDiff.comp contMDiff_fst
    exact h3.prodMk contMDiff_snd
  refine ((hτ n).eq_integral _ (hr.comp hD') fun z hz => ?_).trans
    (setIntegral_congr_fun measurableSet_ball fun z hz => ?_)
  · rw [comp_apply, hDD' (mem_closedBall_zero_iff.2 hz.le)]
    exact h0 z hz
  · have h2 : (fun z => raise (a n) (D' z)) =ᶠ[𝓝 z] fun z => raise (a n) (Φ (D z)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [hDD' (ball_subset_closedBall hw), comp_apply]
    refine (discDensity_congr (τ := τ n) h2).trans (discDensity_comp
      (Φ := fun p => raise (a n) (Φ p)) ?_ (hD.differentiable (by simp) z))
    exact (hr.contMDiffAt.comp _ (hΦ.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (hD1 (ball_subset_closedBall hz))))).of_le (by simp)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Subsequences** of thick curves are thick curves. -/
theorem IsThickAt.comp {a : ℕ → ℝ} {x : ℝ × M} (h : IsThickAt X Z c a x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsThickAt X (Z ∘ φ) (c ∘ φ) (a ∘ φ) x := by
  obtain ⟨K, ε, Φ, J₀, J', Z', τ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨K, ε ∘ φ, Φ, J₀, J' ∘ φ, Z' ∘ φ, τ ∘ φ, h1, h2, h3, fun n => h4 (φ n),
    h5.comp hφ.tendsto_atTop, fun u hu => hφ.tendsto_atTop.eventually (h6 u hu),
    hφ.tendsto_atTop.eventually h7⟩

variable [T2Space M] [CompactSpace M]

/-- **Local limits** of thick curves in a symplectisation. -/
theorem exists_tendstoCurve_of_isThickAt (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {Ω : Set (ℝ × M)} (hΩ : IsOpen Ω) {a : ℕ → ℝ}
    (h : ∀ x ∈ Ω, IsThickAt X Z c a x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w, IsWeightedCurve X Ω w ∧
      TendstoCurve α X Ω (Z ∘ ψ) (c ∘ ψ) (a ∘ ψ) w := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  -- move the sets down
  let Z' (n : ℕ) : Set (ℝ × M) := raise (-a n) '' Z n
  let c' (n : ℕ) (D : ℂ → ℝ × M) : ℤ := c n fun z => raise (- -a n) (D z)
  have hc' (n : ℕ) : IsDiscCount (Z' n) (c' n) := (hc n).image_raise (-a n)
  have h' (x : ℝ × M) (hx : x ∈ Ω) : IsThickAt X Z' c' 0 x := by
    obtain ⟨K, ε, Φ, J₀, J', Z₁, τ, h1, h2, h3, h4, h5, h6, h7⟩ := h x hx
    refine ⟨K, ε, Φ, J₀, J', Z₁, τ, h1, h2, h3, h4, h5, h6, h7.mono fun n ⟨h8, h9, h10, h11, h12⟩ =>
      ⟨h8, fun p hp hpZ => h9 p hp ?_, h10, h11, fun D hD hD1 D' hD' h13 h14 => ?_⟩⟩
    · simpa [raise] using mem_image_raise_iff.1 hpZ
    · simpa [c', raise] using h12 D hD hD1 D' hD' h13 h14
  obtain ⟨ψ, hψ, h1⟩ := exists_strictMono_forall (Ω := Ω)
    (P := fun φ x => HasBranches α X (Z' ∘ φ) (c' ∘ φ) x) (fun φ ψ χ y h => h.comp)
    fun φ hφ x hx => by
      obtain ⟨χ, hχ, R, Φ, J, N, y, rfl, h1⟩ := ((h' x hx).comp hφ).exists_isGraphBox
      have h2 : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ × ℂ) :=
        prod_mem_nhds (ball_mem_nhds _ one_pos) (ball_mem_nhds _ (one_pos.trans h1.one_lt))
      refine ⟨χ, hχ, ?_⟩
      rw [← h1.isBox.map_nhds (isOpen_ball.prod isOpen_ball) (mem_of_mem_nhds h2), eventually_map]
      exact mem_of_superset h2 fun p hp => h1.hasBranches hX hp
  obtain ⟨w, hw, h2⟩ := exists_isWeightedCurve_of_hasBranches hX (fun n => hc' (ψ n)) hΩ h1
  refine ⟨ψ, hψ, w, hw, ?_⟩
  have h3 := h2.image_raise (a ∘ ψ)
  simpa [Z', c', comp_def, image_image, raise_raise, raise] using h3

end EmbeddedContact
