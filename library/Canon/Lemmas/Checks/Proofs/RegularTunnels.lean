/-
Smooth tunnels have smooth regular neighbourhoods in normal form.
-/
import Canon.Lemmas.Checks.Proofs.SmoothTunnels
import Canon.Lemmas.Checks.Tunnels.AlignedFunction
import Canon.Lemmas.Checks.Tunnels.RegularNeighbourhood

/-!
# Smooth tunnels and smooth regular neighbourhoods

The union of a knot and smooth arcs attached to it has a neighbourhood which is in the normal form
of the definition of the tunnel number and is a smooth regular neighbourhood.

## Main results

* `Checks.Tunnels.IsSmoothSystem.exists_isSmoothRegularNeighbourhood`: the neighbourhood.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3 Manifold3.TunnelFilling Spine

/-- The ends of an arc lie on the radii of a tube if the arc runs on two radii and between them
leaves the tube. -/
theorem eventually_endsOnRadii {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
    {J : Type*} {a : J → ℝ} {v : J → ℂ} {φ : E3 → M} (hφ : Continuous φ) {A B C : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C) (hABC : φ '' axisSegment ⊆ A ∪ B ∪ C)
    (hAB : A ∩ B ⊆ C) (hends : ∀ q, 1 ≤ |q 2| → φ q ∉ C)
    (hA' : ∃ j, ∀ x ∈ A, ∃ r > 0, x = T 0 (a j, (r : ℝ) * v j))
    (hB' : ∃ j, ∀ x ∈ B, ∃ r > 0, x = T 0 (a j, (r : ℝ) * v j)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), EndsOnRadii T a v η φ := by
  set p : ℝ → ℝ → M := fun c z => φ ((c * z) • EuclideanSpace.single 2 1)
  have hp : ∀ c, Continuous (p c) := fun c =>
    hφ.comp ((continuous_const.mul continuous_id).smul continuous_const)
  have key : ∀ c : ℝ, |c| = 1 → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ j, ∀ z ∈ Icc (1 - η) 1, ∃ r > 0,
      p c z = T 0 (a j, (r : ℝ) * v j) := fun c hc => by
    have h1 : ∀ᶠ z in 𝓝 1, p c z ∉ C := (hp c).continuousAt.eventually
      (hC.isOpen_compl.mem_nhds (hends _ (by simp [hc])))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with η hη
    have h3 : ∀ z ∈ Icc (1 - η) 1, p c z ∉ C := fun z hz => h2 (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hz.1, hz.2, hη.2.trans_le (min_le_left _ _)])
    have h4 : p c '' Icc (1 - η) 1 ⊆ A ∪ B := by
      rintro _ ⟨z, hz, rfl⟩
      refine (hABC (mem_image_of_mem φ ⟨by simp, by simp, ?_⟩)).resolve_right (h3 z hz)
      simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
        abs_mul, hc, one_mul]
      rw [abs_of_nonneg (by linarith [hz.1, hη.2.trans_le (min_le_right _ _)])]
      exact hz.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Icc.image _ (hp c).continuousOn) A B hA hB h4 (by
        rw [← disjoint_iff_inter_eq_empty, disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ h
        exact h3 z hz (hAB h)) with h | h
    · exact hA'.imp fun j hj z hz => hj _ (h (mem_image_of_mem _ hz))
    · exact hB'.imp fun j hj z hz => hj _ (h (mem_image_of_mem _ hz))
  filter_upwards [key 1 abs_one, key (-1) (by rw [abs_neg, abs_one])] with η h1 h2 c hc
  rcases (abs_eq zero_le_one).1 hc with rfl | rfl
  exacts [h1, h2]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M}

/-- **Smooth tunnels have smooth regular neighbourhoods in normal form.**  In a closed oriented
three-manifold let disjoint smooth arcs meet a knot exactly in their end points, where they are not
tangent to it.  Then the union of the knot and the arcs has a smooth regular neighbourhood which is
in the normal form of the definition of the tunnel number. -/
theorem IsSmoothSystem.exists_isSmoothRegularNeighbourhood [CompactSpace M]
    (h : IsSmoothSystem K τ) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ N, K.IsTunnelNeighbourhood τ N ∧
      Supplements.IsSmoothRegularNeighbourhood 3 (Spine.graph K τ) N := by
  obtain ⟨T₀, hT₀⟩ := K.exists_tube_of_compactSpace o
  obtain ⟨T, φ, a, ε, ρ, hφ, hε, hρ, hερ, hrad, hoff, hax⟩ := h.exists_tunnelCharts T₀ hT₀
  have hερ' : ε < ε * ρ := lt_mul_of_one_lt_right hε hρ
  set v : Fin t × Bool → ℂ := fun _ => 1
  have hv : ∀ k, ‖v k‖ = 1 := fun _ => norm_one
  -- the ends of the tunnels lie on radii
  have hend : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), EndsOnRadii T a v η (φ i) := fun i => by
    have hc : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → IsClosed (τ i '' Icc x y) := fun x y hx hy =>
      (isCompact_Icc.image_of_continuousOn ((h.contMDiffOn i).continuousOn.mono
        (Icc_subset_Icc hx hy))).isClosed
    refine eventually_endsOnRadii (hφ.1 i).1.contMDiff.continuous
      (hc ε (ε * ρ) hε.le (by linarith)) (hc (1 - ε * ρ) (1 - ε) (by linarith) (by linarith))
      (hc (ε * ρ) (1 - ε * ρ) (by linarith) (by linarith)) ?_ ?_ (fun q hq => ?_)
      ⟨(i, false), ?_⟩ ⟨(i, true), ?_⟩
    · rw [show φ i '' axisSegment = τ i '' Icc ε (1 - ε) from hax i]
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s (ε * ρ) with h1 | h1
      · exact .inl (.inl (mem_image_of_mem _ ⟨hs.1, h1⟩))
      rcases le_total (1 - ε * ρ) s with h2 | h2
      · exact .inl (.inr (mem_image_of_mem _ ⟨h2, hs.2⟩))
      · exact .inr (mem_image_of_mem _ ⟨h1, h2⟩)
    · rintro _ ⟨⟨s, hs, rfl⟩, s', hs', h'⟩
      obtain rfl : s' = s := h.injOn i ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ h'
      exact mem_image_of_mem _ ⟨by linarith [hs'.1], by linarith [hs.2]⟩
    · exact fun h' => disjoint_left.1 (hoff i) h' ((Set.ext_iff.1 (hφ.2.2 i) q).2 hq)
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨s / ε, div_pos (hε.trans_le hs.1) hε, ?_⟩
      rw [mul_one, (hrad i _ ⟨div_nonneg (hε.le.trans hs.1) hε.le,
        (div_le_iff₀' hε).2 hs.2⟩).1, mul_div_cancel₀ _ hε.ne']
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨(1 - s) / ε, div_pos (by linarith [hs.2]) hε, ?_⟩
      rw [mul_one, (hrad i _ ⟨div_nonneg (by linarith [hs.2]) hε.le,
        (div_le_iff₀' hε).2 (by linarith [hs.1])⟩).2, mul_div_cancel₀ _ hε.ne', sub_sub_cancel]
  obtain ⟨η, hη, hη0, hη1⟩ := ((eventually_all.2 hend).and (Ioo_mem_nhdsGT one_pos)).exists
  -- the feet of the tunnels are distinct points of the knot
  have hfoot : ∀ k, T 0 (a k, 0) = τ k.1 (if k.2 then 1 else 0) := by
    rintro ⟨i, b⟩
    have h1 := hrad i 0 ⟨le_rfl, by linarith⟩
    rw [Complex.ofReal_zero, mul_zero, sub_zero] at h1
    cases b
    exacts [h1.1, h1.2]
  have ha : Pairwise fun j k => Real.cos (a j - a k) ≠ 1 := fun j k hjk hc => by
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hc
    have h1 : τ j.1 (if j.2 then 1 else 0) = τ k.1 (if k.2 then 1 else 0) := by
      rw [← hfoot, ← hfoot, ← T.apply_add_int_mul 0 (a k) m, hm, add_sub_cancel]
    have hI : ∀ b : Bool, (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
    obtain ⟨i, b⟩ := j
    obtain ⟨i', b'⟩ := k
    obtain rfl : i = i' := by
      by_contra hij
      exact disjoint_left.1 (h.disjoint hij) (mem_image_of_mem _ (hI b))
        (h1 ▸ mem_image_of_mem _ (hI b'))
    have h2 := h.injOn i (hI b) (hI b') h1
    cases b <;> cases b' <;> simp at h2 hjk
  obtain ⟨l, hl, hl0⟩ := ((eventually_all.2 fun i => eventually_growsAt_thin hv ha (hφ.1 i).1 hη0
    hη1 (hη i)).and self_mem_nhdsWithin).exists
  have hφ' := isTunnelCharts_thin hφ hl0
  have hax' : ∀ i, (φ i ∘ thin l) '' axisSegment = φ i '' axisSegment := fun i =>
    image_congr fun q hq => congrArg (φ i) (by
      ext i
      fin_cases i <;> simp [thin, hq.1, hq.2.1])
  have hN := h.isTunnelNeighbourhood hφ' hε hρ hερ hrad fun i => (hax' i).trans (hax i)
  have hX : Spine.graph K τ = range (K 0) ∪ ((⋃ i, (φ i ∘ thin l) '' axisSegment) ∪
      ⋃ j, radius T (a j) (v j)) := by
    have h1 : ∀ i, τ i '' Icc 0 1 = (φ i ∘ thin l) '' axisSegment ∪
        (radius T (a (i, false)) 1 ∪ radius T (a (i, true)) 1) := fun i => by
      rw [hax' i, show φ i '' axisSegment = τ i '' Icc ε (1 - ε) from hax i]
      exact image_Icc_eq_union hε (by linarith) fun r hr => hrad i r ⟨hr.1, hr.2.trans hρ.le⟩
    ext x
    simp only [Spine.graph, h1, v, mem_union, mem_iUnion, Prod.exists, Bool.exists_bool, exists_or]
  refine ⟨_, hN, ?_⟩
  rw [hX]
  exact isSmoothRegularNeighbourhood_of_growsAt hφ' hv hη0 hη1 hl (hX ▸ graph_subset_interior hN)

end Checks.Tunnels
