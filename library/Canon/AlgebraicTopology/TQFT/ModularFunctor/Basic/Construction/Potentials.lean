import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Order.CompletePartialOrder

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Potentials
open unitInterval Metric Filter

variable {A : Type} [AddCommGroup A]

omit [AddCommGroup A] in
/-- a function that is locally constant along a preconnected set is constant on it -/
lemma const_of_ev {Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsPreconnected K)
    (g : Y → A) (hg : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, g y = g x) {x y : Y} (hx : x ∈ K) (hy : y ∈ K) :
    g x = g y := by
  let tA : TopologicalSpace A := ⊥
  have dA : DiscreteTopology A := ⟨rfl⟩
  refine hK.constant (Y := A) (f := g) (fun z hz => ContinuousAt.continuousWithinAt ?_) hx hy
  rw [ContinuousAt, nhds_discrete A, tendsto_pure]
  exact hg z hz

/-- the difference of two local potentials is constant along a preconnected set -/
lemma diff_const {X : Type} [TopologicalSpace X] {ι : Type} {W : ι → Set X} {f : ι → X → A}
    (hW : LocPot W f) {Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsPreconnected K)
    (c : Y → X) (hc : Continuous c) (i j : ι) (hKW : ∀ x ∈ K, c x ∈ W i ∩ W j) {x y : Y}
    (hx : x ∈ K) (hy : y ∈ K) : f i (c x) - f j (c x) = f i (c y) - f j (c y) := by
  refine const_of_ev hK (fun z => f i (c z) - f j (c z)) (fun z hz => ?_) hx hy
  obtain ⟨N, hN, hN'⟩ := hW.2.2 i j (c z) (hKW z hz)
  filter_upwards [hc.continuousAt.preimage_mem_nhds hN] with y hy using hN' _ hy

/-- the row t of a map on the square -/
def row {X : Type} [TopologicalSpace X] (H : C(I × I, X)) (t : I) : C(I, X) :=
  ⟨fun s => H (t, s), by fun_prop⟩

/-- junctions: two local potentials change by the same amount along a vertical segment -/
lemma vert {X : Type} [TopologicalSpace X] {ι : Type} {W : ι → Set X} {f : ι → X → A}
    (hW : LocPot W f) (H : C(I × I, X)) (t₀ t s : I) (i j : ι)
    (hseg : ∀ u : I, dist u t₀ ≤ dist t t₀ → H (u, s) ∈ W i ∩ W j) :
    f i (H (t, s)) - f i (H (t₀, s)) = f j (H (t, s)) - f j (H (t₀, s)) := by
  let c : ℝ → X := fun x => H (Set.projIcc 0 1 zero_le_one x, s)
  have hc : Continuous c := by fun_prop
  have hsub : Set.uIcc (t₀ : ℝ) t ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc t₀.2 t.2
  have key := diff_const hW isPreconnected_uIcc c hc i j (fun x hx => by
    refine hseg _ ?_
    rw [Set.projIcc_of_mem _ (hsub hx), Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
      Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc hx) (Set.right_mem_uIcc) (Set.left_mem_uIcc)
  simp only [c, Set.projIcc_val] at key
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact key

/-- a primitive along a row transports to a primitive along every δ-close row -/
lemma step {X : Type} [TopologicalSpace X] {ι : Type} {W : ι → Set X} {f : ι → X → A}
    (hW : LocPot W f) (H : C(I × I, X)) (h0 : ∀ t, H (t, 0) = H (0, 0))
    (h1 : ∀ t, H (t, 1) = H (0, 1)) {δ : ℝ} (hδ : 0 < δ)
    (hcov : ∀ p : I × I, ∃ i, ball p δ ⊆ H ⁻¹' W i) (t₀ t : I) (ht : dist t t₀ < δ)
    (Φ : I → A) (hΦ : IsPot W f (row H t₀) Φ) :
    ∃ Ψ, IsPot W f (row H t) Ψ ∧ Ψ 1 - Ψ 0 = Φ 1 - Φ 0 := by
  choose ix hix using hcov
  have mem : ∀ s s' u : I, dist s' s < δ → dist u t₀ ≤ dist t t₀ →
      H (u, s') ∈ W (ix (t₀, s)) := fun s s' u hs hu =>
    hix (t₀, s) (by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hu.trans_lt ht, hs⟩)
  let C : I → A := fun s => f (ix (t₀, s)) (H (t, s)) - f (ix (t₀, s)) (H (t₀, s))
  have hC : ∀ s s' : I, dist s' s < δ →
      C s' = f (ix (t₀, s)) (H (t, s')) - f (ix (t₀, s)) (H (t₀, s')) := fun s s' hs =>
    vert hW H t₀ t s' _ _ fun u hu =>
      ⟨mem s' s' u (by rw [dist_self]; exact hδ) hu, mem s s' u hs hu⟩
  have hC1 : ∀ s, H (t, s) = H (t₀, s) → C s = 0 := fun s hs => by
    simp only [C, hs, sub_self]
  refine ⟨fun s => Φ s + C s, fun s j hj => ?_, ?_⟩
  · change H (t, s) ∈ W j at hj
    have hi0 : H (t₀, s) ∈ W (ix (t₀, s)) :=
      mem s s t₀ (by rw [dist_self]; exact hδ) (by rw [dist_self]; exact dist_nonneg)
    have hit : H (t, s) ∈ W (ix (t₀, s)) :=
      mem s s t (by rw [dist_self]; exact hδ) le_rfl
    obtain ⟨N, hN, hN'⟩ := hW.2.2 _ j (H (t, s)) ⟨hit, hj⟩
    have e2 : ∀ᶠ s' in 𝓝 s, H (t, s') ∈ N :=
      (row H t).continuous.continuousAt.preimage_mem_nhds hN
    filter_upwards [hΦ s _ hi0, e2, ball_mem_nhds s hδ] with s' e1 e2 e3
    change Φ s' + C s' - f j (H (t, s')) = Φ s + C s - f j (H (t, s))
    change Φ s' - f _ (H (t₀, s')) = Φ s - f _ (H (t₀, s)) at e1
    rw [hC s s' e3]
    have e4 := hN' _ e2
    calc Φ s' + (f (ix (t₀, s)) (H (t, s')) - f (ix (t₀, s)) (H (t₀, s'))) - f j (H (t, s'))
        = (Φ s' - f (ix (t₀, s)) (H (t₀, s'))) +
          (f (ix (t₀, s)) (H (t, s')) - f j (H (t, s'))) := by abel
      _ = Φ s + C s - f j (H (t, s)) := by rw [e1, e4]; simp only [C]; abel
  · change Φ 1 + C 1 - (Φ 0 + C 0) = _
    rw [hC1 1 (by rw [h1 t, h1 t₀]), hC1 0 (by rw [h0 t, h0 t₀]), add_zero, add_zero]

end Potentials

namespace Potentials
theorem potHtpy (A : Type) [AddCommGroup A] (h : PotEx A) : PotHtpy A := by
  intro X _ ι W f hW H h0 h1 Φ₀ Φ₁ hΦ₀ hΦ₁
  have uniq : ∀ (γ : C(unitInterval, X)) Φ Ψ, IsPot W f γ Φ → IsPot W f γ Ψ →
      Φ 1 - Φ 0 = Ψ 1 - Ψ 0 := fun γ Φ Ψ hΦ hΨ => by
    rw [sub_eq_sub_iff_sub_eq_sub]; exact (h X ι W f hW γ).2 Φ Ψ hΦ hΨ 1
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric
    (s := (Set.univ : Set (unitInterval × unitInterval))) (c := fun i => H ⁻¹' W i)
    isCompact_univ (fun i => (hW.1 i).preimage H.continuous)
    (by rw [← Set.preimage_iUnion, hW.2.1]; exact Set.subset_univ _)
  let D : unitInterval → A := fun t =>
    Classical.choose (h X ι W f hW (row H t)).1 1 - Classical.choose (h X ι W f hW (row H t)).1 0
  have hD : ∀ t Φ, IsPot W f (row H t) Φ → D t = Φ 1 - Φ 0 := fun t Φ hΦ =>
    uniq _ _ _ (Classical.choose_spec (h X ι W f hW (row H t)).1) hΦ
  have lc : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    obtain ⟨Φ, hΦ⟩ := (h X ι W f hW (row H t₀)).1
    obtain ⟨Ψ, hΨ, he⟩ := step hW H h0 h1 hδ (fun p => hcov p (Set.mem_univ p)) t₀ t ht Φ hΦ
    rw [hD t Ψ hΨ, hD t₀ Φ hΦ, he]
  rw [← hD 0 Φ₀ hΦ₀, ← hD 1 Φ₁ hΦ₁]
  exact lc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)

end Potentials

namespace Potentials
open unitInterval

/-- the clamp of `s` to the interval `[a, b]` -/
def clamp (a b s : I) : I := max a (min s b)

lemma continuous_clamp (a b : I) : Continuous (clamp a b) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clamp_of_mem {a b s : I} (h₁ : a ≤ s) (h₂ : s ≤ b) : clamp a b s = s := by
  simp [clamp, h₁, h₂]

/-- away from `[a, b]` the clamp is locally constant -/
lemma clamp_eventually (a b s : I) :
    clamp a b s = s ∨ ∀ᶠ s' in 𝓝 s, clamp a b s' = clamp a b s := by
  by_cases h₁ : s < a
  · right
    filter_upwards [eventually_lt_nhds h₁] with s' hs'
    simp [clamp, (min_le_left s' b).trans hs'.le, (min_le_left s b).trans h₁.le]
  by_cases h₂ : b < s
  · right
    filter_upwards [eventually_gt_nhds h₂] with s' hs'
    simp [clamp, hs'.le, h₂.le]
  · left; exact clamp_of_mem (not_lt.1 h₁) (not_lt.1 h₂)

/-- telescoping along the clamps of a monotone subdivision -/
lemma tele {A : Type} [AddCommGroup A] (F : I → A) (t : ℕ → I) (ht : Monotone t) (s : I)
    (h0 : t 0 ≤ s) (N : ℕ) :
    ∑ k ∈ Finset.range N, (F (clamp (t k) (t (k + 1)) s) - F (t k)) =
      F (min s (t N)) - F (t 0) := by
  induction N with
  | zero => simp [min_eq_right h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases le_total s (t N) with h | h
    · have : clamp (t N) (t (N + 1)) s = t N := by
        simp [clamp, h, (h.trans (ht N.le_succ))]
      rw [this, min_eq_left h, min_eq_left (h.trans (ht N.le_succ))]; abel
    · have : clamp (t N) (t (N + 1)) s = min s (t (N + 1)) := by
        simp [clamp, h, ht N.le_succ]
      rw [this, min_eq_right h]; abel

end Potentials

open DijkgraafWitten.Potentials in
theorem potEx (A : Type) [AddCommGroup A] : PotEx A := by
  intro X _ ι W f ⟨hWo, hWc, hWd⟩ γ
  have hcov : ∀ x, ∃ i, x ∈ W i := fun x => by
    have : x ∈ ⋃ i, W i := hWc ▸ mem_univ x
    simpa using this
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht0, htm, ⟨N, hN⟩, hti⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i => γ ⁻¹' W i) (fun i => (hWo i).preimage γ.continuous)
      (fun s _ => by simpa using hcov (γ s))
    choose i hi using hti
    let G : ℕ → unitInterval → A := fun k s => f (i k) (γ s)
    refine ⟨fun s => ∑ k ∈ Finset.range N,
      (G k (clamp (t k) (t (k + 1)) s) - G k (t k)), ?_⟩
    intro s j hj
    let F : unitInterval → A := fun s => f j (γ s)
    have key : ∀ k, ∀ᶠ s' in 𝓝 s, G k (clamp (t k) (t (k + 1)) s') -
        G k (clamp (t k) (t (k + 1)) s) =
        F (clamp (t k) (t (k + 1)) s') - F (clamp (t k) (t (k + 1)) s) := by
      intro k
      rcases clamp_eventually (t k) (t (k + 1)) s with h | h
      · have hs : s ∈ Icc (t k) (t (k + 1)) := by
          rw [← h]; exact ⟨le_max_left _ _, max_le (htm k.le_succ) (min_le_right _ _)⟩
        have hik : γ s ∈ W (i k) := hi k hs
        obtain ⟨M, hM, hMc⟩ := hWd (i k) j (γ s) ⟨hik, hj⟩
        have hc : Continuous fun s' => γ (clamp (t k) (t (k + 1)) s') :=
          γ.continuous.comp (continuous_clamp _ _)
        have : ∀ᶠ s' in 𝓝 s, γ (clamp (t k) (t (k + 1)) s') ∈ M := by
          apply hc.continuousAt.preimage_mem_nhds
          simpa [h] using hM
        filter_upwards [this] with s' hs'
        have e1 := hMc _ hs'
        simp only [G, F, h]
        rw [sub_eq_sub_iff_sub_eq_sub, e1]
      · filter_upwards [h] with s' hs'
        simp [hs']
    filter_upwards [(Filter.eventually_all_finset (Finset.range N)).2 (fun k _ => key k)]
      with s' hs'
    have e : ∀ u : unitInterval, min u (t N) = u := fun u => by
      rw [hN N le_rfl]; exact min_eq_left u.2.2
    have t1 := tele F t htm s' (ht0 ▸ unitInterval.nonneg') N
    have t2 := tele F t htm s (ht0 ▸ unitInterval.nonneg') N
    rw [e] at t1 t2
    rw [sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib]
    calc _ = ∑ k ∈ Finset.range N, (F (clamp (t k) (t (k + 1)) s') -
          F (clamp (t k) (t (k + 1)) s)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [← hs' k hk]; abel
      _ = F s' - F s := by
            rw [show F s' - F s = (F s' - F (t 0)) - (F s - F (t 0)) by abel, ← t1, ← t2,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            abel
  · intro Φ Φ' hΦ hΦ' s
    have hlc : IsLocallyConstant fun s => Φ s - Φ' s := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      obtain ⟨j, hj⟩ := hcov (γ s)
      filter_upwards [hΦ s j hj, hΦ' s j hj] with s' h1 h2
      rw [show Φ s' - Φ' s' = (Φ s' - f j (γ s')) - (Φ' s' - f j (γ s')) by abel, h1, h2]
      abel
    exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)

end DijkgraafWitten
