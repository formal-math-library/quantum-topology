/-
Orbits kept in a set on which a function increases converge.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Orbits with a function increasing along them

An orbit of a flow on a compact manifold which from some time on stays in a closed set, on which
the rate of a function is nowhere negative and vanishes at finitely many points only, converges to
one of these points, and the field vanishes there.

## Main results

* `Canon.Sutured.exists_tendsto_of_rateAlong_nonneg`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M}

/-- The rate of a function is its derivative along the orbits. -/
theorem hasDerivAt_flow (hφ : IsFlowOf φ X) {u : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (x : M) (t : ℝ) :
    HasDerivAt (fun s => u (φ s x)) (rateAlong X u (φ t x)) t :=
  hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x t

variable [CompactSpace M] [T2Space M]

/-- An orbit which from some time on stays in a closed set, on which a function has non-negative
rate and the rate vanishes at finitely many points only, converges to such a point, at which the
field vanishes. -/
theorem exists_tendsto_of_rateAlong_nonneg (hφ : IsFlowOf φ X) {C : Set M} (hC : IsClosed C)
    {x : M} {T₀ : ℝ} (hx : ∀ t, T₀ ≤ t → φ t x ∈ C) {u : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ y ∈ C, 0 ≤ rateAlong X u y)
    (hfin : {y ∈ C | rateAlong X u y = 0}.Finite) :
    ∃ p ∈ C, X p = 0 ∧ rateAlong X u p = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  set Z := {y ∈ C | rateAlong X u y = 0}
  set c : ℝ → M := fun t => φ t x
  have hcc : Continuous c := hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have horbit : ∀ y, Continuous fun t => φ t y := fun y =>
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hat : ∀ t, Continuous (φ t) := fun t =>
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  -- the function increases from the time on and converges
  have hmono : MonotoneOn (fun t => u (c t)) (Ici T₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
      (hu.continuous.comp hcc).continuousOn
      (fun t _ => (hasDerivAt_flow hφ hu x t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hasDerivAt_flow hφ hu x t).deriv]
    exact hpos _ (hx t (interior_subset ht))
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun t => u (c t)) atTop (𝓝 L) := by
    obtain ⟨b, hb⟩ := (isCompact_range hu.continuous).bddAbove
    set v : ℝ → ℝ := fun t => u (c (max t T₀))
    have hv : Monotone v := fun a a' h => hmono (show max a T₀ ∈ Ici T₀ from le_max_right a T₀)
      (show max a' T₀ ∈ Ici T₀ from le_max_right a' T₀) (max_le_max h le_rfl)
    refine ⟨⨆ t, v t, (tendsto_atTop_ciSup hv ⟨b, ?_⟩).congr' ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hb ⟨_, rfl⟩
    · filter_upwards [eventually_ge_atTop T₀] with t ht
      simp only [v, max_eq_left ht]
  -- cluster points lie in the finite set and are rest points
  have hΩC : ∀ p, MapClusterPt p atTop c → p ∈ C ∧ u p = L := fun p hp => by
    refine ⟨?_, ?_⟩
    · rw [← hC.closure_eq, mem_closure_iff_clusterPt]
      exact hp.clusterPt.mono (le_principal_iff.2 (mem_map.2
        (eventually_atTop.2 ⟨T₀, hx⟩)))
    · have h : MapClusterPt (u p) atTop fun t => u (c t) :=
        hp.continuousAt_comp hu.continuous.continuousAt
      exact eq_of_nhds_neBot (h.neBot.mono (inf_le_inf le_rfl hL))
  have hmove : ∀ p, MapClusterPt p atTop c → ∀ s, MapClusterPt (φ s p) atTop c := fun p hp s => by
    have h : MapClusterPt (φ s p) atTop (φ s ∘ c) := hp.continuousAt_comp (hat s).continuousAt
    refine MapClusterPt.of_comp (φ := fun t => s + t)
      (tendsto_atTop_add_const_left _ s tendsto_id) ?_
    refine h.congrFun (Eventually.of_forall fun t => ?_)
    exact (hφ.map_add s t x).symm
  have hΩ : ∀ p, MapClusterPt p atTop c → p ∈ Z := fun p hp => by
    refine ⟨(hΩC p hp).1, ?_⟩
    have h0 := hasDerivAt_flow hφ hu p 0
    rw [hφ.map_zero] at h0
    have h1 : (fun s => u (φ s p)) = fun _ => L := funext fun s => (hΩC _ (hmove p hp s)).2
    rw [h1] at h0
    exact h0.unique (hasDerivAt_const _ _)
  have hrest : ∀ p, MapClusterPt p atTop c → X p = 0 := fun p hp => by
    have hsub : range (fun s => φ s p) ⊆ Z := by
      rintro _ ⟨s, rfl⟩
      exact hΩ _ (hmove p hp s)
    have hs : (range fun s => φ s p).Subsingleton := fun a ha b hb => by
      by_contra hab
      obtain ⟨q, hq, hqa, hqb⟩ := isPreconnected_range (horbit p) {a}ᶜ
        ((range fun s => φ s p) \ {a})ᶜ isOpen_compl_singleton
        ((hfin.subset hsub).subset sdiff_subset).isClosed.isOpen_compl
        (fun q hq => (em (q = a)).symm.imp id fun e h => h.2 e)
        ⟨b, hb, Ne.symm hab⟩ ⟨a, ha, fun h => h.2 rfl⟩
      exact hqb ⟨hq, hqa⟩
    have hconst : (fun s => φ s p) = fun _ : ℝ => p := funext fun s =>
      hs ⟨s, rfl⟩ ⟨0, hφ.map_zero p⟩
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => φ s p) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X p)) := by
      have h' := hφ.isIntegralCurve p 0
      rwa [show X p = X (φ 0 p) by rw [hφ.map_zero]]
    rw [hconst] at h
    have h1 := DFunLike.congr_fun (hasMFDerivAt_unique h (hasMFDerivAt_const p (0 : ℝ))) (1 : ℝ)
    exact ((one_smul ℝ (X p)).symm.trans h1).trans rfl
  -- one cluster point, which is the limit
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℝ)) (u := c)
    (by rw [principal_univ]; exact le_top)
  refine ⟨p, (hΩC p hp).1, hrest p hp, (hΩ p hp).2, ?_⟩
  have hcl : IsClosed (Z \ {p}) := (hfin.subset sdiff_subset).isClosed
  obtain ⟨U, hUn, hUc, hUs⟩ := exists_mem_nhds_isClosed_subset
    (hcl.isOpen_compl.mem_nhds fun h => h.2 rfl)
  refine tendsto_nhds.2 fun V hV hpV => ?_
  set W := interior U ∩ V
  have hW : IsOpen W := isOpen_interior.inter hV
  have hpW : p ∈ W := ⟨mem_interior_iff_mem_nhds.2 hUn, hpV⟩
  suffices hev : ∀ᶠ t in atTop, c t ∈ W by
    filter_upwards [hev] with t ht using ht.2
  by_contra hnot
  rw [not_eventually] at hnot
  -- the orbit meets the frontier of `W` at arbitrarily large times
  have hfr : ∃ᶠ t in atTop, c t ∈ frontier W := by
    rw [frequently_atTop]
    intro a
    obtain ⟨t₁, ht₁, h₁⟩ := frequently_atTop.1 (hp.frequently (hW.mem_nhds hpW)) a
    obtain ⟨t₂, ht₂, h₂⟩ := frequently_atTop.1 hnot t₁
    by_contra! hno
    obtain ⟨_, -, hW₁, hW₂⟩ := isPreconnected_Icc.image c hcc.continuousOn W (closure W)ᶜ hW
      isClosed_closure.isOpen_compl
      (by
        rintro _ ⟨τ, hτ, rfl⟩
        refine (em (c τ ∈ W)).imp id fun h hc' => hno τ (ht₁.trans hτ.1) ?_
        rw [hW.frontier_eq]
        exact ⟨hc', h⟩)
      ⟨c t₁, mem_image_of_mem c (left_mem_Icc.2 ht₂), h₁⟩
      ⟨c t₂, mem_image_of_mem c (right_mem_Icc.2 ht₂), fun h => hno t₂ (ht₁.trans ht₂) (by
        rw [hW.frontier_eq]; exact ⟨h, h₂⟩)⟩
    exact hW₂ (subset_closure hW₁)
  obtain ⟨q, hq, hqc⟩ := (isClosed_frontier (s := W)).isCompact.exists_mapClusterPt_of_frequently hfr
  refine (show q ∈ Z \ {p} → False from ?_) ⟨hΩ q hqc, fun hqp => ?_⟩
  · intro hqZ
    have : q ∈ closure W := frontier_subset_closure hq
    exact hUs (closure_minimal (inter_subset_left.trans interior_subset) hUc this) hqZ
  · rw [mem_singleton_iff] at hqp
    rw [hW.frontier_eq] at hq
    exact hq.2 (hqp ▸ hpW)

end Canon.Sutured

end
