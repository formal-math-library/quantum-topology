/-
Solutions continue across a bad time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.Crossing
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingBound
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingJets

/-!
# Continuations

A bound of the velocity of the limits near a bad time gives one-sided continuous limits, gauge
transformations between them up to any error, and continuity of the pairings of the velocity
across the time; the crossing estimates then bound the slices in every order, and the limits
continue.  The velocity is bounded near a bad time by iteration on the limit.

## Main results

* `FarTopology.InstantonClosed.exists_field_continuation_of_velocity_le`: the continuation for a
  field, from its crossing estimates;
  `FarTopology.InstantonClosed.exists_continuation_of_velocity_le` for a perturbation.
* `FarTopology.InstantonClosed.hasContinuations`: solutions of bounded energy continue.
-/

open Set Filter MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] in
/-- A solution is differentiable in time at the points. -/
theorem IsFieldSolutionOn.differentiableAt {X : ℝ → Form M → Form M} {w : ℝ → Form M} {c d : ℝ}
    (hw : IsFieldSolutionOn X w (Ioo c d)) {t : ℝ} (ht : t ∈ Ioo c d) (i : Fin 3) (x : M) :
    DifferentiableAt ℝ (fun s => w s i x) t :=
  (((hw.smooth i).contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (⟨ht, mem_univ x⟩ :
    (t, x) ∈ Ioo c d ×ˢ (univ : Set M)))).comp (f := fun s : ℝ => (s, x)) t
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)

variable (e) in
/-- The crossing estimates of a field: a solution with bounded velocity off a time, with uniform
limits on the sides, gauge transformations between them up to any error and one limit of the
pairings of its velocity, has slices bounded in every order near the time. -/
def HasCrossingJets (X : ℝ → Form M → Form M) : Prop :=
  ∀ (W : ℝ → Form M) (a m b V : ℝ), a < m → m < b → IsFieldSolutionOn X W (Ioo a b \ {m}) →
    (∀ t ∈ Ioo a b \ {m}, ∀ i x, ‖X t (W t) i x‖ ≤ V) → ∀ β β' : Form M,
    (∀ i, TendstoUniformly (fun t => W t i) (β' i) (𝓝[<] m)) →
    (∀ i, TendstoUniformly (fun t => W t i) (β i) (𝓝[>] m)) →
    ∀ (φs : ℕ → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]), (∀ k, φs k ∈ gaugeGroup M) →
    TendstoUniformly φs φ atTop →
    (∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop) →
    (∀ ψ, IsConnection ψ →
      (∃ ℓ, Tendsto (fun s => l2Inner e ψ (X s (W s))) (𝓝[<] m) (𝓝 ℓ) ∧
        Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * X t (W t) i x * φ x)
          (𝓝[>] m) (𝓝 ℓ)) ∧
      ∃ ℓ, Tendsto (fun t => l2Inner e ψ (X t (W t))) (𝓝[>] m) (𝓝 ℓ) ∧
        Tendsto (fun s => l2Inner e ψ fun i x => φ x * X s (W s) i x * star (φ x))
          (𝓝[<] m) (𝓝 ℓ)) →
    ∀ l r, a < l → l < m → m < r → r < b → ∀ k, ∃ C, ∀ t ∈ Ioo l r, t ≠ m → formJet e k (W t) ≤ C

variable (P π) in
/-- The crossing estimates of the vector field of a perturbation. -/
theorem hasCrossingJets_vectorField : HasCrossingJets e fun _ => vectorField P π :=
  fun _ _ _ _ _ ha hb hW hV _ _ hlim' hlim _ _ hφs hlimφ hdφ hmode _ _ hal hlm hmr hrb k =>
    exists_formJet_bound_of_crossing ha hb hW.smooth hW.isConnection hW.flow hV hlim' hlim hφs
      hlimφ hdφ hmode hal hlm hmr hrb k

/-- **Continuation from a bound of the velocity**, for a field with continuous pairings. -/
theorem exists_field_continuation_of_velocity_le {X : ℝ → Form M → Form M} (hX : IsFlowField e X)
    (htime : HasSliceTimeBounds e X) (hjets : HasCrossingJets e X)
    (hXc : ∀ t B, IsConnection B → ∀ i, Continuous (X t B i)) {A : ℕ → ℝ → Form M} {a m b E : ℝ}
    (hnear : ∀ ψ, IsConnection ψ → ∀ γ : Form M, (∀ i, Continuous (γ i)) → ∀ ε > 0, ∃ d > 0,
      ∀ᶠ p : ℝ × ℝ in 𝓝 m ×ˢ 𝓝 m, ∀ B B', IsConnection B → IsConnection B' →
        (∀ i x, ‖B i x - γ i x‖ ≤ d) → (∀ i x, ‖B' i x - γ i x‖ ≤ d) →
          |l2Inner e ψ (X p.1 B) - l2Inner e ψ (X p.2 B')| ≤ ε)
    (ha : a < m) (hb : m < b) (hA : ∀ n, IsSmoothPath (A n))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsFieldSolutionOn X wl (Ioo a m))
    (hwr : IsFieldSolutionOn X wr (Ioo m b)) (hl : ConvergesInGauge e A g wl (Ioo a m))
    (hr : ConvergesInGauge e A h wr (Ioo m b))
    (hVl : ∃ δ > 0, ∃ V, ∀ t ∈ Ioo (m - δ) m, ∀ i x, ‖X t (wl t) i x‖ ≤ V)
    (hVr : ∃ δ > 0, ∃ V, ∀ t ∈ Ioo m (m + δ), ∀ i x, ‖X t (wr t) i x‖ ≤ V) :
    ∃ u ∈ gaugeGroup M, ∃ B, IsFieldSolutionOn X B (Ioo a b) ∧ (∀ t ∈ Ioo a m, B t = wl t) ∧
      ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t := by
  obtain ⟨δ₁, hδ₁, V₁, hV₁⟩ := hVl
  obtain ⟨δ₂, hδ₂, V₂, hV₂⟩ := hVr
  set a' := max a (m - δ₁)
  set b' := min b (m + δ₂)
  have ha' : a' < m := max_lt ha (by linarith)
  have hb' : m < b' := lt_min hb (by linarith)
  have hwl' := hwl.mono (Ioo_subset_Ioo_left (le_max_left a (m - δ₁)))
  have hwr' := hwr.mono (Ioo_subset_Ioo_right (min_le_left b (m + δ₂)))
  -- the one-sided limits
  obtain ⟨β', hlim'⟩ := exists_tendstoUniformly_of_velocity_le (l := 𝓝[<] m) (convex_Ioo a' m)
    (Ioo_mem_nhdsLT ha') nhdsWithin_le_nhds (fun s hs => hwl'.differentiableAt hs)
    (fun s hs i x => by
      rw [hwl'.flow s hs]; exact hV₁ s (Ioo_subset_Ioo_left (le_max_right _ _) hs) i x)
  obtain ⟨β, hlim⟩ := exists_tendstoUniformly_of_velocity_le (l := 𝓝[>] m) (convex_Ioo m b')
    (Ioo_mem_nhdsGT hb') nhdsWithin_le_nhds (fun s hs => hwr'.differentiableAt hs)
    (fun s hs i x => by
      rw [hwr'.flow s hs]; exact hV₂ s (Ioo_subset_Ioo_right (min_le_right _ _) hs) i x)
  obtain ⟨φs, φ, hφs, -, -, hlimφ, hdφ, -, hmode⟩ := exists_weakCrossing_field ha hb hA hE hg hh
    hwl.isConnection hwr.isConnection (fun s hs i => hl.tendstoUniformly hs i)
    (fun t ht i => hr.tendstoUniformly ht i) hlim' hlim hXc
    (fun t B g hB hg i x => congrFun (congrFun (hX.covariant t B g hB hg) i) x) hnear
  -- the slices are bounded in every order
  set W : ℝ → Form M := fun t => if t < m then wl t else wr t with hW
  have hWl : EqOn W wl (Iio m) := fun t ht => if_pos ht
  have hWr : EqOn W wr (Ioi m) := fun t ht => if_neg (not_lt.2 (le_of_lt ht))
  have hS : IsFieldSolutionOn X W (Ioo a' b' \ {m}) := isSolutionOn_of_locally fun t ht => by
    rcases lt_or_gt_of_ne (show t ≠ m from ht.2) with hlt | hlt
    · exact ⟨Ioo a' m, wl, isOpen_Ioo, ⟨ht.1.1, hlt⟩, hwl', fun s hs => hWl hs.2⟩
    · exact ⟨Ioo m b', wr, isOpen_Ioo, ⟨hlt, ht.1.2⟩, hwr', fun s hs => hWr hs.1⟩
  have hWV : ∀ t ∈ Ioo a' b' \ {m}, ∀ i x, ‖X t (W t) i x‖ ≤ max V₁ V₂ := by
    intro t ht i x
    rcases lt_or_gt_of_ne (show t ≠ m from ht.2) with hlt | hlt
    · rw [hWl hlt]
      exact (hV₁ t ⟨lt_of_le_of_lt (le_max_right _ _) ht.1.1, hlt⟩ i x).trans (le_max_left _ _)
    · rw [hWr hlt]
      exact (hV₂ t ⟨hlt, lt_of_lt_of_le ht.1.2 (min_le_right _ _)⟩ i x).trans (le_max_right _ _)
  have heL : W =ᶠ[𝓝[<] m] wl := eventually_of_mem self_mem_nhdsWithin hWl
  have heR : W =ᶠ[𝓝[>] m] wr := eventually_of_mem self_mem_nhdsWithin hWr
  have hWlim' : ∀ i, TendstoUniformly (fun s => W s i) (β' i) (𝓝[<] m) := fun i => fun u hu =>
    ((hlim' i u hu).and heL).mono fun s hs x => by
      show (β' i x, W s i x) ∈ u
      rw [hs.2]
      exact hs.1 x
  have hWlim : ∀ i, TendstoUniformly (fun s => W s i) (β i) (𝓝[>] m) := fun i => fun u hu =>
    ((hlim i u hu).and heR).mono fun s hs x => by
      show (β i x, W s i x) ∈ u
      rw [hs.2]
      exact hs.1 x
  have hWmode : ∀ ψ, IsConnection ψ →
      (∃ ℓ, Tendsto (fun s => l2Inner e ψ (X s (W s))) (𝓝[<] m) (𝓝 ℓ) ∧
        Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * X t (W t) i x * φ x)
          (𝓝[>] m) (𝓝 ℓ)) ∧
      ∃ ℓ, Tendsto (fun t => l2Inner e ψ (X t (W t))) (𝓝[>] m) (𝓝 ℓ) ∧
        Tendsto (fun s => l2Inner e ψ fun i x => φ x * X s (W s) i x * star (φ x))
          (𝓝[<] m) (𝓝 ℓ) := fun ψ hψ => by
    obtain ⟨⟨l₁, h₁, h₂⟩, l₂, h₃, h₄⟩ := hmode ψ hψ
    exact ⟨⟨l₁, h₁.congr' (heL.mono fun s hs => by simp only [hs]),
      h₂.congr' (heR.mono fun s hs => by simp only [hs])⟩,
      l₂, h₃.congr' (heR.mono fun s hs => by simp only [hs]),
      h₄.congr' (heL.mono fun s hs => by simp only [hs])⟩
  obtain ⟨l, hal, hlm⟩ := exists_between ha'
  obtain ⟨r, hmr, hrb⟩ := exists_between hb'
  have hjets : ∀ k, ∃ C, ∀ t ∈ Ioo l r, t ≠ m → formJet e k (W t) ≤ C :=
    hjets W a' m b' _ ha' hb' hS hWV β β' hWlim' hWlim φs φ hφs hlimφ hdφ hWmode l r hal hlm hmr
      hrb
  refine exists_field_continuation_of_formJet_le hX htime ha hb hA hE hg hh hwl hwr hl hr
    ⟨m - l, sub_pos.2 hlm, fun k => (hjets k).imp fun _ hC t ht => ?_⟩
    ⟨r - m, sub_pos.2 hmr, fun k => (hjets k).imp fun _ hC t ht => ?_⟩
  · rw [sub_sub_cancel] at ht
    rw [← hWl ht.2]
    exact hC t ⟨ht.1, ht.2.trans hmr⟩ ht.2.ne
  · rw [add_sub_cancel] at ht
    rw [← hWr ht.1]
    exact hC t ⟨hlm.trans ht.1, ht.2⟩ ht.1.ne'

/-- **Continuation from a bound of the velocity** for the flow equation of a perturbation. -/
theorem exists_continuation_of_velocity_le {A : ℕ → ℝ → Form M} {a m b E : ℝ} (ha : a < m)
    (hb : m < b) (hA : ∀ n, IsSmoothPath (A n))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsSolutionOn P π wl (Ioo a m))
    (hwr : IsSolutionOn P π wr (Ioo m b)) (hl : ConvergesInGauge e A g wl (Ioo a m))
    (hr : ConvergesInGauge e A h wr (Ioo m b))
    (hVl : ∃ δ > 0, ∃ V, ∀ t ∈ Ioo (m - δ) m, ∀ i x, ‖vectorField P π (wl t) i x‖ ≤ V)
    (hVr : ∃ δ > 0, ∃ V, ∀ t ∈ Ioo m (m + δ), ∀ i x, ‖vectorField P π (wr t) i x‖ ≤ V) :
    ∃ u ∈ gaugeGroup M, ∃ B, IsSolutionOn P π B (Ioo a b) ∧ (∀ t ∈ Ioo a m, B t = wl t) ∧
      ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t :=
  exists_field_continuation_of_velocity_le (isFlowField_vectorField P π)
    (hasSliceTimeBounds_vectorField P π) (hasCrossingJets_vectorField P π)
    (fun _ _ hB i => ((isConnection_vectorField P π hB) i).1.continuous)
    (fun _ hψ _ hγ _ hε => (exists_forall_abs_mode_sub_le P π hψ hγ hε).imp fun _ hd =>
      ⟨hd.1, .of_forall fun _ => hd.2⟩) ha hb hA hE hg hh hwl hwr hl hr hVl hVr

variable (P π) in
/-- **Solutions of bounded energy continue across a bad time.** -/
theorem hasContinuations : HasContinuations P π := by
  intro A hA hA' a m b E ha hb hflow hE hV g h hg hh wl wr hwl hwr hl hr
  obtain ⟨δ, hδ, V, hVl, hVr⟩ :=
    exists_crossing_bound P π hA hA' ha hb hflow hE hV hg hh hwl hwr hl hr
  exact exists_continuation_of_velocity_le ha hb hA hE hg hh hwl hwr hl hr
    ⟨δ, hδ, V, hVl⟩ ⟨δ, hδ, V, hVr⟩

end FarTopology.InstantonClosed

end
