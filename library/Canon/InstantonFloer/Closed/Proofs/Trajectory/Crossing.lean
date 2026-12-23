/-
Continuation of a limit of solutions of the flow equation across a bad time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.TimeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PiecewiseLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.WeakCrossing

/-!
# Crossing a bad time

Let paths of bounded energy converge in gauges to solutions `wl` before and `wr` after a time `m`
of a flow equation whose derivatives in time are bounded by those of the slices,
and let the norms of every order of the slices of `wl` and `wr` be bounded near `m`.  Then both
have smooth limits at `m`, which are at zero gauge distance by the bound of the energy, so a gauge
transformation carries one to the other and the solutions continue each other across `m`.

## Main results

* `FarTopology.InstantonClosed.IsFieldSolutionOn.exists_limit_of_formJet_le`: the limit at an end.
* `FarTopology.InstantonClosed.exists_field_continuation_of_formJet_le`: the continuation;
  `exists_continuation_of_formJet_le` for the flow equation of a perturbation.
-/

open Set Filter MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {X : ℝ → Form M → Form M}

variable (e X) in
/-- The derivatives in time and along the frame of a solution are bounded at each time by bounds
of the slice at this time in every order. -/
def HasSliceTimeBounds : Prop :=
  ∀ (J : ℕ → ℝ) (j : ℕ) (w : List (Fin 3)), ∃ C : ℝ, ∀ B : ℝ → Form M, IsSmoothPath B →
    (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ, (∀ᶠ t in 𝓝 t₀, formVelocity B t = X t (B t)) →
    (∀ m, formJet e m (B t₀) ≤ J m) →
      ∀ a x, ‖e.iteratedDeriv w (formVelocity^[j] B t₀ a) x‖ ≤ C

variable (P π) in
/-- The slices of solutions of the flow equation of a perturbation bound the derivatives in
time. -/
theorem hasSliceTimeBounds_vectorField : HasSliceTimeBounds e fun _ => vectorField P π :=
  fun J j w => (exists_norm_velocityIterate_le (e := e) (P := P) (P.norm π) J j w).imp
    fun _ hC => hC π le_rfl

/-- A solution with slices bounded in every order has all derivatives bounded and a smooth uniform
limit at an end. -/
theorem IsFieldSolutionOn.exists_limit_of_formJet_le (htime : HasSliceTimeBounds e X)
    {w : ℝ → Form M} {c d t₀ : ℝ} (hcd : c < d)
    (ht₀ : t₀ ∈ Icc c d) (hw : IsFieldSolutionOn X w (Ioo c d))
    (hj : ∀ k, ∃ C, ∀ t ∈ Ioo c d, formJet e k (w t) ≤ C) :
    (∀ k v, ∃ C, ∀ t ∈ Ioo c d, ∀ i x,
      ‖e.iteratedDeriv v (formVelocity^[k] w t i) x‖ ≤ C) ∧
    ∃ β : Form M, IsConnection β ∧
      ∀ i, TendstoUniformly (fun t => w t i) (β i) (𝓝[Ioo c d] t₀) := by
  choose J hJ using hj
  have hjets : ∀ k v, ∃ C, ∀ t ∈ Ioo c d, ∀ i x,
      ‖e.iteratedDeriv v (formVelocity^[k] w t i) x‖ ≤ C := fun k v => by
    obtain ⟨C, hC⟩ := htime J k v
    refine ⟨C, fun t ht i x => ?_⟩
    obtain ⟨w', hw's, hw'c, hw'e⟩ := exists_smooth_model isOpen_Ioo ht hw.smooth hw.isConnection
    rw [← (eventually_formVelocity_iterate_eq hw'e k).self_of_nhds]
    refine hC w' hw's hw'c t ?_ (fun m => hw'e.self_of_nhds ▸ hJ m t ht) i x
    filter_upwards [hw'e, eventually_formVelocity_iterate_eq hw'e 1, isOpen_Ioo.mem_nhds ht]
      with s h₀ h₁ hs
    rw [h₀, ← hw.flow s hs]
    simpa using h₁
  choose C hC using hjets
  obtain ⟨L, hL⟩ := exists_side_limits e isOpen_Ioo (convex_Ioo c d)
    (by rwa [closure_Ioo hcd.ne]) hw.smooth hw.isConnection hC
  refine ⟨fun k v => ⟨C k v, hC k v⟩, L 0, (hL 0).1, fun i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  have h0 : Tendsto (fun t => C 1 [] * |t - t₀|) (𝓝[Ioo c d] t₀) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => C 1 [] * |t - t₀| := by fun_prop
    simpa using (hc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Ioo c d))
  filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds hε)] with t ht hlt x
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (((hL 0).2 [] i x).2 t ht) hlt

/-- **Continuation across a bad time.**  Limits in gauges of paths of bounded energy, with slices
bounded in every order near the time, continue each other up to gauge. -/
theorem exists_field_continuation_of_formJet_le (hX : IsFlowField e X)
    (htime : HasSliceTimeBounds e X) {A : ℕ → ℝ → Form M} {a m b E : ℝ} (ha : a < m)
    (hb : m < b) (hA : ∀ n, IsSmoothPath (A n))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsFieldSolutionOn X wl (Ioo a m))
    (hwr : IsFieldSolutionOn X wr (Ioo m b)) (hl : ConvergesInGauge e A g wl (Ioo a m))
    (hr : ConvergesInGauge e A h wr (Ioo m b))
    (hjl : ∃ δ > 0, ∀ k, ∃ C, ∀ t ∈ Ioo (m - δ) m, formJet e k (wl t) ≤ C)
    (hjr : ∃ δ > 0, ∀ k, ∃ C, ∀ t ∈ Ioo m (m + δ), formJet e k (wr t) ≤ C) :
    ∃ u ∈ gaugeGroup M, ∃ B, IsFieldSolutionOn X B (Ioo a b) ∧ (∀ t ∈ Ioo a m, B t = wl t) ∧
      ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t := by
  obtain ⟨δ, hδ, hjl⟩ := hjl
  obtain ⟨δ', hδ', hjr⟩ := hjr
  set a' := max a (m - δ) with ha'def
  set b' := min b (m + δ') with hb'def
  have ha' : a' < m := max_lt ha (by linarith)
  have hb' : m < b' := lt_min hb (by linarith)
  -- the one-sided limits
  obtain ⟨hjL, βl, hβl, hliml⟩ :=
    IsFieldSolutionOn.exists_limit_of_formJet_le htime ha' (right_mem_Icc.2 ha'.le)
      (hwl.mono (Ioo_subset_Ioo_left (le_max_left a _))) fun k =>
        (hjl k).imp fun _ hC t ht => hC t (Ioo_subset_Ioo_left (le_max_right a _) ht)
  obtain ⟨hjR, βr, hβr, hlimr⟩ :=
    IsFieldSolutionOn.exists_limit_of_formJet_le htime hb' (left_mem_Icc.2 hb'.le)
      (hwr.mono (Ioo_subset_Ioo_right (min_le_left b _))) fun k =>
        (hjr k).imp fun _ hC t ht => hC t (Ioo_subset_Ioo_right (min_le_right b _) ht)
  rw [nhdsWithin_Ioo_eq_nhdsLT ha'] at hliml
  rw [nhdsWithin_Ioo_eq_nhdsGT hb'] at hlimr
  -- they are at zero gauge distance
  have hpt : GaugeSpace.point (e := e) βl hβl = GaugeSpace.point βr hβr := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨f, hf, hfε⟩ := exists_gauge_of_limits (e := e) ha hb hA hE hg hh hwl.isConnection
      hwr.isConnection (fun s hs i => hl.tendstoUniformly hs i)
      (fun t ht i => hr.tendstoUniformly ht i) hliml hlimr hε
    rw [dist_comm, ← GaugeSpace.point_gaugeTransform hβr hf]
    exact GaugeSpace.dist_point_le _ _ hε.le hfε
  obtain ⟨u, hu, hu'⟩ := exists_gauge_of_point_eq hβl hβr hpt
  -- the glued path
  set W : ℝ → Form M := fun t => if t < m then wl t else wr t with hW
  have hWl : EqOn W wl (Iio m) := fun t ht => if_pos ht
  have hWr : EqOn W wr (Ioi m) := fun t ht => if_neg (not_lt.2 (le_of_lt ht))
  have hS : IsFieldSolutionOn X W (Ioo a' b' \ {m}) := isSolutionOn_of_locally fun t ht => by
    rcases lt_or_gt_of_ne (show t ≠ m from ht.2) with hlt | hlt
    · exact ⟨Ioo a m, wl, isOpen_Ioo, ⟨lt_of_le_of_lt (le_max_left _ _) ht.1.1, hlt⟩, hwl,
        fun s hs => hWl hs.2⟩
    · exact ⟨Ioo m b, wr, isOpen_Ioo, ⟨hlt, lt_of_lt_of_le ht.1.2 (min_le_left _ _)⟩, hwr,
        fun s hs => hWr hs.1⟩
  have hjets : ∀ k v, ∃ C, ∀ t ∈ Ioo a' b' \ {m}, ∀ i x,
      ‖e.iteratedDeriv v (formVelocity^[k] W t i) x‖ ≤ C := fun k v => by
    obtain ⟨C₁, h₁⟩ := hjL k v
    obtain ⟨C₂, h₂⟩ := hjR k v
    refine ⟨max C₁ C₂, fun t ht i x => ?_⟩
    rcases lt_or_gt_of_ne (show t ≠ m from ht.2) with hlt | hlt
    · rw [(eventually_formVelocity_iterate_eq (mem_of_superset (Iio_mem_nhds hlt) hWl)
        k).self_of_nhds]
      exact (h₁ t ⟨ht.1.1, hlt⟩ i x).trans (le_max_left _ _)
    · rw [(eventually_formVelocity_iterate_eq (mem_of_superset (Ioi_mem_nhds hlt) hWr)
        k).self_of_nhds]
      exact (h₂ t ⟨hlt, ht.1.2⟩ i x).trans (le_max_right _ _)
  obtain ⟨B, hBm, -, hBl, hBr, hBs, hBf⟩ := exists_smooth_continuation_of_gauge_related_field hX ha' hb'
    hS.smooth hS.isConnection hS.flow hjets hu (β := βl)
    (fun i x => ((hliml i).tendsto_at x).congr'
      (eventually_of_mem self_mem_nhdsWithin fun t ht => (congrFun (congrFun (hWl ht) i) x).symm))
    (fun i x => by
      rw [hu']
      exact ((hlimr i).tendsto_at x).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht => (congrFun (congrFun (hWr ht) i) x).symm))
  have hBr' : ∀ t, m < t → B t = gaugeTransform e (fun x => star (u x)) (wr t) := fun t ht => by
    rw [← hWr ht, ← hBr t ht, gaugeTransform_star_cancel e hu]
  have hBc : ∀ t ∈ Ioo a' b', IsConnection (B t) := fun t ht => by
    rcases lt_trichotomy t m with hlt | rfl | hlt
    · rw [hBl t hlt, hWl hlt]
      exact hwl.isConnection t ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, hlt⟩
    · rwa [hBm]
    · rw [hBr' t hlt]
      exact isConnection_gaugeTransform e (star_mem_gaugeGroup hu)
        (hwr.isConnection t ⟨hlt, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)
  refine ⟨u, hu, B, isSolutionOn_of_locally fun t ht => ?_,
    fun t ht => (hBl t ht.2).trans (hWl ht.2), fun t ht => (hBr t ht.1).trans (hWr ht.1)⟩
  rcases lt_trichotomy t m with hlt | rfl | hlt
  · exact ⟨Ioo a m, wl, isOpen_Ioo, ⟨ht.1, hlt⟩, hwl, fun s hs => (hBl s hs.2).trans (hWl hs.2)⟩
  · exact ⟨Ioo a' b', B, isOpen_Ioo, ⟨ha', hb'⟩, ⟨hBs, hBc, hBf⟩, fun s _ => rfl⟩
  · exact ⟨Ioo m b, _, isOpen_Ioo, ⟨hlt, ht.2⟩,
      hwr.gauge hX isOpen_Ioo (star_mem_gaugeGroup hu), fun s hs => hBr' s hs.1⟩

/-- **Continuation across a bad time** for the flow equation of a perturbation. -/
theorem exists_continuation_of_formJet_le {A : ℕ → ℝ → Form M} {a m b E : ℝ} (ha : a < m)
    (hb : m < b) (hA : ∀ n, IsSmoothPath (A n))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsSolutionOn P π wl (Ioo a m))
    (hwr : IsSolutionOn P π wr (Ioo m b)) (hl : ConvergesInGauge e A g wl (Ioo a m))
    (hr : ConvergesInGauge e A h wr (Ioo m b))
    (hjl : ∃ δ > 0, ∀ k, ∃ C, ∀ t ∈ Ioo (m - δ) m, formJet e k (wl t) ≤ C)
    (hjr : ∃ δ > 0, ∀ k, ∃ C, ∀ t ∈ Ioo m (m + δ), formJet e k (wr t) ≤ C) :
    ∃ u ∈ gaugeGroup M, ∃ B, IsSolutionOn P π B (Ioo a b) ∧ (∀ t ∈ Ioo a m, B t = wl t) ∧
      ∀ t ∈ Ioo m b, gaugeTransform e u (B t) = wr t :=
  exists_field_continuation_of_formJet_le (isFlowField_vectorField P π)
    (hasSliceTimeBounds_vectorField P π) ha hb hA hE hg hh hwl hwr hl hr hjl hjr

end FarTopology.InstantonClosed

end
