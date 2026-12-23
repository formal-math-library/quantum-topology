/-
Finitely many trajectories of index one between two classes.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.IndexOneRadius
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# Finitely many trajectories of index one

Let a gauge invariant potential give every trajectory of index one between two classes the index
one and every moving trajectory an index of at least one.  If the sequences of trajectories of
bounded drop have limits with bubbles, these trajectories have bounded velocity and, translated to
lose a fixed amount by the time zero, uniformly small velocity far out.  With jet bounds and gaps
at the classes this gives uniform exponential decay, so a subsequence converges with all
derivatives to a moving trajectory; so isolation of each trajectory up to translation leaves
finitely many orbits.

## Main results

* `FarTopology.InstantonClosed.finite_trajectoryOrbits_of_decay`: from decay and isolation.
* `FarTopology.InstantonClosed.finite_trajectoryOrbits`: from the index and the bubbled limits.
* `FarTopology.InstantonClosed.index_eq_one_of_potential`: the index from a potential of the flow.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} (d : OrientationData P π)
  (a b : IrreducibleCriticalClass P π)

/-- A potential of the spectral flow gives trajectories of index one the index one. -/
theorem index_eq_one_of_potential {δ : ℝ} (hδ : IsShift P π δ) {ψ : Form M → ℝ}
    (hadd : ∀ A A' B (n : ℤ), IsPath A A' B →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = ψ A' - ψ A)
    {p : (ℝ → Form M) × (M → ℍ[ℝ])} (hp : p ∈ indexOneTrajectories d a b) :
    ψ (d.rep a) - ψ (gaugeTransform e p.2 (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b))) = 1 := by
  obtain ⟨A, hA, -⟩ := (d.representative a).2
  obtain ⟨B, hB, -⟩ := exists_point_gaugeTransform P π d b hp.1
  have ha : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) := by
    rw [OrientationData.rep, ← hA]
    exact A.2
  have hb := B.2
  rw [hB] at hb
  have h := hadd _ _ _ _ (isPath_segment ha.1.1 hb.1.1) (isSpectralFlow_neg_one_of_hasIndexOne P π
    ha hb hp.2.1 hp.2.2 hδ (isPath_segment ha.1.1 hb.1.1))
  push_cast at h
  linarith

omit [T2Space M] [ConnectedSpace M] in
/-- A member of an orbit of trajectories of index one is a trajectory between their ends. -/
theorem exists_isFlowLine_of_mem_orbit {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b)
    {A : ℝ → Form M} (hA : A ∈ O) :
    ∃ p ∈ indexOneTrajectories d a b, translationOrbit p.1 = O ∧
      IsFlowLine P π (d.rep a) (gaugeTransform e p.2 (d.rep b)) A := by
  obtain ⟨p, hp, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨c, rfl⟩ := hA
  exact ⟨p, hp, rfl, isFlowLine_translate hp.2.1 (isConnection_rep d a)
    (isConnection_gaugeTransform e hp.1 (isConnection_rep d b)) c⟩

/-- **Finitely many orbits from decay and isolation.**  If trajectories centred where they have
lost `η` have subsequences of uniformly exponentially decaying velocity and each trajectory is
isolated up to translation, there are finitely many orbits. -/
theorem finite_trajectoryOrbits_of_decay {η : ℝ}
    (hcentre : ∀ O ∈ trajectoryOrbits d a b, ∃ A ∈ O,
      perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A 0) = η)
    (hdec : ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ O ∈ trajectoryOrbits d a b, A n ∈ O) →
      (∀ n, perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A n 0) = η) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
        ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|))
    (hiso : ∀ g ∈ gaugeGroup M, ∀ L, IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep b)) L →
      ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ O ∈ trajectoryOrbits d a b, A n ∈ O) →
        (∀ n, perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A n 0) = η) →
        (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) →
        (∀ j w i, TendstoUniformly
          (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
          (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) →
        ∀ᶠ n in atTop, A n ∈ translationOrbit L) :
    (trajectoryOrbits d a b).Finite := by
  refine not_infinite.1 fun hinf => ?_
  set O : ℕ → Set (ℝ → Form M) := fun n => (hinf.natEmbedding _ n).1
  have hO : ∀ n, O n ∈ trajectoryOrbits d a b := fun n => (hinf.natEmbedding _ n).2
  have hinj : Function.Injective O := Subtype.val_injective.comp (hinf.natEmbedding _).injective
  choose A hAO hAη using fun n => hcentre (O n) (hO n)
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec A (fun n => ⟨O n, hO n, hAO n⟩) hAη
  choose p hp hpO hline using fun n => exists_isFlowLine_of_mem_orbit d a b (hO (φ n)) (hAO (φ n))
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hb := isConnection_rep d b
  obtain ⟨ψ, L, γ, hψ, hγ, hL, hend, huni⟩ := exists_subseq_isFlowLine_of_decay H
    (isConnection_rep d a) (fun n => (isFlowLine_constantData_iff hf hc _ _ _).2 (hline n)) hδ hC
  rw [isFlowLine_constantData_iff hf hc] at hL
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ gaugeGroup M, gaugeTransform e g (d.rep b) = γ := by
    refine exists_gauge_of_point_eq hb hγ (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨n, hn⟩ := (eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (hend i) ε hε).exists
    rw [← GaugeSpace.point_gaugeTransform hb (hp (ψ n)).1]
    exact GaugeSpace.dist_point_le _ _ hε.le fun i x => by
      rw [← dist_eq_norm, dist_comm]; exact (hn i x).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hiso g hg L hL (fun n => A (φ (ψ n)))
    (fun n => ⟨_, hO _, hAO _⟩) (fun n => hAη _) ⟨δ, hδ, C, fun n => hC (ψ n)⟩ huni)
  have horbit : ∀ n, N ≤ n → O (φ (ψ n)) = translationOrbit L := fun n hn => by
    obtain ⟨q, -, hqO⟩ := mem_trajectoryOrbits_iff.1 (hO (φ (ψ n)))
    obtain ⟨c, hc'⟩ := hN n hn
    have hmem := hAO (φ (ψ n))
    rw [← hqO] at hmem ⊢
    obtain ⟨c₁, hc₁⟩ := hmem
    have hq : ∀ t, q.1 t = L (t + (c - c₁)) := fun t => by
      have h := (congrFun hc₁ (t - c₁)).symm.trans (congrFun hc' (t - c₁))
      simp only [sub_add_cancel] at h
      rw [h]
      congr 1
      ring
    refine ext fun B => ⟨fun ⟨s, hs⟩ => ⟨s + (c - c₁), ?_⟩, fun ⟨s, hs⟩ => ⟨s - (c - c₁), ?_⟩⟩
    · subst hs
      funext t
      simp only [hq, add_assoc]
    · subst hs
      funext t
      simp only [hq, add_assoc, sub_add_cancel]
  exact (hψ N.lt_succ_self).ne (hφ.injective (hinj ((horbit N le_rfl).trans
    (horbit _ N.le_succ).symm)))

variable [Finite (CriticalClass P π)] {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))

include hinv in
omit [Finite (CriticalClass P π)] [ConnectedSpace M] in
/-- A trajectory of index one moves. -/
theorem lt_of_index_eq_one {p : Form M} {q : Form M} {w : ℝ → Form M}
    (h : IsFlowLine P π p q w) (hp : IsConnection p) (hq : IsConnection q)
    (hindex : f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1) :
    perturbedChernSimons P π q < perturbedChernSimons P π p := by
  refine lt_of_le_of_ne (perturbedChernSimons_le_of_isFlowLine h hp hq) fun heq => ?_
  have key : ∀ (X : Form M) (hX : IsConnection X), X = p →
      GaugeSpace.point (e := e) X hX = GaugeSpace.point p hp := by
    rintro X hX rfl
    rfl
  have hpt : GaugeSpace.point (e := e) q hq = GaugeSpace.point p hp :=
    tendsto_nhds_unique (tendsto_point_of_isExpSmall h.1 hq (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop h.2.2.2.2) (tendsto_const_nhds.congr fun t =>
        (key _ (h.1 t) (eq_left_of_perturbedChernSimons_eq h hp hq heq.symm t)).symm)
  rw [eq_of_point_eq_of_invariant hinv hq hp hpt, heq] at hindex
  simp at hindex

include hinv hone

/-- **Finitely many trajectories of index one between two classes**, given their index, bubbled
limits, jet bounds, gaps at the two classes and isolation up to translation. -/
theorem finite_trajectoryOrbits
    (hindex : ∀ p ∈ indexOneTrajectories d a b,
      f (d.rep a) - f (gaugeTransform e p.2 (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b))) = 1)
    (hlim : ∀ (E : ℝ) (α β : ℕ → Form M) (A : ℕ → ℝ → Form M)
      (hA : ∀ n, IsFlowLine P π (α n) (β n) (A n)),
      (∀ n, α n ∈ criticalSet P π) → (∀ n, β n ∈ criticalSet P π) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
        HasBubbleLimits P π A (fun n => (hA n).1) fun _ => univ)
    (hjet : HasJetBounds P π)
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hiso : ∀ g ∈ gaugeGroup M, ∀ L, IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep b)) L →
      perturbedChernSimons P π (gaugeTransform e g (d.rep b)) <
        perturbedChernSimons P π (d.rep a) →
      ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ O ∈ trajectoryOrbits d a b, A n ∈ O) →
        (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) →
        (∀ j w i, TendstoUniformly
          (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
          (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) →
        ∀ᶠ n in atTop, A n ∈ translationOrbit L) :
    (trajectoryOrbits d a b).Finite := by
  obtain ⟨ħ, hħ, hquantum⟩ := exists_quantum_drop_add (P := P) (π := π)
  set CS := perturbedChernSimons P π
  have ha := rep_mem_criticalSet d a
  have hb := rep_mem_criticalSet d b
  have hcrit : ∀ g ∈ gaugeGroup M, gaugeTransform e g (d.rep b) ∈ criticalSet P π := fun g hg =>
    gaugeTransform_mem_criticalSet P π hg hb
  obtain ⟨V, hV, hVbound⟩ := exists_bound_vectorField hinv
    (fun p hp q hq w hw hlt => le_trans zero_le_one (hone p hp q hq w hw hlt))
    (show (1 : ℝ) < 8 by norm_num) hlim
  refine finite_trajectoryOrbits_of_decay d a b (η := ħ / 2) (fun O hO => ?_) (fun A hA hAη => ?_)
    fun g hg L hL A hA hAη hdec huni => hiso g hg L hL ?_ A hA hdec huni
  · obtain ⟨p, hp, rfl⟩ := mem_trajectoryOrbits_iff.1 hO
    have hq := hquantum _ ha _ (hcrit _ hp.1) 0 (by
      simpa using lt_of_index_eq_one hinv hp.2.1 ha.1 (hcrit _ hp.1).1 (hindex p hp))
    push_cast at hq
    obtain ⟨c, hc⟩ := exists_time_drop_eq hp.2.1 ha.1 (hcrit _ hp.1).1 (half_pos hħ)
      (by simp only [CS] at hq ⊢; linarith)
    exact ⟨fun t => p.1 (t + c), ⟨c, rfl⟩, by simpa [CS] using hc⟩
  · choose O hO hAO using hA
    choose p hp hpO hline using fun n => exists_isFlowLine_of_mem_orbit d a b (hO n) (hAO n)
    obtain ⟨E, hE⟩ : ∃ E, ∀ n, CS (d.rep a) - CS (gaugeTransform e (p n).2 (d.rep b)) ≤ E :=
      ⟨(1 - f (d.rep a) + f (d.rep b)) / 8, fun n => by
        have := hindex _ (hp n)
        rw [hinv _ (hp n).1 _ hb.1] at this
        simp only [CS]
        linarith⟩
    have hAV : ∀ n t i x, ‖vectorField P π (A n t) i x‖ ≤ V := fun n =>
      hVbound _ ha _ (hcrit _ (hp n).1) _ (hline n) (hindex _ (hp n)).le
    obtain ⟨B, hB⟩ := hjet V 3 1 one_pos
    obtain ⟨C₀, hC₀, hgap₀⟩ := hgap _ ha
    obtain ⟨C₁, hC₁, hgap₁⟩ := hgap _ hb
    have hflow : ∀ n t, formVelocity (A n) t = vectorField P π (A n t) := fun n t =>
      funext₂ fun i x => (hline n).2.2.1 t i x
    refine (exists_uniform_decay_of_velocity_small (P' := P) (π' := π)
      (F := fun _ _ => e) (fun a b => (contMDiff_transition e e a b).comp contMDiff_snd)
      isCompact_singleton (r := fun _ => 0) (fun _ => rfl) le_rfl (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ha.1 hb.1 hC₀ hgap₀ hC₁ hgap₁ (fun n => (hp n).1)
      (fun n => ⟨(hline n).1, (hline n).2.1, fun t _ => hflow n t, fun t _ => hflow n t,
        (hline n).2.2.2.1, (hline n).2.2.2.2⟩) (B := B) (fun n t => ?_) fun ε hε => ?_).elim
      fun δ ⟨hδ, C, hC⟩ => (eventually_atTop.1 hC).elim fun N hN =>
        ⟨fun n => N + n, fun m n h => Nat.add_lt_add_left h N, δ, hδ, C, fun n =>
          hN _ (Nat.le_add_right N n)⟩
    · obtain ⟨g, hg, hgB⟩ := hB (A n) (hline n).2.1 (hline n).1 (t - 1) (t + 2) (by linarith)
        (fun s _ => hflow n s) (fun s _ i x => by rw [hflow n s]; exact hAV n s i x)
      refine ⟨g, hg, fun s hs k u i x => ?_⟩
      have hfix : fixedComponents e (fun _ => e) (A n) = A n := funext fun r => by
        rw [fixedComponents, symmMatrix, transition_self_eq_one]
        exact matForm_one _
      rw [hfix]
      exact hgB s ⟨by linarith [hs.1], by linarith [hs.2]⟩ k u i x
    · obtain ⟨T, hT⟩ := exists_radius_velocity_le_of_index_one hinv hone hline
        (hlim E _ _ A hline (fun _ => ha) (fun n => hcrit _ (hp n).1) hE) hV hAV (fun _ => ha)
        (fun n => hcrit _ (hp n).1) ha hb (fun _ => rfl)
        (fun n => GaugeSpace.point_gaugeTransform hb.1 (hp n).1)
        (fun n => by rw [← hinv _ (hp n).1 _ hb.1]; exact (hindex _ (hp n)).le)
        (half_pos hħ) (fun q hq r hr k hk => by linarith [hquantum q hq r hr k hk]) hAη hε
      exact ⟨max T 0, hT.mono fun n hn =>
        ⟨fun t ht => hn t (by
          rw [abs_of_nonpos (by linarith [le_max_right T 0])]
          linarith [le_max_left T 0]),
        fun t ht => hn t (by
          rw [abs_of_nonneg ((le_max_right T 0).trans ht)]
          exact (le_max_left T 0).trans ht)⟩⟩
  · -- the limit moves
    refine lt_of_le_of_ne (perturbedChernSimons_le_of_isFlowLine hL ha.1 (hcrit g hg).1)
      fun heq => ?_
    have hL0 := eq_left_of_perturbedChernSimons_eq hL ha.1 (hcrit g hg).1 heq.symm 0
    obtain ⟨r, hr, hnear⟩ := exists_radius_perturbedChernSimons_near P π hV
      (half_pos (half_pos hħ))
    obtain ⟨n, hn⟩ := (eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (huni 0 [] i) r hr).exists
    obtain ⟨O, hO, hnO⟩ := hA n
    obtain ⟨p, hp, -, hpl⟩ := exists_isFlowLine_of_mem_orbit d a b hO hnO
    have hclose : ∀ i x, ‖d.rep a i x - A n 0 i x‖ ≤ r := fun i x => by
      have h := (hn i (0, x)).le
      rw [dist_eq_norm] at h
      simpa [OrientedFrame.iteratedDeriv, hL0] using h
    obtain ⟨k, hk⟩ := hnear (d.rep a) (A n 0) ha.1 (hpl.1 0)
      (norm_vectorField_le_of_mem_criticalSet ha hV)
      (hVbound _ ha _ (hcrit _ hp.1) _ hpl (hindex p hp).le 0)
      (GaugeSpace.dist_point_le _ _ hr.le hclose)
    rw [abs_le] at hk
    have h2 := hquantum _ ha _ ha (-k)
    have h4 := hAη n
    simp only [CS] at hk h2 h4
    push_cast at h2
    rcases le_or_gt 0 k with hk0 | hk0
    · have hk1 : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
    · have := h2 (by
        have hk1 : (k : ℝ) < 0 := by exact_mod_cast hk0
        linarith)
      linarith

end FarTopology.InstantonClosed
