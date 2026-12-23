/-
The ends of the moduli space of normalised trajectories of index two.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSequences
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The ends of the moduli space of trajectories of index two

A sequence of normalised trajectories of index two converges, or breaks into a trajectory which
keeps its time, having lost the fixed amount at the time zero, and one which moves to `+∞`.  By
the values of a potential both have index one and meet at an irreducible class.  So one half-line
at each broken pair makes a system of ends.

## Main results

* `FarTopology.InstantonClosed.tendsto_perturbedChernSimons_of_jets`: the functional is continuous.
* `FarTopology.InstantonClosed.pieces_of_brokenPair_limit`: the two pieces have index one.
* `FarTopology.InstantonClosed.exists_mem_brokenPairs`: they are a broken pair.
* `FarTopology.InstantonClosed.exists_subseq_tendsto_or_mem_pairEnds`: sequences.
* `FarTopology.InstantonClosed.exists_trajectoryEnds`: the system of ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

/-- **The functional is continuous for convergence with the derivatives.** -/
theorem tendsto_perturbedChernSimons_of_jets {A : ℕ → Form M} {B : Form M}
    (hA : ∀ n, IsConnection (A n)) (hB : IsConnection B)
    (h : ∀ w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x,
      ‖e.iteratedDeriv w (A n i) x - e.iteratedDeriv w (B i) x‖ ≤ ε) :
    Tendsto (fun n => perturbedChernSimons P π (A n)) atTop
      (𝓝 (perturbedChernSimons P π B)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le P
  obtain ⟨R, hR0, hR⟩ := hB.exists_hasCBound e 1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set c := K * ((R + 1) * (1 + (R + 1)) + P.norm π)
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hc : 0 ≤ c := mul_nonneg hK0 (by positivity)
  obtain ⟨r, hr, hr1, hcr⟩ : ∃ r > 0, r ≤ 1 ∧ c * r < ε := by
    refine ⟨min 1 (ε / (c + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) hc) ?_
    rw [mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [h [] r hr, eventually_all.2 fun i : Fin 3 => h [i] r hr] with n h₀ h₁
  have hsub : ∀ w, w.length ≤ 1 → ∀ a x, ‖e.iteratedDeriv w ((A n - B) a) x‖ ≤ r := by
    intro w hw a x
    rw [show (A n - B) a = fun y => A n a y - B a y from rfl,
      show (fun y => A n a y - B a y) = A n a - B a from rfl,
      iteratedDeriv_sub_apply e w ((hA n) a).1 (hB a).1 x]
    match w, hw with
    | [], _ => exact h₀ a x
    | [i], _ => exact h₁ i a x
  have hb : IsConnection (A n - B) := by
    simpa [sub_eq_add_neg] using (hA n).add (hB.smul (-1))
  have h2 := hK π B (A n - B) (R + 1) r hB hb (by positivity) hr.le
    (fun w hw a x => (hR w hw a x).trans (le_add_of_nonneg_right zero_le_one))
    (fun w hw a x => (hsub w hw a x).trans (hr1.trans (le_add_of_nonneg_left hR0)))
    fun a x => hsub [] (Nat.zero_le 1) a x
  rw [add_sub_cancel] at h2
  exact lt_of_le_of_lt h2 hcr

variable (d : OrientationData P π)

omit [T2Space M] [CompactSpace M] in
/-- The times of a point of the moduli space are connections. -/
theorem isConnection_pathForm_of_mem_trajectoryModuli {η : ℝ}
    {a c : IrreducibleCriticalClass P π} (F : C(ℝ × M, Fin 3 → ℍ[ℝ]))
    (hF : F ∈ trajectoryModuli d η a c) (t : ℝ) : IsConnection (pathForm F t) := by
  obtain ⟨B, g, -, hB, -, hFB⟩ := hF
  rw [show pathForm F t = B t from funext fun i => funext fun x => hFB t x i]
  exact hB.1.1 t

variable {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    ¬ IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      2 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hindexOne : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (HasIndexOne P π w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1))
  (hindexTwo : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (IsIndexTwoTrajectory P π p q w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2))

include hinv hone hred hindexOne

/-- **The pieces of a broken limit of index two** with moving pieces have index one and meet at an
irreducible class. -/
theorem pieces_of_brokenPair_limit {a c : IrreducibleCriticalClass P π} {ζ : Form M}
    (hζ : ζ ∈ criticalSet P π) {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) {L L' : ℝ → Form M}
    (hL : InstantonFloer.Closed.IsFlowLine P π (d.rep a) ζ L)
    (hL' : InstantonFloer.Closed.IsFlowLine P π ζ (gaugeTransform e k (d.rep c)) L')
    (hmove : ∃ t, L t ≠ d.rep a) (hmove' : ∃ t, L' t ≠ gaugeTransform e k (d.rep c))
    (hval : f (d.rep a) - f (gaugeTransform e k (d.rep c)) + 8 * (perturbedChernSimons P π (d.rep a)
      - perturbedChernSimons P π (gaugeTransform e k (d.rep c))) = 2) :
    ∃ (b : IrreducibleCriticalClass P π) (h : M → ℍ[ℝ]), h ∈ gaugeGroup M ∧
      ζ = gaugeTransform e h (d.rep b) ∧ (L, h) ∈ indexOneTrajectories d a b ∧
      ∀ L₀ : ℝ → Form M, (fun t => gaugeTransform e h (L₀ t)) = L' →
        ((L₀, fun x => k x * star (h x)) ∈ indexOneTrajectories d b c) := by
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d c
  have hγ := gaugeTransform_mem_criticalSet P π hk hc
  have h₁ := hone _ ha _ hζ L hL (perturbedChernSimons_lt_of_ne_left hL ha.1 hζ.1 hmove)
  have h₂ := hone _ hζ _ hγ L' hL' (perturbedChernSimons_lt_of_ne_right hL' hζ.1 hγ.1 hmove')
  have hirr : IsIrreducible e ζ := by_contra fun hn => by
    linarith [hred _ ha (isIrreducible_rep d a) _ hζ hn L hL]
  obtain ⟨b, h, hh, rfl⟩ := exists_rep_gauge_eq d hζ hirr
  refine ⟨b, h, hh, rfl, ⟨hh, hL, (hindexOne _ ha (isIrreducible_rep d a) _ hζ hirr L hL).2
    (by linarith)⟩, fun L₀ hL₀ => ?_⟩
  have hs := star_mem_gaugeGroup hh
  have hks := mul_mem_gaugeGroup hk hs
  have hL₀' : InstantonFloer.Closed.IsFlowLine P π (d.rep b)
      (gaugeTransform e (fun x => k x * star (h x)) (d.rep c)) L₀ := by
    have hA := isFlowLine_gaugeTransform hs
      (isConnection_gaugeTransform e hh (isConnection_rep d b)) hγ.1 hL'
    rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e hk hs, ← hL₀] at hA
    simpa only [gaugeTransform_star_gaugeTransform hh] using hA
  refine ⟨hks, hL₀', (hindexOne _ (rep_mem_criticalSet d b) (isIrreducible_rep d b) _
    (gaugeTransform_mem_criticalSet P π hks hc)
    (isIrreducible_gaugeTransform (isIrreducible_rep d c) hks) L₀ hL₀').2 ?_⟩
  have hv : f (gaugeTransform e h (d.rep b)) - f (gaugeTransform e k (d.rep c)) +
      8 * (perturbedChernSimons P π (gaugeTransform e h (d.rep b)) -
        perturbedChernSimons P π (gaugeTransform e k (d.rep c))) = 1 := by linarith
  have hkc : gaugeTransform e k (d.rep c) =
      gaugeTransform e h (gaugeTransform e (fun x => k x * star (h x)) (d.rep c)) := by
    rw [gaugeTransform_mul e hk hs]
    simpa using (gaugeTransform_star_gaugeTransform (e := e) hs
      (gaugeTransform e k (d.rep c))).symm
  rw [hinv h hh _ (isConnection_rep d b), hinv k hk _ hc.1,
    ← hinv _ hks _ hc.1, hkc] at hv
  rw [perturbedChernSimons_gaugeTransform P π (isConnection_rep d b) hh,
    perturbedChernSimons_gaugeTransform P π (isConnection_gaugeTransform e hks hc.1) hh] at hv
  linarith

omit hinv hone hred hindexOne [T2Space M] [CompactSpace M] in
/-- **Two trajectories of index one through one connection are a broken pair.** -/
theorem exists_mem_brokenPairs {a b c : IrreducibleCriticalClass P π} {L L₀ : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hL : (L, h) ∈ indexOneTrajectories d a b)
    (hL₀ : (L₀, k₀) ∈ indexOneTrajectories d b c) :
    ∃ p : brokenPairs d a c, p.1.1 = b ∧ p.1.2.1 = translationOrbit L ∧
      p.1.2.2 = translationOrbit L₀ :=
  ⟨⟨(b, translationOrbit L, translationOrbit L₀), mem_trajectoryOrbits_iff.2 ⟨_, hL, rfl⟩,
    mem_trajectoryOrbits_iff.2 ⟨_, hL₀, rfl⟩⟩, rfl, rfl, rfl⟩

omit hone hred hindexOne in
include hindexTwo in
/-- **The value of the end of a limit** of trajectories of index two is two. -/
theorem value_eq_two_of_tendsto_end {a c : IrreducibleCriticalClass P π} {A : ℕ → ℝ → Form M}
    {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    (hA : ∀ n, IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g n) (d.rep c)) (A n))
    {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) (hend : ∀ i, TendstoUniformly
      (fun n => gaugeTransform e (g n) (d.rep c) i) (gaugeTransform e k (d.rep c) i) atTop) :
    f (d.rep a) - f (gaugeTransform e k (d.rep c)) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e k (d.rep c))) = 2 := by
  have hc := rep_mem_criticalSet d c
  obtain ⟨r, hr, heq⟩ := exists_radius_perturbedChernSimons_eq P π
  obtain ⟨n, hn⟩ :=
    (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hend i) r hr).exists
  have h := (hindexTwo _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P π (hg _) hc)
    (isIrreducible_gaugeTransform (isIrreducible_rep d c) (hg _)) _ (hA n).1).1 (hA n)
  rw [hinv k hk _ hc.1, ← heq _ hc _ (hg n) _ hk fun i x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn i x).le]
  rwa [hinv _ (hg _) _ hc.1] at h

variable [ConnectedSpace M]

include hindexTwo in
/-- **Every sequence subconverges or goes out along the half-lines**, given the decay of
subsequences and the surjectivity of the gluing at the broken pairs. -/
theorem exists_subseq_tendsto_or_mem_pairEnds {η : ℝ} (hη : 0 < η)
    (a c : IrreducibleCriticalClass P π) {ι : Type*} (E : ι → ℝ → trajectoryModuli d η a c)
    (T₀ : ℝ)
    (hdec : ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ g ∈ gaugeGroup M,
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (A n) ∧
        perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A n 0) = η) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|)))
    (hends : ∀ (u : ℕ → trajectoryModuli d η a c) (A : ℕ → ℝ → Form M) (S : ℕ → ℝ)
      (b : IrreducibleCriticalClass P π) (L L₀ : ℝ → Form M) (h k₀ : M → ℍ[ℝ]),
      (L, h) ∈ indexOneTrajectories d a b → (L₀, k₀) ∈ indexOneTrajectories d b c →
      perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (L 0) = η →
      Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = A n t i x) →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep b)) L
          (fun t => gaugeTransform e h (L₀ t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u n ∈ ⋃ i, E i '' Ioi T)
    (u : ℕ → trajectoryModuli d η a c) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, E i '' Ioi T) := by
  choose A g hg hA hAη hu using fun n => (u n).2
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec A fun n => ⟨g n, hg n, hA n, hAη n⟩
  obtain ⟨H, hf, hc'⟩ := exists_constantData P π
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d c
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e (g (φ n)) (d.rep c)) (A (φ n)) :=
    fun n => (isFlowLine_constantData_iff hf hc' _ _ _).2 (hA _).1
  -- the value of the end of a limit
  have hval : ∀ {ψ : ℕ → ℕ} {k : M → ℍ[ℝ]}, k ∈ gaugeGroup M → (∀ i, TendstoUniformly
      (fun n => gaugeTransform e (g (φ (ψ n))) (d.rep c) i) (gaugeTransform e k (d.rep c) i)
        atTop) →
      f (d.rep a) - f (gaugeTransform e k (d.rep c)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e k (d.rep c))) = 2 := fun hk hend =>
    value_eq_two_of_tendsto_end d hinv hindexTwo (fun _ => hg _) (fun _ => hA _) hk hend
  -- normalised limits are points of the space
  have hpoint : ∀ {ψ : ℕ → ℕ} {k : M → ℍ[ℝ]} {B : ℝ → Form M}, k ∈ gaugeGroup M →
      InstantonFloer.Closed.IsFlowLine P π (d.rep a) (gaugeTransform e k (d.rep c)) B →
      f (d.rep a) - f (gaugeTransform e k (d.rep c)) + 8 * (perturbedChernSimons P π (d.rep a) -
        perturbedChernSimons P π (gaugeTransform e k (d.rep c))) = 2 →
      (∀ j w i, TendstoUniformly
        (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A (φ (ψ n))) p.1 i) p.2)
        (fun p => e.iteratedDeriv w (formVelocity^[j] B p.1 i) p.2) atTop) →
      ∃ x, Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 x) := by
    intro ψ k B hk hB hv huni
    have hlost : perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (B 0) = η := by
      refine tendsto_nhds_unique ((tendsto_perturbedChernSimons_of_jets
        (fun n => (hA (φ (ψ n))).1.1 0) (hB.1 0) fun w ε hε => ?_).const_sub _) ?_
      · filter_upwards [eventually_all.2 fun i =>
          Metric.tendstoUniformly_iff.1 (huni 0 w i) ε hε] with n hn i x
        have h := hn i (0, x)
        rw [dist_comm, dist_eq_norm] at h
        exact h.le
      · simp only [hAη]
        exact tendsto_const_nhds
    obtain ⟨F, hF, hFB⟩ := exists_mem_trajectoryModuli d hk
      ((hindexTwo _ ha (isIrreducible_rep d a) _ (gaugeTransform_mem_criticalSet P π hk hc)
        (isIrreducible_gaugeTransform (isIrreducible_rep d c) hk) B hB).2 hv) hlost
    refine ⟨⟨F, hF⟩, tendsto_subtype_rng.2 (tendsto_pathSpace_iff.2 fun K ε hε => ?_)⟩
    filter_upwards [eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (huni 0 [] i) ε hε] with n hn t _ x
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
    simp only [Pi.sub_apply, Function.comp_apply, hu, hFB]
    rw [← dist_eq_norm, dist_comm]
    exact (hn i (t, x)).le
  rcases hC with hC | ⟨S, hS, hS', hC⟩
  · obtain ⟨ψ, B, γ, hψ, hγ, hB, hend, huni⟩ :=
      exists_subseq_isFlowLine_of_decay H ha.1 hline hδ hC
    obtain ⟨k, hk, rfl⟩ :=
      exists_gauge_eq_of_tendstoUniformly hc.1 (fun n => hg (φ (ψ n))) hγ hend
    exact ⟨φ ∘ ψ, hφ.comp hψ, .inl (hpoint hk ((isFlowLine_constantData_iff hf hc' _ _ _).1 hB)
      (hval hk hend) huni)⟩
  obtain ⟨ψ, L, L', ζ, γ, hψ, hζ, hγ, hL, hL', hend, hclose⟩ :=
    exists_subseq_rightBroken_of_decay H ha.1
      (fun n => isConnection_gaugeTransform e (hg (φ n)) hc.1) hline hS hS' hδ hC
  obtain ⟨k, hk, rfl⟩ :=
    exists_gauge_eq_of_tendstoUniformly hc.1 (fun n => hg (φ (ψ n))) hγ hend
  rw [isFlowLine_constantData_iff hf hc'] at hL
  by_cases hmove : ∃ t, L' t ≠ gaugeTransform e k (d.rep c)
  · -- the first piece has lost `η` at the time zero, so it moves
    have hlost : perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (L 0) = η := by
      refine tendsto_nhds_unique ((tendsto_perturbedChernSimons_of_jets
        (fun n => (hA (φ (ψ n))).1.1 0) (hL.1 0) fun w ε hε => ?_).const_sub _) ?_
      · filter_upwards [hclose 0 w ε hε,
          (hS'.comp hψ.tendsto_atTop).eventually (eventually_ge_atTop 2)] with n hn h2 i x
        have h := hn 0 i x
        simp only [Function.iterate_zero, id_eq, zero_sub] at h
        rw [preglue_of_le _ _ _ _ (by simp only [Function.comp_apply] at h2; linarith),
          neg_add_cancel] at h
        exact h
      · simp only [hAη]
        exact tendsto_const_nhds
    have hmove₀ : ∃ t, L t ≠ d.rep a := ⟨0, fun h0 => by rw [h0, sub_self] at hlost; linarith⟩
    obtain ⟨b, h, hh, rfl, hLb, hL₀⟩ := pieces_of_brokenPair_limit d hinv hone hred hindexOne hζ hk
      hL hL' hmove₀ hmove (hval hk hend)
    set L₀ : ℝ → Form M := fun t => gaugeTransform e (fun x => star (h x)) (L' t)
    have hback : (fun t => gaugeTransform e h (L₀ t)) = L' := funext fun t => by
      simpa using gaugeTransform_star_gaugeTransform (e := e) (star_mem_gaugeGroup hh) (L' t)
    refine ⟨φ ∘ ψ, hφ.comp hψ, .inr (hends (u ∘ (φ ∘ ψ)) (fun n => A (φ (ψ n)))
      (fun n => S (ψ n)) b L L₀ h _ hLb (hL₀ L₀ hback) hlost (hS'.comp hψ.tendsto_atTop)
      (fun n => hu (φ (ψ n))) ?_)⟩
    rw [hback]
    exact hclose
  push Not at hmove
  obtain rfl : L' = fun _ => gaugeTransform e k (d.rep c) := funext hmove
  obtain rfl : gaugeTransform e k (d.rep c) = ζ :=
    eq_of_isExpSmall_const (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hγ hζ.1 hL'.2.2.2.1
  refine ⟨φ ∘ ψ, hφ.comp hψ, .inl (hpoint hk hL (hval hk hend) fun j w i =>
    Metric.tendstoUniformly_iff.2 fun ε hε => ?_)⟩
  filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_right hγ
    hL.2.1 hL.2.2.2.2 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)] with n h₁ h₂ p
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)

include hindexTwo in
/-- **The ends of the moduli space of trajectories of index two.**  One half-line at each broken
pair, which far out has at each time the classes of the first piece, in its moving times those of
the second, reads `σ` and contains what comes near the pair, makes a system of ends. -/
theorem exists_trajectoryEnds {η : ℝ} (hη : 0 < η) {a c : IrreducibleCriticalClass P π}
    (hfin : (brokenPairs d a c).Finite)
    (hbc : ∀ b, (trajectoryOrbits d b c).Nonempty → b ≠ c)
    (g : trajectoryModuli d η a c → trajectoryModuli d η a c → ℝ) (σ : brokenPairs d a c → ℤ)
    (hdec : ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ g ∈ gaugeGroup M,
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (A n) ∧
        perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (A n 0) = η) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|)))
    (hpair : ∀ p : brokenPairs d a c, ∃ (E : ℝ → trajectoryModuli d η a c) (T₀ : ℝ)
      (A B : ℝ → Form M) (h k' : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d a p.1.1 ∧ translationOrbit A = p.1.2.1 ∧
      (B, k') ∈ indexOneTrajectories d p.1.1 c ∧ translationOrbit B = p.1.2.2 ∧
      ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ t, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (A t) (hA t)))) ∧
      (∀ hB : ∀ t, IsConnection (B t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e) (pathForm (E T).1 (-1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem_trajectoryModuli d _ (E T).2 _))
          (GaugeSpace.point (B (-t)) (hB (-t))) ≤ ε) ∧
      (∀ (u : ℕ → trajectoryModuli d η a c) (B' : ℕ → ℝ → Form M) (S : ℕ → ℝ)
        (L L₀ : ℝ → Form M) (k k₀ : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
        translationOrbit L = p.1.2.1 → (L₀, k₀) ∈ indexOneTrajectories d p.1.1 c →
        translationOrbit L₀ = p.1.2.2 →
        perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (L 0) = η →
        Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B' n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
              L (fun t => gaugeTransform e k (L₀ t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ p = 1 ∧ 0 < g (E T) (E T') ∨ σ p = -1 ∧ g (E T) (E T') < 0) :
    ∃ (E : brokenPairs d a c → ℝ → trajectoryModuli d η a c) (T₀ : ℝ),
      (∀ i, ContinuousOn (E i) (Ici T₀)) ∧ (∀ i, InjOn (E i) (Ici T₀)) ∧
      (∀ i, ∀ K, IsCompact K → ∀ᶠ T in atTop, E i T ∉ K) ∧
      (Pairwise fun i j => ∃ T, Disjoint (E i '' Ici T) (E j '' Ici T)) ∧
      (∀ u : ℕ → trajectoryModuli d η a c, ∃ r : ℕ → ℕ, StrictMono r ∧
        ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
          ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, E i '' Ioi T)) ∧
      ∀ p, ∃ T > T₀, ∀ᶠ T' in 𝓝[>] T, σ p = 1 ∧ 0 < g (E p T) (E p T') ∨
        σ p = -1 ∧ g (E p T) (E p T') < 0 := by
  have := hfin.to_subtype
  choose E R A B h k' hA hOA hB hOB hcont hinj hfix hmov hsur hsgn using hpair
  obtain ⟨T₀, hT₀⟩ := Finite.exists_le R
  have hA' : ∀ p t, IsConnection (A p t) := fun p => (hA p).2.1.1
  have hB' : ∀ p t, IsConnection (B p t) := fun p => (hB p).2.1.1
  have hne : ∀ p : brokenPairs d a c, p.1.1 ≠ c := fun p => hbc _ ⟨_, p.2.2⟩
  have hX := fun F hF t => isConnection_pathForm_of_mem_trajectoryModuli d (η := η) (a := a)
    (c := c) F hF t
  have hcr := isConnection_rep d c
  refine ⟨E, T₀, fun p => (hcont p).mono (Ici_subset_Ici.2 (hT₀ p)),
    fun p => (hinj p).mono (Ici_subset_Ici.2 (hT₀ p)), fun p K hK => ?_, fun p q hpq => ?_,
    exists_subseq_tendsto_or_mem_pairEnds d hinv hone hred hindexOne hindexTwo hη a c E T₀ hdec
      (fun u A' S b L L₀ h₀ k₀ hL hL₀ hlost hS hu hclose T _ => ?_), fun p => ?_⟩
  · refine eventually_notMem_of_end_ne hX (f := e) (l := atTop) univ_mem
      (q := GaugeSpace.point (d.rep c) hcr) (fun F => ?_) _
      (p := fun t => GaugeSpace.point (e := e) (A p t) (hA' p t))
      (fun t _ => hfix p (hA' p) t) ?_ (point_rep_ne d (hne p).symm) hK
    · obtain ⟨B₀, k, hk, hB₀, -, hFB⟩ := F.2
      exact ((tendsto_point_flowLine_neg hcr hk hB₀.1).comp tendsto_neg_atTop_atBot).congr
        fun t => point_congr _ _ (by
          simp only [neg_neg]
          exact funext fun i => funext fun x => (hFB t x i).symm)
    · exact ((tendsto_point_flowLine_neg (isConnection_rep d _) (hA p).1 (hA p).2.1).comp
        tendsto_neg_atTop_atBot).congr fun t => point_congr _ _ (by
          simp only [neg_neg])
  · by_cases hpt : GaugeSpace.point (e := e) (A p 0) (hA' p 0) = GaugeSpace.point (A q 0) (hA' q 0)
    swap
    · exact exists_disjoint_of_ne hX _ _ (hfix p (hA' p) 0) (hfix q (hA' q) 0) hpt
    have hβp := isConnection_gaugeTransform e (hA p).1 (isConnection_rep d p.1.1)
    have hβq := isConnection_gaugeTransform e (hA q).1 (isConnection_rep d q.1.1)
    have hO := trajectory_orbit_eq_of_point_eq d hβp hβq (hA p).2.1 (hA q).2.1 (c := 0) hpt
    obtain ⟨r, hr⟩ : A p ∈ translationOrbit (A q) := hO ▸ ⟨0, by simp⟩
    have hshift := isFlowLine_translate (hA q).2.1 (isConnection_rep d a) hβq r
    rw [← hr] at hshift
    have hb : p.1.1 = q.1.1 :=
      eq_of_gauge_reps_eq d (hA p).1 (hA q).1 (ends_eq_of_isFlowLine (hA p).2.1 hshift).2
    have hneq := hne q
    refine exists_disjoint_of_not_translate hX _ _ (fun T => -(2 * T)) (fun T => -(2 * T)) (-1)
      (f := e) (q := GaugeSpace.point (d.rep c) hcr)
      (p := fun t => GaugeSpace.point (e := e) (B p (-t)) (hB' p (-t)))
      (p' := fun t => GaugeSpace.point (e := e) (B q (-t)) (hB' q (-t)))
      ((GaugeSpace.continuous_point (hB' q) fun i => ((hB q).2.1.2.1 i).continuous).comp
        continuous_neg)
      (tendsto_point_flowLine_neg hcr (hB p).1 (hB p).2.1)
      (tendsto_point_flowLine_neg hcr (hB q).1 (hB q).2.1)
      (exists_point_neg_ne d (hne p) (hB p)) (exists_point_neg_ne d hneq (hB q))
      (hmov p (hB' p)) (hmov q (hB' q)) ?_
    rintro ⟨s, hs⟩
    have hBq := (hB q).2.1
    rw [← hb] at hBq
    have hO' := trajectory_orbit_eq_of_point_eq d
      (isConnection_gaugeTransform e (hB p).1 hcr) (isConnection_gaugeTransform e (hB q).1 hcr)
      (hB p).2.1 hBq (c := -(0 + s))
      ((point_congr (hB' p 0) (hB' p (-0)) (by rw [neg_zero])).trans (hs 0))
    rw [hOB, hOB] at hO'
    rw [hOA, hOA] at hO
    exact hpq (Subtype.ext (Prod.ext hb (Prod.ext hO hO')))
  · obtain ⟨p, hpb, hpO, hpO'⟩ := exists_mem_brokenPairs d hL hL₀
    subst hpb
    exact (hsur p u A' S L L₀ h₀ k₀ hL hpO.symm hL₀ hpO'.symm hlost hS hu hclose T).mono
      fun n hn => mem_iUnion.2 ⟨p, hn⟩
  · obtain ⟨T, hT, hTT⟩ := ((hsgn p).and (eventually_gt_atTop T₀)).exists
    exact ⟨T, hTT, hT⟩

end FarTopology.InstantonClosed

end
