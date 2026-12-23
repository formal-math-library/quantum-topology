/-
Near points of a moduli space of index one are uniformly near, with rates of bounded integral.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSequences
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# Points of a moduli space of index one near one of them

Along a subsequence solutions of index one decay from one or two centres, so near a point of the
moduli space their curvature and gradient terms have rates with one bound on the integral.  All
late ends have the same value of the functional, so a moving piece cannot be left where the
solutions converge on bounded times to one of index one: they converge uniformly on all times.

* `FarTopology.InstantonClosed.exists_rate_near_moduliSpace`: the rates.
* `FarTopology.InstantonClosed.eventually_norm_sub_le_moduliSpace`: uniform nearness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

omit [T2Space M] [ConnectedSpace M] in
/-- A sequence converging in the moduli space does so on bounded times. -/
theorem exists_seq_near_moduliSpace {p : moduliSpace H d d' a c → Prop}
    (x : moduliSpace H d d' a c) (hp : ∃ᶠ y in 𝓝 x, p y) :
    ∃ u : ℕ → moduliSpace H d d' a c, (∀ n, p (u n)) ∧ ∀ n : ℕ, ∀ t ∈ Icc (-(n : ℝ)) n,
      ∀ z i, ‖(u n).1 (t, z) i - x.1 (t, z) i‖ ≤ 1 / (n + 1) := by
  choose u hu hpu using fun n : ℕ => ((tendsto_pathSpace_iff.1
    (continuous_subtype_val.tendsto x) (n : ℝ) (1 / (n + 1)) (by positivity)).and_frequently
      hp).exists
  exact ⟨u, hpu, fun n t ht z i =>
    (norm_le_pi_norm ((u n).1 (t, z) - x.1 (t, z)) i).trans (hu n t ht z)⟩

variable (hdec : ∀ A : ℕ → ℝ → Form M, (∀ n, ∃ g ∈ gaugeGroup M,
    IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
        C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A (φ n)) t i) x‖ ≤
          C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))

include hdec

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- The velocities of a subsequence are below two exponentials of one rate. -/
theorem exists_subseq_velocity_le {A : ℕ → ℝ → Form M}
    (hA : ∀ n, ∃ g ∈ gaugeGroup M,
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) (A n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∃ s : ℝ, ∀ t i x,
      ‖formVelocity (A (φ n)) t i x‖ ≤
        C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)) := by
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec A hA
  refine ⟨φ, hφ, δ, hδ, |C 0 []|, abs_nonneg _, ?_⟩
  have hle : ∀ {n t i x} {b b' : ℝ}, 0 ≤ b → b ≤ b' →
      ‖e.iteratedDeriv [] (formVelocity^[0 + 1] (A (φ n)) t i) x‖ ≤ C 0 [] * b →
        ‖formVelocity (A (φ n)) t i x‖ ≤ |C 0 []| * b' := fun {n t i x b b'} hb hbb h =>
    (show ‖formVelocity (A (φ n)) t i x‖ ≤ C 0 [] * b by
      simpa [OrientedFrame.iteratedDeriv] using h).trans
        (mul_le_mul (le_abs_self _) hbb hb (abs_nonneg _))
  rcases hC with hC | ⟨S, -, -, hC | hC⟩
  · exact fun n => ⟨0, fun t i x => hle (Real.exp_pos _).le
      (le_add_of_nonneg_right (Real.exp_pos _).le) (hC n 0 [] t i x)⟩
  · exact fun n => ⟨S n, fun t i x =>
      hle (by positivity) (add_comm _ _).le (hC n 0 [] t i x)⟩
  · exact fun n => ⟨-S n, fun t i x =>
      hle (by positivity) (le_of_eq (by rw [sub_eq_add_neg t (S n)])) (hC n 0 [] t i x)⟩

omit [T2Space M] [ConnectedSpace M] in
/-- **The rates.**  Near a point of the moduli space the velocity of the frames and the curvature
and gradient terms lie below continuous rates with one bound on their primitives. -/
theorem exists_rate_near_moduliSpace (x : moduliSpace H d d' a c) :
    ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      (∀ t z i j, |pathVelocity e H.frame t z i j| ≤ ν t) ∧
      ∀ t i z, ‖moverForm e H.frame H.baseGradient t (pathForm y.1 t) i z‖ ≤ ν t := by
  by_contra hne
  push Not at hne
  choose u hbad hu using fun k : ℕ => exists_seq_near_moduliSpace x (hne k)
  -- a diagonal sequence near the point
  let y : ℕ → moduliSpace H d d' a c := fun k => u k (k + 1)
  have hy : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z i, ‖(y k).1 (t, z) i - x.1 (t, z) i‖ ≤ 1 := by
    refine fun k t ht z i => (hu k (k + 1) t ⟨?_, ?_⟩ z i).trans ?_
    · linarith [ht.1, Nat.cast_nonneg (α := ℝ) (k + 1)]
    · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith [ht.2]
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  choose A g hg hA hAy using fun k => (y k).2
  obtain ⟨φ, hφ, δ, hδ, C, hC, hvel⟩ :=
    exists_subseq_velocity_le hdec fun n => ⟨g n, hg n, hA n⟩
  obtain ⟨Cv, hCv, hVb⟩ := exists_abs_pathVelocity_homotopy_le H
  choose S hS using fun i => ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => x.1 (p.1, p.2) i)
      (((continuous_apply i).comp x.1.continuous).continuousOn)
  set S₀ := ∑ i, |S i| + 1
  have hS₀ : 0 ≤ S₀ := by positivity
  have hyS : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, ‖(y k).1 (t, z) i‖ ≤ S₀ := fun k t ht i z => by
    have h1 : ‖x.1 (t, z) i‖ ≤ ∑ j, |S j| := ((hS i (t, z) ⟨ht, trivial⟩).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |S j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith [norm_le_norm_add_norm_sub' ((y k).1 (t, z) i) (x.1 (t, z) i), hy k t ht z i]
  set E := Real.exp δ
  obtain ⟨K, hK⟩ := exists_primitive_bound_two_centres hδ
    (show 0 ≤ C + (3 * Cv * S₀ + Cv) * E by positivity)
  obtain ⟨k, hk⟩ := exists_nat_ge K
  obtain ⟨s, hs⟩ := hvel k
  obtain ⟨ν, N, hν, hν0, hN, hNK, hle⟩ := hK s
  have hsum : ∀ t, C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)) ≤ ν t := fun t => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hle t)
    exact le_add_of_nonneg_right (by positivity)
  -- on the window the rate exceeds the bounds
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)) +
      (3 * Cv * S₀ + Cv) ≤ ν t := fun t ht => by
    refine le_trans ?_ (hle t)
    have h1 : 1 ≤ E * Real.exp (-δ * |t|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, abs_of_nonneg ht.1]
      nlinarith [ht.2]
    have h2 := Real.exp_pos (-δ * |t + s|)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * Cv * S₀ + Cv by positivity),
      mul_nonneg (mul_nonneg (show 0 ≤ 3 * Cv * S₀ + Cv by positivity) (Real.exp_pos δ).le) h2.le]
  have hwin : ∀ t, t ∉ Icc (0 : ℝ) 1 → pathVelocity e H.frame t = 0 := fun t ht =>
    frameVelocity_eq_zero_of_notMem H ht
  have hbig : K ≤ (φ k : ℝ) := hk.trans (Nat.cast_le.2 hφ.le_apply)
  have hVν : ∀ t z i j, |pathVelocity e H.frame t z i j| ≤ ν t := fun t z i j => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have h0 : 0 ≤ C * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)) := by positivity
      linarith [hVb t z i j, hin t ht, mul_nonneg (mul_nonneg zero_le_three hCv) hS₀]
    · simpa [hwin t ht] using hν0 t
  obtain ⟨t, i, z, h⟩ := hbad (φ k) (φ k + 1) ν N hν hν0 hN
    (fun t => ⟨(hNK t).1, (hNK t).2.trans hbig⟩) hVν
  refine h.not_ge ?_
  have hyA : pathForm (y (φ k)).1 t = A (φ k) t :=
    funext fun j => funext fun w => hAy (φ k) t w j
  rw [hyA]
  have hform := congrFun (congrFun (formVelocity_eq
    ((isPathSolution_homotopy H _ _ _).2 (hA (φ k)).1) t) i) z
  rw [Pi.add_apply, Pi.add_apply, ← sub_eq_iff_eq_add'] at hform
  rw [← hform]
  refine (norm_sub_le _ _).trans ?_
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hm : ‖matForm (pathVelocity e H.frame t) (A (φ k) t) i z‖ ≤ 3 * Cv * S₀ :=
      norm_matForm_apply_le hCv (fun x a j => hVb t x a j) (fun a x => by
        rw [← hAy]
        exact hyS (φ k) t ht a x) i z
    linarith [hs t i z, hin t ht]
  · rw [hwin t ht, show matForm (0 : M → Matrix (Fin 3) (Fin 3) ℝ) (A (φ k) t) i z = 0 by
      simp [matForm], norm_zero, add_zero]
    exact (hs t i z).trans (hsum t)

variable {f f' : Form M → ℝ}
  (hindex : ∀ g ∈ gaugeGroup M, ∀ w,
    H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
      IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1)

include hindex

/-- **Uniform nearness.**  Points of the moduli space near one of them on bounded times are near
it on all times. -/
theorem eventually_norm_sub_le_moduliSpace (x : moduliSpace H d d' a c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t z i, ‖y.1 (t, z) i - x.1 (t, z) i‖ ≤ ε := by
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨u, hbad, hu⟩ := exists_seq_near_moduliSpace x hne
  choose A g hg hA huA using fun n => (u n).2
  obtain ⟨B, g₀, hg₀, hB, hxB⟩ := x.2
  have hpt : ∀ t z i, Tendsto (fun n => A n t i z) atTop (𝓝 (B t i z)) := fun t z i => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun n => norm_nonneg _)
      ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
    filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
    rw [← huA, ← hxB]
    exact hu n t (abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))) z i
  have ha := rep_mem_criticalSet d a
  have hc := rep_mem_criticalSet d' c
  have hc₀ := isConnection_gaugeTransform e' hg₀ hc.1
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec A fun n => ⟨g n, hg n, hA n⟩
  have hline : ∀ n, H.IsFlowLine (d.rep a) (gaugeTransform e' (g (φ n)) (d'.rep c)) (A (φ n)) :=
    fun n => (hA _).1
  suffices ∃ ψ : ℕ → ℕ, ∀ᶠ n in atTop, ∀ t z i, ‖A (φ (ψ n)) t i z - B t i z‖ ≤ ε by
    obtain ⟨ψ, h⟩ := this
    obtain ⟨n, hn⟩ := h.exists
    exact hbad (φ (ψ n)) fun t z i => by rw [huA, hxB]; exact hn t z i
  rcases hC with hC | ⟨S, hS, hS', hC | hC⟩
  · obtain ⟨ψ, L, -, hψ, -, -, -, huni⟩ := exists_subseq_isFlowLine_of_decay H ha.1 hline hδ hC
    have huni0 : ∀ i, TendstoUniformly (fun n (p : ℝ × M) => A (φ (ψ n)) p.1 i p.2)
        (fun p => L p.1 i p.2) atTop := fun i => by
      simpa [OrientedFrame.iteratedDeriv] using huni 0 [] i
    refine ⟨ψ, (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (huni0 i) ε hε).mono
      fun n hn t z i => ?_⟩
    rw [tendsto_nhds_unique ((hpt t z i).comp (hφ.comp hψ).tendsto_atTop)
      ((huni0 i).tendsto_at (t, z)), ← dist_eq_norm, dist_comm]
    exact (hn i (t, z)).le
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', -, hclose⟩ :=
      exists_subseq_leftBroken_of_decay H ha.1 hline hS hS' hδ hC
    have hS2 := hS'.comp hψ.tendsto_atTop
    -- on bounded times the late piece is seen
    have hLB : L' = B := funext fun t => funext fun i => funext fun z => by
      refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
        ((hpt t z i).comp (hφ.comp hψ).tendsto_atTop)
      refine Metric.tendsto_nhds.2 fun r hr => ?_
      filter_upwards [hclose 0 [] (r / 2) (half_pos hr),
        hS2.eventually (eventually_ge_atTop (2 * (1 - t)))] with n hn hS
      have h := hn t i z
      simp only [Function.iterate_zero, id_eq, OrientedFrame.iteratedDeriv, List.foldr_nil] at h
      rw [preglue_of_ge _ _ _ _ (by simp only [Function.comp_apply] at hS; linarith),
        add_sub_cancel_right] at h
      rw [Real.dist_0_eq_abs, abs_norm]
      exact lt_of_le_of_lt h (half_lt_self hr)
    subst hLB
    obtain ⟨rfl, -⟩ := homotopy_ends_eq H hL' hB.1
    have hrest : ∀ t, L t = d.rep a := fun t => by
      by_contra hmove
      exact lt_irrefl _ (perturbedChernSimons_lt_of_ne_left hL ha.1 ha.1 ⟨t, hmove⟩)
    obtain rfl : L = fun _ => d.rep a := funext hrest
    refine ⟨ψ, ?_⟩
    filter_upwards [hclose 0 [] (ε / 2) (half_pos hε), eventually_jet_preglue_const_left ha.1
      hL'.2.1 hL'.2.2.2.1 hS2 0 [] (half_pos hε)] with n h₁ h₂ t z i
    have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₁ t i z) (h₂ t i z))
    simpa [OrientedFrame.iteratedDeriv] using h
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_rightBroken_of_decay H ha.1
        (fun n => isConnection_gaugeTransform e' (hg (φ n)) hc.1) hline hS hS' hδ hC
    have hS2 := hS'.comp hψ.tendsto_atTop
    have hLB : L = B := funext fun t => funext fun i => funext fun z => by
      refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
        ((hpt t z i).comp (hφ.comp hψ).tendsto_atTop)
      refine Metric.tendsto_nhds.2 fun r hr => ?_
      filter_upwards [hclose 0 [] (r / 2) (half_pos hr),
        hS2.eventually (eventually_ge_atTop (2 * (t + 1)))] with n hn hS
      have h := hn t i z
      simp only [Function.iterate_zero, id_eq, OrientedFrame.iteratedDeriv, List.foldr_nil] at h
      rw [preglue_of_le _ _ _ _ (by simp only [Function.comp_apply] at hS; linarith),
        sub_add_cancel] at h
      rw [Real.dist_0_eq_abs, abs_norm]
      exact lt_of_le_of_lt h (half_lt_self hr)
    subst hLB
    obtain ⟨k, hk, rfl⟩ :=
      exists_gauge_eq_of_tendstoUniformly hc.1 (fun n => hg (φ (ψ n))) hγ hend
    obtain ⟨-, rfl⟩ := homotopy_ends_eq H hL hB.1
    by_cases hmove : ∃ t, L' t ≠ gaugeTransform e' k (d'.rep c)
    · -- all late ends have one value of the functional
      obtain ⟨r, hr, heq⟩ := exists_radius_perturbedChernSimons_eq P' π'
      obtain ⟨n, hn⟩ :=
        (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hend i) r hr).exists
      have h₁ := perturbedChernSimons_lt_of_ne_right hL' hc₀
        (isConnection_gaugeTransform e' hk hc.1) hmove
      have h₂ := hindex _ (hg (φ (ψ n))) _ (hA _).1 (hA _)
      have h₃ := hindex g₀ hg₀ _ hB.1 hB
      rw [heq _ hc _ (hg (φ (ψ n))) _ hk fun i z => by
        rw [← dist_eq_norm, dist_comm]
        exact (hn i z).le] at h₂
      linarith
    push Not at hmove
    obtain rfl : L' = fun _ => gaugeTransform e' k (d'.rep c) := funext hmove
    have hk₀ : gaugeTransform e' k (d'.rep c) = gaugeTransform e' g₀ (d'.rep c) :=
      eq_of_isExpSmall_const (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hγ hc₀ hL'.2.2.2.1
    rw [hk₀] at hclose hγ
    refine ⟨ψ, ?_⟩
    filter_upwards [hclose 0 [] (ε / 2) (half_pos hε), eventually_jet_preglue_const_right hγ
      hL.2.1 hL.2.2.2.2 hS2 0 [] (half_pos hε)] with n h₁ h₂ t z i
    have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₁ t i z) (h₂ t i z))
    simpa [OrientedFrame.iteratedDeriv] using h

end FarTopology.InstantonClosed

end
