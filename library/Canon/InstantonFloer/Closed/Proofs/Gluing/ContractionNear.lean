/-
Converging points of one moduli space along a regular segment decay about one centre.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNearDecay

/-!
# Converging points along a regular segment

Points of a moduli space along a regular segment have value zero.  So a sequence of them that
converges to one of them does not break: a trajectory at one end would have no drop and be
constant.  Hence a subsequence converges with all derivatives, uniformly on the line, and decays
about one centre; in particular near points are uniformly near with all derivatives in the
manifold.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_decay_of_tendsto_segment`: converging points decay
  about one centre along subsequences.
* `FarTopology.InstantonClosed.eventually_iteratedDeriv_near_segment`: near points are uniformly
  near.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i) (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
  {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
    perturbedChernSimons P π q < perturbedChernSimons P π p →
      1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => ρ (s, t)) r = 0)
  (hleast : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    IsPathSolution e F (contractionGradient H K T c r) p q w →
      -1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}
  (hgood : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) → ∀ g ∈ gaugeGroup M, ∀ B,
    IsPathSolution e F (contractionGradient H K T c r) (d.rep a) (gaugeTransform e g (d.rep z))
        B →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) = 0 ∧ ∀ u ∈ sections e,
          pathLinearization e F (contractionGradient H K T c r) B u = 0 → u = 0)

include hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg hrest hleast hgood

/-- **Converging points decay about one centre along subsequences**, with uniform convergence of
all derivatives. -/
theorem exists_subseq_decay_of_tendsto_segment
    (x : parametrisedModuli H K T c (fun _ => F) d a z)
    (u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z) (hu : Tendsto u atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i y,
        ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i y => (u (φ n)).1.2 (t, y) i) t i) y‖ ≤
            C j w * Real.exp (-δ * |t|)) ∧
      ∀ j w i, TendstoUniformly
        (fun n (q : ℝ × M) => e.iteratedDeriv w
          (formVelocity^[j] (fun t i y => (u (φ n)).1.2 (t, y) i) q.1 i) q.2)
        (fun q => e.iteratedDeriv w
          (formVelocity^[j] (fun t i y => x.1.2 (t, y) i) q.1 i) q.2) atTop := by
  have hFs : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.2) p.2 i j := fun i j => by
    have hq : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : (ℝ × ℝ) × M => (p.1.2, p.2) :=
      ContMDiff.prodMk (f := fun p : (ℝ × ℝ) × M => p.1.2) (g := Prod.snd)
        (contDiff_snd.comp_contMDiff contMDiff_fst) contMDiff_snd
    simpa only [Function.comp_def] using (hF i j).comp hq
  have hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0 := fun r t ht => funext fun i => by
    rw [hc, hρout r t ht]; rfl
  have hgap := exists_gap_of_isGeneric P π hπ.2
  have ha := isConnection_rep d a
  have hz := isConnection_rep d z
  obtain ⟨hx, B₀, g₀, hg₀, hsol₀, hker₀, hB₀⟩ := x.2
  obtain rfl : B₀ = fun t i y => x.1.2 (t, y) i :=
    funext fun t => funext fun i => funext fun y => (hB₀ t y i).symm
  have hval := (continuous_subtype_val.tendsto x).comp hu
  have hrx : Tendsto (fun n => (u n).1.1) atTop (𝓝 x.1.1) := (continuous_fst.tendsto _).comp hval
  have hpt : ∀ (t : ℝ) (y : M) (i : Fin 3),
      Tendsto (fun n => (u n).1.2 (t, y) i) atTop (𝓝 (x.1.2 (t, y) i)) := fun t y i =>
    ((continuous_apply i).tendsto _).comp (((continuous_eval_const (t, y)).tendsto _).comp
      ((continuous_snd.tendsto _).comp hval))
  choose B g hg hsol hker hB using fun n => (u n).2.2
  obtain rfl : B = fun n t i y => (u n).1.2 (t, y) i :=
    funext fun n => funext fun t => funext fun i => funext fun y => (hB n t y i).symm
  have hval0 : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ∀ {k : M → ℍ[ℝ]}, k ∈ gaugeGroup M →
      ∀ {B : ℝ → Form M}, IsPathSolution e F (contractionGradient H K T c r) (d.rep a)
        (gaugeTransform e k (d.rep z)) B →
      (∃ (τ₀ : ℝ) (v : PairPath M), v ∈ sections e ∧ (τ₀ ≠ 0 ∨ v ≠ 0) ∧
        parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r B τ₀ v = 0 ∧
        ∀ τ, ∀ u ∈ sections e,
          parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) r B τ u = 0 →
            ∃ s : ℝ, τ = s * τ₀ ∧ u = s • v) →
      pathValue P π f (d.rep a) (gaugeTransform e k (d.rep z)) = 0 := fun hr k hk _ hB hl =>
    (line_iff_pathValue_eq_zero hF hT hρ hc hρout hFe hB hδ hM hπ.1 hadd
      ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
      ⟨gaugeTransform_mem_criticalSet P π hk (rep_mem_criticalSet d z),
        isIrreducible_gaugeTransform (isIrreducible_rep d z) hk⟩ hreg hrest hr
      fun hmid => hgood _ hr hmid k hk _ hB).1 hl
  suffices ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℝ → Form M, ∀ j w i, TendstoUniformly
      (fun n (q : ℝ × M) => e.iteratedDeriv w
        (formVelocity^[j] (fun t i y => (u (φ n)).1.2 (t, y) i) q.1 i) q.2)
      (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop by
    obtain ⟨φ, hφ, L, huni⟩ := this
    obtain rfl : L = fun t i y => x.1.2 (t, y) i := funext fun t => funext fun i => funext fun y =>
      tendsto_nhds_unique ((huni 0 [] i).tendsto_at (t, y)) ((hpt t y i).comp hφ.tendsto_atTop)
    obtain ⟨C₀, hC₀, hgap₀⟩ := hgap _ (rep_mem_criticalSet d a)
    obtain ⟨C₁, hC₁, hgap₁⟩ := hgap _ (rep_mem_criticalSet d z)
    obtain ⟨δ', hδ', C, hC⟩ := exists_decay_of_jets (F := fun _ => F) hFs (zero_le_one.trans hT)
      (fun _ t ht => hFe t ht) hcT hC₀ hgap₀ hC₁ hgap₁
      (fun n => Ioo_subset_Icc_self (u (φ n)).2.1) (fun n => hg (φ n)) (fun n => hsol (φ n)) ha
      (isConnection_gaugeTransform e hg₀ hz) hsol₀ huni
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    exact ⟨fun n => φ (N + n), fun _ _ h => hφ (Nat.add_lt_add_left h N),
      ⟨δ', hδ', C, fun n => hN _ (Nat.le_add_right N n)⟩, fun j w i =>
        Metric.tendstoUniformly_iff.2 fun ε hε =>
          (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id).eventually
            (Metric.tendstoUniformly_iff.1 (huni j w i) ε hε)⟩
  obtain ⟨φ, hφ, δ', hδ', C, hC⟩ :=
    exists_subseq_decay_segment hF hT hρ hc hρout hFe hδ hM hπ hadd hinv hone hreg hrest hleast u
  have hlim := hrx.comp hφ.tendsto_atTop
  have hsol' := fun n => hsol (φ n)
  rcases hC with hC | ⟨S, hS, hS', hC | hC⟩
  · obtain ⟨ψ, L, -, hψ, -, -, -, huni⟩ := exists_subseq_isPathSolution_of_decay H K
      (F := fun _ => F) hFs hρ.continuous hc hlim ha hsol' hδ' hC
    exact ⟨φ ∘ ψ, hφ.comp hψ, L, huni⟩
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', -, hclose⟩ :=
      exists_subseq_contraction_leftBroken_of_decay H K (F := fun _ => F) hFs hρ.continuous hc
        (zero_le_one.trans hT) (fun _ t ht => hFe t ht) hcT hlim ha hsol' hS hS' hδ' hC
    have hS₂ : Tendsto (fun n => S (ψ n) / 2) atTop atTop :=
      (hS'.comp hψ.tendsto_atTop).atTop_div_const two_pos
    have heq : ∀ t i y, x.1.2 (t, y) i = L' t i y := fun t i y => by
      refine tendsto_nhds_unique ((hpt t y i).comp (hφ.comp hψ).tendsto_atTop)
        (Metric.tendsto_nhds.2 fun ε hε => ?_)
      filter_upwards [hclose 0 [] (ε / 2) (half_pos hε), hS₂.eventually_ge_atTop (1 - t)]
        with n hn ht
      have h : ‖(u (φ (ψ n))).1.2 (t, y) i -
          preglue η L L' (S (ψ n) / 2) (t + S (ψ n) / 2) i y‖ ≤ ε / 2 := hn t i y
      rw [preglue_of_ge _ _ _ _ (by linarith), add_sub_cancel_right] at h
      rw [dist_eq_norm]
      exact lt_of_le_of_lt h (half_lt_self hε)
    obtain rfl : η = d.rep a := funext fun i => funext fun y => tendsto_nhds_unique
      (tendsto_form_of_isExpSmall hL'.1 hη.1 (S := Iic (0 : ℝ)) (s := id) (l := atBot)
        (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hL'.2.2.2.1 i y)
      ((tendsto_form_of_isExpSmall hsol₀.1 ha (S := Iic (0 : ℝ)) (s := id) (l := atBot)
        (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hsol₀.2.2.2.1 i y).congr fun t => heq t i y)
    obtain rfl : L = fun _ => d.rep a :=
      funext (eq_left_of_perturbedChernSimons_eq hL ha ha rfl)
    refine ⟨φ ∘ ψ, hφ.comp hψ, L', fun j w i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
    filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_left ha
      hL'.2.1 hL'.2.2.2.1 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)] with n h₁ h₂
      p
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_contraction_rightBroken_of_decay H K (F := fun _ => F) hFs hρ.continuous hc
        (zero_le_one.trans hT) (fun _ t ht => hFe t ht) hcT hlim ha hsol' hS hS' hδ'
        (fun n => isConnection_gaugeTransform e (hg _) hz) hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hz (fun n => hg _) hγ hend
    have hS₂ : Tendsto (fun n => S (ψ n) / 2) atTop atTop :=
      (hS'.comp hψ.tendsto_atTop).atTop_div_const two_pos
    have heq : ∀ t i y, x.1.2 (t, y) i = L t i y := fun t i y => by
      refine tendsto_nhds_unique ((hpt t y i).comp (hφ.comp hψ).tendsto_atTop)
        (Metric.tendsto_nhds.2 fun ε hε => ?_)
      filter_upwards [hclose 0 [] (ε / 2) (half_pos hε), hS₂.eventually_ge_atTop (t + 1)]
        with n hn ht
      have h : ‖(u (φ (ψ n))).1.2 (t, y) i -
          preglue η L L' (S (ψ n) / 2) (t - S (ψ n) / 2) i y‖ ≤ ε / 2 := hn t i y
      rw [preglue_of_le _ _ _ _ (by linarith), sub_add_cancel] at h
      rw [dist_eq_norm]
      exact lt_of_le_of_lt h (half_lt_self hε)
    obtain rfl : η = gaugeTransform e g₀ (d.rep z) := funext fun i => funext fun y =>
      tendsto_nhds_unique
        (tendsto_form_of_isExpSmall hL.1 hη.1 (S := Ici (0 : ℝ)) (s := id) (l := atTop)
          (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hL.2.2.2.2 i y)
        ((tendsto_form_of_isExpSmall hsol₀.1 (isConnection_gaugeTransform e hg₀ hz)
          (S := Ici (0 : ℝ)) (s := id) (l := atTop) (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
          hsol₀.2.2.2.2 i y).congr fun t => heq t i y)
    obtain ⟨ε₀, hε₀, hCS⟩ := exists_radius_perturbedChernSimons_eq P π
    obtain ⟨n, hn⟩ :=
      (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hend i) ε₀ hε₀).exists
    have hcs : perturbedChernSimons P π (gaugeTransform e k (d.rep z)) =
        perturbedChernSimons P π (gaugeTransform e g₀ (d.rep z)) := by
      have h₀ := hval0 hx hg₀ hsol₀ hker₀
      have h₁ := hval0 (u (φ (ψ n))).2.1 (hg _) (hsol' (ψ n)) (hker _)
      rw [hCS _ (rep_mem_criticalSet d z) _ hk _ (hg (φ (ψ n))) fun i y => by
        rw [← dist_eq_norm]; exact (hn i y).le]
      simp only [pathValue, hinv _ hg₀ _ hz, hinv _ (hg (φ (ψ n))) _ hz] at h₀ h₁
      linarith
    have hconst := eq_left_of_perturbedChernSimons_eq hL' (isConnection_gaugeTransform e hg₀ hz)
      (isConnection_gaugeTransform e hk hz) hcs.symm
    obtain rfl : L' = fun _ => gaugeTransform e g₀ (d.rep z) := funext hconst
    refine ⟨φ ∘ ψ, hφ.comp hψ, L, fun j w i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
    filter_upwards [hclose j w (ε / 3) (by linarith),
      eventually_jet_preglue_const_right (isConnection_gaugeTransform e hg₀ hz)
      hL.2.1 hL.2.2.2.2 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)] with n h₁ h₂
      p
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)

/-- **Near points are uniformly near with all derivatives in the manifold.** -/
theorem eventually_iteratedDeriv_near_segment
    (x : parametrisedModuli H K T c (fun _ => F) d a z) (w : List (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t i p, ‖e.iteratedDeriv w (pathForm y.1.2 t i) p -
      e.iteratedDeriv w (pathForm x.1.2 t i) p‖ ≤ ε := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  by_contra hne
  have hfreq := fun n => ((not_eventually.1 hne).and_eventually (hB.mem n)).exists
  choose u hu hmem using hfreq
  obtain ⟨φ, -, -, huni⟩ := exists_subseq_decay_of_tendsto_segment hF hT hρ hc hρout hFe hδ hM hπ
    hadd hinv hone hreg hrest hleast hgood x u (hB.tendsto hmem)
  obtain ⟨n, hn⟩ :=
    (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (huni 0 w i) ε hε).exists
  refine hu (φ n) fun t i p => ?_
  have h := hn i (t, p)
  rw [dist_eq_norm, norm_sub_rev] at h
  exact h.le

end FarTopology.InstantonClosed

end
