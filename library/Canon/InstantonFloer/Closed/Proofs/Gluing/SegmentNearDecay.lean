/-
Points converging in the moduli space of a contraction decay uniformly along subsequences.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionDecay
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionSequences

/-!
# Decay near a point of the moduli space of a contraction

Points of the moduli space of a contraction that converge to a point of it do not break: their
subsequences with decay about two centres are either out on the half-lines, which leave the
compact sets, or next to a trajectory at rest.  So a subsequence converges with all derivatives,
uniformly on the line, and then its velocities are small far out and decay with all derivatives at
one rate about one centre.

## Main results

* `FarTopology.InstantonClosed.exists_decay_of_jets`: solutions converging with all derivatives
  decay uniformly.
* `FarTopology.InstantonClosed.exists_subseq_decay_of_tendsto`: convergence in the moduli space
  gives both.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o} {d : OrientationData P π}
  {a z : IrreducibleCriticalClass P π}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  (hT : 0 ≤ T) (hFT : ∀ r t, T + 1 ≤ |t| → F r t = e) (hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0)
  {C₀ C₁ : ℝ} (hC₀ : 0 < C₀)
  (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
    C₀ * ∫ x, pairInner (hessian P π (d.rep a) u) (hessian P π (d.rep a) u) x
      ∂Manifold.frameVolume e.toFun)
  (hC₁ : 0 < C₁)
  (hgap' : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
    C₁ * ∫ x, pairInner (hessian P π (d.rep z) u) (hessian P π (d.rep z) u) x
      ∂Manifold.frameVolume e.toFun)

include hF hT hFT hcT hC₀ hgap hC₁ hgap'

/-- **Solutions converging with all derivatives decay uniformly.**  Solutions along a contraction
between two classes which converge with all derivatives, uniformly on the line, to a solution have
velocities which decay with all derivatives at one rate in the end. -/
theorem exists_decay_of_jets {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) {g : ℕ → M → ℍ[ℝ]}
    (hg : ∀ n, g n ∈ gaugeGroup M) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, IsPathSolution e (F (r n)) (contractionGradient H K T c (r n)) (d.rep a)
      (gaugeTransform e (g n) (d.rep z)) (A n))
    {F₀ : ℝ → OrientedFrame o} {G₀ : ℝ → Form M → Form M} {α β : Form M} {L : ℝ → Form M}
    (hα : IsConnection α) (hβ : IsConnection β) (hL : IsPathSolution e F₀ G₀ α β L)
    (huni : ∀ j w i, TendstoUniformly
      (fun n (q : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) q.1 i) q.2)
      (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop) :
    ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ n in atTop, ∀ j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|) := by
  have hz := isConnection_rep d z
  have hβn : ∀ n, IsConnection (gaugeTransform e (g n) (d.rep z)) :=
    fun n => isConnection_gaugeTransform e (hg n) hz
  -- bounds of all derivatives, uniform in the solutions
  have hbd : ∀ j w, ∃ R, 0 ≤ R ∧ ∀ n t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x‖ ≤ R := by
    intro j w
    choose R hR using fun n => exists_jet_bound_isEndPath
      ⟨(hA n).1, (hA n).2.1, (hA n).2.2.2⟩ (isConnection_rep d a) (hβn n) j w
    obtain ⟨R', hR'⟩ := exists_jet_bound_isEndPath (e := e) ⟨hL.1, hL.2.1, hL.2.2.2⟩ hα hβ j w
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (huni j w i) 1 one_pos)
    refine ⟨|R'| + 1 + ∑ n ∈ Finset.range N, |R n|,
      add_nonneg (by positivity) (Finset.sum_nonneg fun n _ => abs_nonneg _), fun n t i x => ?_⟩
    rcases le_or_gt N n with hn | hn
    · have h := hN n hn i (t, x)
      rw [dist_eq_norm] at h
      linarith [norm_le_norm_add_norm_sub (e.iteratedDeriv w (formVelocity^[j] L t i) x)
        (e.iteratedDeriv w (formVelocity^[j] (A n) t i) x), (hR' t i x).trans (le_abs_self R'),
        Finset.sum_nonneg (s := Finset.range N) fun n _ => abs_nonneg (R n)]
    · linarith [(hR n t i x).trans (le_abs_self _), abs_nonneg R',
        Finset.single_le_sum (f := fun n => |R n|) (fun n _ => abs_nonneg _)
          (Finset.mem_range.2 hn)]
  choose R hR0 hR using hbd
  -- the same in the fixed frame
  have hsym : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => symmMatrix e (F p.1.1) p.1.2 p.2 a b := fun a b =>
    (SeibergWitten.contMDiff_inv_frameMatrix_family
      (e' := fun q : ℝ × ℝ => (F q.1 q.2).toFun) e.isFrame (fun q => (F q.1 q.2).isFrame) hF
      a b).congr fun p =>
        (congrFun (congrFun (congrFun (inv_transition e (F p.1.1 p.1.2)) p.2) a) b).symm
  choose Km hKm hKm' using fun p : ℕ × ℕ =>
    exists_norm_iteratedDeriv_velocity_matForm_le e (J := Icc (0 : ℝ) 1) isCompact_Icc
      (isCompact_Icc (a := -(T + 1)) (b := T + 1)) p.2 p.1 (fun q => symmMatrix e (F q)) hsym
  set S := fun (k : ℕ) (w : List (Fin 3)) =>
    ∑ p ∈ Finset.range (k + 1) ×ˢ (List.finite_length_le (Fin 3) w.length).toFinset, |R p.1 p.2|
  have hsm : ∀ n, IsSmoothFramePath e (F (r n)) := fun n => isSmoothFramePath_of_smooth fun a b =>
    isSmoothFamily_member (F := fun q s y => e.transition (F q s) y a b) (hF a b) (r n)
  have hjets : ∀ n t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun q => gaugeTransform e h (fixedComponents e (F (r n)) (A n) q)) s i)
        x‖ ≤ R k u + Km (k, u.length) * S k u := fun n t => by
    refine ⟨fun _ => 1, ⟨contMDiff_const, fun _ => norm_one⟩, fun s _ k u i x => ?_⟩
    simp only [gaugeTransform_const_one]
    rcases le_or_gt |s| (T + 1) with hs | hs
    · refine (hKm' (k, u.length) _ (hr n) (A n) (hA n).2.1 s (abs_le.1 hs) (S k u)
        (fun l hl v hv b y => ((hR l v n s b y).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun p : ℕ × List (Fin 3) => |R p.1 p.2|)
            (fun p _ => abs_nonneg _) (a := (l, v)) (Finset.mem_product.2
              ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hl),
                (List.finite_length_le (Fin 3) u.length).mem_toFinset.2 hv⟩)))
        u le_rfl i x).trans (le_add_of_nonneg_left (hR0 k u))
    · have hev : ∀ᶠ q in 𝓝 s, fixedComponents e (F (r n)) (A n) q = A n q :=
        Filter.mem_of_superset
          ((isOpen_lt continuous_const continuous_abs).mem_nhds (show T + 1 < |s| from hs))
          fun q (hq : T + 1 < |q|) => by
            rw [mem_ofPred_eq, fixedComponents, symmMatrix, hFT _ q hq.le, transition_self_eq_one,
              matForm_one]
      rw [(eventually_formVelocity_iterate_eq hev k).self_of_nhds]
      exact (hR k u n s i x).trans (le_add_of_nonneg_right
        (mul_nonneg (hKm _) (Finset.sum_nonneg fun p _ => abs_nonneg _)))
  -- small velocity far out
  obtain ⟨κ, hκ, D, -, hD⟩ :=
    exists_norm_velocity_isEndPath_le (e := e) (α := α) (β := β) ⟨hL.1, hL.2.1, hL.2.2.2⟩
  refine exists_uniform_decay_of_velocity_small (P := P) (P' := P) hF isCompact_Icc hr
    (R₀ := T + 1) (by linarith) (fun n t ht => hFT _ t (le_abs.2 (Or.inr (by linarith))))
    (fun n t ht => hFT _ t (le_abs.2 (Or.inl ht.le))) (isConnection_rep d a) hz hC₀ hgap hC₁
    hgap' hg (fun n => isEndedSolution_of_isPathSolution H K hT hFT hcT (hA n)) hjets
    fun ε hε => ?_
  have hlim : Tendsto (fun s : ℝ => D * Real.exp (-κ * s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ))).const_mul D
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hlim.eventually_le_const (half_pos hε))
  refine ⟨max T₁ (T + 2), ?_⟩
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformly_iff.1 (huni 1 [] i) (ε / 2) (half_pos hε)] with n hn
  have hnear : ∀ t i x, T₁ ≤ |t| → ‖formVelocity (A n) t i x‖ ≤ ε := fun t i x h => by
    have h' : dist (formVelocity L t i x) (formVelocity (A n) t i x) < ε / 2 := hn i (t, x)
    rw [dist_eq_norm] at h'
    linarith [norm_le_norm_add_norm_sub (formVelocity L t i x) (formVelocity (A n) t i x),
      (hD t i x).trans (hT₁ _ h)]
  have hsol := isEndedSolution_of_isPathSolution H K hT hFT hcT (hA n)
  have hb₁ := le_max_left T₁ (T + 2)
  have hb₂ := le_max_right T₁ (T + 2)
  refine ⟨fun t ht i x => ?_, fun t ht i x => ?_⟩
  · rw [← hsol.flow_left t (by linarith)]
    exact hnear t i x (le_abs.2 (Or.inr (by linarith)))
  · rw [← hsol.flow_right t (by linarith)]
    exact hnear t i x (le_abs.2 (Or.inl (by linarith)))

/-- **Convergence in the moduli space is uniform with all derivatives along a subsequence, whose
velocities decay about one centre**, when subsequences decay about one or two centres and what
breaks against a moving trajectory lies far out on finitely many half-lines which leave the
compact sets. -/
theorem exists_subseq_decay_of_tendsto {ρ : ℝ × ℝ → P.Element} (hρ : Continuous ρ)
    (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)
    {ι : Type*} [Finite ι] (f : ι → ℝ → parametrisedModuli H K T c F d a z) (T₀ : ℝ)
    (hleave : ∀ i, ∀ S, IsCompact S → ∀ᶠ τ in atTop, f i τ ∉ S)
    (hdec : ∀ u : ℕ → parametrisedModuli H K T c F d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ((∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
          ∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
    (hleft : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L t ≠ d.rep a) → IsFlowLine P π (d.rep a) η L →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) η
        (gaugeTransform e g (d.rep z)) L' →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) t i) x -
          e.iteratedDeriv w (formVelocity^[j]
            (fun s => preglue η L L' (S n / 2) (s + S n / 2)) t i) x‖ ≤ ε) →
      ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ)
    (hright : ∀ (u : ℕ → parametrisedModuli H K T c F d a z) (S : ℕ → ℝ) (L L' : ℝ → Form M),
      ∀ r₀ ∈ Ioo (0 : ℝ) 1, ∀ η ∈ criticalSet P π, ∀ g ∈ gaugeGroup M,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) → Tendsto S atTop atTop →
      (∃ t, L' t ≠ gaugeTransform e g (d.rep z)) →
      IsPathSolution e (F r₀) (contractionGradient H K T c r₀) (d.rep a) η L →
      IsFlowLine P π η (gaugeTransform e g (d.rep z)) L' →
      (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w
        (formVelocity^[j] (fun t i x => (u n).1.2 (t, x) i) t i) x -
          e.iteratedDeriv w (formVelocity^[j]
            (fun s => preglue η L L' (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
      ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u n ∈ ⋃ i, f i '' Ioi τ)
    {u : ℕ → parametrisedModuli H K T c F d a z} {x : parametrisedModuli H K T c F d a z}
    (hu : Tendsto u atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i y,
        ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i y => (u (φ n)).1.2 (t, y) i) t i) y‖ ≤
            C j w * Real.exp (-δ * |t|)) ∧
      ∀ j w i, TendstoUniformly
        (fun n (q : ℝ × M) => e.iteratedDeriv w
          (formVelocity^[j] (fun t i y => (u (φ n)).1.2 (t, y) i) q.1 i) q.2)
        (fun q => e.iteratedDeriv w
          (formVelocity^[j] (fun t i y => x.1.2 (t, y) i) q.1 i) q.2) atTop := by
  obtain ⟨hx, B₀, g₀, hg₀, hsol₀, -, hB₀⟩ := x.2
  obtain rfl : B₀ = fun t i y => x.1.2 (t, y) i :=
    funext fun t => funext fun i => funext fun y => (hB₀ t y i).symm
  have hval := (continuous_subtype_val.tendsto x).comp hu
  have hrx : Tendsto (fun n => (u n).1.1) atTop (𝓝 x.1.1) := (continuous_fst.tendsto _).comp hval
  choose B g hg hsol _ hB using fun n => (u n).2.2
  obtain rfl : B = fun n t i y => (u n).1.2 (t, y) i :=
    funext fun n => funext fun t => funext fun i => funext fun y => (hB n t y i).symm
  have ha := isConnection_rep d a
  have hz := isConnection_rep d z
  suffices ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℝ → Form M, ∀ j w i, TendstoUniformly
      (fun n (q : ℝ × M) => e.iteratedDeriv w
        (formVelocity^[j] (fun t i y => (u (φ n)).1.2 (t, y) i) q.1 i) q.2)
      (fun q => e.iteratedDeriv w (formVelocity^[j] L q.1 i) q.2) atTop by
    obtain ⟨φ, hφ, L, huni⟩ := this
    obtain rfl : L = fun t i y => x.1.2 (t, y) i := funext fun t => funext fun i => funext fun y =>
      tendsto_nhds_unique ((huni 0 [] i).tendsto_at (t, y))
        (((continuous_apply i).tendsto _).comp (((continuous_eval_const (t, y)).tendsto _).comp
          ((continuous_snd.tendsto _).comp (hval.comp hφ.tendsto_atTop))))
    obtain ⟨δ, hδ, C, hC⟩ := exists_decay_of_jets hF hT hFT hcT hC₀ hgap hC₁ hgap'
      (fun n => Ioo_subset_Icc_self (u (φ n)).2.1) (fun n => hg (φ n)) (fun n => hsol (φ n)) ha
      (isConnection_gaugeTransform e hg₀ hz) hsol₀ huni
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC
    exact ⟨fun n => φ (N + n), fun _ _ h => hφ (Nat.add_lt_add_left h N),
      ⟨δ, hδ, C, fun n => hN _ (Nat.le_add_right N n)⟩, fun j w i => Metric.tendstoUniformly_iff.2
        fun ε hε => (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id).eventually
          (Metric.tendstoUniformly_iff.1 (huni j w i) ε hε)⟩
  -- the half-lines leave the sequence with its limit
  have hout : ∀ {φ : ℕ → ℕ}, StrictMono φ →
      ¬ ∀ τ, T₀ ≤ τ → ∀ᶠ n in atTop, u (φ n) ∈ ⋃ i, f i '' Ioi τ := by
    intro φ hφ hmem
    obtain ⟨τ₁, hτ₁⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
      hleave i _ (hu.comp hφ.tendsto_atTop).isCompact_insert_range)
    obtain ⟨n, hn⟩ := (hmem _ (le_max_left T₀ τ₁)).exists
    obtain ⟨i, τ, hτ, hτu⟩ := mem_iUnion.1 hn
    exact hτ₁ τ ((le_max_right T₀ τ₁).trans (le_of_lt hτ)) i
      (hτu ▸ Or.inr ⟨n, rfl⟩)
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec u x.1.1 hx hrx
  have hlim := hrx.comp hφ.tendsto_atTop
  have hsol' := fun n => hsol (φ n)
  rcases hC with hC | ⟨S, hS, hS', hC | hC⟩
  · obtain ⟨ψ, L, -, hψ, -, -, -, huni⟩ :=
      exists_subseq_isPathSolution_of_decay H K hF hρ hc hlim ha hsol' hδ hC
    exact ⟨φ ∘ ψ, hφ.comp hψ, L, huni⟩
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_contraction_leftBroken_of_decay H K hF hρ hc hT hFT hcT hlim ha hsol' hS hS'
        hδ hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hz (fun n => hg _) hγ hend
    by_cases hmove : ∃ t, L t ≠ d.rep a
    · exact absurd (hleft (fun n => u (φ (ψ n))) (fun n => S (ψ n)) L L' x.1.1 hx η hη k hk
        (hlim.comp hψ.tendsto_atTop) (hS'.comp hψ.tendsto_atTop) hmove hL hL' hclose)
        (hout (hφ.comp hψ))
    push Not at hmove
    obtain rfl : L = fun _ => d.rep a := funext hmove
    obtain rfl : d.rep a = η :=
      eq_of_isExpSmall_const (Ici_mem_atTop 0) tendsto_abs_atTop_atTop ha hη.1 hL.2.2.2.2
    refine ⟨φ ∘ ψ, hφ.comp hψ, L', fun j w i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
    filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_left ha
      hL'.2.1 hL'.2.2.2.1 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)] with n h₁ h₂
      p
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)
  · obtain ⟨ψ, L, L', η, γ, hψ, hη, hγ, hL, hL', hend, hclose⟩ :=
      exists_subseq_contraction_rightBroken_of_decay H K hF hρ hc hT hFT hcT hlim ha hsol' hS hS'
        hδ (fun n => isConnection_gaugeTransform e (hg _) hz) hC
    obtain ⟨k, hk, rfl⟩ := exists_gauge_eq_of_tendstoUniformly hz (fun n => hg _) hγ hend
    by_cases hmove : ∃ t, L' t ≠ gaugeTransform e k (d.rep z)
    · exact absurd (hright (fun n => u (φ (ψ n))) (fun n => S (ψ n)) L L' x.1.1 hx η hη k hk
        (hlim.comp hψ.tendsto_atTop) (hS'.comp hψ.tendsto_atTop) hmove hL hL' hclose)
        (hout (hφ.comp hψ))
    push Not at hmove
    obtain rfl : L' = fun _ => gaugeTransform e k (d.rep z) := funext hmove
    obtain rfl : gaugeTransform e k (d.rep z) = η :=
      eq_of_isExpSmall_const (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hγ hη.1 hL'.2.2.2.1
    refine ⟨φ ∘ ψ, hφ.comp hψ, L, fun j w i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
    filter_upwards [hclose j w (ε / 3) (by linarith), eventually_jet_preglue_const_right hγ
      hL.2.1 hL.2.2.2.2 (hS'.comp hψ.tendsto_atTop) j w (show 0 < ε / 3 by linarith)] with n h₁ h₂
      p
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h₁ p.1 i p.2) (h₂ p.1 i p.2))) (by linarith)

end FarTopology.InstantonClosed

end
