/-
The sign of a border along solutions with a moving parameter and a moving end.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# A moving parameter and a moving end

Let operators depend on a parameter.  Where solutions at parameters tending to `r₀` are near two
pieces with ends tending to the end of the second, continuing them by short paths back to this
end and moving the parameter to `r₀` joins them to paths with fixed ends near the pieces, along
segments of which borders frame.  So such borders have along the solutions the sign they have at
`r₀` along the spliced paths.

* `FarTopology.InstantonClosed.eventually_isPathSign_parameter_moved_end`: the sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}
  {Φ : ℝ → ℝ → Form M → Pair M → Pair M} (hS : HasSwitchTheory P π)
  (hsw : HasMovingSwitchTheory P π P π Φ) (d : OrientationData P π)
  {α η γ : Form M} {fα : Border (PairPath M) (PairPath M)} (hα : IsEndFraming P π α fα)
  (hγ : γ ∈ criticalSet P π) (hγi : IsIrreducible e γ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hzero : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ C, IsEndPath e p q C →
    (∀ t i x, ‖C t i x - γ i x‖ ≤ ε₀) →
      ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (C t)) c)
  {A B : ℝ → Form M} {E G : ℝ → ℝ → Form M} {q : ℝ → Form M} {a b r : ℝ → ℝ} {r₀ : ℝ}
  {x : ℝ → Border (PairPath M) (PairPath M)}

include hS hsw hα hγ hγi hε₀ hzero in
omit [ConnectedSpace M] in
/-- **The sign with a moving parameter and a moving end.**  The paths `E T` are near the two
pieces with ends `q T` tending to `γ` and parameters `r T` tending to `r₀`; the borders `x T`
frame along every family with the end `γ` near the pieces at parameters tending to `r₀`.  Then,
where they frame along `E T` at `r T`, they have there the sign they have along `G T` at
`r₀`. -/
theorem eventually_isPathSign_parameter_moved_end
    (hspl' : ∀ᶠ s in 𝓝 r₀, HasSplicedSwitchTheory P π P π P π (Φ s) (fun _ => hessian P π)
      (fun _ => Φ s) (-1))
    (hη : IsConnection η) (hB : IsEndPath e η γ B) (hr : Tendsto r atTop (𝓝 r₀))
    (hq : ∀ᶠ T in atTop, ∃ k ∈ gaugeGroup M, q T = gaugeTransform e k γ ∧
      IsEndPath e α (q T) (E T))
    (hqn : ∀ ε > 0, ∀ᶠ T in atTop, ∀ i y, ‖q T i y - γ i y‖ ≤ ε)
    (hnear : IsNearPieces e atTop a b A B E) (hGe : ∀ T, IsEndPath e α γ (G T))
    (hGn : IsNearPieces e atTop a b A B G)
    (hframe : ∀ (p : ℝ → ℝ → Form M) (s : ℝ → ℝ), (∀ᶠ T in atTop, IsEndPath e α γ (p T)) →
      IsNearPieces e atTop a b A B p → Tendsto s atTop (𝓝 r₀) →
        ∀ᶠ T in atTop, IsPathFraming e (fun t => Φ (s T) t (p T t)) (x T))
    {ρ : ℤ} (hkey : ∀ᶠ T in atTop,
      IsPathSign e (fun t => Φ r₀ t (G T t)) (x T) fα (pointFraming d γ) ρ) :
    ∀ᶠ T in atTop, IsPathFraming e (fun t => Φ (r T) t (E T t)) (x T) →
      IsPathSign e (fun t => Φ (r T) t (E T t)) (x T) fα (pointFraming d (q T)) ρ := by
  have hαc : IsConnection α := hα.1.1
  have hf₀ := isEndFraming_pointFraming d hγ hγi
  obtain ⟨δ, hδ, -, hcont⟩ :=
    exists_radius_eventually_isPathSign_splice hS d hγ hγi hzero hε₀
  have hqc : ∀ᶠ T in atTop, IsConnection (q T) ∧ IsEndPath e α (q T) (E T) :=
    hq.mono fun T ⟨k, hk, hqk, hE⟩ =>
      ⟨hqk ▸ (gaugeTransform_mem_criticalSet P π hk hγ).1, hE⟩
  set W : (ℝ → ℝ) → ℝ → ℝ → Form M := fun S T t => preglue (q T) (E T)
    (fun u => preglue γ (fun _ => q T) (fun _ => γ) 0 u) (S T) (t - S T) with hWd
  -- continue far enough
  have hgood : ∀ᶠ T in atTop, IsPathFraming e (fun t => Φ (r T) t (E T t)) (x T) →
      ∀ᶠ S : ℝ in atTop, ∀ σ,
      IsPathSign e (fun t => Φ (r T) t (E T t)) (x T) fα (pointFraming d (q T)) σ →
      IsPathSign e (fun t => Φ (r T) t (W (fun _ => S) T t))
        (x T) fα (pointFraming d γ) σ := by
    filter_upwards [hq, hqn δ hδ, hr.eventually hspl'] with T ⟨k, hk, hqk, hE⟩ hn hspl hx
    simp only [hWd]
    rw [hqk] at hn hE ⊢
    have hswE := hsw.switchable (r T) _ _ _ _ _ hα (isEndFraming_pointFraming d
      (gaugeTransform_mem_criticalSet P π hk hγ) (isIrreducible_gaugeTransform hγi hk)) hE
    obtain ⟨σ₀, hσ₀u, hσ₀⟩ := hswE.exists_isPathSign hx
    obtain ⟨bc, hm, hn', hev⟩ := hcont (Φ (r T)) hspl α fα k (E T) hα hk hE hn (x T) σ₀ hx hσ₀ hσ₀u
    filter_upwards [hev] with S ⟨_, _, hS⟩ σ hσ
    obtain rfl := hswE.isPathSign_unique hx hσ₀ hσ
    simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, neg_add_cancel, gluedBorder,
      transport_shift_zero] at hS
    rwa [append_of_level_zero (by obtain ⟨m, n, ψ, Q, N⟩ := bc; exact hm)
      (by obtain ⟨m, n, ψ, Q, N⟩ := bc; exact hn')] at hS
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hgood
  have hS₀ : ∀ T, ∃ S, |a T| + |b T| + |T| ≤ S ∧ (T₁ ≤ T →
      IsPathFraming e (fun t => Φ (r T) t (E T t)) (x T) → ∀ σ,
      IsPathSign e (fun t => Φ (r T) t (E T t)) (x T) fα (pointFraming d (q T)) σ →
      IsPathSign e (fun t => Φ (r T) t (W (fun _ => S) T t))
        (x T) fα (pointFraming d γ) σ) := fun T => by
    by_cases hT : T₁ ≤ T ∧ IsPathFraming e (fun t => Φ (r T) t (E T t)) (x T)
    · obtain ⟨S, h₁, h₂⟩ :=
        ((eventually_ge_atTop (|a T| + |b T| + |T|)).and (hT₁ T hT.1 hT.2)).exists
      exact ⟨S, h₁, fun _ _ => h₂⟩
    · exact ⟨_, le_rfl, fun h h' => absurd ⟨h, h'⟩ hT⟩
  choose S hSge hScont using hS₀
  have hWe : ∀ᶠ T in atTop, IsEndPath e α γ (W S T) := by
    filter_upwards [hqc] with T ⟨hc₀, hE⟩
    have hc := isEndPath_splice_const (e := e) hc₀ hγ.1
    simpa [hWd, sub_eq_add_neg] using (isEndPath_preglue hαc hγ.1 hc₀ hE.1 hE.2.1 hc.1 hc.2.1
      hE.2.2.1 hc.2.2.2 (S T)).comp_add_time hαc hγ.1 (-S T)
  have hWn : IsNearPieces e atTop a b A B (W S) :=
    hnear.continued hαc hη hγ.1 hB hqc hSge
  -- the segments of parameters and paths
  have hseg : ∀ᶠ T in atTop, ∀ σ ∈ Icc (0 : ℝ) 1,
      IsPathFraming e (fun t => Φ ((1 - σ) * r₀ + σ * r T) t ((1 - σ) • G T t + σ • W S T t))
        (x T) := by
    classical
    let σ' : ℝ → ℝ := fun T =>
      if h : ∃ σ ∈ Icc (0 : ℝ) 1, ¬IsPathFraming e
          (fun t => Φ ((1 - σ) * r₀ + σ * r T) t ((1 - σ) • G T t + σ • W S T t)) (x T)
        then h.choose else 0
    have hσ' : ∀ T, σ' T ∈ Icc (0 : ℝ) 1 := fun T => by
      simp only [σ']
      split_ifs with h
      exacts [h.choose_spec.1, ⟨le_rfl, zero_le_one⟩]
    have hs : Tendsto (fun T => (1 - σ' T) * r₀ + σ' T * r T) atTop (𝓝 r₀) := by
      refine Metric.tendsto_nhds.2 fun ε hε => (Metric.tendsto_nhds.1 hr ε hε).mono fun T hT => ?_
      rw [Real.dist_eq] at hT ⊢
      rw [show (1 - σ' T) * r₀ + σ' T * r T - r₀ = σ' T * (r T - r₀) by ring, abs_mul,
        abs_of_nonneg (hσ' T).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hσ' T).2) hT
    have hp := hframe (fun T t => (1 - σ' T) • G T t + σ' T • W S T t) _
      (hWe.mono fun T hW => (hGe T).segment hW hαc hγ.1 _)
      (hGn.segment hWn (.of_forall fun T => (hGe T).1) (hWe.mono fun T hW => hW.1) hσ') hs
    refine hp.mono fun T hT σ hσ => ?_
    by_contra hne
    have h : ∃ σ ∈ Icc (0 : ℝ) 1, ¬IsPathFraming e
        (fun t => Φ ((1 - σ) * r₀ + σ * r T) t ((1 - σ) • G T t + σ • W S T t)) (x T) :=
      ⟨σ, hσ, hne⟩
    exact h.choose_spec.2 (by simpa only [σ', dif_pos h] using hT)
  filter_upwards [hq, hWe, hkey, hseg, eventually_ge_atTop T₁] with
      T ⟨k, hk, hqk, hE⟩ hW hG hseg hT hxE
  have hfq : IsEndFraming P π (q T) (pointFraming d (q T)) := hqk ▸ isEndFraming_pointFraming d
    (gaugeTransform_mem_criticalSet P π hk hγ) (isIrreducible_gaugeTransform hγi hk)
  obtain ⟨σ₀, -, hσ₀⟩ := (hsw.switchable (r T) _ _ _ _ _ hα hfq hE).exists_isPathSign hxE
  have hfam := hsw.family (fun σ => (1 - σ) * r₀ + σ * r T) α γ _ _ _ (by fun_prop) hα hf₀
    (isEndCurve_segment (hGe T) hW hαc hγ.1)
  have h1 := hfam.isPathSign_right (bA := x T) hseg (s := ρ) (by simpa using hG)
  have hxW : IsPathFraming e (fun t => Φ (r T) t (W S T t)) (x T) := by
    simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain rfl := (hsw.switchable (r T) _ _ _ _ _ hα hf₀ hW).isPathSign_unique hxW
    (by simpa using h1) (hScont T hT hxE σ₀ hσ₀)
  exact hσ₀

end FarTopology.InstantonClosed

end
