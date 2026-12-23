/-
Glued borders keep their sign along glued solutions with a moving end.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory

/-!
# The sign of a glued border along solutions with a moving end

The late ends of solutions of interpolating data near two pieces are transforms of the end of
their spliced paths, near that end.  Continued by short paths back to it, which count `1`, the
solutions join paths near the same pieces with fixed ends, along segments of which the glued
border frames.  So they give it the sign it has along the spliced paths.

## Main results

* `FarTopology.InstantonClosed.exists_continued_end_homotopy`: the continuation.
* `FarTopology.InstantonClosed.eventually_isPathSign_homotopy_moved_end`: the sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} (hH : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)
  (hT' : HasSwitchTheory P' π')
  (hspl' : HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
    (fun _ => H.operatorAt) (-1))
  (d' : OrientationData P' π') {α γ : Form M} {fα : Border (PairPath M) (PairPath M)}
  (hα : IsEndFraming P π α fα) (hγ : γ ∈ criticalSet P' π') (hγi : IsIrreducible e' γ)
  {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hzero : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ C, IsEndPath e' p q C →
    (∀ t i x, ‖C t i x - γ i x‖ ≤ ε₀) →
      ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e' (fun t => hessian P' π' (C t)) c)

include hH hT' hspl' hα hγ hγi hε₀ hzero in
omit [T2Space M] in
/-- **The continuation back to the fixed end.**  Near `γ`, a path from `α` to a transform of `γ`
continued far out by the short path back to `γ` keeps the sign of each of its framings. -/
theorem exists_continued_end_homotopy :
    ∃ δ > 0, ∀ (k : M → ℍ[ℝ]) (C : ℝ → Form M) (x : Border (PairPath M) (PairPath M)),
      k ∈ gaugeGroup M → (∀ i y, ‖gaugeTransform e' k γ i y - γ i y‖ ≤ δ) →
      IsEndPath e α (gaugeTransform e' k γ) C →
      IsPathFraming e (fun t => H.operatorAt t (C t)) x →
      ∀ᶠ S in atTop, ∀ σ,
        IsPathSign e (fun t => H.operatorAt t (C t)) x fα
          (pointFraming d' (gaugeTransform e' k γ)) σ →
        IsPathSign e (fun t => H.operatorAt t (preglue (gaugeTransform e' k γ) C
            (fun r => preglue γ (fun _ => gaugeTransform e' k γ) (fun _ => γ) 0 r) S (t - S)))
          x fα (pointFraming d' γ) σ := by
  obtain ⟨δ₀, hδ₀, hroot⟩ := exists_radius_gauge_root hγ.1 hγi hε₀
  refine ⟨min δ₀ ε₀, lt_min hδ₀ hε₀, fun k C x hk hqn hC hx => ?_⟩
  set q := gaugeTransform e' k γ
  have hq : q ∈ criticalSet P' π' := gaugeTransform_mem_criticalSet P' π' hk hγ
  have hfq := isEndFraming_pointFraming d' hq (isIrreducible_gaugeTransform hγi hk)
  have hf₀ := isEndFraming_pointFraming d' hγ hγi
  obtain ⟨h, hh, hhk, hh₁⟩ := hroot k hk fun i y => (hqn i y).trans (min_le_left _ _)
  set c : ℝ → Form M := fun r => preglue γ (fun _ => q) (fun _ => γ) 0 r with hcd
  have hc' : IsEndPath e' q γ c := isEndPath_splice_const hq.1 hγ.1
  have hcn : ∀ t i y, ‖c t i y - γ i y‖ ≤ ε₀ := fun t i y => by
    rw [hcd]
    dsimp only
    rw [preglue_eq_mix]
    exact norm_mix_sub_le (spliceCutOff_mem t)
      (fun _ => (hqn i y).trans (min_le_right _ _)) fun _ => by simpa using hε₀.le
  obtain ⟨bc, hbcm, hbcn, hbc⟩ := hzero _ hq _ hγ c hc' hcn
  obtain ⟨tc, -, htc⟩ := (hT'.switchable _ _ _ _ _ hfq hf₀ hc').exists_isPathSign hbc
  obtain rfl : tc = 1 := isPathSign_eq_one_of_orbit hT' d' hγ hγi hzero hε₀.le hh hh₁
    (fun i y => by rw [hhk]; exact (hqn i y).trans (min_le_right _ _)) (c := c)
    (by rw [hhk]; exact hc') hcn hbcm hbcn hbc (by rw [hhk]; exact htc)
  have hsw := hH.switchable () _ _ _ _ _ hα hfq hC
  obtain ⟨σ₀, hσ₀u, hσ₀⟩ := hsw.exists_isPathSign hx
  filter_upwards [(hspl' α q γ C c _ _ _ hα hfq hf₀ hC
    (isEndPath_splice_const hq.1 hγ.1)).eventually_isPathSign hx (isPathFraming_frame hbc e) hσ₀
    (isPathSign_frame htc e) hσ₀u isUnit_one] with S hS σ hσ
  obtain rfl := hsw.isPathSign_unique hx hσ₀ hσ
  have key := hS.2
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, mul_one, neg_add_cancel,
    gluedBorder, transport_shift_zero] at key
  rwa [append_of_level_zero (by obtain ⟨m, n, ψ, Q, N⟩ := bc; exact hbcm)
    (by obtain ⟨m, n, ψ, Q, N⟩ := bc; exact hbcn)] at key

variable [ConnectedSpace M] {η : Form M} {A B : ℝ → Form M} {E G : ℝ → ℝ → Form M}
  {q : ℝ → Form M} {a b : ℝ → ℝ} {x : ℝ → Border (PairPath M) (PairPath M)}

include hH hT' hspl' hα hγ hγi hε₀ hzero in
omit [ConnectedSpace M] in
/-- **The sign of a glued border along solutions with a moving end.**  The paths `E T` are near
the two pieces and their ends `q T` tend to `γ`, of which they are transforms; the paths `G T` are
near the pieces with the end `γ`, and the borders `x T` frame along every family near the pieces
(`hframe`).  Then they have along `E T` the sign they have along `G T`. -/
theorem eventually_isPathSign_homotopy_moved_end (hη : IsConnection η) (hB : IsEndPath e η γ B)
    (hq : ∀ᶠ T in atTop, ∃ k ∈ gaugeGroup M, q T = gaugeTransform e' k γ ∧
      IsEndPath e α (q T) (E T))
    (hqn : ∀ ε > 0, ∀ᶠ T in atTop, ∀ i y, ‖q T i y - γ i y‖ ≤ ε)
    (hnear : IsNearPieces e atTop a b A B E) (hGe : ∀ T, IsEndPath e α γ (G T))
    (hGn : IsNearPieces e atTop a b A B G)
    (hEx : ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (E T t)) (x T))
    (hframe : ∀ p : ℝ → ℝ → Form M, (∀ᶠ T in atTop, IsEndPath e α γ (p T)) →
      IsNearPieces e atTop a b A B p →
        ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (p T t)) (x T))
    {ρ : ℤ} (hkey : ∀ᶠ T in atTop,
      IsPathSign e (fun t => H.operatorAt t (G T t)) (x T) fα (pointFraming d' γ) ρ) :
    ∀ᶠ T in atTop, IsPathFraming e (fun t => H.operatorAt t (E T t)) (x T) ∧
      IsPathSign e (fun t => H.operatorAt t (E T t)) (x T) fα (pointFraming d' (q T)) ρ := by
  have hαc : IsConnection α := hα.1.1
  have hf₀ := isEndFraming_pointFraming d' hγ hγi
  obtain ⟨δ, hδ, hcont⟩ := exists_continued_end_homotopy hH hT' hspl' d' hα hγ hγi hε₀ hzero
  have hqc : ∀ᶠ T in atTop, IsConnection (q T) ∧ IsEndPath e α (q T) (E T) :=
    hq.mono fun T ⟨k, hk, hqk, hE⟩ =>
      ⟨hqk ▸ (gaugeTransform_mem_criticalSet P' π' hk hγ).1, hE⟩
  set W : (ℝ → ℝ) → ℝ → ℝ → Form M := fun S T t => preglue (q T) (E T)
    (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) (S T) (t - S T) with hWd
  -- continue far enough
  have hgood : ∀ᶠ T in atTop, ∀ᶠ S : ℝ in atTop, ∀ σ,
      IsPathSign e (fun t => H.operatorAt t (E T t)) (x T) fα (pointFraming d' (q T)) σ →
      IsPathSign e (fun t => H.operatorAt t (W (fun _ => S) T t))
        (x T) fα (pointFraming d' γ) σ := by
    filter_upwards [hq, hqn δ hδ, hEx] with T ⟨k, hk, hqk, hE⟩ hn hx
    simp only [hWd]
    rw [hqk] at hn hE ⊢
    exact hcont k (E T) _ hk hn hE hx
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hgood
  have hS₀ : ∀ T, ∃ S, |a T| + |b T| + |T| ≤ S ∧ (T₁ ≤ T → ∀ σ,
      IsPathSign e (fun t => H.operatorAt t (E T t)) (x T) fα (pointFraming d' (q T)) σ →
      IsPathSign e (fun t => H.operatorAt t (W (fun _ => S) T t))
        (x T) fα (pointFraming d' γ) σ) := fun T => by
    by_cases hT : T₁ ≤ T
    · obtain ⟨S, h₁, h₂⟩ := ((eventually_ge_atTop (|a T| + |b T| + |T|)).and (hT₁ T hT)).exists
      exact ⟨S, h₁, fun _ => h₂⟩
    · exact ⟨_, le_rfl, fun h => absurd h hT⟩
  choose S hSge hScont using hS₀
  have hWe : ∀ᶠ T in atTop, IsEndPath e α γ (W S T) := by
    filter_upwards [hqc] with T ⟨hc₀, hE⟩
    have hc := isEndPath_splice_const (e := e) hc₀ hγ.1
    simpa [hWd, sub_eq_add_neg] using (isEndPath_preglue hαc hγ.1 hc₀ hE.1 hE.2.1 hc.1 hc.2.1
      hE.2.2.1 hc.2.2.2 (S T)).comp_add_time hαc hγ.1 (-S T)
  have hWn : IsNearPieces e atTop a b A B (W S) :=
    hnear.continued hαc hη hγ.1 hB hqc hSge
  -- the segments
  have hseg : ∀ᶠ T in atTop, ∀ σ ∈ Icc (0 : ℝ) 1,
      IsPathFraming e (fun t => H.operatorAt t ((1 - σ) • G T t + σ • W S T t)) (x T) := by
    classical
    let σ' : ℝ → ℝ := fun T =>
      if h : ∃ σ ∈ Icc (0 : ℝ) 1,
          ¬IsPathFraming e (fun t => H.operatorAt t ((1 - σ) • G T t + σ • W S T t)) (x T)
        then h.choose else 0
    have hσ' : ∀ T, σ' T ∈ Icc (0 : ℝ) 1 := fun T => by
      simp only [σ']
      split_ifs with h
      exacts [h.choose_spec.1, ⟨le_rfl, zero_le_one⟩]
    have hp := hframe (fun T t => (1 - σ' T) • G T t + σ' T • W S T t)
      (hWe.mono fun T hW => (hGe T).segment hW hαc hγ.1 _)
      (hGn.segment hWn (.of_forall fun T => (hGe T).1) (hWe.mono fun T hW => hW.1) hσ')
    refine hp.mono fun T hT σ hσ => ?_
    by_contra hne
    have h : ∃ σ ∈ Icc (0 : ℝ) 1,
        ¬IsPathFraming e (fun t => H.operatorAt t ((1 - σ) • G T t + σ • W S T t)) (x T) :=
      ⟨σ, hσ, hne⟩
    exact h.choose_spec.2 (by simpa only [σ', dif_pos h] using hT)
  filter_upwards [hq, hEx, hWe, hkey, hseg, eventually_ge_atTop T₁] with
      T ⟨k, hk, hqk, hE⟩ hxE hW hG hseg hT
  have hfq : IsEndFraming P' π' (q T) (pointFraming d' (q T)) := hqk ▸ isEndFraming_pointFraming d'
    (gaugeTransform_mem_criticalSet P' π' hk hγ) (isIrreducible_gaugeTransform hγi hk)
  obtain ⟨σ₀, -, hσ₀⟩ := (hH.switchable () _ _ _ _ _ hα hfq hE).exists_isPathSign hxE
  have hfam := hH.family (fun _ => ()) α γ _ _ _ continuousOn_const hα hf₀
    (isEndCurve_segment (hGe T) hW hαc hγ.1)
  have h1 := hfam.isPathSign_right (bA := x T) hseg (s := ρ) (by simpa using hG)
  have hxW : IsPathFraming e (fun t => H.operatorAt t (W S T t)) (x T) := by
    simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain rfl := (hH.switchable () _ _ _ _ _ hα hf₀ hW).isPathSign_unique hxW (by simpa using h1)
    (hScont T hT σ₀ hσ₀)
  exact ⟨hxE, hσ₀⟩

end FarTopology.InstantonClosed

end
