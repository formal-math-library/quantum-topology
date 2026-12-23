/-
Changes of changed structures.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Canon.Lemmas.EmbeddedContact.Nearby.Basic
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure

/-!
# Changes of changed structures

An almost complex structure that is changed in thin tubes about closed curves, and then changed
again in thinner ones, is a change of the first structure.

## Main results

* `EmbeddedContact.contDiffAt_tubeStructure`: the structure in coordinates is smooth.
* `EmbeddedContact.IsTubeChange.tubeStructure_eq`: the structures agree outside the thin tubes.
* `EmbeddedContact.IsTubeChange.trans`: changes of changed structures.
-/

open FarFloer.Taubes Set Topology
open EmbeddedContact.Ends (contDiffAt_pulledStructure tubeDeriv)
open EmbeddedContact.Flat (IsContactTube)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

/-- Functions that agree outside a cylinder have the same derivatives there. -/
theorem fderiv_eq_of_le_norm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : ℝ × ℂ → W} {p : ℝ × ℂ} {r : ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (hr : r ≤ ‖p.2‖)
    (h : ∀ᶠ q in 𝓝 p, r ≤ ‖q.2‖ → f q = g q) : fderiv ℝ f p = fderiv ℝ g p := by
  let S : Set (ℝ × ℂ) := {q | ‖p.2‖ ^ 2 ≤ ⟪p.2, q.2⟫}
  have hS : UniqueDiffWithinAt ℝ S p := by
    refine uniqueDiffWithinAt_convex (convex_halfSpace_ge (f := fun q : ℝ × ℂ => ⟪p.2, q.2⟫)
      ⟨fun q q' => inner_add_right _ _ _, fun c q => inner_smul_right_eq_smul _ _ _⟩ _) ?_
      (subset_closure (real_inner_self_eq_norm_sq p.2).ge)
    rcases eq_or_ne p.2 0 with h0 | h0
    · simp [h0]
    · refine ⟨(0, (2 : ℝ) • p.2), mem_interior.2 ⟨{q | ‖p.2‖ ^ 2 < ⟪p.2, q.2⟫},
        fun q hq => (mem_ofPred.1 hq).le, isOpen_lt (by fun_prop) (by fun_prop), ?_⟩⟩
      change ‖p.2‖ ^ 2 < ⟪p.2, (2 : ℝ) • p.2⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact lt_mul_of_one_lt_left (pow_pos (norm_pos_iff.2 h0) 2) one_lt_two
  have h1 : f =ᶠ[𝓝[S] p] g := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with q hq hq'
    refine hq' (hr.trans ?_)
    rcases (norm_nonneg p.2).eq_or_lt with h0 | h0
    · exact h0 ▸ norm_nonneg q.2
    · refine le_of_mul_le_mul_left ?_ h0
      rw [← sq]
      exact (mem_ofPred.1 hq).trans (real_inner_le_norm _ _)
  rw [← hf.fderivWithin hS, h1.fderivWithin_eq (h.self_of_nhds hr), hg.fderivWithin hS]

/-- The part of the derivative of a structure that determines the linearised equation. -/
theorem norm_snd_snd_le (D : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (h : ℂ) :
    ‖(D (0, h) (0, 1, 0)).2.2‖ ≤ ‖D‖ * ‖h‖ := by
  refine ((norm_snd_le _).trans (norm_snd_le _)).trans (((D (0, h)).le_opNorm (0, 1, 0)).trans ?_)
  simpa using D.le_opNorm (0, h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The structure in coordinates** near a closed curve is smooth where they are a local
diffeomorphism. -/
theorem contDiffAt_tubeStructure {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ∀ x₀, ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target)
    {Ψ : ℝ × ℂ → M} {ρ : ℝ} (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ {p | ‖p.2‖ < ρ}) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < ρ) (hi : (tubeDeriv 1 Ψ p).IsInvertible) :
    ContDiffAt ℝ ∞ (tubeStructure X Ψ) p := by
  have h0 := norm_nonneg p.2
  let f : ContDiffBump (0 : ℂ) := ⟨(‖p.2‖ + ρ) / 2, (‖p.2‖ + 3 * ρ) / 4, h0.trans_lt
      (left_lt_add_div_two.2 hp), by linarith⟩
  let g (q : ℝ × ℂ) : ℝ × ℂ := (q.1, f q.2 • q.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((f.contDiff.comp contDiff_snd).smul contDiff_snd)
  have hgρ (q : ℝ × ℂ) : ‖(g q).2‖ < ρ := by
    rcases lt_or_ge ‖q.2‖ f.rOut with h | h
    · rw [norm_smul, Real.norm_of_nonneg f.nonneg]
      refine (mul_le_of_le_one_left (norm_nonneg q.2) f.le_one).trans_lt (h.trans ?_)
      change (‖p.2‖ + 3 * ρ) / 4 < ρ
      linarith
    · change ‖f q.2 • q.2‖ < ρ
      rw [f.zero_of_le_dist (by rwa [dist_zero_right]), zero_smul, norm_zero]
      exact h0.trans_lt hp
  have hgp : Ψ ∘ g =ᶠ[𝓝 p] Ψ := by
    have h1 : ∀ᶠ q : ℝ × ℂ in 𝓝 p, ‖q.2‖ < f.rIn :=
      (continuous_snd.norm.continuousAt).eventually_lt continuousAt_const
        (show ‖p.2‖ < (‖p.2‖ + ρ) / 2 from left_lt_add_div_two.2 hp)
    filter_upwards [h1] with q hq
    have h2 : f q.2 = 1 := f.one_of_mem_closedBall (by simpa using hq.le)
    exact congrArg Ψ (Prod.ext rfl (by simp only [g, h2, one_smul]))
  have hD : ∀ᶠ q in 𝓝 p, tubeDeriv 1 (Ψ ∘ g) q = tubeDeriv 1 Ψ q := by
    filter_upwards [hgp.eventuallyEq_nhds] with q hq
    exact congrArg (ContinuousLinearMap.prodMap _) hq.mfderiv_eq
  refine (contDiffAt_pulledStructure hX (hΨ.comp_contMDiff hg.contMDiff hgρ)
    (hD.self_of_nhds ▸ hi)).2.congr_of_eventuallyEq ?_
  filter_upwards [hgp, hD] with q hq hq'
  rw [hq', hq]
  rfl

variable {ι : Type*} {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The structures agree outside the thin tubes. -/
theorem IsTubeChange.tubeStructure_eq (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {C η δ : ℝ} {X X' : M → ℝ × Space →L[ℝ] ℝ × Space} (h : IsTubeChange Ψ C η δ X X')
    (hδ : ∀ i, δ ≤ ρ i) {i : ι} {q : ℝ × ℂ} (hq : δ ≤ ‖q.2‖) (hqρ : ‖q.2‖ < ρ i) :
    tubeStructure X' (Ψ i) q = tubeStructure X (Ψ i) q := by
  have h2 : X' (Ψ i q) = X (Ψ i q) := by
    refine h.eq_of_notMem _ fun j => ?_
    rintro ⟨q', hq', hqq⟩
    have h3 : ‖q'.2‖ < ρ j := hq'.trans_le (hδ j)
    rcases eq_or_ne i j with rfl | hij
    · exact (hq.trans_eq (congrArg norm (((hΨ i).eq_iff q' q h3 hqρ).1 hqq).1.symm)).not_gt hq'
    · exact Set.disjoint_left.1 (hd hij) ⟨q, hqρ, rfl⟩ ⟨q', h3, hqq⟩
  rw [tubeStructure, tubeStructure, h2]

/-- **Changes of changed structures** are changes of the first structure. -/
theorem IsTubeChange.trans (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {C η η₀ δ δ₀ : ℝ} {X₀ X X' : M → ℝ × Space →L[ℝ] ℝ × Space} (hX : IsInvariantStructure X)
    (hX' : IsInvariantStructure X') (hδ : δ ≤ δ₀) (hδ₀ : ∀ i, δ₀ < ρ i)
    (h : IsTubeChange Ψ C η₀ δ₀ X₀ X) (h' : IsTubeChange Ψ C η δ X X') :
    ∃ η', IsTubeChange Ψ C η' δ₀ X₀ X' := by
  have hC (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ₀) : ‖fderiv ℝ (tubeStructure X' (Ψ i)) p‖ ≤ C := by
    rcases lt_or_ge ‖p.2‖ δ with hpδ | hpδ
    · exact h'.norm_fderiv_le i p hpδ
    have hpρ : ‖p.2‖ < ρ i := hp.trans (hδ₀ i)
    by_cases hi : (tubeDeriv 1 (Ψ i) p).IsInvertible
    · have h2 {X : M → ℝ × Space →L[ℝ] ℝ × Space} (hX : IsInvariantStructure X) :
          DifferentiableAt ℝ (tubeStructure X (Ψ i)) p :=
        (contDiffAt_tubeStructure hX.contDiffOn (hΨ i).contMDiffOn hpρ hi).differentiableAt
          (by simp)
      rw [fderiv_eq_of_le_norm (h2 hX') (h2 hX) hpδ]
      · exact h.norm_fderiv_le i p hp
      · filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hpρ]
          with q hqρ hq
        exact h'.tubeStructure_eq hΨ hd (fun j => hδ.trans (hδ₀ j).le) hq hqρ
    · -- there is no structure at `p`, so if it is differentiable it is zero nearby
      have h2 {q : ℝ × ℂ} (hq : ¬ (tubeDeriv 1 (Ψ i) q).IsInvertible) :
          tubeStructure X' (Ψ i) q = 0 := by
        rw [tubeStructure, ContinuousLinearMap.inverse_of_not_isInvertible hq,
          ContinuousLinearMap.zero_comp]
      suffices h3 : fderiv ℝ (tubeStructure X' (Ψ i)) p = 0 from
        (congrArg norm h3).trans_le
          (ContinuousLinearMap.opNorm_zero.trans_le
            ((ContinuousLinearMap.opNorm_nonneg _).trans (h.norm_fderiv_le i p hp)))
      by_cases h3 : DifferentiableAt ℝ (tubeStructure X' (Ψ i)) p
      · have h4 : tubeStructure X' (Ψ i) =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [h3.continuousAt.norm.eventually_lt continuousAt_const
            (show ‖tubeStructure X' (Ψ i) p‖ < 1 by rw [h2 hi, norm_zero]; exact one_pos)] with q hq
          by_contra h5
          have h6 : (tubeDeriv 1 (Ψ i) q).IsInvertible := of_not_not fun h6 => h5 (h2 h6)
          have h7 : tubeStructure X' (Ψ i) q (tubeStructure X' (Ψ i) q (1, 0)) = -(1, 0) := by
            change (tubeDeriv 1 (Ψ i) q).inverse (X' _ (tubeDeriv 1 (Ψ i) q
              ((tubeDeriv 1 (Ψ i) q).inverse (X' _ (tubeDeriv 1 (Ψ i) q _))))) = _
            rw [h6.self_apply_inverse, hX'.apply_apply, map_neg, h6.inverse_apply_self]
          have h8 : ‖((1 : ℝ), (0 : ℝ × ℂ))‖ = 1 := by simp
          have h9 := (tubeStructure X' (Ψ i) q).le_opNorm (1, 0)
          have h10 := (tubeStructure X' (Ψ i) q).le_of_opNorm_le hq.le
            (tubeStructure X' (Ψ i) q (1, 0))
          rw [h7, norm_neg, h8] at h10
          rw [h8] at h9
          linarith
        rw [h4.fderiv_eq, fderiv_const_apply]
      · exact fderiv_zero_of_not_differentiableAt h3
  refine ⟨2 * C + η₀, fun x hx => ?_, fun i t => (h'.eq_zero i t).trans (h.eq_zero i t), hC,
    fun i p w hp => ?_⟩
  · rw [h'.eq_of_notMem x fun i hi => hx i (image_mono (fun p hp => hp.trans_le hδ) hi),
      h.eq_of_notMem x hx]
  · have h2 (A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (hA : ‖A‖ ≤ C) :
        ‖(A (0, w) (0, 1, 0)).2.2‖ ≤ C * ‖w‖ :=
      (norm_snd_snd_le A w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w))
    have h0 : ‖((p.1, 0) : ℝ × ℂ).2‖ < δ₀ := by
      rw [norm_zero]
      exact (norm_nonneg _).trans_lt hp
    have h3 := h2 _ (hC i p hp)
    have h4 := h2 _ (h.norm_fderiv_le i (p.1, 0) h0)
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ((_root_.norm_sub_le _ _).trans (add_le_add h3 h4))
        (h.norm_sub_le i (p.1, 0) w h0)).trans_eq ?_)
    ring

end EmbeddedContact
