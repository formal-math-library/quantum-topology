/-
Invariance of the signed count of orbits of zeros along a symmetric family.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Generic
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Count
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Universal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The signed counts at the ends of a symmetric family agree

A symmetric family whose zeros over `[a, b]` are compact modulo the group and moved by the
phases, with regular ends, is made regular in between by a small combination of invariant
gradient fields, cut off at the ends.  So the signed numbers of orbits at the two ends agree.

## Main results

* `SymmetricFamilyCount.exists_cutOff`: cut-off functions in the parameter.
* `SymmetricFamilyCount.IsPhaseFamily.exists_regular_perturbation`: a regular perturbation.
* `SymmetricFamilyCount.IsPhaseFamily.sum_sign_eq_of_detect`: the invariance of the count.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

namespace SymmetricFamilyCount

/-- A smooth cut-off, zero with zero derivative at `a` and `b` and non-zero between them. -/
theorem exists_cutOff {a b : ℝ} : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ t ∈ Ioo a b, ρ t ≠ 0) ∧ ∀ t, t = a ∨ t = b → ρ t = 0 ∧ deriv ρ t = 0 := by
  refine ⟨fun t => expNegInvGlue (t - a) * expNegInvGlue (b - t), ?_, fun t ht => ?_, ?_⟩
  · exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  · exact (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 ht.1))
      (expNegInvGlue.pos_of_pos (sub_pos.2 ht.2))).ne'
  · intro t ht
    have h0 : expNegInvGlue (t - a) * expNegInvGlue (b - t) = 0 := by
      rcases ht with rfl | rfl <;> simp [expNegInvGlue.zero_of_nonpos le_rfl]
    refine ⟨h0, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u => ?_)⟩
    exact h0.le.trans (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

variable {D H G κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Group G] [MulAction G D]

namespace IsPhaseFamily

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D}
  {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H} {W : Set (ℝ × D)}
  (h : IsPhaseFamily j J JD A U Φ W) (hΦ : ContDiffOn ℝ ∞ Φ W)
  (hcr : ∀ z ∈ W, SpectralFlow.CompactResolvent j (spaceDeriv Φ z))
  {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a b : ℝ} (hρne : ∀ t ∈ Ioo a b, ρ t ≠ 0)
  (hρ0 : ∀ t, t = a ∨ t = b → ρ t = 0 ∧ deriv ρ t = 0)
  {V : κ → D → H} (hV : ∀ k, IsPerturbationField j J U (V k))

include h hΦ hρ hρ0 hV in
omit [CompleteSpace D] [CompleteSpace H] in
/-- At the ends the perturbed family has the equation and the derivatives of the family. -/
theorem perturbed_end {F : Finset κ} (s : F → ℝ) {z : ℝ × D} (hz : z ∈ W)
    (ht : z.1 = a ∨ z.1 = b) :
    perturbed Φ ρ (fun i : F => V i) s z = Φ z ∧
      spaceDeriv (perturbed Φ ρ (fun i : F => V i) s) z = spaceDeriv Φ z ∧
      timeDeriv (perturbed Φ ρ (fun i : F => V i) s) z = timeDeriv Φ z := by
  obtain ⟨h1, h2⟩ := hρ0 _ ht
  obtain ⟨e1, e2⟩ := spaceDeriv_perturbed hρ (fun i : F => hV i) s (z := z)
    ((hΦ.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp))
  exact ⟨by simp [perturbed, h1], by simp [e1, h1], by simp [e2, h2]⟩

variable [TopologicalSpace.SeparableSpace D]
  (hab : a ≤ b) {K : Set (ℝ × D)} (hKW : ∀ z ∈ K, z ∈ W ∧ Φ z = 0 ∧ z.1 ∈ Icc a b)
  (hK : IsCompact K)
  (hcov : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Icc a b → ∃ g : G, ((z.1, g • z.2) : ℝ × D) ∈ K)
  (hinjEnd : ∀ z ∈ W, Φ z = 0 → z.1 = a ∨ z.1 = b →
    ∀ (w : D) (c : ℝ), spaceDeriv Φ z w + c • J (j z.2) = 0 → ⟪J (j z.2), j w⟫ = 0 →
      w = 0 ∧ c = 0)
  (hdet : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Ioo a b → ∀ w : D, spaceDeriv Φ z w = 0 →
    ⟪J (j z.2), j w⟫ = 0 → w ≠ 0 → ∃ k, ⟪V k z.2, j w⟫ ≠ 0)

include h hΦ hcr hρ hρne hρ0 hV hab hKW hK hcov hinjEnd hdet in
/-- **A regular perturbation.**  For some small combination of finitely many of the fields the
perturbed family has an open invariant set `W'` and a compact piece `K'` of its zeros there, on
which it is regular and which meets all orbits over `[a, b]`; all zeros of the family over the
ends lie in `W'`. -/
theorem exists_regular_perturbation :
    ∃ (F : Finset κ) (s : F → ℝ) (W' K' : Set (ℝ × D)),
      IsPhaseFamily j J JD A U (perturbed Φ ρ (fun i : F => V i) s) W' ∧ W' ⊆ W ∧
      (∀ z ∈ W', perturbed Φ ρ (fun i : F => V i) s z = 0 →
        IsRegular j (spaceDeriv (perturbed Φ ρ (fun i : F => V i) s) z) (J (j z.2))
          (timeDeriv (perturbed Φ ρ (fun i : F => V i) s) z)) ∧
      IsCompact K' ∧ (∀ z ∈ K', z ∈ W' ∧ perturbed Φ ρ (fun i : F => V i) s z = 0) ∧
      (∀ z ∈ W', perturbed Φ ρ (fun i : F => V i) s z = 0 → z.1 ∈ Icc a b →
        ∃ g : G, ((z.1, g • z.2) : ℝ × D) ∈ K') ∧
      ∀ z ∈ W, Φ z = 0 → z.1 = a ∨ z.1 = b → z ∈ W' := by
  classical
  have hdd : ∀ z ∈ W, DifferentiableAt ℝ Φ z := fun z hz =>
    (hΦ.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp)
  -- finitely many fields span along `K`
  obtain ⟨F, hF⟩ := exists_finset_isSpanning (j := j) (V := fun k (z : ℝ × D) => V k z.2) hK
    (A := spaceDeriv Φ) (v := fun z => J (j z.2))
    (fun z hz => h.continuousOn_spaceDeriv.continuousAt (h.isOpen.mem_nhds (hKW z hz).1))
    (fun z _ => by fun_prop)
    (fun k z _ => (((hV k).contDiff.continuous).comp continuous_snd).continuousAt)
    (fun z hz => hcr z (hKW z hz).1)
    (fun z hz w hw hw' hne => by
      obtain ⟨hzW, hz0, hzI⟩ := hKW z hz
      by_cases hend : z.1 = a ∨ z.1 = b
      · exact absurd (hinjEnd z hzW hz0 hend w 0 (by simp [hw]) hw').1 hne
      · push Not at hend
        exact hdet z hzW hz0 ⟨lt_of_le_of_ne hzI.1 (Ne.symm hend.1), lt_of_le_of_ne hzI.2 hend.2⟩
          w hw hw' hne)
  set Vf : F → D → H := fun i => V i with hVfdef
  have hVf : ∀ i, IsPerturbationField j J U (Vf i) := fun i => hV i
  set Ψ : (ℝ × D) × (F → ℝ) → H := fun q => perturbed Φ ρ Vf q.2 q.1
  have hspanW : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Icc a b →
      IsSpanning (spaceDeriv Φ z) (J (j z.2)) fun i => Vf i z.2 := by
    intro z hz h0 ht
    obtain ⟨g, hg⟩ := hcov z hz h0 ht
    refine (hF _ hg).map (A g).symm (U g).symm (fun w => ?_) ?_ fun i => ?_
    · obtain ⟨e, -⟩ := h.spaceDeriv_smul g hz ((A g).symm w)
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      rw [e, LinearIsometryEquiv.symm_apply_apply]
    · simp [h.skew_smul]
    · simp [hVfdef, (hV i).equivariant]
  -- compact pieces of zeros around `K`
  choose! r hr hrW hrC using fun z (hz : z ∈ K) =>
    exists_closedBall_isCompact h.isOpen hΦ hρ hVf (hKW z hz).1 (hcr z (hKW z hz).1)
  obtain ⟨T, hTK, hTcov⟩ := hK.elim_nhds_subcover (fun z => ball z (r z))
    fun z hz => ball_mem_nhds z (hr z hz)
  set O : Set (ℝ × D) := ⋃ z ∈ T, ball z (r z)
  have hO : IsOpen O := isOpen_biUnion fun z _ => isOpen_ball
  set C : Set ((ℝ × D) × (F → ℝ)) := ⋃ z ∈ T, closedBall (z, 0) (r z) ∩ Ψ ⁻¹' {0}
  have hC : IsCompact C := T.isCompact_biUnion fun z hz => hrC z (hTK z hz)
  have hCW : ∀ q ∈ C, q.1 ∈ W ∧ Ψ q = 0 := by
    intro q hq
    obtain ⟨z, hz, hqz, hq0⟩ := mem_iUnion₂.1 hq
    exact ⟨(hrW z (hTK z hz) hqz).1, hq0⟩
  set Usat : Set (ℝ × D) := ⋃ g : G, (fun z : ℝ × D => ((z.1, g • z.2) : ℝ × D)) ⁻¹' O
  have hsm : ∀ g : G, Continuous fun z : ℝ × D => ((z.1, g • z.2) : ℝ × D) := fun g =>
    continuous_fst.prodMk ((continuous_iff_continuousAt.2 fun x =>
      (h.hasFDerivAt_smul g x).continuousAt).comp continuous_snd)
  have hUo : IsOpen Usat := isOpen_iUnion fun g => hO.preimage (hsm g)
  have hUinv : ∀ (g : G), ∀ z ∈ Usat, ((z.1, g • z.2) : ℝ × D) ∈ Usat := by
    intro g z hz
    obtain ⟨g', hg'⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2 ⟨g' * g⁻¹, ?_⟩
    show ((z.1, (g' * g⁻¹) • g • z.2) : ℝ × D) ∈ O
    rw [mul_smul, inv_smul_smul]
    exact hg'
  have hUcov : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Icc a b → z ∈ Usat := fun z hz h0 ht => by
    obtain ⟨g, hg⟩ := hcov z hz h0 ht
    exact mem_iUnion.2 ⟨g, hTcov hg⟩
  -- the good pairs
  set good : Set ((ℝ × D) × (F → ℝ)) := {q | q.1 ∈ Usat ∧ J (j q.1.2) ≠ 0 ∧
    IsSpanning (spaceDeriv (perturbed Φ ρ Vf q.2) q.1) (J (j q.1.2)) fun i => Vf i q.1.2}
  have hgood : ∀ q : (ℝ × D) × (F → ℝ), q.1 ∈ W → q ∈ good → ∀ᶠ q' in 𝓝 q, q' ∈ good := by
    rintro q hqW ⟨hqU, hqv, hqs⟩
    have hq' : ∀ᶠ q' in 𝓝 q, q'.1 ∈ W :=
      (continuous_fst.tendsto q).eventually (h.isOpen.mem_nhds hqW)
    have hA : ContinuousAt (fun q' => spaceDeriv (perturbed Φ ρ Vf q'.2) q'.1) q := by
      have hc : ContinuousAt (fun q' : (ℝ × D) × (F → ℝ) =>
          spaceDeriv Φ q'.1 + ρ q'.1.1 • ∑ i, q'.2 i • fderiv ℝ (Vf i) q'.1.2) q := by
        have h1 : ContinuousAt (fun q' : (ℝ × D) × (F → ℝ) => spaceDeriv Φ q'.1) q :=
          (h.continuousOn_spaceDeriv.continuousAt (h.isOpen.mem_nhds hqW)).comp_of_eq
            continuousAt_fst rfl
        have h2 : ∀ i, Continuous fun q' : (ℝ × D) × (F → ℝ) => fderiv ℝ (Vf i) q'.1.2 := fun i =>
          ((hVf i).contDiff.continuous_fderiv (by simp)).comp (continuous_snd.comp continuous_fst)
        have h3 : Continuous ρ := hρ.continuous
        fun_prop
      exact hc.congr (hq'.mono fun q' hq'' =>
        (spaceDeriv_perturbed hρ hVf q'.2 (hdd _ hq'')).1.symm)
    have hs := eventually_isSpanning (j := j) (A := fun q' : (ℝ × D) × (F → ℝ) =>
        spaceDeriv (perturbed Φ ρ Vf q'.2) q'.1) (v := fun q' => J (j q'.1.2))
      (V := fun i q' => Vf i q'.1.2) hA (by fun_prop)
      (fun i => (((hVf i).contDiff.continuous).comp
        (continuous_snd.comp continuous_fst)).continuousAt)
      (compactResolvent_perturbed hρ hVf q.2 (hdd _ hqW) (hcr _ hqW)) hqs
    filter_upwards [hs, (continuous_fst.tendsto q).eventually (hUo.mem_nhds hqU),
      ((by fun_prop : Continuous fun q' : (ℝ × D) × (F → ℝ) => J (j q'.1.2)).tendsto q).eventually
        (isOpen_compl_singleton.mem_nhds hqv)] with q' h1 h2 h3
    exact ⟨h2, h3, h1⟩
  -- for small coefficients all zeros in the pieces are good
  set bad : Set ((ℝ × D) × (F → ℝ)) :=
    C ∩ (fun q => q.1.1) ⁻¹' Icc a b ∩ {q | q ∉ good}
  have hbad : IsCompact bad := by
    refine IsSeqCompact.isCompact fun q hq => ?_
    obtain ⟨q₀, hq₀, φ, hφ, hlim⟩ := hC.tendsto_subseq fun n => (hq n).1.1
    refine ⟨q₀, ⟨⟨hq₀, (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).mem_of_tendsto
      hlim (Eventually.of_forall fun n => (hq (φ n)).1.2)⟩, fun hg => ?_⟩, φ, hφ, hlim⟩
    obtain ⟨n, hn⟩ := (hlim.eventually (hgood q₀ (hCW q₀ hq₀).1 hg)).exists
    exact (hq (φ n)).2 hn
  have h0bad : (0 : F → ℝ) ∉ Prod.snd '' bad := by
    rintro ⟨⟨z, s⟩, ⟨⟨hzC, hzt⟩, hzg⟩, rfl⟩
    obtain ⟨hzW, hz0⟩ := hCW _ hzC
    have hz0' : Φ z = 0 := by simpa [Ψ, perturbed_zero] using hz0
    exact hzg ⟨hUcov z hzW hz0' hzt, h.moved z hzW hz0', by
      simpa [(spaceDeriv_perturbed hρ hVf 0 (hdd z hzW)).1] using hspanW z hzW hz0' hzt⟩
  -- a regular small coefficient
  set Ω : Set (((ℝ × D) × ℝ) × (F → ℝ)) :=
    {q | q.1.1 ∈ W ∧ J (j q.1.1.2) ≠ 0 ∧ ρ q.1.1.1 ≠ 0 ∧ (q.1.1, q.2) ∈ good}
  have hΩ : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨h1, h2, h3, h4⟩
    have hc : Continuous fun q : ((ℝ × D) × ℝ) × (F → ℝ) => ((q.1.1, q.2) : (ℝ × D) × (F → ℝ)) := by
      fun_prop
    filter_upwards [((continuous_fst.comp continuous_fst).tendsto q).eventually
        (h.isOpen.mem_nhds h1),
      ((by fun_prop : Continuous fun q : ((ℝ × D) × ℝ) × (F → ℝ) => J (j q.1.1.2)).tendsto
        q).eventually (isOpen_compl_singleton.mem_nhds h2),
      ((hρ.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).tendsto
        q).eventually (isOpen_compl_singleton.mem_nhds h3),
      (hc.tendsto q).eventually (hgood _ h1 h4)] with q' e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  have hzeroc : ∀ q ∈ Ω, universal j J Φ ρ Vf q = 0 →
      q.1.2 = 0 ∧ perturbed Φ ρ Vf q.2 q.1.1 = 0 := by
    rintro q ⟨hqW, hqv, -⟩ hq0
    have hP : ⟪perturbed Φ ρ Vf q.2 q.1.1, J (j q.1.1.2)⟫ = 0 := by
      simp [perturbed, inner_add_left, h.orthogonal _ hqW, real_inner_smul_left, sum_inner,
        (hVf _).orthogonal]
    have e := congrArg (fun y => ⟪y, J (j q.1.1.2)⟫) hq0
    simp only [universal, inner_add_left, real_inner_smul_left, hP, zero_add,
      inner_zero_left] at e
    have hc : q.1.2 = 0 := (mul_eq_zero.1 e).resolve_right (inner_self_ne_zero.2 hqv)
    exact ⟨hc, by simpa [universal, hc] using hq0⟩
  obtain ⟨Gs, -, hGs, hreg⟩ := ParametrisedTransversality.exists_isGδ_dense_regular_parameters
    (X := (ℝ × D) × ℝ) (P := F → ℝ) hΩ
    ((contDiffOn_universal hΦ hρ hVf).mono fun q (hq : q ∈ Ω) => hq.1)
    (fun q hq hq0 => by
      obtain ⟨hc, -⟩ := hzeroc q hq hq0
      obtain ⟨⟨z, c⟩, s⟩ := q
      obtain rfl : c = 0 := hc
      exact surjective_fderiv_universal h.isOpen hΦ hρ hVf hq.1 s hq.2.2.1 hq.2.2.2.2.2)
    (fun q hq hq0 => by
      obtain ⟨hc, -⟩ := hzeroc q hq hq0
      obtain ⟨⟨z, c⟩, s⟩ := q
      obtain rfl : c = 0 := hc
      exact isFredholm_fderiv_universal h.isOpen hΦ hρ hVf hq.1 s (hcr _ hq.1))
  obtain ⟨s, ⟨hs, hsr⟩, hsG⟩ := hGs.inter_open_nonempty _
    ((hbad.image continuous_snd).isClosed.isOpen_compl.inter
      (isOpen_biInter_finset (s := T) (f := fun z => ball (0 : F → ℝ) (r z))
        fun z _ => isOpen_ball))
    ⟨0, h0bad, mem_iInter₂.2 fun z hz => mem_ball_self (hr z (hTK z hz))⟩
  have hnotbad : ∀ z : ℝ × D, (z, s) ∈ C → z.1 ∈ Icc a b → (z, s) ∈ good := fun z hz ht =>
    by_contra fun hg => hs ⟨(z, s), ⟨⟨hz, ht⟩, hg⟩, rfl⟩
  -- the perturbed phase family
  set Φs := perturbed Φ ρ Vf s with hΦsdef
  set W₀ : Set (ℝ × D) := Usat ∩ W ∩ {z | J (j z.2) ≠ 0}
  have hW₀o : IsOpen W₀ :=
    (hUo.inter h.isOpen).inter (isOpen_compl_singleton.preimage (by fun_prop))
  have hW₀inv : ∀ (g : G), ∀ z ∈ W₀, ((z.1, g • z.2) : ℝ × D) ∈ W₀ := by
    rintro g z ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨hUinv g z h1, h.smul_mem g z h2⟩, by
      show J (j (g • z.2)) ≠ 0
      rw [h.skew_smul]
      exact fun e => h3 ((U g).injective (by rw [e, map_zero]))⟩
  have h₁ : IsPhaseFamily j J JD A U Φs W₀ :=
    h.perturb hΦ hcr hρ hVf s hW₀o (fun z hz => hz.1.2) hW₀inv fun z hz _ => hz.2
  set W' : Set (ℝ × D) := {z ∈ W₀ | ∃ l, Function.Bijective (borderedAt j J Φs z l)}
  have hW'o : IsOpen W' := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, l, hl⟩
    filter_upwards [hW₀o.mem_nhds hz, h₁.eventually_bijective_borderedAt hz hl] with y h1 h2
    exact ⟨h1, l, h2⟩
  have hW'inv : ∀ (g : G), ∀ z ∈ W', ((z.1, g • z.2) : ℝ × D) ∈ W' := by
    rintro g z ⟨hz, l, hl⟩
    exact ⟨hW₀inv g z hz, l, (h₁.bijective_borderedAt_smul_iff g hz l).2 hl⟩
  have hmem : ∀ z ∈ W₀, Φs z = 0 →
      IsRegular j (spaceDeriv Φs z) (J (j z.2)) (timeDeriv Φs z) → z ∈ W' := fun z hz hz0 hR =>
    ⟨hz, exists_bordered_bijective (A := spaceDeriv Φs z) h₁.injective (h₁.symm z hz) hR
      (h₁.fredholm z hz hz0)⟩
  -- zeros over the ends are regular
  have hregEnd : ∀ z ∈ W₀, Φs z = 0 → z.1 = a ∨ z.1 = b → z ∈ W' := by
    intro z hz hz0 hend
    refine hmem z hz hz0 (isRegular_of_surjective (u := JD z.2) (h.lift _)
      (h₁.spaceDeriv_skew hz hz0) hz.2 fun y => ?_)
    obtain ⟨e1, e2, -⟩ := perturbed_end h hΦ hρ hρ0 hV s hz.1.2 hend
    have hz0' : Φ z = 0 := e1.symm.trans hz0
    have hsurj := surjective_coprod_of_detect (hcr z hz.1.2)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (J (j z.2))) fun w hw hr =>
        (hinjEnd z hz.1.2 hz0' hend w 0 (by simp [hw]) (by simpa using hr 1)).1
    obtain ⟨⟨w, c⟩, hw⟩ := hsurj y
    exact ⟨(w, c, 0), by simpa [hΦsdef, hVfdef, e2] using hw⟩
  -- zeros in the pieces are regular
  have hregC : ∀ z, (z, s) ∈ C → z.1 ∈ Icc a b → z ∈ W' := by
    intro z hzC ht
    obtain ⟨hzW, hz0⟩ := hCW _ hzC
    have hg := hnotbad z hzC ht
    have hz : z ∈ W₀ := ⟨⟨hg.1, hzW⟩, hg.2.1⟩
    by_cases hend : z.1 = a ∨ z.1 = b
    · exact hregEnd z hz hz0 hend
    push Not at hend
    have htI : z.1 ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hend.1), lt_of_le_of_ne ht.2 hend.2⟩
    refine hmem z hz hz0 (isRegular_of_surjective (u := JD z.2) (h.lift _)
      (h₁.spaceDeriv_skew hz hz0) hz.2 fun y => ?_)
    obtain ⟨k, hk⟩ := hreg s hsG (z, 0) ⟨hzW, hz.2, hρne _ htI, hg⟩
      (by simpa [universal] using hz0) y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      fderiv_universal h.isOpen hΦ hρ hVf hzW] at hk
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero] at hk
    refine ⟨(k.1.2, k.2, k.1.1), ?_⟩
    rw [← hk]
    abel
  set K' := Prod.fst '' (C ∩ {q | q.2 = s ∧ q.1.1 ∈ Icc a b})
  have hK' : IsCompact K' := (hC.inter_right ((isClosed_eq continuous_snd continuous_const).inter
    (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)))).image continuous_fst
  refine ⟨F, s, W', K', h.perturb hΦ hcr hρ hVf s hW'o (fun z hz => hz.1.1.2) hW'inv
    fun z hz _ => hz.1.2, fun z hz => hz.1.1.2, ?_, hK', ?_, ?_, ?_⟩
  · rintro z ⟨hz, l, hl⟩ - y r'
    obtain ⟨p, hp⟩ := hl.2 (y, r', 0)
    simp only [borderedAt, bordered_apply, Prod.mk.injEq] at hp
    exact ⟨p, hp.1, hp.2.1⟩
  · rintro _ ⟨⟨z, s'⟩, ⟨hzC, rfl, ht⟩, rfl⟩
    exact ⟨hregC z hzC ht, (hCW _ hzC).2⟩
  · intro z hz hz0 ht
    obtain ⟨g, hg⟩ := mem_iUnion.1 hz.1.1.1
    obtain ⟨z₁, hz₁, hb⟩ := mem_iUnion₂.1 hg
    have hg0 : Φs (z.1, g • z.2) = 0 := by
      rw [h₁.equivariant g z hz.1, (show Φs z = 0 from hz0), map_zero]
    refine ⟨g, ((z.1, g • z.2), s), ⟨mem_iUnion₂.2 ⟨z₁, hz₁, ?_, hg0⟩, rfl, ht⟩, rfl⟩
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_ball.1 hb).le (mem_ball.1 (mem_iInter₂.1 hsr z₁ hz₁)).le
  · intro z hz h0 hend
    have htI : z.1 ∈ Icc a b := by
      rcases hend with e | e <;> rw [e] <;> simp [hab]
    exact hregEnd z ⟨⟨hUcov z hz h0 htI, hz⟩, h.moved z hz h0⟩
      ((perturbed_end h hΦ hρ hρ0 hV s hz hend).1.trans h0) hend

include h hΦ hcr hρ hρne hρ0 hV hKW hK hcov in
/-- **Invariance of the signed count.**  A symmetric family whose zeros over `[a, b]` are compact
modulo the group, with regular ends and enough fields of perturbation to see every null vector in
between, has the same signed number of orbits of zeros at the two ends.  The signs `P` of the
bordered operators are needed for each combination of finitely many of the fields. -/
theorem sum_sign_eq_of_detect
    (hdet : ∀ z ∈ W, Φ z = 0 → z.1 ∈ Ioo a b → ∀ w : D, spaceDeriv Φ z w = 0 →
      ⟪J (j z.2), j w⟫ = 0 → w ≠ 0 → ∃ k, ⟪V k z.2, j w⟫ ≠ 0)
    {P : ∀ F : Finset κ, (F → ℝ) → ℝ × D → ℝ → ℤ}
    (hP : ∀ (F : Finset κ) (s : F → ℝ), ∀ z ∈ W,
      perturbed Φ ρ (fun i : F => V i) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l, Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => V i) s) z l) →
        P F s z l = 1 ∨ P F s z l = -1)
    (hloc : ∀ (F : Finset κ) (s : F → ℝ), ∀ z ∈ W,
      perturbed Φ ρ (fun i : F => V i) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l, Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => V i) s) z l) →
        ∀ᶠ q in 𝓝 (z, l), P F s q.1 q.2 = P F s z l)
    (hflip : ∀ (F : Finset κ) (s : F → ℝ), ∀ z ∈ W,
      perturbed Φ ρ (fun i : F => V i) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l l₀ l', l < l₀ → l₀ < l' →
        ¬ Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => V i) s) z l₀) →
        Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => V i) s) z l) →
        Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => V i) s) z l') →
          P F s z l = -P F s z l')
    (hinv : ∀ (F : Finset κ) (s : F → ℝ) (g : G), ∀ z ∈ W,
      perturbed Φ ρ (fun i : F => V i) s z = 0 → J (j z.2) ≠ 0 →
      ∀ l, Function.Bijective (borderedAt j J (perturbed Φ ρ (fun i : F => V i) s) z l) →
        P F s (z.1, g • z.2) l = P F s z l)
    (hlocal : ∀ z ∈ W, J (j z.2) ≠ 0 →
      ∀ᶠ p in 𝓝 (z.2, z.2), ∀ g : G, g • p.1 = p.2 → ∃ θ, p.2 = phaseRot JD θ p.1)
    (hclosed : IsClosed {p : W × W | ∃ g : G, ((p.1.1.1, g • p.1.1.2) : ℝ × D) = p.2.1})
    (hab' : a < b) {ε : ℝ × D → ℤ}
    (hend : ∀ z ∈ W, Φ z = 0 → z.1 = a ∨ z.1 = b →
      (∀ (w : D) (c : ℝ), spaceDeriv Φ z w + c • J (j z.2) = 0 → ⟪J (j z.2), j w⟫ = 0 →
        w = 0 ∧ c = 0) ∧
      (ε z = 1 ∨ ε z = -1) ∧
      ∀ (F : Finset κ) (s : F → ℝ) l₀ l, l₀ < l →
        ¬ Function.Bijective (borderedAt j J Φ z l₀) →
        Function.Bijective (borderedAt j J Φ z l) → P F s z l = ε z)
    {Ra Rb : Finset D} (hRa : ∀ r ∈ Ra, (a, r) ∈ W ∧ Φ (a, r) = 0)
    (hRb : ∀ r ∈ Rb, (b, r) ∈ W ∧ Φ (b, r) = 0)
    (hRa' : ∀ x, (a, x) ∈ W → Φ (a, x) = 0 → ∃! r, r ∈ Ra ∧ ∃ g : G, g • x = r)
    (hRb' : ∀ x, (b, x) ∈ W → Φ (b, x) = 0 → ∃! r, r ∈ Rb ∧ ∃ g : G, g • x = r) :
    ∑ r ∈ Ra, ε (a, r) = ∑ r ∈ Rb, ε (b, r) := by
  obtain ⟨F, s, W', K', h₂, hsub, hreg, hK', hK'W, hcov', hendW⟩ :=
    exists_regular_perturbation h hΦ hcr hρ hρne hρ0 hV hab'.le hKW hK hcov
      (fun z hz h0 he => (hend z hz h0 he).1) hdet
  set Φs := perturbed Φ ρ (fun i : F => V i) s
  have heq : ∀ z ∈ W, z.1 = a ∨ z.1 = b →
      Φs z = Φ z ∧ spaceDeriv Φs z = spaceDeriv Φ z ∧ timeDeriv Φs z = timeDeriv Φ z :=
    fun z hz ht => perturbed_end h hΦ hρ hρ0 hV s hz ht
  refine h₂.sum_sign_eq (P := P F s) hreg
    (fun z hz hz0 => hP F s z (hsub hz) hz0 (h₂.moved z hz hz0))
    (fun z hz hz0 => hloc F s z (hsub hz) hz0 (h₂.moved z hz hz0))
    (fun z hz hz0 => hflip F s z (hsub hz) hz0 (h₂.moved z hz hz0))
    (fun g z hz hz0 => hinv F s g z (hsub hz) hz0 (h₂.moved z hz hz0))
    (fun z hz hz0 => hlocal z (hsub hz) (h₂.moved z hz hz0)) ?_ hab'
    hK'W hK' hcov' (ε := ε) ?_ ?_ ?_ ?_ ?_
  · let π : {z // z ∈ W' ∧ Φs z = 0} → W := fun z => ⟨z.1, hsub z.2.1⟩
    exact hclosed.preimage ((continuous_subtype_val.subtype_mk _ : Continuous π).prodMap
      (continuous_subtype_val.subtype_mk _ : Continuous π))
  · intro z hz hz0 ht
    obtain ⟨e1, e2, e3⟩ := heq z (hsub hz) ht
    obtain ⟨hinj, hε, hsign⟩ := hend z (hsub hz) (e1.symm.trans hz0) ht
    refine ⟨e2 ▸ hinj, hε, fun l₀ l hl => ?_⟩
    simp only [borderedAt, e2, e3]
    exact hsign F s l₀ l hl
  · exact fun r hr => ⟨hendW _ (hRa r hr).1 (hRa r hr).2 (Or.inl rfl),
      (heq _ (hRa r hr).1 (Or.inl rfl)).1.trans (hRa r hr).2⟩
  · exact fun r hr => ⟨hendW _ (hRb r hr).1 (hRb r hr).2 (Or.inr rfl),
      (heq _ (hRb r hr).1 (Or.inr rfl)).1.trans (hRb r hr).2⟩
  · exact fun x hx hx0 => hRa' x (hsub hx) ((heq _ (hsub hx) (Or.inl rfl)).1.symm.trans hx0)
  · exact fun x hx hx0 => hRb' x (hsub hx) ((heq _ (hsub hx) (Or.inr rfl)).1.symm.trans hx0)

end IsPhaseFamily

end SymmetricFamilyCount
