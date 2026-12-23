/-
Closed two-forms with whole periods count the intersections of discs with their support.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxDeriv
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickForm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Two-forms that count intersections

Let `τ` be a closed two-form on the product of the line with a three-manifold that vanishes off the
set `Z`. If its integrals over discs with boundary off `Z` are integers, these are numbers of
intersections of the discs with `Z`.

## Main definition

* `EmbeddedContact.discDensity τ D`: the two-form on the disc `D`, as a function.

## Main result

* `EmbeddedContact.exists_isCountingForm`
-/

open Complex MeasureTheory Metric Set Filter Topology Manifold
open scoped ContDiff Manifold ComplexConjugate

noncomputable section

namespace EmbeddedContact

open FarFloer.Taubes (curveDeriv)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- The density of the two-form `τ` on the disc `D`. -/
def discDensity (τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) (D : ℂ → ℝ × M)
    (z : ℂ) : ℝ :=
  τ (D z) ![curveDeriv (planeMap ∅ D) z 1, curveDeriv (planeMap ∅ D) z I]

/-- The differential of a disc in coordinates. -/
theorem curveDeriv_comp {Φ : ℂ × ℂ → ℝ × M} {Ψ : ℂ → ℂ × ℂ} {z : ℂ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (Ψ z)) (hΨ : DifferentiableAt ℝ Ψ z) :
    curveDeriv (planeMap ∅ fun z => Φ (Ψ z)) z = (boxDeriv Φ (Ψ z)).comp (fderiv ℝ Ψ z) := by
  have h1 : DifferentiableAt ℝ (fun q => (Φ q).1) (Ψ z) :=
    (hΦ.fst.mdifferentiableAt one_ne_zero).differentiableAt
  have h2 := hΦ.snd.mdifferentiableAt one_ne_zero
  have h3 := mfderiv_comp z h2 hΨ.mdifferentiableAt
  have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (Φ (Ψ z)).1) z =
      (fderiv ℝ (fun q => (Φ q).1) (Ψ z)).comp (fderiv ℝ Ψ z) :=
    mfderiv_eq_fderiv.trans (fderiv_comp (g := fun q => (Φ q).1) z h1 hΨ)
  rw [mfderiv_eq_fderiv] at h3
  exact ContinuousLinearMap.ext fun x => Prod.ext (congrArg (fun L => L x) h4)
    (congrArg (fun L => L x) h3)

/-- The density on a disc in coordinates. -/
theorem discDensity_comp {Φ : ℂ × ℂ → ℝ × M} {Ψ : ℂ → ℂ × ℂ} {z : ℂ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (Ψ z)) (hΨ : DifferentiableAt ℝ Ψ z) :
    discDensity τ (fun z => Φ (Ψ z)) z =
      boxForm Φ τ (Ψ z) ![fderiv ℝ Ψ z 1, fderiv ℝ Ψ z I] := by
  rw [discDensity, curveDeriv_comp hΦ hΨ, boxForm]
  refine congrArg (τ (Φ (Ψ z))) ?_
  ext i : 1
  fin_cases i <;> rfl

/-- A two-form on a complex line. -/
private theorem twoForm_line (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (a b : ℂ) :
    T ![(a, 0), (b, 0)] = (conj a * b).im * T ![(1, 0), (I, 0)] := by
  have h (a : ℂ) : ((a, 0) : ℂ × ℂ) = a.re • (1, 0) + a.im • (I, 0) := by
    ext <;> simp
  rw [← twoForm_apply, ← twoForm_apply, h a, h b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, twoForm_self,
    twoForm_swap T (1, 0) (I, 0), smul_eq_mul]
  simp
  ring

/-- The density on a disc after a map of the plane. -/
theorem discDensity_comp_plane {D : ℂ → ℝ × M} {A : ℂ → ℂ} {z : ℂ}
    (hD : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 D (A z)) (hA : DifferentiableAt ℝ A z) :
    discDensity τ (fun z => D (A z)) z =
      (conj (fderiv ℝ A z 1) * fderiv ℝ A z I).im * discDensity τ D (A z) := by
  have h1 (w : ℂ) (hD : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 D w) :
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 (fun p : ℂ × ℂ => D p.1) (w, 0) :=
    ContMDiffAt.comp (w, 0) hD contDiff_fst.contMDiff.contMDiffAt
  have h2 := discDensity_comp (τ := τ) (Φ := fun p => D p.1) (Ψ := fun z => (A z, 0)) (z := z)
    (h1 _ hD) (hA.prodMk (differentiableAt_const 0))
  have h3 := discDensity_comp (τ := τ) (Φ := fun p => D p.1) (Ψ := fun z => (z, 0)) (z := A z)
    (h1 _ hD) (differentiableAt_id.prodMk (differentiableAt_const 0))
  rw [(hA.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℂ) z)).fderiv] at h2
  rw [show fderiv ℝ (fun z : ℂ => (z, (0 : ℂ))) (A z) = .inl ℝ ℂ ℂ from
    (ContinuousLinearMap.inl ℝ ℂ ℂ).fderiv] at h3
  exact h2.trans ((twoForm_line _ _ _).trans (congrArg _ h3.symm))

variable {Z : Set (ℝ × M)}
  (hτ : ∀ (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ)), IsOpen W →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W →
      ContDiffOn ℝ ∞ (boxForm Φ τ) W ∧ ∀ p ∈ W, extDeriv (boxForm Φ τ) p = 0)

include hτ in
/-- The density on a family of discs is continuous. -/
theorem continuous_discDensity {H : ℝ × ℂ → ℝ × M}
    (hH : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H) :
    Continuous fun x : ℝ × ℂ => discDensity τ (fun z => H (x.1, z)) x.2 := by
  let Φ : ℂ × ℂ → ℝ × M := fun p => H (p.1.re, p.2)
  have h1 : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ :=
    hH.comp ((reCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have h2 := (hτ Φ univ isOpen_univ h1.contMDiffOn).1.continuousOn
  rw [continuousOn_univ] at h2
  have h3 (x : ℝ × ℂ) : discDensity τ (fun z => H (x.1, z)) x.2 =
      boxForm Φ τ (x.1, x.2) ![(0, 1), (0, I)] := by
    have h4 := (hasFDerivAt_const (x.1 : ℂ) x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2)
    refine (discDensity_comp (Φ := Φ) (h1.contMDiffAt.of_le (by simp)) h4.differentiableAt).trans ?_
    rw [h4.fderiv]
    rfl
  simp only [h3]
  exact (h2.comp (by fun_prop)).eval_const _

/-- The density depends on the disc near the point. -/
theorem discDensity_congr {D D' : ℂ → ℝ × M} {z : ℂ} (h : D =ᶠ[𝓝 z] D') :
    discDensity τ D z = discDensity τ D' z := by
  have h1 : curveDeriv (planeMap ∅ D) z = curveDeriv (planeMap ∅ D') z :=
    congrArg₂ ContinuousLinearMap.prod (h.fun_comp Prod.fst).mfderiv_eq
      (h.fun_comp Prod.snd).mfderiv_eq
  rw [discDensity, discDensity, h1, h.eq_of_nhds]

/-- The integral of a function over a small disc. -/
private theorem setIntegral_small_ball (g : ℂ → ℝ) (b : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball 0 1, r ^ 2 * g (b + r * z) = ∫ z in ball b r, g z := by
  have h1 := Measure.setIntegral_comp_smul_of_pos MeasureTheory.volume (fun z => g (b + z))
    (ball (0 : ℂ) 1) hr
  rw [smul_unitBall_of_pos hr, Complex.finrank_real_complex] at h1
  have h2 := (measurePreserving_add_left MeasureTheory.volume b).setIntegral_preimage_emb
    (measurableEmbedding_addLeft b) g (ball b r)
  rw [preimage_add_ball, sub_self] at h2
  simp only [real_smul] at h1
  rw [integral_const_mul, h1, h2, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

/-- The open disc is the closed one up to a set of measure zero. -/
private theorem ball_ae_eq_closedBall : ball (0 : ℂ) 1 =ᵐ[MeasureTheory.volume] closedBall 0 1 := by
  have h := closure_ae_eq_of_null_frontier (μ := MeasureTheory.volume) (s := ball (0 : ℂ) 1)
    (by rw [frontier_ball _ one_ne_zero, Measure.addHaar_sphere])
  rw [closure_ball _ one_ne_zero] at h
  exact h.symm

include hτ in
/-- **Closed two-forms with whole periods** that vanish off `Z` count intersections with `Z`. -/
theorem exists_isCountingForm [IsManifold (𝓡 3) ∞ M] (h0 : ∀ p, p ∉ Z → τ p = 0)
    (hc : ∀ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
      (∀ z, ‖z‖ = 1 → D z ∉ Z) → ∃ m : ℤ, ∫ z in ball 0 1,
        τ (D z) ![curveDeriv (planeMap ∅ D) z 1, curveDeriv (planeMap ∅ D) z I] = m) :
    ∃ c, IsDiscCount Z c ∧ IsCountingForm Z c τ := by
  let N (D : ℂ → ℝ × M) : ℝ := ∫ z in ball 0 1, discDensity τ D z
  have hN (D : ℂ → ℝ × M) (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
      (hDZ : ∀ z, ‖z‖ = 1 → D z ∉ Z) : ∃ m : ℤ, N D = m := hc D hD hDZ
  refine ⟨fun D => round (N D), ⟨fun D D' h => ?_, fun H hH hHZ => ?_, fun D hD hDZ => ?_,
    fun D B hD hB hBd hBZ => ?_⟩, ⟨fun Φ W hW hΦ => (hτ Φ W hW hΦ).1,
      fun Φ W hW hΦ => (hτ Φ W hW hΦ).2, h0, fun D hD hDZ => ?_⟩⟩
  · refine congrArg round (setIntegral_congr_fun measurableSet_ball fun z hz => ?_)
    exact discDensity_congr (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using h (ball_subset_closedBall hw))
  · have h1 : Continuous fun t => N fun z => H (t, z) := by
      have h2 := continuous_parametric_integral_of_continuous (μ := MeasureTheory.volume)
        (f := fun t z => discDensity τ (fun z => H (t, z)) z) (continuous_discDensity hτ hH)
        (isCompact_closedBall 0 1)
      exact h2.congr fun t => (setIntegral_congr_set ball_ae_eq_closedBall).symm
    refine congrArg round (isPreconnected_Icc.constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range h1.continuousOn (fun t ht => ?_)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one))
    obtain ⟨m, hm⟩ := hN (fun z => H (t, z))
      (hH.comp (contDiff_const.prodMk contDiff_id).contMDiff) (hHZ t ht)
    exact ⟨m, hm.symm⟩
  · have h1 (z : ℂ) : discDensity τ (fun z => D (conj z)) z = -discDensity τ D (conj z) := by
      have h2 : HasFDerivAt (fun z : ℂ => conj z) conjCLE.toContinuousLinearMap z :=
        conjCLE.hasFDerivAt
      rw [discDensity_comp_plane (hD.contMDiffAt.of_le (by simp)) h2.differentiableAt, h2.fderiv]
      simp
    have h3 : N (fun z => D (conj z)) = -N D := by
      have h4 := conjLIE.measurePreserving.setIntegral_preimage_emb
        conjLIE.toHomeomorph.measurableEmbedding (discDensity τ D) (ball 0 1)
      rw [conjLIE.preimage_ball, map_zero] at h4
      simp only [N, h1, integral_neg]
      exact congrArg _ h4
    obtain ⟨m, hm⟩ := hN D hD hDZ
    change round (N fun z => D (conj z)) = -round (N D)
    rw [h3, hm, ← Int.cast_neg, round_intCast, round_intCast]
  · have hg : Continuous (discDensity τ D) :=
      (continuous_discDensity hτ (H := fun x => D x.2) (hD.comp contDiff_snd.contMDiff)).comp
        (continuous_const.prodMk continuous_id : Continuous fun z : ℂ => ((0 : ℝ), z))
    have h1 (b : ℂ × ℝ) (hb : 0 < b.2) :
        N (fun z => D (b.1 + b.2 * z)) = ∫ z in ball b.1 b.2, discDensity τ D z := by
      rw [← setIntegral_small_ball _ _ hb]
      refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
      have h2 : HasFDerivAt (fun z : ℂ => b.1 + b.2 * z) _ z :=
        ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul (b.2 : ℂ)).const_add b.1
      rw [discDensity_comp_plane (hD.contMDiffAt.of_le (by simp)) h2.differentiableAt, h2.fderiv]
      simp [sq]
    have h2 : N D = ∑ b ∈ B, ∫ z in ball b.1 b.2, discDensity τ D z := by
      rw [← integral_biUnion_finset B (fun b _ => measurableSet_ball)
        (fun b hb b' hb' h => (hBd hb hb' h).mono ball_subset_closedBall ball_subset_closedBall)
        fun b _ => (hg.continuousOn.integrableOn_compact (isCompact_closedBall b.1 b.2)).mono_set
          ball_subset_closedBall]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
        (iUnion₂_subset fun b hb => ball_subset_closedBall.trans (hB b hb).2) fun z hz => ?_
      have h3 : D z ∉ Z := fun h => hz.2 (by
        obtain ⟨b, hb, hz'⟩ := hBZ z (mem_ball_zero_iff.1 hz.1).le h
        exact mem_iUnion₂.2 ⟨b, hb, hz'⟩)
      rw [discDensity, h0 _ h3]
      rfl
    have h3 (b : ℂ × ℝ) (hb : b ∈ B) : ∃ m : ℤ, N (fun z => D (b.1 + b.2 * z)) = m := by
      refine hN _ (hD.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℂ => b.1 + b.2 * z).contMDiff)
        fun z hz h => ?_
      have h4 : b.1 + b.2 * z ∈ sphere b.1 b.2 := by
        simp [hz, abs_of_pos (hB b hb).1]
      obtain ⟨b', hb', hz'⟩ := hBZ (b.1 + b.2 * z)
        (mem_ball_zero_iff.1 ((hB b hb).2 (sphere_subset_closedBall h4))).le h
      rcases eq_or_ne b b' with rfl | hne
      · exact (mem_ball.1 hz').ne (mem_sphere.1 h4)
      · exact (hBd hb hb' hne).le_bot ⟨sphere_subset_closedBall h4, ball_subset_closedBall hz'⟩
    choose! m hm using h3
    change round (N D) = ∑ b ∈ B, round (N fun z => D (b.1 + b.2 * z))
    rw [h2, Finset.sum_congr rfl fun b hb => (h1 b (hB b hb).1).symm, Finset.sum_congr rfl hm,
      ← Int.cast_sum, round_intCast]
    exact Finset.sum_congr rfl fun b hb => by rw [hm b hb, round_intCast]
  · obtain ⟨m, hm⟩ := hN D hD hDZ
    change (round (N D) : ℝ) = N D
    rw [hm, round_intCast]

end EmbeddedContact
