/-
Closed two-forms in real dimension four that tend to zero along one factor.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Current
import Canon.Lemmas.MeasureTheory.SmoothTranslates
import Canon.Lemmas.SeibergWitten.PlaneVortex.DbarOnto
import Canon.Lemmas.SeibergWitten.PlaneVortex.Laplacian
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Closed forms of type (1, 1) that tend to zero

A closed two-form of type `(1, 1)` on `ℂ × ℂ` is determined by its component along the second
factor, up to functions that are harmonic there: the Laplacian of each component along the second
factor is a second derivative of this one. So if the component along the second factor tends weakly
to zero, and the forms vanish near the boundary of the second disc, then all components tend to
zero, and so do the means of the integrals over the translates of a disc.

## Main definition

* `EmbeddedContact.IsNullSequence b R β`: these sequences of forms.

## Main results

* `EmbeddedContact.IsNullSequence.tendsto_laplacian`: all components tend to zero.
* `EmbeddedContact.IsNullSequence.tendsto_integral_disc`: so do the integrals over discs.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- Closed two-forms on a bidisc that vanish near the boundary of the second disc, are nearly of
type `(1, 1)` and have a component along the second factor that tends weakly to zero. -/
structure IsNullSequence (b R : ℝ) (β : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  pos : 0 < b
  lt : b < R
  contDiffOn (n : ℕ) : ContDiffOn ℝ ∞ (β n) (ball 0 1 ×ˢ ball 0 R)
  extDeriv_eq_zero (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) :
    extDeriv (β n) p = 0
  eq_zero (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) (h : b < ‖p.2‖) :
    β n p = 0
  tendsto_sub (f : ℂ × ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1 ×ˢ ball 0 R) (u v : ℂ × ℂ) :
    Tendsto (fun n => ∫ p, f p * (β n p ![I • u, I • v] - β n p ![u, v])) atTop (𝓝 0)
  tendsto_vertical (f : ℂ × ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1 ×ˢ ball 0 R) :
    Tendsto (fun n => ∫ p, f p * β n p ![(0, 1), (0, I)]) atTop (𝓝 0)

variable {b R : ℝ} {β : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {g : ℂ × ℂ → ℝ}

/-- Partial derivatives of a partial derivative. -/
theorem fderiv_fderiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (p u v : E) :
    fderiv ℝ (fun q => fderiv ℝ g q v) p u = fderiv ℝ (fderiv ℝ g) p u v := by
  rw [fderiv_clm_apply ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)
    (differentiableAt_const _)]
  simp

namespace IsNullSequence

/-- **All components** tend weakly to zero. -/
theorem tendsto_laplacian (h : IsNullSequence b R β) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ ball 0 1 ×ˢ ball 0 R) (u v : ℂ × ℂ) :
    Tendsto (fun n => ∫ p, (fderiv ℝ (fderiv ℝ g) p (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ g) p (0, I) (0, I)) * β n p ![u, v]) atTop (𝓝 0) := by
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have hβ (n : ℕ) (a b : ℂ × ℂ) : ContinuousOn (fun p => β n p ![a, b])
      (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]).continuous.comp_continuousOn
      (h.contDiffOn n).continuousOn
  -- second derivatives are test functions
  have hg' (a : ℂ × ℂ) : ContDiff ℝ ∞ fun p => fderiv ℝ g p a :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hd (a b : ℂ × ℂ) : ContDiff ℝ ∞ (fun p => fderiv ℝ (fderiv ℝ g) p a b) ∧
      HasCompactSupport (fun p => fderiv ℝ (fderiv ℝ g) p a b) ∧
      tsupport (fun p => fderiv ℝ (fderiv ℝ g) p a b) ⊆ ball 0 1 ×ˢ ball 0 R := by
    simp only [← fderiv_fderiv_eq hg]
    have h1 : tsupport (fun p => fderiv ℝ (fun q => fderiv ℝ g q b) p a) ⊆ tsupport g :=
      (tsupport_fderiv_apply_subset ℝ a).trans (tsupport_fderiv_apply_subset ℝ b)
    exact ⟨((hg' b).fderiv_right (by simp)).clm_apply contDiff_const,
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans hs⟩
  have hi (n : ℕ) (a b c d : ℂ × ℂ) :
      Integrable fun p => fderiv ℝ (fderiv ℝ g) p a b * β n p ![c, d] :=
    integrable_mul_of_tsupport hU (hd a b).1.continuous (hd a b).2.1 (hd a b).2.2 (hβ n c d)
  set T : ℕ → ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℝ := fun n a b c d =>
    ∫ p, fderiv ℝ (fderiv ℝ g) p a b * β n p ![c, d] with hT
  have hcl (n : ℕ) (a b c d : ℂ × ℂ) : T n b a c d - T n c a b d + T n d a b c = 0 := by
    have h1 := integral_fderiv_mul_apply hU ((h.contDiffOn n).of_le (by simp))
      (h.extDeriv_eq_zero n) ((hg' a).of_le (by simp))
      (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ a))
      ((tsupport_fderiv_apply_subset ℝ a).trans hs) b c d
    simp only [fderiv_fderiv_eq hg] at h1
    have h2 := integral_add ((hi n b a c d).sub (hi n c a b d)) (hi n d a b c)
    rw [integral_sub' (hi n b a c d) (hi n c a b d)] at h2
    exact h2.symm.trans h1
  have hsw (n : ℕ) (a b c d : ℂ × ℂ) : T n a b c d = -T n a b d c := by
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans (integral_neg _)
    rw [← twoForm_apply, ← twoForm_apply, twoForm_swap]
    ring
  have hng (n : ℕ) (a b c d : ℂ × ℂ) : T n a b c (I • I • d) = -T n a b c d := by
    refine (integral_congr_ae (.of_forall fun p => ?_)).trans (integral_neg _)
    rw [smul_smul, I_mul_I, neg_one_smul, ← twoForm_apply, ← twoForm_apply, map_neg]
    ring
  have hcm (n : ℕ) (a b c d : ℂ × ℂ) : T n a b c d = T n b a c d := by
    have h1 (p : ℂ × ℂ) : fderiv ℝ (fderiv ℝ g) p a b = fderiv ℝ (fderiv ℝ g) p b a :=
      ((hg.contDiffAt.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
        (by simp)).eq a b
    simp only [hT, h1]
  have hE (a b c d : ℂ × ℂ) :
      Tendsto (fun n => T n a b (I • c) (I • d) - T n a b c d) atTop (𝓝 0) := by
    refine (h.tendsto_sub _ (hd a b).1 (hd a b).2.1 (hd a b).2.2 c d).congr fun n => ?_
    rw [← integral_sub (hi n _ _ _ _) (hi n _ _ _ _)]
    congr 1 with p
    ring
  have hV (a b : ℂ × ℂ) : Tendsto (fun n => T n a b (0, 1) (0, I)) atTop (𝓝 0) :=
    h.tendsto_vertical _ (hd a b).1 (hd a b).2.1 (hd a b).2.2
  set w : ℂ × ℂ := (0, 1)
  have hw : ((0, I) : ℂ × ℂ) = I • w := by simp [w]
  simp only [hw] at hV ⊢
  have key := ((((hV v (I • u)).sub (hV u (I • v))).add (hE u w v w)).sub (hE v w u w)).sub
    (((hE u (I • w) w (I • v)).sub (hE v (I • w) w (I • u))))
  simp only [sub_zero, add_zero] at key
  refine key.congr fun n => ?_
  have e0 : ∫ p, (fderiv ℝ (fderiv ℝ g) p w w + fderiv ℝ (fderiv ℝ g) p (I • w) (I • w)) *
      β n p ![u, v] = T n w w u v + T n (I • w) (I • w) u v := by
    rw [← integral_add (hi n _ _ _ _) (hi n _ _ _ _)]
    congr 1 with p
    ring
  rw [e0]
  have e1 := hcl n w w u v
  have e2 := hcl n (I • w) (I • w) u v
  have e3 := hcl n u (I • v) w (I • w)
  have e4 := hcl n v (I • u) w (I • w)
  rw [hng, hng]
  linear_combination -e1 - e2 - e3 + e4 - hsw n u w w v + hsw n v w w u -
    hcm n u (I • v) w (I • w) + hcm n u w (I • v) (I • w) + hcm n (I • w) u (I • v) w +
    hsw n u (I • w) (I • v) w + hcm n v (I • u) w (I • w) - hcm n v w (I • u) (I • w) -
    hcm n (I • w) v (I • u) w - hsw n v (I • w) (I • u) w

end IsNullSequence

open InnerProductSpace Laplacian SeibergWitten.PlaneVortex StableMappingClass.Moduli in
/-- Every smooth function on the plane is the Laplacian of a smooth function. -/
theorem exists_laplacian_eq {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) : ∃ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ ∧
    ∀ z, fderiv ℝ (fderiv ℝ ψ) z 1 1 + fderiv ℝ (fderiv ℝ ψ) z I I = ρ z := by
  obtain ⟨u, hu, hu'⟩ := exists_contDiff_wirtingerBar_eq (σ := fun z => (ρ z : ℂ) / 4)
    ((ofRealCLM.contDiff.comp hρ).div_const _)
  obtain ⟨v, hv, hv'⟩ := exists_contDiff_wirtingerBar_eq (conjCLE.contDiff.comp hu)
  have hV : ContDiff ℝ ∞ fun z => conj (v z) := conjCLE.contDiff.comp hv
  have h1 : wirtinger (fun z => conj (v z)) = u := funext fun z => by
    rw [(wirtinger_conj (hv.differentiable (by simp) z)).1, hv']
    exact conj_conj _
  refine ⟨fun z => (conj (v z)).re, reCLM.contDiff.comp hV, fun z => ?_⟩
  have h2 := laplacian_eq_wirtinger (hV.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (z := z)
  have h3 : Δ (fun z => (conj (v z)).re) z = (Δ (fun z => conj (v z)) z).re :=
    (hV.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).laplacian_CLM_comp_left (l := reCLM)
  rw [h2, h1, hu', mul_div_cancel₀ _ (by norm_num), ofReal_re,
    laplacian_eq_iteratedFDeriv_complexPlane] at h3
  simp only [iteratedFDeriv_two_apply] at h3
  exact h3

/-- Partial derivatives of a product. -/
theorem fderiv_mul_apply_right {k h : ℂ → ℝ} (hk : Differentiable ℝ k) (hh : Differentiable ℝ h)
    (p : ℂ × ℂ) (a : ℂ) :
    fderiv ℝ (fun p : ℂ × ℂ => k p.1 * h p.2) p (0, a) = k p.1 * fderiv ℝ h p.2 a := by
  have h1 := ((hk p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
    ((hh p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  refine (DFunLike.congr_fun h1.fderiv (0, a)).trans ?_
  simp

/-- **A smooth density** that is the Laplacian along the second factor of a function with compact
support. -/
theorem exists_density_eq_laplacian {ε : ℝ} (hε : 0 < ε) (R : ℝ) : ∃ ρ ψ : ℂ × ℂ → ℝ,
    ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ closedBall 0 ε ∧ ∫ p, ρ p = 1 ∧ ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧ (∀ p, ε < ‖p.1‖ → ψ p = 0) ∧
      ∀ p, ‖p.2‖ < R → fderiv ℝ (fderiv ℝ ψ) p (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ ψ) p (0, I) (0, I) = ρ p := by
  let k : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set ρ := k.normed volume
  have hρ : ContDiff ℝ ∞ ρ := k.contDiff_normed
  obtain ⟨ψ, hψ, hψ'⟩ := exists_laplacian_eq hρ
  have h1 : ContDiff ℝ ∞ fun z => χ z * ψ z := χ.contDiff.mul hψ
  have hs (z : ℂ) (hz : ε < ‖z‖) : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    rw [k.tsupport_normed_eq, mem_closedBall_zero_iff] at h
    exact absurd hz h.not_gt
  refine ⟨fun p => ρ p.1 * ρ p.2, fun p => ρ p.1 * (χ p.2 * ψ p.2),
    (hρ.comp contDiff_fst).mul (hρ.comp contDiff_snd), ?_, ?_,
    (hρ.comp contDiff_fst).mul (h1.comp contDiff_snd), ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine closure_minimal (fun p hp => mem_closedBall_zero_iff.2 (max_le ?_ ?_))
      isClosed_closedBall
    · exact not_lt.1 fun h => hp (by simp [hs _ h])
    · exact not_lt.1 fun h => hp (by simp [hs _ h])
  · rw [Measure.volume_eq_prod, integral_prod_mul, k.integral_normed, mul_one]
  · refine .intro ((isCompact_closedBall 0 ε).prod (isCompact_closedBall 0 (|R| + 2)))
      fun p hp => ?_
    rw [mem_prod, not_and_or, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_le,
      not_le] at hp
    rcases hp with h | h
    · rw [hs _ h, zero_mul]
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact h.le), zero_mul, mul_zero]
  · exact mul_eq_zero_of_left (hs _ hp) _
  · have h2 (a : ℂ) : fderiv ℝ (fderiv ℝ fun p : ℂ × ℂ => ρ p.1 * (χ p.2 * ψ p.2)) p (0, a) (0, a) =
        ρ p.1 * fderiv ℝ (fderiv ℝ ψ) p.2 a a := by
      have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ρ p.1 * (χ p.2 * ψ p.2) :=
        (hρ.comp contDiff_fst).mul (h1.comp contDiff_snd)
      rw [← fderiv_fderiv_eq h3]
      simp only [fderiv_mul_apply_right (hρ.differentiable (by simp)) (h1.differentiable (by simp))]
      rw [fderiv_mul_apply_right (hρ.differentiable (by simp))
        (((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)),
        fderiv_fderiv_eq h1]
      have h4 : (fun z => χ z * ψ z) =ᶠ[𝓝 p.2] ψ := by
        filter_upwards [isOpen_ball.mem_nhds (show p.2 ∈ ball 0 (|R| + 1) from
          mem_ball_zero_iff.2 (by linarith [le_abs_self R]))] with z hz
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
      rw [h4.fderiv.fderiv_eq]
    rw [h2, h2, ← mul_add, hψ']

/-- **Integrals over discs** tend to zero if the translates of the disc have the same integrals. -/
theorem IsNullSequence.tendsto_integral_disc (h : IsNullSequence b R β) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) {ε : ℝ} (hε : 0 < ε) (hb : b + ε < R)
    (hDU : ∀ z, ‖z‖ ≤ 1 → ‖(D z).1‖ + 2 * ε ≤ 1 ∧ ‖(D z).2‖ + 2 * ε ≤ R)
    (hc : ∀ᶠ n in atTop, ∀ q ∈ closedBall (0 : ℂ × ℂ) ε,
      ∫ z in ball 0 1, β n (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] =
        ∫ z in ball 0 1, β n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I]) :
    Tendsto (fun n => ∫ z in ball 0 1, β n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I]) atTop
      (𝓝 0) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  obtain ⟨ρ, ψ, hρ, hρs, hρ1, hψ, hψc, hψ0, hψρ⟩ := exists_density_eq_laplacian hε (2 * R)
  have hρc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) hρs
  set ν : Measure ℂ := volume.restrict (ball 0 1)
  set e := Module.finBasis ℝ (ℂ × ℂ)
  have hD' (w : ℂ) : Continuous fun z => fderiv ℝ D z w :=
    (hD.continuous_fderiv (by simp)).clm_apply continuous_const
  set M : Fin (Module.finrank ℝ (ℂ × ℂ)) → Fin (Module.finrank ℝ (ℂ × ℂ)) → ℂ → ℝ := fun i j z =>
    e.repr (fderiv ℝ D z 1) i * e.repr (fderiv ℝ D z I) j with hM
  have hMc (i j) : Continuous (M i j) := by
    have h1 (i) : Continuous fun v : ℂ × ℂ => e.repr v i :=
      (LinearMap.toContinuousLinearMap (e.coord i)).continuous
    exact ((h1 i).comp (hD' 1)).mul ((h1 j).comp (hD' I))
  have hMi (i j) : Integrable (M i j) ν :=
    ((hMc i j).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hDν : AEStronglyMeasurable D ν := hD.continuous.aestronglyMeasurable
  have hβ (t : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (z : ℂ) : t ![fderiv ℝ D z 1, fderiv ℝ D z I] =
      ∑ i, ∑ j, t ![e i, e j] * M i j z := by
    rw [← twoForm_apply]
    nth_rw 1 [← e.sum_repr (fderiv ℝ D z 1), ← e.sum_repr (fderiv ℝ D z I)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      twoForm_apply, hM]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hε1 : 2 * ε ≤ 1 := by linarith [(hDU 0 (by simp)).1, norm_nonneg (D 0).1]
  -- the integrals against test functions
  let χ : ContDiffBump (0 : ℂ) := ⟨R - ε, R - ε / 2, by linarith [h.pos], by linarith⟩
  set Φ : Fin (Module.finrank ℝ (ℂ × ℂ)) → Fin (Module.finrank ℝ (ℂ × ℂ)) → ℂ × ℂ → ℝ :=
    fun i j p => ∫ t, ψ (p - D t) * M i j t ∂ν with hΦ
  have hΦs (i j) : ContDiff ℝ ∞ (Φ i j) :=
    contDiff_integral_translate (ContinuousLinearMap.mul ℝ ℝ) hψ hψc hDν (hMi i j)
  have hfar {f : ℂ × ℂ → ℝ} (hf : ∀ p, ε < ‖p.1‖ → f p = 0) {p : ℂ × ℂ} (hp : 1 - ε < ‖p.1‖)
      (i j) : ∫ t, f (p - D t) * M i j t ∂ν = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [hf _ ?_, zero_mul]
    have h1 := norm_sub_norm_le p.1 (D t).1
    rw [Prod.fst_sub]
    linarith [(hDU t (mem_ball_zero_iff.1 ht).le).1]
  set G := fun i j (p : ℂ × ℂ) => χ p.2 * Φ i j p with hG
  have hGs (i j) : ContDiff ℝ ∞ (G i j) := (χ.contDiff.comp contDiff_snd).mul (hΦs i j)
  have hGt (i j) : tsupport (G i j) ⊆ closedBall 0 (1 - ε) ×ˢ closedBall 0 (R - ε / 2) := by
    refine closure_minimal (fun p hp => ⟨?_, ?_⟩) (isClosed_closedBall.prod isClosed_closedBall)
    · refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => hp ?_)
      exact mul_eq_zero_of_right _ (hfar hψ0 h1 i j)
    · refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => hp ?_)
      exact mul_eq_zero_of_left (χ.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le)) _
  have hGU (i j) : tsupport (G i j) ⊆ ball 0 1 ×ˢ ball 0 R := (hGt i j).trans (prod_mono
    (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith)))
  have hGc (i j) : HasCompactSupport (G i j) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) (hGt i j)
  have key : Tendsto (fun n => ∑ i, ∑ j, ∫ p, (fderiv ℝ (fderiv ℝ (G i j)) p (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ (G i j)) p (0, I) (0, I)) * β n p ![e i, e j]) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      h.tendsto_laplacian (hGs i j) (hGc i j) (hGU i j) (e i) (e j)
    simpa using h1
  refine key.congr' ?_
  filter_upwards [hc] with n hn
  -- the forms, cut off
  let χ₁ : ContDiffBump (0 : ℂ) := ⟨1 - ε, 1 - ε / 2, by linarith, by linarith⟩
  set κ : ℂ × ℂ → ℝ := fun p => χ₁ p.1 * χ p.2 with hκ
  have hκc : Continuous κ :=
    (χ₁.continuous.comp continuous_fst).mul (χ.continuous.comp continuous_snd)
  have hκt : tsupport κ ⊆ closedBall 0 (1 - ε / 2) ×ˢ closedBall 0 (R - ε / 2) := by
    refine closure_minimal (fun p hp => ⟨?_, ?_⟩) (isClosed_closedBall.prod isClosed_closedBall)
    · refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => hp ?_)
      exact mul_eq_zero_of_left (χ₁.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le)) _
    · refine mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => hp ?_)
      exact mul_eq_zero_of_right _ (χ.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le))
  have hκU : tsupport κ ⊆ ball 0 1 ×ˢ ball 0 R := hκt.trans (prod_mono
    (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith)))
  have hκs : HasCompactSupport κ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) hκt
  have hκ1 {p : ℂ × ℂ} (h1 : ‖p.1‖ ≤ 1 - ε) (h2 : ‖p.2‖ ≤ R - ε) : κ p = 1 := by
    rw [hκ]
    simp only
    rw [χ₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1),
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2), mul_one]
  set g := fun i j (p : ℂ × ℂ) => κ p * β n p ![e i, e j] with hg
  have hgc (i j) : Continuous (g i j) := continuous_of_tsupport fun p hp =>
    hκc.continuousAt.mul (((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
      ![e i, e j]).continuous.continuousAt).comp ((h.contDiffOn n).continuousOn.continuousAt
        (hU.mem_nhds (hκU (tsupport_mul_subset_left hp)))))
  have hgs (i j) : HasCompactSupport (g i j) := hκs.mul_right
  have hpt (i j) (p : ℂ × ℂ) : g i j p * ∫ t, ρ (p - D t) * M i j t ∂ν =
      (fderiv ℝ (fderiv ℝ (G i j)) p (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ (G i j)) p (0, I) (0, I)) * β n p ![e i, e j] := by
    have hd (a b : ℂ × ℂ) : fderiv ℝ (fderiv ℝ (Φ i j)) p a b =
        ∫ t, fderiv ℝ (fderiv ℝ ψ) (p - D t) a b * M i j t ∂ν := by
      have h1 (p : ℂ × ℂ) : fderiv ℝ (Φ i j) p b = ∫ t, fderiv ℝ ψ (p - D t) b * M i j t ∂ν :=
        (fderiv_integral_translate (ContinuousLinearMap.mul ℝ ℝ) (hψ.of_le (by simp)) hψc hDν
          (hMi i j) p b).2
      have h2 : ContDiff ℝ ∞ fun p => fderiv ℝ ψ p b :=
        (hψ.fderiv_right (by simp)).clm_apply contDiff_const
      rw [← fderiv_fderiv_eq (hΦs i j), funext h1]
      simp only [← fderiv_fderiv_eq hψ]
      exact (fderiv_integral_translate (ContinuousLinearMap.mul ℝ ℝ) (h2.of_le (by simp))
        (hψc.fderiv_apply ℝ b) hDν (hMi i j) p a).2
    have hdi (a b : ℂ × ℂ) :
        Integrable (fun t => fderiv ℝ (fderiv ℝ ψ) (p - D t) a b * M i j t) ν := by
      have h2 : ContDiff ℝ ∞ fun p => fderiv ℝ ψ p b :=
        (hψ.fderiv_right (by simp)).clm_apply contDiff_const
      simp only [← fderiv_fderiv_eq hψ]
      exact (fderiv_integral_translate (ContinuousLinearMap.mul ℝ ℝ) (h2.of_le (by simp))
        (hψc.fderiv_apply ℝ b) hDν (hMi i j) p a).1
    by_cases hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R
    · rcases lt_or_ge b ‖p.2‖ with hpb | hpb
      · simp [hg, h.eq_zero n p hp hpb]
      · have h1 : G i j =ᶠ[𝓝 p] Φ i j := by
          filter_upwards [continuousAt_snd.eventually (isOpen_ball.mem_nhds
            (show p.2 ∈ ball 0 (R - ε) from mem_ball_zero_iff.2 (by linarith)))] with q hq
          change χ q.2 * _ = _
          rw [χ.one_of_mem_closedBall (ball_subset_closedBall hq), one_mul]
        rw [h1.fderiv.fderiv_eq, hd, hd, ← integral_add (hdi _ _) (hdi _ _)]
        have h2 : ∫ t, ρ (p - D t) * M i j t ∂ν =
            ∫ t, (fderiv ℝ (fderiv ℝ ψ) (p - D t) (0, 1) (0, 1) * M i j t +
              fderiv ℝ (fderiv ℝ ψ) (p - D t) (0, I) (0, I) * M i j t) ∂ν := by
          refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
          rw [← add_mul, hψρ]
          have h3 := norm_sub_le p.2 (D t).2
          have h4 := (hDU t (mem_ball_zero_iff.1 ht).le).2
          have h5 := mem_ball_zero_iff.1 hp.2
          rw [Prod.snd_sub]
          linarith
        rw [← h2]
        by_cases hp1 : ‖p.1‖ ≤ 1 - ε
        · change κ p * _ * _ = _
          rw [hκ1 hp1 (by linarith)]
          ring
        · have h3 : ∀ p : ℂ × ℂ, ε < ‖p.1‖ → ρ p = 0 := fun p hp =>
            image_eq_zero_of_notMem_tsupport fun h3 => hp.not_ge
              ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 (hρs h3)))
          rw [hfar h3 (not_le.1 hp1), mul_zero, zero_mul]
    · have h1 : fderiv ℝ (fderiv ℝ (G i j)) p = 0 := image_eq_zero_of_notMem_tsupport fun h1 =>
        hp (hGU i j (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h1)))
      have h2 : κ p = 0 := image_eq_zero_of_notMem_tsupport fun h1 => hp (hκU h1)
      simp [hg, h1, h2]
  simp only [← hpt]
  -- Fubini's theorem
  have hF (i j) := integral_mul_integral_translate (μ := volume) (f := ρ)
    (hρ.continuous.integrable_of_hasCompactSupport hρc) (hgc i j) (hgs i j) hDν.neg (hMi i j)
  have hF' (i j) := (integral_mul_integral_translate (μ := volume)
    ((hgc i j).integrable_of_hasCompactSupport (hgs i j)) hρ.continuous hρc hDν (hMi i j)).2.2
  have h1 (i j) : ∫ p, g i j p * ∫ t, ρ (p - D t) * M i j t ∂ν =
      ∫ q, ρ q * ∫ t, g i j (q - (-D) t) * M i j t ∂ν := by
    rw [hF', (hF i j).2.2]
    congr 1 with t
    rw [← integral_add_right_eq_self _ (D t)]
    congr 2 with q
    simp [mul_comm]
  simp only [h1]
  rw [← Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hF i j).1,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hF i j).1]
  have h2 : ∫ q, ρ q * ∫ z in ball 0 1, β n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] =
      ∫ z in ball 0 1, β n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
    rw [integral_mul_const, hρ1, one_mul]
  rw [← h2]
  congr 1 with q
  by_cases hq : q ∈ closedBall (0 : ℂ × ℂ) ε
  · rw [← hn q hq]
    simp only [← Finset.mul_sum]
    congr 1
    have h3 (i j) : Integrable (fun t => g i j (q - (-D) t) * M i j t) ν :=
      integrable_translate (ContinuousLinearMap.mul ℝ ℝ) (hgc i j) (hgs i j) hDν.neg (hMi i j) q
    rw [← Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h3 i j,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h3 i j]
    refine setIntegral_congr_fun measurableSet_ball fun t ht => ?_
    have h4 := mem_closedBall_zero_iff.1 hq
    have h5 := hDU t (mem_ball_zero_iff.1 ht).le
    have h6 : q - (-D) t = q + D t := by rw [Pi.neg_apply, sub_neg_eq_add]
    have h7 : κ (q + D t) = 1 := hκ1
      ((norm_add_le q.1 (D t).1).trans (by linarith [norm_fst_le q]))
      ((norm_add_le q.2 (D t).2).trans (by linarith [norm_snd_le q]))
    simp only [hβ, hg, h6, h7, one_mul]
  · have h2 : ρ q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hρs h)
    simp [h2]

end EmbeddedContact
