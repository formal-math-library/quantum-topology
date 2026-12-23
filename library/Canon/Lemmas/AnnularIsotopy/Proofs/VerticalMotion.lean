/-
Vertical motions of annular tangles.
-/
import Canon.Lemmas.AnnularIsotopy.Proofs.SteepPoints
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Motion
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.SameWord

/-!
# Vertical motions of annular tangles

The points of an annular tangle are moved on vertical lines, where they keep their order.  If the
boundary of the annulus stays fixed, this is an isotopy.

## Main results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_isIsotopic_vertical`
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

variable {a b : ShadedObj}

/-- **Vertical motions.** The height of every point grows by `k`, so that points of a vertical line
keep their order, and the boundary of the annulus is fixed.  The image of a tangle is an isotopic
tangle. -/
theorem GeometricTangle.exists_isIsotopic_vertical (T : GeometricTangle a b) {k : ℂ → ℝ}
    (hfr : ∀ p ∈ frontier (annulus a.weight b.weight), k p = 0)
    (hmark : ∀ p ∈ annulusMarks a.weight b.weight, ∀ᶠ z in 𝓝 p, k z = 0)
    (hmono : ∀ x, StrictMono fun y => y + k ⟨x, y⟩)
    (hk : ∀ p ∈ T.curve, ∃ k' : ℂ → ℝ, ContDiff ℝ ∞ k' ∧ (∀ᶠ z in 𝓝 p, k z = k' z) ∧
      -1 < fderiv ℝ k' p Complex.I) :
    ∃ T' : GeometricTangle a b, T.IsIsotopic T' ∧
      T'.curve = (fun z => (⟨z.re, z.im + k z⟩ : ℂ)) '' T.curve := by
  let F : ℂ → ℂ := fun z => ⟨z.re, z.im + k z⟩
  have hF : ∀ (σ : ℝ) z, z + σ • (F z - z) = ⟨z.re, z.im + σ * k z⟩ := fun σ z => by
    apply Complex.ext <;> simp [F]
  have hinj : ∀ σ ∈ Icc (0 : ℝ) 1, Function.Injective fun z => z + σ • (F z - z) := by
    intro σ hσ z z' h
    simp only [hF, Complex.mk.injEq] at h
    obtain ⟨hre, him⟩ := h
    have key : ∀ {z z' : ℂ}, z.re = z'.re → z.im < z'.im →
        z.im + σ * k z < z'.im + σ * k z' := fun {z z'} hre hlt => by
      have h1 : z.im + k z < z'.im + k z' := by
        have h2 := hmono z.re hlt
        simp only at h2
        rwa [show (⟨z.re, z'.im⟩ : ℂ) = z' by rw [hre]] at h2
      have h2 := add_mul_sub_lt hσ hlt h1
      simpa using h2
    rcases lt_trichotomy z.im z'.im with h | h | h
    · exact absurd him (key hre h).ne
    · exact Complex.ext hre h
    · exact absurd him (key hre.symm h).ne'
  -- curves through a point of the tangle
  have hloc : ∀ p ∈ T.curve, ∃ x y : ℝ → ℝ, ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ x 0 = p.re ∧
      y 0 = p.im ∧ (∀ ε > 0, ∀ᶠ q in 𝓝 p, q ∈ T.curve → ∃ t, |t| < ε ∧ x t = q.re ∧ y t = q.im) ∧
      (deriv y 0 = 0 → deriv x 0 ≠ 0 ∧ p ∉ annulusMarks a.weight b.weight) := by
    intro p hp
    have hadd : ∀ c : ℝ, ContDiff ℝ ∞ fun t => c + t := fun c => contDiff_const.add contDiff_id
    have hder : ∀ c : ℝ, deriv (fun t => c + t) 0 = 1 := fun c => by simp
    rcases isSteepAt_or hp with ⟨g, hg, hgp, h⟩ | ⟨hm, f, hf, hfp, -, h⟩
    · refine ⟨fun t => g (p.im + t), fun t => p.im + t, hg.comp (hadd _), hadd _, by simp [hgp],
        by simp, fun ε hε => ?_, fun h0 => absurd h0 (by rw [hder]; exact one_ne_zero)⟩
      filter_upwards [h, Complex.continuous_im.continuousAt.eventually
        (Metric.ball_mem_nhds _ hε)] with q hq hq' hqT
      exact ⟨q.im - p.im, hq', by simp only [add_sub_cancel, ← (hq.1 hqT).2],
        add_sub_cancel _ _⟩
    · refine ⟨fun t => p.re + t, fun t => f (p.re + t), hadd _, hf.comp (hadd _), by simp,
        by simp [hfp], fun ε hε => ?_, fun _ => ⟨by rw [hder]; exact one_ne_zero, hm⟩⟩
      filter_upwards [h, Complex.continuous_re.continuousAt.eventually
        (Metric.ball_mem_nhds _ hε)] with q hq hq' hqT
      exact ⟨q.re - p.re, hq', add_sub_cancel _ _, by simp only [add_sub_cancel, ← hq.1 hqT]⟩
  obtain ⟨H, hH, h1⟩ := exists_isAmbientIsotopyRel_of_segments
    (isClosed_annulus a.weight b.weight) T.isCompact (F := F)
    (fun σ hσ => (hinj σ hσ).injOn) (fun p hp => by
      obtain ⟨x, y, hx, hy, hx0, hy0, hcov, hd⟩ := hloc p hp
      obtain ⟨k', hk', hkk, hkI⟩ := hk p hp
      have hp0 : (⟨x 0, y 0⟩ : ℂ) = p := by rw [hx0, hy0]
      have hK : ContDiff ℝ ∞ fun t => k' ⟨x t, y t⟩ := hk'.comp (contDiff_mk hx hy)
      have hdK : deriv (fun t => k' ⟨x t, y t⟩) 0 = fderiv ℝ k' p ⟨deriv x 0, deriv y 0⟩ := by
        have h2 : HasDerivAt (fun t => (⟨x t, y t⟩ : ℂ)) ⟨deriv x 0, deriv y 0⟩ 0 :=
          Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hx.differentiable (by simp) 0).hasDerivAt.prodMk
              (hy.differentiable (by simp) 0).hasDerivAt)
        have h3 : HasFDerivAt k' (fderiv ℝ k' p) (⟨x 0, y 0⟩ : ℂ) := by
          rw [hp0]
          exact (hk'.differentiable (by simp) p).hasFDerivAt
        exact (h3.comp_hasDerivAt (0 : ℝ) h2).deriv
      have hvel : ∀ σ, deriv (fun t => (⟨x t, y t⟩ : ℂ)) 0 +
          σ • (deriv (fun t => (⟨x t, y t + k' ⟨x t, y t⟩⟩ : ℂ)) 0 -
            deriv (fun t => (⟨x t, y t⟩ : ℂ)) 0) =
          ⟨deriv x 0, deriv y 0 + σ * deriv (fun t => k' ⟨x t, y t⟩) 0⟩ := fun σ => by
        rw [deriv_mk_add_smul_sub hx hy hx (hy.add hK),
          deriv_fun_add (hy.differentiable (by simp) 0) (hK.differentiable (by simp) 0)]
        apply Complex.ext <;> simp
      refine ⟨fun t => ⟨x t, y t⟩, fun t => ⟨x t, y t + k' ⟨x t, y t⟩⟩, contDiff_mk hx hy,
        contDiff_mk hx (hy.add hK), hp0, ?_, fun ε hε => ?_, fun σ hσ => ?_⟩
      · simp only [← hkk.self_of_nhds, F, hx0, hy0]
      · filter_upwards [hcov ε hε, hkk] with q hq hq' hqT
        obtain ⟨t, ht, h2, h3⟩ := hq hqT
        refine ⟨t, ht, by rw [h2, h3], ?_⟩
        rw [h2, h3, show (⟨q.re, q.im⟩ : ℂ) = q from rfl, ← hq']
      · rw [hvel, hF]
        by_cases hpf : p ∈ frontier (annulus a.weight b.weight)
        · have hpm : p ∈ annulusMarks a.weight b.weight := T.inter_frontier.subset ⟨hp, hpf⟩
          have hp1 : k p = 0 := hfr p hpf
          refine Or.inr ⟨by simp only [F, hp1, add_zero], Complex.imCLM, ?_,
            eventually_im_eq_of_mem_frontier hpm⟩
          have h2 : fderiv ℝ k' p = 0 := by
            have h3 : k' =ᶠ[𝓝 p] fun _ => 0 := by
              filter_upwards [hkk, hmark p hpm] with z hz hz'
              rw [← hz, hz']
            rw [h3.fderiv_eq, fderiv_fun_const]
            rfl
          rw [hdK, h2]
          simp only [zero_apply, mul_zero, add_zero, Complex.imCLM_apply]
          exact fun h0 => (hd h0).2 hpm
        · refine Or.inl ⟨fun h0 => ?_, fun h0 => ?_⟩
          · obtain ⟨h2, h3⟩ := Complex.ext_iff.1 h0
            have h2' : deriv x 0 = 0 := h2
            have h3' : deriv y 0 + σ * deriv (fun t => k' ⟨x t, y t⟩) 0 = 0 := h3
            have h4 : (⟨0, deriv y 0⟩ : ℂ) = deriv y 0 • Complex.I := by
              apply Complex.ext <;> simp
            rw [hdK, h2', h4, map_smul, smul_eq_mul] at h3'
            have h5 : deriv y 0 * (1 + σ * fderiv ℝ k' p Complex.I) = 0 := by linarith
            rcases mul_eq_zero.1 h5 with h6 | h6
            · exact (hd h6).1 h2'
            · have h7 := add_mul_sub_lt hσ zero_lt_one (neg_lt_iff_pos_add'.1 hkI)
              simp only [sub_self, mul_zero, add_zero, add_sub_cancel_left] at h7
              exact h7.ne' h6
          · have h2 := hF σ (⟨p.re, p.im + σ * k p⟩ : ℂ)
            rw [hfr _ h0, mul_zero, add_zero] at h2
            have h3 := hinj σ hσ (h2.trans (hF σ p).symm)
            exact hpf (h3 ▸ h0))
  obtain ⟨T', hT', hi⟩ := Examples.exists_isIsotopic_of_isAmbientIsotopyRel T hH
  exact ⟨T', hi, hT'.trans (image_congr h1)⟩

end ComparisonTheorems.AnnularIsotopy
