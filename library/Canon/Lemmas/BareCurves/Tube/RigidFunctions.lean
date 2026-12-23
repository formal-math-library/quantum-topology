/-
Solutions of a linear equation along annuli and discs in the complex plane of dimension two.
-/
import Canon.Lemmas.BareCurves.HolomorphicComponents

/-!
# Fields along the curves of the model

The curves with boundary on the third Lagrangian of the model are annuli on a quadric
`ζ₀² + ζ₁² = Q` and discs. A field along them that solves the linearised equation gives functions
on the surface. This file shows that they are zero.

## Main results

* `BareCurves.eq_zero_of_quadric`: the annuli.
* `BareCurves.eq_zero_of_disc`: the discs.
-/

open Complex Manifold Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f g : S → ℂ}
  {p : S}

theorem partialDeriv_mul (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g p) (j : Fin 2) :
    partialDeriv (fun p => f p * g p) j p = f p * partialDeriv g j p + g p * partialDeriv f j p :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv _

theorem partialDeriv_add (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g p) (j : Fin 2) :
    partialDeriv (fun p => f p + g p) j p = partialDeriv f j p + partialDeriv g j p :=
  DFunLike.congr_fun (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv _

theorem partialDeriv_const (c : ℂ) (j : Fin 2) : partialDeriv (fun _ : S => c) j p = 0 :=
  DFunLike.congr_fun mfderiv_const _

theorem partialDeriv_conj (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p) (j : Fin 2) :
    partialDeriv (fun p => conj (f p)) j p = conj (partialDeriv f j p) :=
  (partialDeriv_comp_fderiv conjCLE.differentiableAt hf j).trans (by rw [conjCLE.fderiv]; rfl)

variable [BorderedRiemannSurface S] [CompactSpace S] {W : S → ℂ} {κ : ℝ}

/-- **Fields along an annulus.** -/
theorem eq_zero_of_quadric {ζ η : Fin 2 → S → ℂ} (hζ : ∀ j, IsHolomorphicFunction (ζ j))
    (hζ' : ∀ p, ∃ j, partialDeriv (ζ j) 1 p ≠ 0) {Q : ℝ} (hQ : Q ≠ 0)
    (hζQ : ∀ p, ζ 0 p ^ 2 + ζ 1 p ^ 2 = Q) (hη : ∀ j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (η j))
    (hW : IsHolomorphicFunction W) (hD : ∀ p, ∃ c : ℂ, ∀ j,
      partialDeriv (η j) 1 p + I * partialDeriv (η j) 0 p =
        c * partialDeriv (ζ j) 1 p - κ * (W p).re * conj (partialDeriv (ζ j) 1 p))
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (hb : ∀ p ∈ (𝓡∂ 2).boundary S,
      (‖ζ 0 p + I * ζ 1 p‖ = m ∧ (W p).re = 0 ∧ (ζ 0 p * η 0 p + ζ 1 p * η 1 p).im = 0) ∨
      (‖ζ 0 p + I * ζ 1 p‖ = M ∧ (W p).im = 0 ∧ (ζ 0 p * η 0 p + ζ 1 p * η 1 p).re = 0)) (p : S) :
    W p = 0 ∧ ∃ c : ℂ, ∀ j, η j p = c * partialDeriv (ζ j) 1 p := by
  have hd (j : Fin 2) (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (ζ j) p :=
    (hζ j).1.mdifferentiableAt (by simp)
  have hηd (j : Fin 2) (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (η j) p :=
    (hη j).mdifferentiableAt (by simp)
  have hI : IsHolomorphicFunction fun _ : S => I :=
    ⟨contMDiff_const, fun p => by rw [partialDeriv_const, partialDeriv_const, mul_zero]⟩
  have ha : IsHolomorphicFunction fun p => ζ 0 p + I * ζ 1 p := (hζ 0).add (hI.mul (hζ 1))
  have hζ0 (p : S) : ζ 0 p * partialDeriv (ζ 0) 1 p + ζ 1 p * partialDeriv (ζ 1) 1 p = 0 := by
    have h1 : (fun p => ζ 0 p * ζ 0 p + ζ 1 p * ζ 1 p) = fun _ => (Q : ℂ) :=
      funext fun p => by rw [← hζQ p]; ring
    have h2 := partialDeriv_const (p := p) (Q : ℂ) 1
    rw [← h1, partialDeriv_add (((hζ 0).mul (hζ 0)).1.mdifferentiableAt (by simp))
      (((hζ 1).mul (hζ 1)).1.mdifferentiableAt (by simp)), partialDeriv_mul (hd 0 p) (hd 0 p),
      partialDeriv_mul (hd 1 p) (hd 1 p)] at h2
    linear_combination h2 / 2
  have ha0 (p : S) : ζ 0 p + I * ζ 1 p ≠ 0 := fun h => hQ (ofReal_eq_zero.1 (by
    rw [← hζQ p]
    linear_combination (ζ 0 p - I * ζ 1 p) * h + ζ 1 p ^ 2 * I_sq))
  have ha1 (p : S) : partialDeriv (fun p => ζ 0 p + I * ζ 1 p) 1 p ≠ 0 := by
    rw [partialDeriv_add (hd 0 p) ((hI.mul (hζ 1)).1.mdifferentiableAt (by simp)),
      partialDeriv_mul (hI.1.mdifferentiableAt (by simp)) (hd 1 p), partialDeriv_const, mul_zero,
      add_zero]
    intro h
    have h1 : partialDeriv (ζ 1) 1 p = 0 := (mul_eq_zero.1 (by
      linear_combination hζ0 p - ζ 0 p * h :
        (ζ 1 p - I * ζ 0 p) * partialDeriv (ζ 1) 1 p = 0)).resolve_left fun h1 => ha0 p (by
          linear_combination I * h1 + ζ 0 p * I_sq)
    rcases Fin.exists_fin_two.1 (hζ' p) with h2 | h2
    · exact h2 (by linear_combination h - I * h1)
    · exact h2 h1
  have hne {m : ℝ} (hm : 0 < m) (p : S) (h : ∀ q ∈ connectedComponent p,
      q ∈ (𝓡∂ 2).boundary S → ‖ζ 0 q + I * ζ 1 q‖ = m) : False := by
    obtain ⟨q, hq, hqp⟩ := exists_ne_of_partialDeriv_ne_zero (ha1 p)
    exact hqp (eq_of_norm_eq_of_mem ha (fun q _ => ha0 q) hm h q hq)
  have hW0 : ∀ p, W p = 0 := by
    refine hW.eq_zero_of_re_im (fun p hp => (hb p hp).symm.imp (fun h => h.2.1) fun h => h.2.1)
      fun p => ⟨?_, ?_⟩ <;> by_contra! h
    · exact hne hm p fun q hq hqb => ((hb q hqb).resolve_right fun h1 => h q hq h1.2.1).1
    · exact hne hM p fun q hq hqb => ((hb q hqb).resolve_left fun h1 => h q hq h1.2.1).1
  have hh : IsHolomorphicFunction fun p => ζ 0 p * η 0 p + ζ 1 p * η 1 p := by
    have h1 (j : Fin 2) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => ζ j p * η j p :=
      (contDiff_fst.mul contDiff_snd).contMDiff.comp ((hζ j).1.prodMk_space (hη j))
    refine ⟨(h1 0).add (h1 1), fun p => ?_⟩
    have h2 (j : Fin 2) : partialDeriv (fun p => ζ 0 p * η 0 p + ζ 1 p * η 1 p) j p =
        ζ 0 p * partialDeriv (η 0) j p + η 0 p * partialDeriv (ζ 0) j p +
          (ζ 1 p * partialDeriv (η 1) j p + η 1 p * partialDeriv (ζ 1) j p) := by
      rw [partialDeriv_add ((h1 0).mdifferentiableAt (by simp))
        ((h1 1).mdifferentiableAt (by simp)), partialDeriv_mul (hd 0 p) (hηd 0 p),
        partialDeriv_mul (hd 1 p) (hηd 1 p)]
    obtain ⟨c, hc⟩ := hD p
    have h3 := hc 0
    have h4 := hc 1
    rw [hW0, zero_re, ofReal_zero, mul_zero, zero_mul, sub_zero] at h3 h4
    rw [h2, h2, (hζ 0).2, (hζ 1).2]
    linear_combination -I * (ζ 0 p * h3 + ζ 1 p * h4) - I * c * hζ0 p +
      (ζ 0 p * partialDeriv (η 0) 0 p + ζ 1 p * partialDeriv (η 1) 0 p) * I_sq
  have hh0 : ∀ p, ζ 0 p * η 0 p + ζ 1 p * η 1 p = 0 := by
    refine hh.eq_zero_of_re_im (fun p hp => (hb p hp).imp (fun h => h.2.2) fun h => h.2.2)
      fun p => ⟨?_, ?_⟩ <;> by_contra! h
    · exact hne hM p fun q hq hqb => ((hb q hqb).resolve_left fun h1 => h q hq h1.2.2).1
    · exact hne hm p fun q hq hqb => ((hb q hqb).resolve_right fun h1 => h q hq h1.2.2).1
  refine ⟨hW0 p, ?_⟩
  have h1 : η 0 p * partialDeriv (ζ 1) 1 p = η 1 p * partialDeriv (ζ 0) 1 p := by
    by_cases h2 : ζ 0 p = 0
    · refine mul_left_cancel₀ (a := ζ 1 p) (fun h3 => ha0 p (by rw [h2, h3]; simp)) ?_
      linear_combination η 0 p * hζ0 p - partialDeriv (ζ 0) 1 p * hh0 p
    · refine mul_left_cancel₀ h2 ?_
      linear_combination partialDeriv (ζ 1) 1 p * hh0 p - η 1 p * hζ0 p
  obtain ⟨j, hj⟩ := hζ' p
  refine ⟨η j p / partialDeriv (ζ j) 1 p, fun k => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  fin_cases j <;> fin_cases k <;> first | rfl | exact h1 | exact h1.symm

/-- **Fields along a disc.** -/
theorem eq_zero_of_disc (hf : IsHolomorphicFunction f) (hf' : ∀ p, partialDeriv f 1 p ≠ 0)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g) (hW : IsHolomorphicFunction W) (hκ : κ ≠ 0)
    (hD : ∀ p, partialDeriv g 1 p + I * partialDeriv g 0 p =
      -(2 * κ * (W p).re * conj (partialDeriv f 1 p))) {r : ℝ} (hr : 0 < r)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖f p‖ = r ∧ (W p).im = 0 ∧ (f p * g p).re = 0) (p : S) :
    W p = 0 ∧ g p = 0 := by
  have hfd (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p := hf.1.mdifferentiableAt (by simp)
  have hgd (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g p := hg.mdifferentiableAt (by simp)
  have hWd (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) W p := hW.1.mdifferentiableAt (by simp)
  have hW1 := eq_of_im_eq_zero hW fun p hp => (hb p hp).2.1
  have hW0 (p : S) : (W p).im = 0 := by
    obtain ⟨q, hq, hqb⟩ := hf.exists_mem_boundary (exists_ne_of_partialDeriv_ne_zero (hf' p))
    rw [← hW1 p q hq]
    exact (hb q hqb).2.1
  have hc (c : ℂ) : IsHolomorphicFunction fun _ : S => c :=
    ⟨contMDiff_const, fun p => by rw [partialDeriv_const, partialDeriv_const, mul_zero]⟩
  -- the holomorphic function
  let h : S → ℂ := fun p => g p + κ * W p * conj (f p)
  have hcd (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => conj (f p)) p :=
    (conjCLE.contDiff.contMDiff.comp hf.1).mdifferentiableAt (n := ∞) (by simp)
  have hκW := (hc κ).mul hW
  have hh : IsHolomorphicFunction h := by
    have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => κ * W p * conj (f p) :=
      (contDiff_fst.mul contDiff_snd).contMDiff.comp
        (hκW.1.prodMk_space (conjCLE.contDiff.contMDiff.comp hf.1))
    refine ⟨hg.add h1, fun p => ?_⟩
    have h2 (j : Fin 2) : partialDeriv h j p = partialDeriv g j p + (κ * W p *
        conj (partialDeriv f j p) + conj (f p) * partialDeriv (fun p => κ * W p) j p) := by
      rw [← partialDeriv_conj (hfd p),
        ← partialDeriv_mul (hκW.1.mdifferentiableAt (by simp)) (hcd p)]
      exact partialDeriv_add (hgd p) (h1.mdifferentiableAt (by simp)) j
    have h3 : ((W p).re : ℂ) = W p := Complex.ext rfl (hW0 p).symm
    have h4 := hD p
    rw [h3] at h4
    rw [h2, h2, hκW.2, hf.2, map_mul, conj_I]
    linear_combination -I * h4 + partialDeriv g 0 p * I_sq
  have hF := (hc I).mul ((hf.mul hh).add ((hc (-(κ * r ^ 2))).mul hW))
  have h0 (p : S) (hp : p ∈ (𝓡∂ 2).boundary S) : f p * h p + -(κ * r ^ 2) * W p = f p * g p := by
    have h1 := mul_conj' (f p)
    rw [(hb p hp).1] at h1
    linear_combination κ * W p * h1
  have h1 := eq_of_im_eq_zero hF fun p hp => by
    rw [h0 p hp, I_mul_im]
    exact (hb p hp).2.2
  have h2 (p : S) : W p = 0 ∧ f p * g p = 0 := by
    obtain ⟨q, hq, hqp⟩ := exists_ne_of_partialDeriv_ne_zero (hf' p)
    obtain ⟨x, hx, hxb⟩ := hf.exists_mem_boundary ⟨q, hq, hqp⟩
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ connectedComponent p, f y = 0 := by
      by_contra! h
      exact hqp (eq_of_norm_eq_of_mem hf h hr (fun q _ h => (hb q h).1) q hq)
    have h3 := mul_left_cancel₀ I_ne_zero (h1 p x hx)
    have h4 := mul_left_cancel₀ I_ne_zero (h1 p y hy)
    rw [h0 x hxb] at h3
    rw [hy0, zero_mul, zero_add, hW1 p y hy] at h4
    have h5 : W p = 0 := by
      refine Complex.ext ((mul_eq_zero.1 ?_).resolve_left
        (mul_ne_zero hκ (pow_ne_zero 2 hr.ne'))) (hW0 p)
      have h5 := congrArg re (h4.trans h3.symm)
      rw [(hb x hxb).2.2, ← ofReal_pow, ← ofReal_mul, ← ofReal_neg, re_ofReal_mul] at h5
      linarith
    refine ⟨h5, ?_⟩
    simpa [h, h5] using h4.symm
  refine ⟨(h2 p).1, ?_⟩
  by_cases h3 : f p = 0
  · have h4 : (fun p => f p * g p) = fun _ => 0 := funext fun p => (h2 p).2
    have h5 := partialDeriv_const (p := p) 0 1
    rw [← h4, partialDeriv_mul (hfd p) (hgd p), h3, zero_mul, zero_add] at h5
    exact (mul_eq_zero.1 h5).resolve_right (hf' p)
  · exact (mul_eq_zero.1 (h2 p).2).resolve_left h3

end BareCurves

end
