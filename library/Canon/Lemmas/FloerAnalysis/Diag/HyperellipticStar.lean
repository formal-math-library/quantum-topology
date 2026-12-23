/-
Connected sets on a hyperelliptic curve over the complement of rays.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticPoint
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# Complements of rays on a hyperelliptic curve

In a coordinate `τ` of the line in which the form is a multiple of `∏ (1 - κ i τ)` the rays from the
roots away from zero leave a star-shaped set, over which the form has a square root.  If one root
is put back, then the two sheets over this set meet there, so they make a connected dense set.

## Main definitions

* `FloerAnalysis.Diag.Hyperelliptic.csqrt`: the principal square root.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.isConnected_of_star`: every larger set is connected.
-/

open Set Topology Filter Complex

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

/-- The principal square root. -/
def csqrt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem csqrt_sq (z : ℂ) : csqrt z ^ 2 = z :=
  Complex.cpow_ofNat_inv_pow z 2

theorem csqrt_eq_zero_iff {z : ℂ} : csqrt z = 0 ↔ z = 0 := by
  rw [← sq_eq_zero_iff, csqrt_sq]

/-- The principal square root is holomorphic on the slit plane. -/
theorem differentiableAt_csqrt {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ csqrt z :=
  differentiableAt_id.cpow_const hz

/-- The principal square root is continuous on the slit plane and at zero. -/
theorem continuousAt_csqrt {z : ℂ} (hz : z ∈ slitPlane ∨ z = 0) : ContinuousAt csqrt z := by
  refine continuousAt_cpow_const_of_re_pos ?_ (by norm_num)
  rcases hz with (h | h) | rfl
  exacts [Or.inl h.le, Or.inr h, Or.inl le_rfl]

variable {ι : Type*}

/-- The complement of the rays from the roots, one root put back. -/
def star (κ : ι → ℂ) (j : ι) : Set ℂ :=
  {τ | (∀ i ≠ j, 1 - κ i * τ ∈ slitPlane) ∧ (1 - κ j * τ ∈ slitPlane ∨ 1 - κ j * τ = 0)}

theorem starConvex_star (κ : ι → ℂ) (j : ι) : StarConvex ℝ 0 (star κ j) := by
  intro τ hτ a b ha hb hab
  have key : ∀ i, 1 - κ i * (a • (0 : ℂ) + b • τ) = a • (1 : ℂ) + b • (1 - κ i * τ) := fun i => by
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    simp only [real_smul, mul_zero, zero_add, mul_one]
    linear_combination -this
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [key]
    exact starConvex_one_slitPlane (hτ.1 i hi) ha hb hab
  · rw [key]
    rcases hτ.2 with h | h
    · exact Or.inl (starConvex_one_slitPlane h ha hb hab)
    · rw [h, smul_zero, add_zero, real_smul, mul_one]
      rcases ha.eq_or_lt with rfl | ha
      · exact Or.inr ofReal_zero
      · exact Or.inl (Or.inl (by simpa using ha))

/-- Near a point that is not turned the turned ones are in the star. -/
theorem eventually_mem_star [Finite ι] (κ : ι → ℂ) (j : ι) (τ : ℂ) :
    ∀ᶠ θ : ℝ in 𝓝[≠] 0, τ * exp (θ * I) ∈ star κ j := by
  have h : ∀ i, ∀ᶠ θ : ℝ in 𝓝[≠] 0, 1 - κ i * (τ * exp (θ * I)) ∈ slitPlane := by
    intro i
    have hc : Continuous fun θ : ℝ => 1 - κ i * (τ * exp (θ * I)) := by fun_prop
    by_cases hi : 1 - κ i * τ ∈ slitPlane
    · refine nhdsWithin_le_nhds (hc.continuousAt.eventually
        (isOpen_slitPlane.eventually_mem ?_))
      simpa using hi
    · obtain ⟨hre, him⟩ := not_or.1 fun h => hi (mem_slitPlane_iff.2 h)
      rw [not_not, sub_im, one_im, zero_sub, neg_eq_zero] at him
      have hw : κ i * τ = ((κ i * τ).re : ℂ) := Complex.ext rfl (him.trans (ofReal_im _).symm)
      have hpos : 0 < (κ i * τ).re := by
        rw [sub_re, one_re] at hre
        linarith
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos),
        self_mem_nhdsWithin] with θ hθ hθ0
      refine mem_slitPlane_iff.2 (Or.inr ?_)
      rw [← mul_assoc, hw, sub_im, one_im, zero_sub, im_ofReal_mul, exp_ofReal_mul_I_im]
      refine neg_ne_zero.2 (mul_ne_zero hpos.ne' fun h => hθ0 ?_)
      exact (Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).1 h
  filter_upwards [eventually_all.2 h] with θ hθ
  exact ⟨fun i _ => hθ i, Or.inl (hθ j)⟩

variable {g : ℕ} [Fintype ι] {κ : ι → ℂ} {K p₀ p₁ q₀ q₁ : ℂ}

/-- Two linear forms with a non-zero determinant do not vanish together. -/
theorem ne_zero_or_ne_zero (hdet : p₀ * q₁ ≠ p₁ * q₀) (τ : ℂ) :
    p₀ + p₁ * τ ≠ 0 ∨ q₀ + q₁ * τ ≠ 0 := by
  by_contra h
  push Not at h
  exact hdet (by linear_combination q₁ * h.1 - p₁ * h.2)

/-- The square root of the form. -/
def starRoot (κ : ι → ℂ) (K τ : ℂ) : ℂ := csqrt K * ∏ i, csqrt (1 - κ i * τ)

theorem starRoot_sq (κ : ι → ℂ) (K τ : ℂ) : starRoot κ K τ ^ 2 = K * ∏ i, (1 - κ i * τ) := by
  simp only [starRoot, mul_pow, csqrt_sq, ← Finset.prod_pow]

theorem continuousOn_starRoot (κ : ι → ℂ) (K : ℂ) (j : ι) :
    ContinuousOn (starRoot κ K) (star κ j) := by
  refine continuousOn_const.mul (continuousOn_finsetProd _ fun i _ τ hτ => ?_)
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (continuousAt_csqrt ?_) (by fun_prop))
  by_cases hi : i = j
  · exact hi ▸ hτ.2
  · exact Or.inl (hτ.1 i hi)

/-- **A set over a star.**  A set on the curve that contains every point over a star with one root
put back is connected. -/
theorem isConnected_of_star (hdet : p₀ * q₁ ≠ p₁ * q₀)
    (hF : ∀ τ, form g (p₀ + p₁ * τ) (q₀ + q₁ * τ) = K * ∏ i, (1 - κ i * τ)) {j : ι}
    (hj : κ j ≠ 0) (hjt : ∀ i ≠ j, 1 - κ i / κ j ∈ slitPlane) {X : Set (Curve g)}
    (hX : ∀ τ ∈ star κ j, ∀ Y, IsWeighted g (p₀ + p₁ * τ) (q₀ + q₁ * τ) Y →
      point g (p₀ + p₁ * τ) (q₀ + q₁ * τ) Y ∈ X) : IsConnected X := by
  have hw : ∀ {τ Y}, Y ^ 2 = K * ∏ i, (1 - κ i * τ) →
      IsWeighted g (p₀ + p₁ * τ) (q₀ + q₁ * τ) Y := fun h =>
    ⟨ne_zero_or_ne_zero hdet _, h.trans (hF _).symm⟩
  let σ : ℂ → ℂ → Curve g := fun c τ => point g (p₀ + p₁ * τ) (q₀ + q₁ * τ) (c * starRoot κ K τ)
  have hσ : ∀ {c : ℂ}, c ^ 2 = 1 → ∀ τ, IsWeighted g (p₀ + p₁ * τ) (q₀ + q₁ * τ)
      (c * starRoot κ K τ) := fun hc τ => hw (by rw [mul_pow, hc, one_mul, starRoot_sq])
  -- each sheet is connected
  have hV : IsPreconnected (star κ j) :=
    ((starConvex_star κ j).isPathConnected
      ⟨fun i _ => by simp, by simp⟩).isConnected.isPreconnected
  have hs : ∀ {c : ℂ}, c ^ 2 = 1 → IsPreconnected (σ c '' star κ j) := fun {c} hc =>
    hV.image _ (continuousOn_point (by fun_prop) (by fun_prop)
      (continuousOn_const.mul (continuousOn_starRoot κ K j)) fun τ _ => hσ hc τ)
  -- they meet over the root
  have hroot : (κ j)⁻¹ ∈ star κ j := ⟨fun i hi => by simpa [div_eq_mul_inv] using hjt i hi,
    Or.inr (by rw [mul_inv_cancel₀ hj, sub_self])⟩
  have h0 : starRoot κ K (κ j)⁻¹ = 0 := by
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [csqrt_eq_zero_iff, mul_inv_cancel₀ hj, sub_self]
  have hA : IsPreconnected (σ 1 '' star κ j ∪ σ (-1) '' star κ j) :=
    IsPreconnected.union (σ 1 (κ j)⁻¹) (mem_image_of_mem _ hroot)
      ⟨_, hroot, by simp only [σ, h0, mul_zero]⟩ (hs (by norm_num)) (hs (by norm_num))
  have hAX : σ 1 '' star κ j ∪ σ (-1) '' star κ j ⊆ X := by
    refine union_subset ?_ ?_ <;> rintro _ ⟨τ, hτ, rfl⟩
    exacts [hX τ hτ _ (hσ (by norm_num) τ), hX τ hτ _ (hσ (by norm_num) τ)]
  refine ⟨⟨_, hAX (Or.inl (mem_image_of_mem _ hroot))⟩, hA.subset_closure hAX ?_⟩
  -- they are dense
  let F : ℂ → ℂ := fun τ => K * ∏ i, (1 - κ i * τ)
  have hfin : ∀ {τ Y}, IsWeighted g (p₀ + p₁ * τ) (q₀ + q₁ * τ) Y →
      point g (p₀ + p₁ * τ) (q₀ + q₁ * τ) Y ∈ closure (σ 1 '' star κ j ∪ σ (-1) '' star κ j) := by
    intro τ Y h
    have hY : Y ^ 2 = F τ := h.2.trans (hF τ)
    have hFc : Continuous F := by fun_prop
    let T : ℝ → ℂ := fun θ => τ * exp (θ * I)
    have hT : Continuous T := by fun_prop
    have hT0 : T 0 = τ := by simp [T]
    obtain ⟨Z, hZ, hZ0, hZc⟩ : ∃ Z : ℝ → ℂ, (∀ θ, Z θ ^ 2 = F (T θ)) ∧ Z 0 = Y ∧
        ContinuousAt Z 0 := by
      by_cases h0 : F τ = 0
      · refine ⟨fun θ => csqrt (F (T θ)), fun θ => csqrt_sq _, ?_, ?_⟩
        · show csqrt (F (T 0)) = Y
          rw [hT0, h0, csqrt_eq_zero_iff.2 rfl]
          rw [h0] at hY
          exact (pow_eq_zero_iff two_ne_zero |>.1 hY).symm
        · refine ContinuousAt.comp (continuousAt_csqrt (Or.inr ?_)) (hFc.comp hT).continuousAt
          rw [hT0, h0]
      · refine ⟨fun θ => Y * csqrt (F (T θ) / F τ), fun θ => ?_, ?_, ?_⟩
        · rw [mul_pow, csqrt_sq, hY, mul_div_cancel₀ _ h0]
        · show Y * csqrt (F (T 0) / F τ) = Y
          rw [hT0, div_self h0, csqrt, one_cpow, mul_one]
        · refine continuousAt_const.mul (ContinuousAt.comp (continuousAt_csqrt (Or.inl ?_))
            ((hFc.comp hT).div_const _).continuousAt)
          rw [hT0, div_self h0]
          exact one_mem_slitPlane
    have hlim : ContinuousAt (fun θ => point g (p₀ + p₁ * T θ) (q₀ + q₁ * T θ) (Z θ)) 0 := by
      rw [← continuousWithinAt_univ]
      exact continuousWithinAt_point (mem_univ _) (by fun_prop) (by fun_prop)
        hZc.continuousWithinAt fun θ _ => hw (hZ θ)
    have hlim' := hlim.tendsto
    rw [hT0, hZ0] at hlim'
    refine mem_closure_of_tendsto (hlim'.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [eventually_mem_star κ j τ] with θ hθ
    have hsq : Z θ ^ 2 = starRoot κ K (T θ) ^ 2 := by rw [hZ, starRoot_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact Or.inl ⟨T θ, hθ, by simp only [σ, one_mul, e]⟩
    · exact Or.inr ⟨T θ, hθ, by simp only [σ, neg_mul, one_mul, e]⟩
  set N : Set (Curve g) :=
    {point g p₁ q₁ (csqrt (form g p₁ q₁)), point g p₁ q₁ (-csqrt (form g p₁ q₁))}
  have hN : univ \ N ⊆ closure (σ 1 '' star κ j ∪ σ (-1) '' star κ j) := by
    rintro r ⟨-, hr⟩
    obtain ⟨p, q, Y, h, rfl⟩ := exists_point_eq r
    have hd : p₀ * q₁ - p₁ * q₀ ≠ 0 := sub_ne_zero.2 hdet
    set a := (p * q₁ - p₁ * q) / (p₀ * q₁ - p₁ * q₀)
    set b := (p₀ * q - p * q₀) / (p₀ * q₁ - p₁ * q₀)
    have hp : p = a * p₀ + b * p₁ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
    have hq : q = a * q₀ + b * q₁ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        rintro hb
        rw [ha, hb] at hp hq
        rcases h.1 with h' | h'
        exacts [h' (by simpa using hp), h' (by simpa using hq)]
      rw [ha, zero_mul, zero_add] at hp hq
      rw [hp, hq] at h hr
      obtain ⟨Y', h', e⟩ := exists_point_of_mul hb h
      rw [← e] at hr
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h'.2.trans (csqrt_sq _).symm) with e' | e'
      · exact absurd (Or.inl (by rw [e'])) hr
      · exact absurd (Or.inr (by rw [e']; rfl)) hr
    · have hp' : p = a * (p₀ + p₁ * (b / a)) := by rw [hp]; field_simp
      have hq' : q = a * (q₀ + q₁ * (b / a)) := by rw [hq]; field_simp
      rw [hp', hq'] at h ⊢
      obtain ⟨Y', h', e⟩ := exists_point_of_mul ha h
      rw [← e]
      exact hfin h'
  have hdense : Dense (univ \ N) := dense_univ.sdiff_finite (by simp [N])
  rw [(dense_closure.1 (hdense.mono hN)).closure_eq]
  exact subset_univ _

end FloerAnalysis.Diag.Hyperelliptic

end
