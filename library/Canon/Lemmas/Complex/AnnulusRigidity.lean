import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The annuli `1/2 ≤ |z| ≤ 2` and `1/2 ≤ |z| ≤ 8` are not biholomorphic

A homeomorphism of the closed annulus `1/2 ≤ |z| ≤ 2` onto the closed annulus `1/2 ≤ |z| ≤ 8`
that is holomorphic inside and maps the open annulus onto the open annulus does not exist: after
an inversion `z ↦ 1 / z` it maps the inner circle to the inner circle, and then `f z / (2 z²)` has
modulus one on both boundary circles, so it is constant by the maximum principle for it and for
its inverse, and `f z = 2 c z²` is not injective.
-/

open Set Metric

namespace Complex

/-- The open annulus `1/2 < |z| < 2` is preconnected: it is the image of a strip under polar
coordinates. -/
theorem isPreconnected_annulus_half_two : IsPreconnected {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
  have h : {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo (1 / 2 : ℝ) 2 ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
      have hn : ‖(t : ℂ) * exp (θ * I)‖ = t := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
      show 1 / 2 < ‖(t : ℂ) * exp (θ * I)‖ ∧ ‖(t : ℂ) * exp (θ * I)‖ < 2
      rw [hn]
      exact ht
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- A function on the closed annulus `1/2 ≤ |z| ≤ 2` without zeros, continuous, holomorphic
inside, of modulus `1/2` on the inner circle and `8` on the outer circle, takes the same value at
`1` and at `-1`: it is `2 c z²`. -/
theorem eq_neg_one_of_norm_eq_on_circles {f : ℂ → ℂ}
    (hc : ContinuousOn f {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hd : DifferentiableOn ℂ f {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})
    (hne : ∀ z, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 → f z ≠ 0)
    (hin : ∀ z, ‖z‖ = 1 / 2 → ‖f z‖ = 1 / 2) (hout : ∀ z, ‖z‖ = 2 → ‖f z‖ = 8) :
    f 1 = f (-1) := by
  set U : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} with hU
  set K : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hK
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hKc : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hcl : closure U ⊆ K := closure_minimal hUK hKc
  have hz0 : ∀ z ∈ K, z ≠ 0 := by
    rintro z hz rfl
    have h1 : (1 : ℝ) / 2 ≤ ‖(0 : ℂ)‖ := hz.1
    rw [norm_zero] at h1
    norm_num at h1
  have hden : ∀ z ∈ K, (2 : ℂ) * z ^ 2 ≠ 0 := fun z hz =>
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (hz0 z hz))
  have hfr : ∀ z ∈ frontier U, ‖z‖ = 1 / 2 ∨ ‖z‖ = 2 := by
    intro z hz
    rw [frontier, hUo.interior_eq] at hz
    have hzK := hcl hz.1
    by_contra hcon
    rw [not_or] at hcon
    exact hz.2 ⟨lt_of_le_of_ne hzK.1 (Ne.symm hcon.1), lt_of_le_of_ne hzK.2 hcon.2⟩
  have hUb : Bornology.IsBounded U :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.2.le
  have hnorm : ∀ z, ‖(2 : ℂ) * z ^ 2‖ = 2 * ‖z‖ ^ 2 := fun z => by
    rw [norm_mul, norm_pow, Complex.norm_two]
  -- the quotient `f z / (2 z²)` and its inverse have modulus one on the boundary circles
  have hd1 : DiffContOnCl ℂ (fun z => f z / (2 * z ^ 2)) U :=
    ⟨hd.div (by fun_prop) fun z hz => hden z (hUK hz),
      (hc.div (by fun_prop) hden).mono hcl⟩
  have hd2 : DiffContOnCl ℂ (fun z => (2 * z ^ 2) / f z) U :=
    ⟨DifferentiableOn.div (by fun_prop) hd fun z hz => hne z (hUK hz).1 (hUK hz).2,
      (ContinuousOn.div (by fun_prop) hc fun z hz => hne z hz.1 hz.2).mono hcl⟩
  have hb1 : ∀ z ∈ frontier U, ‖f z / (2 * z ^ 2)‖ ≤ 1 := by
    intro z hz
    rw [norm_div, hnorm]
    rcases hfr z hz with h | h
    · rw [hin z h, h]; norm_num
    · rw [hout z h, h]; norm_num
  have hb2 : ∀ z ∈ frontier U, ‖(2 * z ^ 2) / f z‖ ≤ 1 := by
    intro z hz
    rw [norm_div, hnorm]
    rcases hfr z hz with h | h
    · rw [hin z h, h]; norm_num
    · rw [hout z h, h]; norm_num
  have hone : ∀ z ∈ U, ‖f z / (2 * z ^ 2)‖ = 1 := by
    intro z hz
    have h1 := norm_le_of_forall_mem_frontier_norm_le hUb hd1 hb1 (subset_closure hz)
    have h2 := norm_le_of_forall_mem_frontier_norm_le hUb hd2 hb2 (subset_closure hz)
    have hf0 : 0 < ‖f z‖ := norm_pos_iff.2 (hne z (hUK hz).1 (hUK hz).2)
    have hq0 : 0 < ‖(2 : ℂ) * z ^ 2‖ := norm_pos_iff.2 (hden z (hUK hz))
    rw [norm_div] at h1 h2 ⊢
    rw [div_le_one hq0] at h1
    rw [div_le_one hf0] at h2
    rw [div_eq_one_iff_eq hq0.ne']
    exact le_antisymm h1 h2
  have h1U : (1 : ℂ) ∈ U := by
    show 1 / 2 < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < 2
    rw [norm_one]; norm_num
  have hm1U : (-1 : ℂ) ∈ U := by
    show 1 / 2 < ‖(-1 : ℂ)‖ ∧ ‖(-1 : ℂ)‖ < 2
    rw [norm_neg, norm_one]; norm_num
  have hmax : IsMaxOn (norm ∘ fun z => f z / (2 * z ^ 2)) U 1 := fun z hz => by
    show ‖f z / (2 * z ^ 2)‖ ≤ ‖f 1 / (2 * 1 ^ 2)‖
    rw [hone z hz, hone 1 h1U]
  have heq := eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_annulus_half_two hUo
    hd1.differentiableOn h1U hmax hm1U
  have heq' : f (-1) / (2 * (-1) ^ 2) = f 1 / (2 * 1 ^ 2) := heq
  have h2 : (2 : ℂ) * (-1) ^ 2 = 2 * 1 ^ 2 := by norm_num
  rw [h2] at heq'
  exact ((div_left_inj' (by norm_num : (2 : ℂ) * 1 ^ 2 ≠ 0)).1 heq').symm

/-- There is no homeomorphism of the closed annulus `1/2 ≤ |z| ≤ 2` onto the closed annulus
`1/2 ≤ |z| ≤ 8` that is holomorphic inside and maps the open annulus onto the open annulus. -/
theorem not_bijOn_annulus_two_eight (f : ℂ → ℂ)
    (hb : BijOn f {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 8})
    (hc : ContinuousOn f {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hbi : BijOn f {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 8})
    (hd : DifferentiableOn ℂ f {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}) : False := by
  set K : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hK
  set U : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} with hU
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hz0 : ∀ z ∈ K, z ≠ 0 := by
    rintro z hz rfl
    have h1 : (1 : ℝ) / 2 ≤ ‖(0 : ℂ)‖ := hz.1
    rw [norm_zero] at h1
    norm_num at h1
  have hne : ∀ z, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 → f z ≠ 0 := by
    intro z h1 h2 h0
    have h := (hb.mapsTo (show z ∈ K from ⟨h1, h2⟩)).1
    rw [h0, norm_zero] at h
    norm_num at h
  -- the boundary circles are mapped into the boundary circles
  have hbd : ∀ z ∈ K, z ∉ U → ‖f z‖ = 1 / 2 ∨ ‖f z‖ = 8 := by
    intro z hz hzU
    have h := hb.mapsTo hz
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨z', hz', he⟩ := hbi.surjOn (show f z ∈ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 8} from
      ⟨lt_of_le_of_ne h.1 (Ne.symm hcon.1), lt_of_le_of_ne h.2 hcon.2⟩)
    rw [hb.injOn (hUK hz') hz he] at hz'
    exact hzU hz'
  have hin : ∀ z ∈ U, ‖f z‖ ≠ 1 / 2 ∧ ‖f z‖ ≠ 8 := fun z hz =>
    ⟨(hbi.mapsTo hz).1.ne', (hbi.mapsTo hz).2.ne⟩
  -- on each boundary circle the modulus is constant
  have hconst : ∀ r : ℝ, r = 1 / 2 ∨ r = 2 →
      (∀ z, ‖z‖ = r → ‖f z‖ = 1 / 2) ∨ (∀ z, ‖z‖ = r → ‖f z‖ = 8) := by
    intro r hr
    have hsub : ∀ z : ℂ, ‖z‖ = r → z ∈ K ∧ z ∉ U := by
      intro z hz
      rcases hr with rfl | rfl
      · exact ⟨⟨hz.ge, by rw [hz]; norm_num⟩, fun h => h.1.ne' hz⟩
      · exact ⟨⟨by rw [hz]; norm_num, hz.le⟩, fun h => h.2.ne hz⟩
    by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, h₂⟩⟩ := hcon
    have h₁' : ‖f z₁‖ = 8 := (hbd z₁ (hsub z₁ hz₁).1 (hsub z₁ hz₁).2).resolve_left h₁
    have h₂' : ‖f z₂‖ = 1 / 2 := (hbd z₂ (hsub z₂ hz₂).1 (hsub z₂ hz₂).2).resolve_right h₂
    have hsph : IsPreconnected (sphere (0 : ℂ) r) :=
      isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 r
    have hcn : ContinuousOn (fun z => ‖f z‖) (sphere (0 : ℂ) r) :=
      (hc.mono fun z hz => (hsub z (mem_sphere_zero_iff_norm.1 hz)).1).norm
    obtain ⟨z, hz, hz'⟩ := hsph.intermediate_value (mem_sphere_zero_iff_norm.2 hz₂)
      (mem_sphere_zero_iff_norm.2 hz₁) hcn
      (show (1 : ℝ) ∈ Icc ‖f z₂‖ ‖f z₁‖ by rw [h₁', h₂']; norm_num)
    have hz'' : ‖f z‖ = 1 := hz'
    rcases hbd z (hsub z (mem_sphere_zero_iff_norm.1 hz)).1
      (hsub z (mem_sphere_zero_iff_norm.1 hz)).2 with h | h <;> rw [h] at hz'' <;>
      norm_num at hz''
  -- both values are taken on the boundary circles
  have hval : ∀ w : ℂ, ‖w‖ = 1 / 2 ∨ ‖w‖ = 8 → ∃ z, (‖z‖ = 1 / 2 ∨ ‖z‖ = 2) ∧ f z = w := by
    intro w hw
    have hwK : w ∈ {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 8} := by
      rcases hw with h | h
      · exact ⟨h.ge, by rw [h]; norm_num⟩
      · exact ⟨by rw [h]; norm_num, h.le⟩
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hwK
    refine ⟨z, ?_, rfl⟩
    by_contra hcon
    rw [not_or] at hcon
    have hzU : z ∈ U := ⟨lt_of_le_of_ne hz.1 (Ne.symm hcon.1), lt_of_le_of_ne hz.2 hcon.2⟩
    rcases hw with h | h
    · exact (hin z hzU).1 h
    · exact (hin z hzU).2 h
  have h1K : (1 : ℂ) ∈ K := by
    show 1 / 2 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 2
    rw [norm_one]; norm_num
  have hm1K : (-1 : ℂ) ∈ K := by
    show 1 / 2 ≤ ‖(-1 : ℂ)‖ ∧ ‖(-1 : ℂ)‖ ≤ 2
    rw [norm_neg, norm_one]; norm_num
  have hinj : f 1 ≠ f (-1) := fun h => by
    have := hb.injOn h1K hm1K h
    norm_num at this
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real]; norm_num
  have height : ‖((8 : ℝ) : ℂ)‖ = 8 := by
    rw [Complex.norm_real]; norm_num
  rcases hconst (1 / 2) (Or.inl rfl) with h₁ | h₁ <;> rcases hconst 2 (Or.inr rfl) with h₂ | h₂
  · obtain ⟨z, hz, he⟩ := hval ((8 : ℝ) : ℂ) (Or.inr height)
    have h8 : ‖f z‖ = 8 := by rw [he, height]
    rcases hz with hz | hz
    · rw [h₁ z hz] at h8; norm_num at h8
    · rw [h₂ z hz] at h8; norm_num at h8
  · exact hinj (eq_neg_one_of_norm_eq_on_circles hc hd hne h₁ h₂)
  · -- the inner circle goes to the outer circle: precompose with the inversion
    have hinvK : MapsTo (fun z : ℂ => z⁻¹) K K := by
      intro z hz
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      show 1 / 2 ≤ ‖z⁻¹‖ ∧ ‖z⁻¹‖ ≤ 2
      rw [norm_inv]
      constructor
      · rw [one_div, inv_le_inv₀ two_pos hpos]; exact hz.2
      · rw [inv_le_comm₀ hpos two_pos, ← one_div]; exact hz.1
    have hinvU : MapsTo (fun z : ℂ => z⁻¹) U U := by
      intro z hz
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z (hUK hz))
      show 1 / 2 < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < 2
      rw [norm_inv]
      constructor
      · rw [one_div, inv_lt_inv₀ two_pos hpos]; exact hz.2
      · rw [inv_lt_comm₀ hpos two_pos, ← one_div]; exact hz.1
    have hc' : ContinuousOn (fun z => f z⁻¹) K :=
      hc.comp (continuousOn_inv₀.mono fun z hz => hz0 z hz) hinvK
    have hd' : DifferentiableOn ℂ (fun z => f z⁻¹) U :=
      hd.comp (differentiableOn_inv.mono fun z hz => hz0 z (hUK hz)) hinvU
    have h := eq_neg_one_of_norm_eq_on_circles hc' hd'
      (fun z h1 h2 => hne _ (hinvK (show z ∈ K from ⟨h1, h2⟩)).1 (hinvK (show z ∈ K from ⟨h1, h2⟩)).2)
      (fun z hz => h₂ _ (by rw [norm_inv, hz]; norm_num))
      (fun z hz => h₁ _ (by rw [norm_inv, hz]; norm_num))
    simp only [inv_one, inv_neg_one] at h
    exact hinj h
  · obtain ⟨z, hz, he⟩ := hval ((1 / 2 : ℝ) : ℂ) (Or.inl hhalf)
    have h8 : ‖f z‖ = 1 / 2 := by rw [he, hhalf]
    rcases hz with hz | hz
    · rw [h₁ z hz] at h8; norm_num at h8
    · rw [h₂ z hz] at h8; norm_num at h8

end Complex
