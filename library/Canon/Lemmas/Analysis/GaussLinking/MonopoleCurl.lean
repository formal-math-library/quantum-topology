/-
The exterior derivative of the monopole potentials is the solid-angle form, and the resulting
exactness of the Gauss integrand over a strip of the parameter plane.
-/
import Canon.Lemmas.Analysis.GaussLinking.Monopole
import Canon.Lemmas.Analysis.GaussLinking.Symmetry

/-!
# The curl of the monopole potentials

For a unit vector `n` the monopole potential `GaussLinking.monopole n` is a primitive of the
solid-angle form away from the closed half-line spanned by `-n`.  This file gives the derivative
of the potential along a curve (`GaussLinking.hasDerivAt_monopole`), the identity saying that its
antisymmetrised derivative is the Gauss integrand
(`GaussLinking.monopoleDeriv_sub_monopoleDeriv`), and the consequence for two curves `a`, `b`:
over a strip `[0, T] × [v₁, v₂]` of the parameter plane on which one potential is defined, the
integral of the Gauss integrand is the difference of the integrals of the potential along the two
closed curves `u ↦ a u - b v₂` and `u ↦ a u - b v₁` (`GaussLinking.integral_gaussIntegrand_strip`).
-/

open MeasureTheory Set

namespace GaussLinking

/-- The derivative of `r ↦ monopole n r e` at `r` in the direction `ξ`, as an explicit
quotient. -/
noncomputable def monopoleDeriv (n r ξ e : ℝ × ℝ × ℝ) : ℝ :=
  (det3 n ξ e * (Real.sqrt (dot3 r r) ^ 2 * (Real.sqrt (dot3 r r) + dot3 n r))
      - det3 n r e * (dot3 r ξ * (2 * Real.sqrt (dot3 r r) + dot3 n r)
        + Real.sqrt (dot3 r r) ^ 2 * dot3 n ξ))
    / (Real.sqrt (dot3 r r) ^ 3 * (Real.sqrt (dot3 r r) + dot3 n r) ^ 2)

/-- The derivative of the monopole potential is odd in the direction of differentiation. -/
theorem monopoleDeriv_neg (n r ξ e : ℝ × ℝ × ℝ) :
    monopoleDeriv n r (-ξ) e = -monopoleDeriv n r ξ e := by
  unfold monopoleDeriv
  simp only [det3, dot3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The polynomial identity behind the curl of the monopole potential: `ρ` stands for the length
of `r` and `n` is a unit vector. -/
theorem monopole_curl_poly (n r ξ η : ℝ × ℝ × ℝ) (ρ : ℝ) (hρ : ρ ^ 2 = dot3 r r)
    (hn : dot3 n n = 1) :
    (det3 n ξ η * (ρ ^ 2 * (ρ + dot3 n r))
        - det3 n r η * (dot3 r ξ * (2 * ρ + dot3 n r) + ρ ^ 2 * dot3 n ξ))
      - (det3 n η ξ * (ρ ^ 2 * (ρ + dot3 n r))
        - det3 n r ξ * (dot3 r η * (2 * ρ + dot3 n r) + ρ ^ 2 * dot3 n η))
      = det3 ξ η r * (ρ + dot3 n r) ^ 2 := by
  unfold dot3 det3 at *
  linear_combination ((2 * ρ + (n.1 * r.1 + n.2.1 * r.2.1 + n.2.2 * r.2.2)) *
    (n.1 * (ξ.2.1 * η.2.2 - ξ.2.2 * η.2.1) - n.2.1 * (ξ.1 * η.2.2 - ξ.2.2 * η.1)
      + n.2.2 * (ξ.1 * η.2.1 - ξ.2.1 * η.1))) * hρ
    + (ρ ^ 2 * (ξ.1 * (η.2.1 * r.2.2 - η.2.2 * r.2.1) - ξ.2.1 * (η.1 * r.2.2 - η.2.2 * r.1)
      + ξ.2.2 * (η.1 * r.2.1 - η.2.1 * r.1))) * hn

/-- **The curl of the monopole potential is the solid-angle form.** For a unit vector `n` and a
point `r` off the closed half-line spanned by `-n`, the antisymmetrised derivative of the
monopole potential is `det (ξ, η, r) / |r|³`. -/
theorem monopoleDeriv_sub_monopoleDeriv {n r : ℝ × ℝ × ℝ} (hn : dot3 n n = 1)
    (h : 0 < Real.sqrt (dot3 r r) + dot3 n r) (ξ η : ℝ × ℝ × ℝ) :
    monopoleDeriv n r ξ η - monopoleDeriv n r η ξ = gaussIntegrand ξ η r := by
  have hpos := dot3_self_pos_of_pos h
  have hρ : 0 < Real.sqrt (dot3 r r) := Real.sqrt_pos.2 hpos
  have h' := h.ne'
  unfold monopoleDeriv gaussIntegrand
  rw [div_sub_div_same, monopole_curl_poly n r ξ η _ (Real.sq_sqrt hpos.le) hn]
  field_simp

/-- The derivative of the monopole potential along a curve `x`, the vector argument being fixed:
it is `monopoleDeriv` in the direction of the velocity of the curve. -/
theorem hasDerivAt_monopole (n e : ℝ × ℝ × ℝ) {x : ℝ → ℝ × ℝ × ℝ} {x' : ℝ × ℝ × ℝ} {s : ℝ}
    (hx : HasDerivAt x x' s) (h : 0 < Real.sqrt (dot3 (x s) (x s)) + dot3 n (x s)) :
    HasDerivAt (fun s => monopole n (x s) e) (monopoleDeriv n (x s) x' e) s := by
  have hpos := dot3_self_pos_of_pos h
  have hρpos : 0 < Real.sqrt (dot3 (x s) (x s)) := Real.sqrt_pos.2 hpos
  have hρ := hasDerivAt_sqrt_dot3_self hx hpos
  have hm := hasDerivAt_dot3_const (n := n) hx
  have hN : HasDerivAt (fun s => det3 n (x s) e) (det3 n x' e) s :=
    (hasDerivAt_det3 (hasDerivAt_const s n) hx (hasDerivAt_const s e)).congr_deriv
      (by simp [det3])
  have hD := hρ.mul (hρ.add hm)
  have := hN.div hD (mul_ne_zero hρpos.ne' h.ne')
  refine this.congr_deriv ?_
  unfold monopoleDeriv
  simp only [Pi.add_apply, Pi.mul_apply]
  have h' := h.ne'
  field_simp
  ring

/-- The derivative of the monopole potential is continuous along continuous maps as long as the
point stays off the half-line spanned by `-n`. -/
theorem continuous_monopoleDeriv {α : Type*} [TopologicalSpace α] {n : ℝ × ℝ × ℝ}
    {r ξ e : α → ℝ × ℝ × ℝ} (hr : Continuous r) (hξ : Continuous ξ) (he : Continuous e)
    (h : ∀ s, 0 < Real.sqrt (dot3 (r s) (r s)) + dot3 n (r s)) :
    Continuous fun s => monopoleDeriv n (r s) (ξ s) (e s) := by
  unfold monopoleDeriv
  have hρ : Continuous fun s => Real.sqrt (dot3 (r s) (r s)) :=
    Real.continuous_sqrt.comp (continuous_dot3 hr hr)
  have hm : Continuous fun s => dot3 n (r s) := continuous_dot3 continuous_const hr
  refine Continuous.div ?_ ((hρ.pow 3).mul ((hρ.add hm).pow 2)) fun s => ?_
  · exact ((continuous_det3 continuous_const hξ he).mul ((hρ.pow 2).mul (hρ.add hm))).sub
      ((continuous_det3 continuous_const hr he).mul
        (((continuous_dot3 hr hξ).mul ((continuous_const.mul hρ).add hm)).add
          ((hρ.pow 2).mul (continuous_dot3 continuous_const hξ))))
  · exact mul_ne_zero (pow_pos (Real.sqrt_pos.2 (dot3_self_pos_of_pos (h s))) 3).ne'
      (pow_pos (h s) 2).ne'

/-- **The Gauss integrand is exact on a strip.** Let `a`, `b` be disjoint continuously
differentiable curves, `a` of period `T`, and let the unit vector `n` be such that
`a u - b v` stays off the half-line spanned by `-n` for all `u` and all `v` between `v₁` and
`v₂`.  Then the integral of the Gauss integrand over the strip `[0, T] × [v₁, v₂]` is the
difference of the integrals of the monopole potential of `n` along the closed curves
`u ↦ a u - b v₂` and `u ↦ a u - b v₁`. -/
theorem integral_gaussIntegrand_strip {a b : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hpa : Function.Periodic a T) (hne : ∀ u v, a u ≠ b v)
    {n : ℝ × ℝ × ℝ} (hn : dot3 n n = 1) {v₁ v₂ : ℝ}
    (hgood : ∀ v ∈ uIcc v₁ v₂, ∀ u,
      0 < Real.sqrt (dot3 (a u - b v) (a u - b v)) + dot3 n (a u - b v)) :
    ∫ u in (0:ℝ)..T, ∫ v in v₁..v₂, gaussIntegrand (deriv a u) (deriv b v) (a u - b v) =
      (∫ u in (0:ℝ)..T, monopole n (a u - b v₂) (deriv a u))
        - ∫ u in (0:ℝ)..T, monopole n (a u - b v₁) (deriv a u) := by
  have hac : Continuous a := ha.continuous
  have hbc : Continuous b := hb.continuous
  have ha' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hb' : Continuous (deriv b) := hb.continuous_deriv le_rfl
  have had : ∀ u, HasDerivAt a (deriv a u) u := fun u =>
    (ha.differentiable one_ne_zero u).hasDerivAt
  have hbd : ∀ v, HasDerivAt b (deriv b v) v := fun v =>
    (hb.differentiable one_ne_zero v).hasDerivAt
  have hv₁ : v₁ ∈ uIcc v₁ v₂ := left_mem_uIcc
  have hv₂ : v₂ ∈ uIcc v₁ v₂ := right_mem_uIcc
  -- the derivative in `v` of the `u`-component of the potential
  have hPv : ∀ u, ∀ v ∈ uIcc v₁ v₂, HasDerivAt (fun v => monopole n (a u - b v) (deriv a u))
      (-monopoleDeriv n (a u - b v) (deriv b v) (deriv a u)) v := by
    intro u v hv
    have h1 : HasDerivAt (fun v => a u - b v) (-deriv b v) v := (hbd v).const_sub (a u)
    have h2 := hasDerivAt_monopole n (deriv a u) h1 (hgood v hv u)
    rwa [monopoleDeriv_neg] at h2
  -- the derivative in `u` of the `v`-component of the potential
  have hQu : ∀ v ∈ uIcc v₁ v₂, ∀ u, HasDerivAt (fun u => monopole n (a u - b v) (deriv b v))
      (monopoleDeriv n (a u - b v) (deriv a u) (deriv b v)) u := by
    intro v hv u
    have h1 : HasDerivAt (fun u => a u - b v) (deriv a u) u := (had u).sub_const (b v)
    exact hasDerivAt_monopole n (deriv b v) h1 (hgood v hv u)
  -- continuity of the two derivatives
  have hPvc : ∀ u, ContinuousOn
      (fun v => -monopoleDeriv n (a u - b v) (deriv b v) (deriv a u)) (uIcc v₁ v₂) := by
    intro u
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_monopoleDeriv (α := uIcc v₁ v₂) (r := fun v => a u - b v)
      (ξ := fun v => deriv b v) (e := fun _ => deriv a u)
      (continuous_const.sub (hbc.comp continuous_subtype_val))
      (hb'.comp continuous_subtype_val) continuous_const fun v => hgood v.1 v.2 u).neg
  have hQuc : ContinuousOn
      (fun p : ℝ × ℝ => monopoleDeriv n (a p.1 - b p.2) (deriv a p.1) (deriv b p.2))
      (uIcc 0 T ×ˢ uIcc v₁ v₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_monopoleDeriv (α := (uIcc 0 T ×ˢ uIcc v₁ v₂ : Set (ℝ × ℝ)))
      (r := fun p => a p.1.1 - b p.1.2) (ξ := fun p => deriv a p.1.1)
      (e := fun p => deriv b p.1.2)
      ((hac.comp (continuous_fst.comp continuous_subtype_val)).sub
        (hbc.comp (continuous_snd.comp continuous_subtype_val)))
      (ha'.comp (continuous_fst.comp continuous_subtype_val))
      (hb'.comp (continuous_snd.comp continuous_subtype_val)) fun p => hgood p.1.2 p.2.2 p.1.1
  have hQuc' : ∀ v ∈ uIcc v₁ v₂, Continuous
      fun u => monopoleDeriv n (a u - b v) (deriv a u) (deriv b v) := fun v hv =>
    continuous_monopoleDeriv (hac.sub continuous_const) ha' continuous_const fun u => hgood v hv u
  have hQuc'' : ∀ u, ContinuousOn
      (fun v => monopoleDeriv n (a u - b v) (deriv a u) (deriv b v)) (uIcc v₁ v₂) := by
    intro u
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_monopoleDeriv (α := uIcc v₁ v₂) (r := fun v => a u - b v)
      (ξ := fun _ => deriv a u) (e := fun v => deriv b v)
      (continuous_const.sub (hbc.comp continuous_subtype_val)) continuous_const
      (hb'.comp continuous_subtype_val) fun v => hgood v.1 v.2 u
  -- the inner integral, for every `u`
  have hinner : ∀ u, ∫ v in v₁..v₂, gaussIntegrand (deriv a u) (deriv b v) (a u - b v) =
      (∫ v in v₁..v₂, monopoleDeriv n (a u - b v) (deriv a u) (deriv b v))
        + (monopole n (a u - b v₂) (deriv a u) - monopole n (a u - b v₁) (deriv a u)) := by
    intro u
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (hPv u) (hPvc u).intervalIntegrable,
      ← intervalIntegral.integral_add (hQuc'' u).intervalIntegrable
        (hPvc u).intervalIntegrable]
    refine intervalIntegral.integral_congr fun v hv => ?_
    show gaussIntegrand (deriv a u) (deriv b v) (a u - b v) = _
    rw [← monopoleDeriv_sub_monopoleDeriv hn (hgood v hv u)]
    ring
  -- the integral over `u` of the `u`-derivative vanishes by periodicity
  have hzero : ∀ v ∈ uIcc v₁ v₂,
      ∫ u in (0:ℝ)..T, monopoleDeriv n (a u - b v) (deriv a u) (deriv b v) = 0 := by
    intro v hv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hQu v hv u)
      ((hQuc' v hv).intervalIntegrable 0 T)]
    have : a T = a 0 := by simpa using hpa 0
    rw [this, sub_self]
  have hswap : ∫ u in (0:ℝ)..T, ∫ v in v₁..v₂,
      monopoleDeriv n (a u - b v) (deriv a u) (deriv b v) = 0 := by
    rw [intervalIntegral_intervalIntegral_swap
      (F := fun u v => monopoleDeriv n (a u - b v) (deriv a u) (deriv b v))]
    · rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun v hv => hzero v hv]
      simp
    · exact (hQuc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  -- continuity in `u` of the terms of `hinner`
  have hK : Continuous fun u => ∫ v in v₁..v₂,
      gaussIntegrand (deriv a u) (deriv b v) (a u - b v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_gaussIntegrand_of_contDiff ha hb hne) v₁ v₂
  have hP : ∀ v ∈ uIcc v₁ v₂, Continuous fun u => monopole n (a u - b v) (deriv a u) :=
    fun v hv => continuous_monopole (hac.sub continuous_const) ha' fun u => hgood v hv u
  have hsub : ∀ u, ∫ v in v₁..v₂, monopoleDeriv n (a u - b v) (deriv a u) (deriv b v) =
      (∫ v in v₁..v₂, gaussIntegrand (deriv a u) (deriv b v) (a u - b v))
        - (monopole n (a u - b v₂) (deriv a u) - monopole n (a u - b v₁) (deriv a u)) := by
    intro u
    rw [hinner u]
    ring
  have hH : Continuous fun u =>
      monopole n (a u - b v₂) (deriv a u) - monopole n (a u - b v₁) (deriv a u) :=
    (hP v₂ hv₂).sub (hP v₁ hv₁)
  have e1 := intervalIntegral.integral_sub (μ := volume) (hK.intervalIntegrable 0 T)
    (hH.intervalIntegrable 0 T)
  have e2 := intervalIntegral.integral_sub (μ := volume)
    ((hP v₂ hv₂).intervalIntegrable 0 T) ((hP v₁ hv₁).intervalIntegrable 0 T)
  simp only [hsub] at hswap
  beta_reduce at e1 e2
  linarith

end GaussLinking
