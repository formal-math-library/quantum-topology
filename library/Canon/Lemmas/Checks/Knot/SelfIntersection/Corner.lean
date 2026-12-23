/-
Fields along the closed surface made of a pushed surface and of a surface in the sphere.
-/
import Canon.Lemmas.Checks.Knot.SelfIntersection.NormalPart
import Canon.Lemmas.Knot.SeifertMatrixSurface

/-!
# Fields along a closed surface with a corner

A pushed surface and a surface of the link in the sphere make up a closed surface with a corner
along the link.  At the corner the sums of tangent vectors of the two surfaces are the zeros of a
linear form.  A field on which it does not vanish winds along the link like the framing by the
surface in the sphere.  So on the pushed surface the signs of its zeros add up to those of a section
that extends this framing, and on the surface in the sphere they cancel.

## Main results

* `Checks.SelfIntersection.sum_index_eq`: the signs on the pushed surface.
* `Checks.SelfIntersection.sum_index_eq_zero`: the signs on the surface in the sphere.
-/

open Filter Knot Set
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

noncomputable section

namespace Checks.SelfIntersection

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F S : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The tangent vectors of a spanning surface at a point are the vectors normal to a unit vector. -/
theorem exists_forall_mem_tangentConeAt_iff (hF : L.IsSpanningSurface F)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) :
    ∃ N : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 ∧
      ∀ v, v ∈ tangentConeAt ℝ F x ↔ ⟪N, v⟫_ℝ = 0 := by
  obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hx
  obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hx
  refine ⟨c.normal (c.coord x), c.norm_normal hqd, fun v => ?_⟩
  have h := c.mem_tangentConeAt_iff hqd hq0 (w := v)
  rw [hqp] at h
  rw [h]
  refine ⟨?_, c.mem_range_fderiv_param_of_inner_normal hqd⟩
  rintro ⟨ξ, rfl⟩
  exact c.inner_normal _ ξ

/-- A vector normal to the tangent vectors of a spanning surface is a multiple of a unit normal. -/
theorem inner_eq_of_forall_inner_eq_zero (hF : L.IsSpanningSurface F)
    {x μ a : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) (hμ1 : ‖μ‖ = 1)
    (hμ : ∀ v ∈ tangentConeAt ℝ F x, ⟪μ, v⟫_ℝ = 0) (ha : ∀ v ∈ tangentConeAt ℝ F x, ⟪a, v⟫_ℝ = 0)
    (b : EuclideanSpace ℝ (Fin 3)) : ⟪a, b⟫_ℝ = ⟪a, μ⟫_ℝ * ⟪μ, b⟫_ℝ := by
  obtain ⟨N, hN1, hN⟩ := exists_forall_mem_tangentConeAt_iff hF hx
  have hNN : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN1, one_pow]
  have hmul : ∀ {d : EuclideanSpace ℝ (Fin 3)}, (∀ v ∈ tangentConeAt ℝ F x, ⟪d, v⟫_ℝ = 0) →
      ∀ e, ⟪d, e⟫_ℝ = ⟪d, N⟫_ℝ * ⟪N, e⟫_ℝ := fun {d} hd e => by
    have h := hd (e - ⟪N, e⟫_ℝ • N) ((hN _).2 (by
      rw [inner_sub_right, inner_smul_right, hNN, mul_one, sub_self]))
    rw [inner_sub_right, inner_smul_right] at h
    linarith
  have h1 := hmul hμ μ
  rw [real_inner_self_eq_norm_sq, hμ1, one_pow, real_inner_comm N μ] at h1
  rw [hmul ha b, hmul ha μ, hmul hμ b, real_inner_comm N μ]
  linear_combination ⟪a, N⟫_ℝ * ⟪N, b⟫_ℝ * h1

/-- At its edge a tangent vector of a spanning surface is a combination of the velocity of the link
and of any other tangent vector. -/
theorem exists_eq_smul_deriv_add_smul (hF : L.IsSpanningSurface F) {j : Fin n} {t : ℝ}
    {u v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tangentConeAt ℝ F (L j t))
    (hvT : ∀ c : ℝ, v ≠ c • deriv (L j) t) (hu : u ∈ tangentConeAt ℝ F (L j t)) :
    ∃ a b : ℝ, u = a • deriv (L j) t + b • v := by
  obtain ⟨N, hN1, hN⟩ := exists_forall_mem_tangentConeAt_iff hF (hF.apply_mem j t)
  have hX := inner_cross_self_pos (L.deriv_ne_zero j t) hvT
  have h := eq_smul_cross_of_inner_eq_zero hX.ne'
    ((hN _).1 (hF.deriv_mem_tangentConeAt j t)) ((hN _).1 hv)
  have h0 : ⟪cross (deriv (L j) t) v, u⟫_ℝ = 0 := by
    have h1 := (hN _).1 hu
    rw [h, inner_smul_left, conj_trivial] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
    rw [h2, zero_smul] at h
    simp [h] at hN1
  have hdec := inner_cross_self_smul (deriv (L j) t) v u
  rw [h0, zero_smul, zero_add] at hdec
  have h1 := (eq_inv_smul_iff₀ hX.ne').2 hdec
  rw [smul_add, smul_smul, smul_smul] at h1
  exact ⟨_, _, h1⟩

/-- The linear form on `ℝ⁴`, at a point `x` of the link, that vanishes on the tangent vectors of the
pushed surface and on those of the surface in the sphere with the normal `N`.  Here `v` is tangent
to the surface that is pushed, but not to the link. -/
def cornerForm (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x v N : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  fderiv ℝ f x v •
      innerSL ℝ (fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x N) +
    (stereoLam x ^ 2 * ⟪v, N⟫_ℝ) • innerSL ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4))

/-- The values of the form. -/
theorem cornerForm_apply (x v N : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 4)) :
    cornerForm f x v N y =
      fderiv ℝ f x v * ⟪fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x N, y⟫_ℝ +
        stereoLam x ^ 2 * ⟪v, N⟫_ℝ * ⟪(stereoInv x : EuclideanSpace ℝ (Fin 4)), y⟫_ℝ := by
  simp [cornerForm]

/-- The form on the tangent vectors of the sphere. -/
theorem cornerForm_fderiv_stereoInv (x v N u : EuclideanSpace ℝ (Fin 3)) :
    cornerForm f x v N (fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x u) =
      fderiv ℝ f x v * (stereoLam x ^ 2 * ⟪N, u⟫_ℝ) := by
  rw [cornerForm_apply, inner_fderiv_stereoInv_eq_stereoLam, inner_stereoInv_fderiv, mul_zero,
    add_zero]

/-- The form vanishes on the tangent vectors of the pushed surface. -/
theorem cornerForm_fderiv_pushPoint (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) {j : Fin n} {t : ℝ} {u v N : EuclideanSpace ℝ (Fin 3)}
    (hN : ⟪N, deriv (L j) t⟫_ℝ = 0) (hv : v ∈ tangentConeAt ℝ F (L j t))
    (hvT : ∀ c : ℝ, v ≠ c • deriv (L j) t) (hu : u ∈ tangentConeAt ℝ F (L j t)) :
    cornerForm f (L j t) v N (fderiv ℝ (pushPoint f) (L j t) u) = 0 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_deriv_add_smul hF hv hvT hu
  have h0 := Link.fderiv_deriv_eq_zero hf hf0 j t
  rw [fderiv_pushPoint hf, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩), sub_zero, one_smul, map_sub,
    cornerForm_fderiv_stereoInv, map_smul, cornerForm_apply, inner_stereoInv_self]
  simp only [map_add, map_smul, h0, smul_eq_mul, inner_add_right, inner_smul_right, hN,
    real_inner_comm (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4)), inner_stereoInv_fderiv]
  rw [real_inner_comm N v]
  ring

/-- Every vector of `ℝ⁴` is the sum of a radial vector and of a tangent vector of the sphere. -/
theorem exists_eq_smul_stereoInv_add (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 4)) :
    ∃ (b : ℝ) (a : EuclideanSpace ℝ (Fin 3)), y = b • (stereoInv x : EuclideanSpace ℝ (Fin 4)) +
      fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x a := by
  set J := fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x with hJ
  refine ⟨⟪(stereoInv x : EuclideanSpace ℝ (Fin 4)), y⟫_ℝ,
    (stereoLam x ^ 2)⁻¹ • J.adjoint y, sub_eq_zero.1 ?_⟩
  have hl : stereoLam x ^ 2 ≠ 0 := pow_ne_zero _ (stereoLam_pos x).ne'
  refine eq_zero_of_forall_inner_stereoFrame x ?_ fun u => ?_
  · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_stereoInv_self,
      inner_stereoInv_fderiv]
    ring
  · have h : ⟪J u, (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (inner_stereoInv_fderiv x u)
    rw [inner_sub_right, inner_add_right, inner_smul_right, h, mul_zero, zero_add,
      inner_fderiv_stereoInv_eq_stereoLam, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, mul_inv_cancel_left₀ hl, sub_self]

/-- Where the form vanishes a vector is the sum of tangent vectors of the two surfaces. -/
theorem exists_eq_of_cornerForm_eq_zero (hf : ContDiff ℝ ∞ f) {x v N : EuclideanSpace ℝ (Fin 3)}
    (hx : f x = 0) (hv : 0 < fderiv ℝ f x v) {y : EuclideanSpace ℝ (Fin 4)}
    (h : cornerForm f x v N y = 0) : ∃ (b : ℝ) (u : EuclideanSpace ℝ (Fin 3)), ⟪N, u⟫_ℝ = 0 ∧
      y = b • fderiv ℝ (pushPoint f) x v +
        fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x u := by
  obtain ⟨b, a, rfl⟩ := exists_eq_smul_stereoInv_add x y
  rw [map_add, cornerForm_fderiv_stereoInv, map_smul, cornerForm_apply, inner_stereoInv_self,
    real_inner_comm, inner_stereoInv_fderiv, smul_eq_mul] at h
  refine ⟨-(fderiv ℝ f x v)⁻¹ * b, a + ((fderiv ℝ f x v)⁻¹ * b) • v, ?_, ?_⟩
  · have h1 : fderiv ℝ f x v * stereoLam x ^ 2 * ⟪N, a + ((fderiv ℝ f x v)⁻¹ * b) • v⟫_ℝ = 0 := by
      rw [inner_add_right, inner_smul_right, real_inner_comm v N]
      field_simp
      linear_combination h
    exact (mul_eq_zero.1 h1).resolve_left
      (mul_ne_zero hv.ne' (pow_ne_zero _ (stereoLam_pos x).ne'))
  · rw [fderiv_pushPoint hf, hx, sub_zero, one_smul, map_add, map_smul, smul_sub, smul_smul,
      neg_mul, neg_mul, mul_right_comm, inv_mul_cancel₀ hv.ne', one_mul, neg_smul, neg_smul]
    abel

/-- The form does not vanish on a vector that is not a sum of tangent vectors of the surfaces. -/
theorem cornerForm_ne_zero (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) {j : Fin n} {t : ℝ} {v N : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tangentConeAt ℝ F (L j t)) (hfv : 0 < fderiv ℝ f (L j t) v)
    {y : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ u ∈ tangentConeAt ℝ F (L j t), ∀ u', ⟪N, u'⟫_ℝ = 0 → y ≠
      fderiv ℝ (pushPoint f) (L j t) u +
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L j t) u') :
    cornerForm f (L j t) v N y ≠ 0 := fun h0 => by
  obtain ⟨b, u, hu, h1⟩ :=
    exists_eq_of_cornerForm_eq_zero hf (hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩)) hfv h0
  obtain ⟨M, -, hM⟩ := exists_forall_mem_tangentConeAt_iff hF (hF.apply_mem j t)
  refine h (b • v) ((hM _).2 ?_) u hu (by rw [h1, map_smul])
  rw [inner_smul_right, (hM _).1 hv, mul_zero]

/-- Two closed plane curves that never meet the kernels of a continuous family of linear forms wind
equally. -/
theorem integral_angVel_eq_of_forall_ne_zero {x y x' y' α β : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hx' : ContDiff ℝ ∞ x') (hy' : ContDiff ℝ ∞ y')
    (hxp : Function.Periodic x (2 * Real.pi)) (hyp : Function.Periodic y (2 * Real.pi))
    (hxp' : Function.Periodic x' (2 * Real.pi)) (hyp' : Function.Periodic y' (2 * Real.pi))
    (hα : Continuous α) (hβ : Continuous β) (h : ∀ t, α t * x t + β t * y t ≠ 0)
    (h' : ∀ t, α t * x' t + β t * y' t ≠ 0) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel x y t =
      ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel x' y' t := by
  have hpos : ∀ a b p q : ℝ, a * p + b * q ≠ 0 → 0 < p ^ 2 + q ^ 2 := fun a b p q h => by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h0 => h ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
    rw [pow_eq_zero_iff two_ne_zero] at h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  -- curves on which the forms have the same sign
  have key : ∀ {x' y' : ℝ → ℝ}, ContDiff ℝ ∞ x' → ContDiff ℝ ∞ y' →
      Function.Periodic x' (2 * Real.pi) → Function.Periodic y' (2 * Real.pi) →
      (∀ t, 0 < (α t * x t + β t * y t) * (α t * x' t + β t * y' t)) →
      ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel x y t =
        ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel x' y' t := by
    intro x' y' hx' hy' hxp' hyp' hp
    refine Link.AngularForm.integral_angVel_eq_of_not_antipodal hx hy hx' hy' hxp hyp hxp' hyp'
      (fun t => hpos _ _ _ _ (h t)) (fun t => hpos _ _ _ _ (right_ne_zero_of_mul (hp t).ne'))
      fun t ht => pos_of_mul_pos_left
        (b := (α t * x t + β t * y t) * (α t * x' t + β t * y' t)) ?_ (hp t).le
    have hk : (x t * x' t + y t * y' t) *
        ((α t * x t + β t * y t) * (α t * x' t + β t * y' t)) =
          (α t * x' t + β t * y' t) ^ 2 * (x t ^ 2 + y t ^ 2) := by
      linear_combination (α t * x' t + β t * y' t) * (α t * y t - β t * x t) * ht
    rw [hk]
    exact mul_pos (sq_pos_iff.2 (right_ne_zero_of_mul (hp t).ne')) (hpos _ _ _ _ (h t))
  have hc : Continuous fun t => (α t * x t + β t * y t) * (α t * x' t + β t * y' t) :=
    ((hα.mul hx.continuous).add (hβ.mul hy.continuous)).mul
      ((hα.mul hx'.continuous).add (hβ.mul hy'.continuous))
  by_cases hp : ∀ t, 0 < (α t * x t + β t * y t) * (α t * x' t + β t * y' t)
  · exact key hx' hy' hxp' hyp' hp
  · push Not at hp
    have hn : ∀ t, (α t * x t + β t * y t) * (α t * x' t + β t * y' t) < 0 := fun t => by
      by_contra ht
      obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc hp ⟨t, not_lt.1 ht⟩
      exact mul_ne_zero (h r) (h' r) hr
    rw [key hx'.neg hy'.neg (fun t => congrArg Neg.neg (hxp' t))
      (fun t => congrArg Neg.neg (hyp' t))
      fun t => by linarith [hn t]]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Link.AngularForm.angVel, deriv.fun_neg]
    ring_nf

/-- The form on a vector normal to the pushed surface, in terms of the components of the vector. -/
theorem cornerForm_apply_pushPoint (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x v N μ : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) (hfx : f x = 0)
    (hs : ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0) (hμ1 : ‖μ‖ = 1)
    (hμ : ∀ u ∈ tangentConeAt ℝ F x, ⟪μ, u⟫_ℝ = 0) :
    cornerForm f x v N (s (pushPoint f x)) =
      fderiv ℝ f x v * ⟪μ, N⟫_ℝ * ⟪pushField f s x, μ⟫_ℝ +
        (fderiv ℝ f x v * fderiv ℝ f x N + stereoLam x ^ 2 * ⟪v, N⟫_ℝ) * pushHeight f s x := by
  have h := inner_pushField_eq (s := s) hf x N
  rw [inner_eq_of_forall_inner_eq_zero hF hx hμ1 hμ hs, hfx, sub_zero, one_mul] at h
  rw [cornerForm_apply, real_inner_comm (s (pushPoint f x)), pushHeight,
    real_inner_comm (s (pushPoint f x)) (stereoInv x : EuclideanSpace ℝ (Fin 4))]
  rw [pushHeight] at h
  linear_combination -fderiv ℝ f x v * h

/-- Two fields normal to the pushed surface wind equally along the link if at no point of it they
are sums of tangent vectors of the pushed surface and of the surface in the sphere. -/
theorem integral_angVel_pushField_eq (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0)
    {s s' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hs : ContDiff ℝ ∞ s)
    (hs' : ContDiff ℝ ∞ s')
    (hnorm : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0)
    (hnorm' : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s' x, u⟫_ℝ = 0)
    {j : Fin n} {v N μ : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : Continuous v) (hN : Continuous N)
    (hμ : ContDiff ℝ ∞ μ) (hμp : Function.Periodic μ (2 * Real.pi))
    (hμn : ∀ t, ‖μ t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (L j t), ⟪μ t, w⟫_ℝ = 0)
    (h : ∀ t, cornerForm f (L j t) (v t) (N t) (s (pushPoint f (L j t))) ≠ 0)
    (h' : ∀ t, cornerForm f (L j t) (v t) (N t) (s' (pushPoint f (L j t))) ≠ 0) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
        (fun t => ⟪pushField f s (L j t), μ t⟫_ℝ) (fun t => pushHeight f s (L j t)) t =
      ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
        (fun t => ⟪pushField f s' (L j t), μ t⟫_ℝ) (fun t => pushHeight f s' (L j t)) t := by
  have hL := L.contDiff j
  have hd : ∀ {w : ℝ → EuclideanSpace ℝ (Fin 3)}, Continuous w →
      Continuous fun t => fderiv ℝ f (L j t) (w t) := fun hw =>
    ((hf.continuous_fderiv (by simp)).comp hL.continuous).clm_apply hw
  have hc : ∀ {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)},
      (∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0) → ∀ t, _ :=
    fun {s} hs t => cornerForm_apply_pushPoint (v := v t) (N := N t) hF hf (hF.apply_mem j t)
      (hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩)) (hs _ (hF.apply_mem j t)) (hμn t).1 (hμn t).2
  refine integral_angVel_eq_of_forall_ne_zero
    (α := fun t => fderiv ℝ f (L j t) (v t) * ⟪μ t, N t⟫_ℝ)
    (β := fun t => fderiv ℝ f (L j t) (v t) * fderiv ℝ f (L j t) (N t) +
      stereoLam (L j t) ^ 2 * ⟪v t, N t⟫_ℝ)
    (((contDiff_pushField hf hs).comp hL).inner ℝ hμ) ((contDiff_pushHeight hf hs).comp hL)
    (((contDiff_pushField hf hs').comp hL).inner ℝ hμ) ((contDiff_pushHeight hf hs').comp hL)
    (fun t => by simp only [L.periodic j t, hμp t]) (fun t => by simp only [L.periodic j t])
    (fun t => by simp only [L.periodic j t, hμp t]) (fun t => by simp only [L.periodic j t])
    ((hd hv).mul (hμ.continuous.inner hN))
    (((hd hv).mul (hd hN)).add (((contDiff_stereoLam.continuous.comp hL.continuous).pow 2).mul
      (hv.inner hN))) (fun t => ?_) fun t => ?_
  · exact (hc hnorm t).symm.trans_ne (h t)
  · exact (hc hnorm' t).symm.trans_ne (h' t)

/-- A field does not wind along the link, in the frame of the surface in the sphere with the normal
`N`, if at no point of the link it is a sum of tangent vectors of the two surfaces. -/
theorem integral_angVel_pushField_zero (hf : ContDiff ℝ ∞ f)
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hs : ContDiff ℝ ∞ s) {j : Fin n}
    {v N : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : Continuous v) (hN : ContDiff ℝ ∞ N)
    (hNp : Function.Periodic N (2 * Real.pi)) (hfv : ∀ t, fderiv ℝ f (L j t) (v t) ≠ 0)
    (h : ∀ t, cornerForm f (L j t) (v t) (N t) (s (pushPoint (fun _ => 0) (L j t))) ≠ 0) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
        (fun t => ⟪pushField (fun _ => 0) s (L j t), N t⟫_ℝ)
        (fun t => pushHeight (fun _ => 0) s (L j t)) t = 0 := by
  have hL := L.contDiff j
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  refine (integral_angVel_eq_of_forall_ne_zero
    (x := fun t => ⟪pushField (fun _ => 0) s (L j t), N t⟫_ℝ)
    (y := fun t => pushHeight (fun _ => 0) s (L j t)) (x' := fun _ => 1) (y' := fun _ => 0)
    (α := fun t => fderiv ℝ f (L j t) (v t)) (β := fun t => stereoLam (L j t) ^ 2 * ⟪v t, N t⟫_ℝ)
    (((contDiff_pushField h0 hs).comp hL).inner ℝ hN) ((contDiff_pushHeight h0 hs).comp hL)
    contDiff_const contDiff_const
    (fun t => by simp only [L.periodic j t, hNp t]) (fun t => by simp only [L.periodic j t])
    (fun _ => rfl) (fun _ => rfl)
    (((hf.continuous_fderiv (by simp)).comp hL.continuous).clm_apply hv)
    (((contDiff_stereoLam.continuous.comp hL.continuous).pow 2).mul (hv.inner hN.continuous))
    (fun t => ?_) fun t => by simpa using hfv t).trans (by simp [Link.AngularForm.angVel])
  · refine (Eq.symm ?_).trans_ne (h t)
    rw [cornerForm_apply, real_inner_comm (s (pushPoint (fun _ => 0) (L j t))), pushHeight,
      real_inner_comm (s (pushPoint (fun _ => 0) (L j t)))
        (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4)), inner_pushField, fderiv_pushPoint h0]
    simp

/-- The framing of the link by an oriented surface extends to a section of the normal bundle of the
pushed surface that has finitely many zeros, each with a local index. -/
theorem exists_framingSection (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hf01 : ∀ p ∈ F \ L.carrier, 0 < f p ∧ f p < 1)
    (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν) :
    ∃ (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (Z : Finset (EuclideanSpace ℝ (Fin 4))) (index : EuclideanSpace ℝ (Fin 4) → ℤ),
      ContDiff ℝ ∞ s ∧
      (∀ p ∈ pushPoint f '' F, ∀ w ∈ tangentConeAt ℝ (pushPoint f '' F) p, ⟪s p, w⟫_ℝ = 0) ∧
      (∀ i t, s (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)) -
          fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L i t) (ν (L i t)) ∈
        Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F)
          (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)))) ∧
      ↑Z = {p ∈ pushPoint f '' F | s p = 0} ∧
      ∀ p ∈ Z, Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s p (index p) := by
  obtain ⟨W, U, b, Z, hW, hFW, hU, hb, hUn, hbd, hZ, hZL, hreg⟩ :=
    hF.exists_section hf hf0 (fun p hp => (hf01 p hp).1) hfd hS.2.1
      (fun i t => hS.unit_normal_link i t) contDiff_stereoLam stereoLam_pos
  exact exists_normalSection_of_section hF hf hf0 hlt hW hFW hU hb hUn hbd
    (Z.finite_toSet.subset fun x hx => (hZ x).2 hx)
    fun x hx hb0 hU0 => ⟨hZL x ((hZ x).2 ⟨hx, hb0, hU0⟩), hreg x ((hZ x).2 ⟨hx, hb0, hU0⟩)⟩

/-- The form on a section that extends the framing of the link. -/
theorem cornerForm_framingSection (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1) {j : Fin n} {t : ℝ}
    (hνT : ‖ν (L j t)‖ = 1 ∧ ⟪ν (L j t), deriv (L j) t⟫_ℝ = 0)
    {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hν : s (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4)) -
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L j t) (ν (L j t)) ∈
      Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F)
        (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4))))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tangentConeAt ℝ F (L j t))
    (hvT : ∀ c : ℝ, v ≠ c • deriv (L j) t) :
    cornerForm f (L j t) v (ν (L j t)) (s (pushPoint f (L j t))) =
      fderiv ℝ f (L j t) v * stereoLam (L j t) ^ 2 := by
  have hpush : pushPoint f (L j t) = (stereoInv (L j t) : EuclideanSpace ℝ (Fin 4)) := by
    rw [pushPoint, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩), sub_zero, one_smul]
  have h1 : Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F) (pushPoint f (L j t))) ≤
      LinearMap.ker (cornerForm f (L j t) v (ν (L j t))).toLinearMap :=
    Submodule.span_le.2 fun y hy => by
      obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff hf hlt (hF.apply_mem j t)).1 hy
      exact cornerForm_fderiv_pushPoint hF hf hf0 hνT.2 hv hvT hu
  have h2 := h1 (hpush ▸ hν)
  rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, cornerForm_fderiv_stereoInv,
    sub_eq_zero, real_inner_self_eq_norm_sq, hνT.1, one_pow, mul_one] at h2

/-- **The signs on the pushed surface.**  A field that is tangent to the pushed surface in finitely
many points only, in which it vanishes, and at no point of the link is a sum of tangent vectors of
the two surfaces, has the index sum of a normal section that extends the framing of the link. -/
theorem sum_index_eq (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {s w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hs : ContDiff ℝ ∞ s)
    (hperp : ∀ p ∈ pushPoint f '' F, ∀ w ∈ tangentConeAt ℝ (pushPoint f '' F) p, ⟪s p, w⟫_ℝ = 0)
    (hν : ∀ i t, s (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)) -
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L i t) (ν (L i t)) ∈
      Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F)
        (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4))))
    {Z₀ : Finset (EuclideanSpace ℝ (Fin 4))} {k₀ : EuclideanSpace ℝ (Fin 4) → ℤ}
    (hZ₀ : ↑Z₀ = {p ∈ pushPoint f '' F | s p = 0})
    (hk₀ : ∀ p ∈ Z₀, Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s p (k₀ p))
    (hw : ContDiff ℝ ∞ w) {Z : Finset (EuclideanSpace ℝ (Fin 4))}
    {k : EuclideanSpace ℝ (Fin 4) → ℤ}
    (hT : ∀ x ∈ F, ∀ v ∈ tangentConeAt ℝ F x,
      w (pushPoint f x) = fderiv ℝ (pushPoint f) x v → pushPoint f x ∈ Z)
    (hZ : ∀ p ∈ Z, p ∈ pushPoint f '' F ∧ w p = 0 ∧
      Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) w p (k p))
    (hL : ∀ j t, ∀ u ∈ tangentConeAt ℝ F (L j t), ∀ u', ⟪ν (L j t), u'⟫_ℝ = 0 →
      w (pushPoint f (L j t)) ≠ fderiv ℝ (pushPoint f) (L j t) u +
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L j t) u') :
    ∑ p ∈ Z, k p = ∑ p ∈ Z₀, k₀ p := by
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  choose μ hμn hμp hμ using fun j =>
    hF.exists_periodic_isNormalAlong j (hv j).1 (hv j).2 (hin j)
  have hvT : ∀ j t, v j t ∈ tangentConeAt ℝ F (L j t) := fun j t =>
    tangentConeAt_mono_field (hin j t).1
  have hfv : ∀ j t, 0 < fderiv ℝ f (L j t) (v j t) := fun j t => hfd j t _ (hin j t).1 (hin j t).2
  have hnorm := (forall_inner_image_pushPoint_iff hf hlt).1 hperp
  have hsign : ∀ j t, ∀ w ∈ posTangentConeAt F (L j t), (∀ a : ℝ, w ≠ a • deriv (L j) t) →
      0 < ⟪μ j t, cross (deriv (L j) t) w⟫_ℝ := fun j t w hw hwT =>
    Link.inner_normal_cross_pos hf hf0 hfd (hin j t).1 (hin j t).2 (hμ j t).2.2 ((hμn j).2 t).2
      hw hwT
  -- the field on the link
  have hcw : ∀ j t, cornerForm f (L j t) (v j t) (ν (L j t)) (w (pushPoint f (L j t))) ≠ 0 :=
    fun j t => cornerForm_ne_zero hF hf hf0 (hvT j t) (hfv j t) (hL j t)
  have hLZ : ∀ j t, pushPoint f (L j t) ∉ Z := fun j t h => hcw j t (by rw [(hZ _ h).2.1, map_zero])
  obtain ⟨r, hr, hrnorm, -, hdec, hsum⟩ := exists_normalPart_winding hF hf hlt hw hT hZ hLZ
    (fun j => (hμn j).1) (fun j t => (hμn j).2 t) hsign
  have hcr : ∀ j t, cornerForm f (L j t) (v j t) (ν (L j t)) (r (pushPoint f (L j t))) ≠ 0 := by
    intro j t
    obtain ⟨u, hu, h1⟩ := hdec _ (hF.apply_mem j t)
    have h2 := hcw j t
    rwa [h1, map_add, cornerForm_fderiv_pushPoint hF hf hf0 (hS.unit_normal_link j t).2 (hvT j t)
      (hin j t).2 hu, add_zero] at h2
  -- the section on the link
  have hcs : ∀ j t, cornerForm f (L j t) (v j t) (ν (L j t)) (s (pushPoint f (L j t))) ≠ 0 := by
    intro j t
    rw [cornerForm_framingSection hF hf hf0 hlt (hS.unit_normal_link j t) (hν j t) (hvT j t)
      (hin j t).2]
    exact (mul_pos (hfv j t) (pow_pos (stereoLam_pos _) 2)).ne'
  have hsum₀ := sum_integral_angVel_pushField_eq hF hf hlt hs hnorm
    (fun j t h0 => hcs j t (by rw [h0, map_zero])) (Z := Z₀) (k := k₀)
    (fun p => by rw [← Finset.mem_coe, hZ₀]; rfl) hk₀ (fun j => (hμn j).1)
    (fun j t => (hμn j).2 t) hsign
  rw [Finset.sum_congr rfl fun j _ => integral_angVel_pushField_eq hF hf hf0 hr hs hrnorm hnorm
    (hv j).1.continuous (hS.2.1.continuous.comp (L.contDiff j).continuous) (hμn j).1 (hμp j)
    (fun t => (hμn j).2 t) (hcr j) (hcs j), hsum₀, neg_inj] at hsum
  exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' hsum).symm

/-- An oriented surface of a link is a spanning surface. -/
theorem isSpanningSurface_of_isOrientedSurface
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν) : L.IsSpanningSurface S :=
  ⟨hS.1.1, fun _ hp => hS.1.nonempty_connectedComponentIn_inter_carrier hp, hS.1.2.1, hS.1.2.2.1⟩

/-- The tangent vectors of an oriented surface are the vectors normal to its normal field. -/
theorem mem_tangentConeAt_iff_inner_normal (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ S) (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ tangentConeAt ℝ S x ↔ ⟪ν x, u⟫_ℝ = 0 := by
  have hperp : ∀ v ∈ tangentConeAt ℝ S x, ⟪ν x, v⟫_ℝ = 0 := fun v hv =>
    inner_normal_eq_zero_of_orientedSurface hS.1.2.1 hS.1.2.2.1
      (fun γ w a b => (hS.2.2.2 γ w a b).1) hx hv
  refine ⟨hperp u, fun h => ?_⟩
  have hS' := isSpanningSurface_of_isOrientedSurface hS
  obtain ⟨N, hN1, hN⟩ := exists_forall_mem_tangentConeAt_iff hS' hx
  rw [hN, inner_eq_of_forall_inner_eq_zero hS' hx (hS.2.2.1 x hx) hperp
    (fun v hv => (hN v).1 hv) u, h, mul_zero]

/-- **The signs on the surface in the sphere.**  They cancel for a field that is tangent to the
surface in finitely many points only, in which it vanishes, and at no point of the link is a sum of
tangent vectors of the two surfaces. -/
theorem sum_index_eq_zero (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0)
    (hfd : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
      0 < fderiv ℝ f (L i t) w)
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {w : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hw : ContDiff ℝ ∞ w)
    {Z : Finset (EuclideanSpace ℝ (Fin 4))} {k : EuclideanSpace ℝ (Fin 4) → ℤ}
    (hT : ∀ x ∈ S, ∀ v ∈ tangentConeAt ℝ S x, w (pushPoint (fun _ => 0) x) =
      fderiv ℝ (pushPoint fun _ => 0) x v → pushPoint (fun _ => 0) x ∈ Z)
    (hZ : ∀ p ∈ Z, p ∈ pushPoint (fun _ => 0) '' S ∧ w p = 0 ∧
      Link.IsEulerNumber.IsLocalIndex (pushPoint (fun _ => 0) '' S) w p (k p))
    (hL : ∀ j t, ∀ u ∈ tangentConeAt ℝ F (L j t), ∀ u', ⟪ν (L j t), u'⟫_ℝ = 0 →
      w (pushPoint f (L j t)) ≠ fderiv ℝ (pushPoint f) (L j t) u +
        fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L j t) u') :
    ∑ p ∈ Z, k p = 0 := by
  have h0 : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ) := contDiff_const
  have hS' := isSpanningSurface_of_isOrientedSurface hS
  have hpush : ∀ j t, pushPoint f (L j t) = pushPoint (fun _ => 0) (L j t) :=
    fun j t => by rw [pushPoint, pushPoint, hf0 _ (mem_iUnion.2 ⟨j, t, rfl⟩)]
  obtain ⟨v, hv, hin⟩ := hF.exists_inwardField
  have hfv : ∀ j t, 0 < fderiv ℝ f (L j t) (v j t) := fun j t => hfd j t _ (hin j t).1 (hin j t).2
  have hcw : ∀ j t, cornerForm f (L j t) (v j t) (ν (L j t))
      (w (pushPoint (fun _ => 0) (L j t))) ≠ 0 := fun j t => by
    rw [← hpush]
    exact cornerForm_ne_zero hF hf hf0 (tangentConeAt_mono_field (hin j t).1) (hfv j t) (hL j t)
  have hLZ : ∀ j t, pushPoint (fun _ => 0) (L j t) ∉ Z := fun j t h =>
    hcw j t (by rw [(hZ _ h).2.1, map_zero])
  obtain ⟨r, hr, -, -, hdec, hsum⟩ := exists_normalPart_winding hS' h0 (fun _ _ => one_pos) hw hT hZ
    hLZ (μ := fun j t => ν (L j t)) (fun j => hS.2.1.comp (L.contDiff j))
    (fun j t => ⟨(hS.unit_normal_link j t).1, fun u hu =>
      (mem_tangentConeAt_iff_inner_normal hS (hS'.apply_mem j t) u).1 hu⟩)
    fun j t u hu hnt => inner_cross_pos_of_edge hS.1.2.1 hS.1.2.2.1 hS.2.2.1 hS.2.2.2 hu hnt
  rw [Finset.sum_eq_zero fun j _ => integral_angVel_pushField_zero (N := fun t => ν (L j t)) hf hr
    (hv j).1.continuous (hS.2.1.comp (L.contDiff j)) (fun t => congrArg ν (L.periodic j t))
    (fun t => (hfv j t).ne') fun t => ?_, zero_eq_neg, mul_eq_zero] at hsum
  · exact_mod_cast hsum.resolve_left Real.two_pi_pos.ne'
  · obtain ⟨u, hu, h1⟩ := hdec _ (hS'.apply_mem j t)
    have h2 := hcw j t
    rwa [h1, map_add, fderiv_pushPoint h0, sub_zero, one_smul, fderiv_fun_const, Pi.zero_apply,
      zero_apply, zero_smul, sub_zero, cornerForm_fderiv_stereoInv,
      (mem_tangentConeAt_iff_inner_normal hS (hS'.apply_mem j t) u).1 hu, mul_zero, mul_zero,
      add_zero] at h2

end Checks.SelfIntersection
