import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Green

/-!
# Haberland's formula for a family of primitives

Let `H` be a subgroup of finite index of `SL(2, ℤ)`, and let `Φ s`, for `s ∈ SL(2, ℤ)`, be
holomorphic functions on the upper half plane that decay at `i∞`, such that `Φ s` depends only on
the coset `H s`, `Φ s (z + 1) = Φ (s T) z` and `Φ s (-1 / z) = Φ (s S) z + c s`.  For two such
families `(Φ, c)` and `(Ψ, d)` the sum over the cosets of the area integrals of
`(Φ s)' conj((Ψ s)')` over the standard fundamental domain is a finite sum of products of the
constants `c` and `d`.

## Main results

* `ComplementaryLemmas.Haberland.IsPrimitiveFamily.sum_integral_eq`
-/

open Complex Filter Function Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Topology Real ComplexConjugate MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Haberland

/-- The reflection `z ↦ -1 / z` turns the arc of the unit circle around. -/
theorem neg_inv_arcPoint_zero {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    -(arcPoint x 0)⁻¹ = arcPoint (-x) 0 := by
  have h0 : arcPoint x 0 ≠ 0 := fun h ↦ by
    have := arcPoint_im_pos hx le_rfl
    rw [h] at this
    exact lt_irrefl _ this
  rw [neg_eq_iff_eq_neg, inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, eq_comm]
  refine inv_eq_of_mul_eq_one_right ?_
  have h1 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have h2 : ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by exact_mod_cast h1
  simp only [arcPoint, add_zero, neg_sq]
  push_cast
  linear_combination h2 - ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2 * I_sq

/-- The two end points of the arc differ by `1`. -/
theorem arcPoint_half (t : ℝ) : arcPoint (1 / 2) t = arcPoint (-(1 / 2)) t + 1 := by
  simp only [arcPoint, neg_sq]
  push_cast
  ring

/-- The integral of `conj(Ψ) dΦ` along the arc of the unit circle between the abscissas `-1/2` and
`1/2`. -/
def arcIntegral (Φ Ψ : ℂ → ℂ) : ℂ :=
  ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcSlope x * (deriv Φ (arcPoint x 0) * conj (Ψ (arcPoint x 0)))

/-- Turning the arc around: if `Φ (-1 / z) = Φ' z + c` and `Ψ (-1 / z) = Ψ' z + d`, then the arc
integrals of `(Φ, Ψ)` and of `(Φ', Ψ')` add up to a boundary term. -/
theorem arcIntegral_add_arcIntegral {Φ Φ' Ψ Ψ' : ℂ → ℂ} {c d : ℂ} (hΦ : IsDecaying Φ)
    (hΦ' : IsDecaying Φ') (hΨ' : IsDecaying Ψ')
    (h : ∀ z : ℂ, 0 < z.im → Φ (-z⁻¹) = Φ' z + c) (h' : ∀ z : ℂ, 0 < z.im → Ψ (-z⁻¹) = Ψ' z + d) :
    arcIntegral Φ Ψ + arcIntegral Φ' Ψ' =
      -(conj d * (Φ' (arcPoint (1 / 2) 0) - Φ' (arcPoint (-(1 / 2)) 0))) := by
  have hle : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hneg {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : -x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomp {F : ℂ → ℂ} (hF : IsDecaying F) {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
      HasDerivAt (fun x ↦ F (arcPoint x 0)) (arcSlope x * deriv F (arcPoint x 0)) x :=
    (hF.differentiableAt (arcPoint_im_pos hx le_rfl)).hasDerivAt.scomp x
      (hasDerivAt_arcPoint_left hx 0)
  have hcont : ContinuousOn (fun x ↦ arcSlope x * deriv Φ' (arcPoint x 0))
      (Icc (-(1 / 2)) (1 / 2)) := by
    refine continuousOn_arcSlope.mul (hΦ'.deriv.differentiableOn.continuousOn.comp ?_
      fun x hx ↦ arcPoint_im_pos hx le_rfl)
    exact (continuous_arcPoint.comp
      (by fun_prop : Continuous fun x : ℝ ↦ (x, (0 : ℝ)))).continuousOn
  -- the slope of `Φ` at the turned point
  have hturn {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
      arcSlope (-x) * deriv Φ (arcPoint (-x) 0) = -(arcSlope x * deriv Φ' (arcPoint x 0)) := by
    have h1 := (hcomp hΦ (hneg (Ioo_subset_Icc_self hx))).scomp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun x ↦ Φ' (arcPoint x 0) + c) (arcSlope x * deriv Φ' (arcPoint x 0)) x :=
      (hcomp hΦ' (Ioo_subset_Icc_self hx)).add_const c
    have h3 : ((fun x ↦ Φ (arcPoint x 0)) ∘ fun x ↦ -x) =ᶠ[𝓝 x]
        fun x ↦ Φ' (arcPoint x 0) + c := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy' := Ioo_subset_Icc_self hy
      rw [comp_apply, ← neg_inv_arcPoint_zero hy', h _ (arcPoint_im_pos hy' le_rfl)]
    have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
    rw [neg_one_smul] at h4
    rw [← h4, neg_neg]
  have hI : arcIntegral Φ Ψ = ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
      -(arcSlope x * (deriv Φ' (arcPoint x 0) * conj (Ψ' (arcPoint x 0))) +
        conj d * (arcSlope x * deriv Φ' (arcPoint x 0))) := by
    have h1 := intervalIntegral.integral_comp_neg (a := -(1 / 2)) (b := 1 / 2)
      (fun x ↦ arcSlope x * (deriv Φ (arcPoint x 0) * conj (Ψ (arcPoint x 0))))
    rw [neg_neg] at h1
    rw [arcIntegral, ← h1, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx' := Ioo_subset_Icc_self hx
    have h2 : Ψ (arcPoint (-x) 0) = Ψ' (arcPoint x 0) + d := by
      rw [← neg_inv_arcPoint_zero hx', h' _ (arcPoint_im_pos hx' le_rfl)]
    change arcSlope (-x) * (deriv Φ (arcPoint (-x) 0) * conj (Ψ (arcPoint (-x) 0))) = _
    rw [← mul_assoc, hturn hx, h2, map_add]
    ring
  have hint : IntervalIntegrable (fun x ↦ conj d * (arcSlope x * deriv Φ' (arcPoint x 0))) volume
      (-(1 / 2)) (1 / 2) := by
    refine (ContinuousOn.intervalIntegrable ?_).const_mul _
    rwa [uIcc_of_le hle]
  have hint' : IntervalIntegrable (fun x ↦ arcSlope x *
      (deriv Φ' (arcPoint x 0) * conj (Ψ' (arcPoint x 0)))) volume (-(1 / 2)) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact continuousOn_arcSlope.mul ((continuousOn_mul_conj hΦ'.deriv hΨ').comp
      (f := fun x : ℝ ↦ (x, (0 : ℝ))) (by fun_prop) fun x hx ↦ ⟨hx, mem_Ici.2 le_rfl⟩)
  have hFTC : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), arcSlope x * deriv Φ' (arcPoint x 0) =
      Φ' (arcPoint (1 / 2) 0) - Φ' (arcPoint (-(1 / 2)) 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Φ' (arcPoint x 0))
      (fun x hx ↦ ?_) ?_
    · rw [uIcc_of_le hle] at hx
      exact hcomp hΦ' hx
    · refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hle]
  rw [hI, intervalIntegral.integral_neg, intervalIntegral.integral_add hint' hint,
    intervalIntegral.integral_const_mul, hFTC, arcIntegral]
  ring

/-- A function on a group that is invariant on the left under a subgroup `H` can be summed over the
cosets `H g`; the sum does not change when the argument is multiplied on the right. -/
theorem finsum_coset_mul_right {G M : Type*} [Group G] [AddCommMonoid M] (H : Subgroup G)
    {v : G → M} (hv : ∀ h ∈ H, ∀ g, v (h * g) = v g) (γ : G) :
    ∑ᶠ q : G ⧸ H, v (q.out⁻¹ * γ) = ∑ᶠ q : G ⧸ H, v q.out⁻¹ := by
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm γ⁻¹ : Equiv.Perm (G ⧸ H))]
  refine finsum_congr fun q ↦ ?_
  have h1 : MulAction.toPerm γ⁻¹ q = ((γ⁻¹ * q.out : G) : G ⧸ H) := by
    conv_lhs => rw [← q.out_eq']
    rfl
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (γ⁻¹ * q.out)
  rw [h1, hh, mul_inv_rev, hv _ (H.inv_mem h.2), mul_inv_rev, inv_inv]

/-- The square of `S` is `-1`. -/
theorem S_mul_S : ModularGroup.S * ModularGroup.S = -1 := by decide

/-- The cube of `S T` is `-1`. -/
theorem S_mul_T_pow_three : (ModularGroup.S * ModularGroup.T) ^ 3 = -1 := by decide

/-- A family of holomorphic functions `Φ s`, `s ∈ SL(2, ℤ)`, on the upper half plane that decay at
`i∞`, such that `Φ s` depends only on the coset `H s` and on `s` up to sign,
`Φ s (z + 1) = Φ (s T) z` and `Φ s (-1 / z) = Φ (s S) z + c s`. -/
structure IsPrimitiveFamily (H : Subgroup SL(2, ℤ)) (Φ : SL(2, ℤ) → ℂ → ℂ) (c : SL(2, ℤ) → ℂ) :
    Prop where
  isDecaying : ∀ s, IsDecaying (Φ s)
  mul_left : ∀ h ∈ H, ∀ s, Φ (h * s) = Φ s
  neg : ∀ s, Φ (-s) = Φ s
  add_one : ∀ s, ∀ z : ℂ, 0 < z.im → Φ s (z + 1) = Φ (s * ModularGroup.T) z
  neg_inv : ∀ s, ∀ z : ℂ, 0 < z.im → Φ s (-z⁻¹) = Φ (s * ModularGroup.S) z + c s

namespace IsPrimitiveFamily

variable {H : Subgroup SL(2, ℤ)} {Φ Ψ : SL(2, ℤ) → ℂ → ℂ} {c d : SL(2, ℤ) → ℂ}

/-- The left end point of the arc, a primitive third root of unity. -/
theorem arcPoint_neg_half_im_pos : 0 < (arcPoint (-(1 / 2)) 0).im :=
  arcPoint_im_pos (by norm_num) le_rfl

/-- The constant `c s` is the difference of two values at the left end point of the arc. -/
theorem const_eq (hΦ : IsPrimitiveFamily H Φ c) (s : SL(2, ℤ)) :
    c s = Φ s (arcPoint (-(1 / 2)) 0) -
      Φ (s * (ModularGroup.S * ModularGroup.T)) (arcPoint (-(1 / 2)) 0) := by
  have h1 := hΦ.neg_inv s (arcPoint (1 / 2) 0) (arcPoint_im_pos (by norm_num) le_rfl)
  rw [neg_inv_arcPoint_zero (by norm_num), arcPoint_half,
    hΦ.add_one _ _ arcPoint_neg_half_im_pos, mul_assoc] at h1
  rw [h1]
  ring

/-- The constant `c s` depends only on the coset `H s`. -/
theorem const_mul_left (hΦ : IsPrimitiveFamily H Φ c) {h : SL(2, ℤ)} (hh : h ∈ H) (s : SL(2, ℤ)) :
    c (h * s) = c s := by
  rw [hΦ.const_eq, hΦ.const_eq, hΦ.mul_left h hh, mul_assoc, hΦ.mul_left h hh]

/-- The constants of `s` and `s S` are opposite. -/
theorem const_mul_S (hΦ : IsPrimitiveFamily H Φ c) (s : SL(2, ℤ)) :
    c (s * ModularGroup.S) = -c s := by
  have h1 := hΦ.neg_inv s I (by simp)
  have h2 := hΦ.neg_inv (s * ModularGroup.S) I (by simp)
  have h3 : s * ModularGroup.S * ModularGroup.S = -s := by
    rw [mul_assoc, S_mul_S, mul_neg, mul_one]
  rw [h3, hΦ.neg] at h2
  rw [inv_I, neg_neg] at h1 h2
  linear_combination -h1 - h2

/-- The constants of `s`, `s R` and `s R²`, for `R = S T`, add up to zero. -/
theorem const_add_const_add_const (hΦ : IsPrimitiveFamily H Φ c) (s : SL(2, ℤ)) :
    c s + c (s * (ModularGroup.S * ModularGroup.T)) +
      c (s * (ModularGroup.S * ModularGroup.T) ^ 2) = 0 := by
  have h3 : s * (ModularGroup.S * ModularGroup.T) ^ 2 * (ModularGroup.S * ModularGroup.T) = -s := by
    rw [mul_assoc, ← pow_succ, S_mul_T_pow_three, mul_neg, mul_one]
  rw [hΦ.const_eq, hΦ.const_eq, hΦ.const_eq, h3, hΦ.neg, mul_assoc, ← sq]
  ring

/-- The derivatives of `Φ s` at `z + 1` and of `Φ (s T)` at `z` agree. -/
theorem deriv_add_one (hΦ : IsPrimitiveFamily H Φ c) (s : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    deriv (Φ s) (z + 1) = deriv (Φ (s * ModularGroup.T)) z := by
  rw [← deriv_comp_add_const]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_im_pos.mem_nhds hz] with w hw using hΦ.add_one s w hw

/-- **Haberland's formula for a family of primitives.**  For two families `(Φ, c)` and `(Ψ, d)` of
primitives, the sum over the cosets `H s` of the area integrals of `(Φ s)' conj((Ψ s)')` over the
standard fundamental domain is a sum of products of the constants; here `R = S T`. -/
theorem finsum_integral_eq [H.FiniteIndex] (hΦ : IsPrimitiveFamily H Φ c)
    (hΨ : IsPrimitiveFamily H Ψ d) :
    12 * I * ∑ᶠ q : SL(2, ℤ) ⧸ H, ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ),
        deriv (Φ q.out⁻¹) (arcPoint p.1 p.2) * conj (deriv (Ψ q.out⁻¹) (arcPoint p.1 p.2)) =
      ∑ᶠ q : SL(2, ℤ) ⧸ H, c q.out⁻¹ * conj (d (q.out⁻¹ * (ModularGroup.S * ModularGroup.T)) -
        d (q.out⁻¹ * (ModularGroup.S * ModularGroup.T) ^ 2)) := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ H)
  have hsum {v : SL(2, ℤ) → ℂ} (hv : ∀ h ∈ H, ∀ g, v (h * g) = v g) (γ : SL(2, ℤ)) :
      ∑ q : SL(2, ℤ) ⧸ H, v (q.out⁻¹ * γ) = ∑ q : SL(2, ℤ) ⧸ H, v q.out⁻¹ := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, finsum_coset_mul_right H hv]
  simp only [finsum_eq_sum_of_fintype]
  set R := ModularGroup.S * ModularGroup.T with hR
  set ρ := arcPoint (-(1 / 2)) 0 with hρ
  -- the left side of the half strip
  set L : SL(2, ℤ) → ℂ := fun s ↦ ∫ t in Ioi (0 : ℝ),
    deriv (Φ s) (arcPoint (-(1 / 2)) t) * conj (Ψ s (arcPoint (-(1 / 2)) t)) with hL
  have hgreen (s : SL(2, ℤ)) : 2 * I * ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ),
      deriv (Φ s) (arcPoint p.1 p.2) * conj (deriv (Ψ s) (arcPoint p.1 p.2)) =
      arcIntegral (Φ s) (Ψ s) + I * (L (s * ModularGroup.T) - L s) := by
    rw [green (hΦ.isDecaying s) (hΨ.isDecaying s), arcIntegral]
    congr 3
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h1 : 0 < (arcPoint (-(1 / 2)) t).im := arcPoint_im_pos (by norm_num) (mem_Ioi.1 ht).le
    simp only [arcPoint_half, hΦ.deriv_add_one s h1, hΨ.add_one s _ h1]
  have harc (s : SL(2, ℤ)) : arcIntegral (Φ s) (Ψ s) +
      arcIntegral (Φ (s * ModularGroup.S)) (Ψ (s * ModularGroup.S)) =
      -(conj (d s) * (Φ (s * R) ρ - Φ (s * ModularGroup.S) ρ)) := by
    rw [arcIntegral_add_arcIntegral (hΦ.isDecaying s) (hΦ.isDecaying _) (hΨ.isDecaying _)
      (hΦ.neg_inv s) (hΨ.neg_inv s), arcPoint_half, hΦ.add_one _ _ arcPoint_neg_half_im_pos,
      mul_assoc]
  have hΦR (s : SL(2, ℤ)) : Φ (s * R) ρ = Φ s ρ - c s := by rw [hΦ.const_eq s]; ring
  have hΦR2 (s : SL(2, ℤ)) : Φ (s * R ^ 2) ρ = Φ s ρ + c (s * R ^ 2) := by
    have h1 := hΦ.const_add_const_add_const s
    rw [sq, ← mul_assoc, hΦR, hΦR, mul_assoc, ← sq]
    linear_combination -h1
  -- the sums over the cosets that occur
  set Da := ∑ q : SL(2, ℤ) ⧸ H, conj (d q.out⁻¹) * Φ q.out⁻¹ ρ with hDa
  set D1a := ∑ q : SL(2, ℤ) ⧸ H, conj (d (q.out⁻¹ * R)) * Φ q.out⁻¹ ρ with hD1a
  set D2a := ∑ q : SL(2, ℤ) ⧸ H, conj (d (q.out⁻¹ * R ^ 2)) * Φ q.out⁻¹ ρ with hD2a
  set Dc := ∑ q : SL(2, ℤ) ⧸ H, conj (d q.out⁻¹) * c q.out⁻¹ with hDc
  set D1c := ∑ q : SL(2, ℤ) ⧸ H, conj (d (q.out⁻¹ * R)) * c q.out⁻¹ with hD1c
  set D2c := ∑ q : SL(2, ℤ) ⧸ H, conj (d (q.out⁻¹ * R ^ 2)) * c q.out⁻¹ with hD2c
  have hd0 (s : SL(2, ℤ)) : conj (d s) + conj (d (s * R)) + conj (d (s * R ^ 2)) = 0 := by
    rw [← map_add, ← map_add, hΨ.const_add_const_add_const, map_zero]
  have e1 : D1a - D1c = Da := by
    rw [hD1a, hD1c, hDa, ← Finset.sum_sub_distrib,
      ← hsum (v := fun s ↦ conj (d s) * Φ s ρ) (fun h hh s ↦ by
        rw [hΨ.const_mul_left hh, hΦ.mul_left h hh]) R]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hΦR]; ring
  have e2 : D2a + Dc = Da := by
    rw [hD2a, hDc, hDa, ← hsum (v := fun s ↦ conj (d s) * c s) (fun h hh s ↦ by
        rw [hΨ.const_mul_left hh, hΦ.const_mul_left hh]) (R ^ 2), ← Finset.sum_add_distrib,
      ← hsum (v := fun s ↦ conj (d s) * Φ s ρ) (fun h hh s ↦ by
        rw [hΨ.const_mul_left hh, hΦ.mul_left h hh]) (R ^ 2)]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hΦR2]; ring
  have e3 : Da + D1a + D2a = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [← add_mul, ← add_mul, hd0, zero_mul]
  have e4 : Dc + D1c + D2c = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun q _ ↦ by rw [← add_mul, ← add_mul, hd0, zero_mul]
  have e5 : ∑ q : SL(2, ℤ) ⧸ H, conj (d q.out⁻¹) * Φ (q.out⁻¹ * ModularGroup.S) ρ = -Da := by
    rw [← hsum (v := fun s ↦ conj (d s) * Φ (s * ModularGroup.S) ρ) (fun h hh s ↦ by
        rw [hΨ.const_mul_left hh, mul_assoc, hΦ.mul_left h hh]) ModularGroup.S,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hΨ.const_mul_S, mul_assoc, S_mul_S, mul_neg, mul_one, hΦ.neg, map_neg, neg_mul]
  -- the arcs
  have e6 : 2 * ∑ q : SL(2, ℤ) ⧸ H, arcIntegral (Φ q.out⁻¹) (Ψ q.out⁻¹) = Dc - 2 * Da := by
    have h1 : ∑ q : SL(2, ℤ) ⧸ H, (arcIntegral (Φ q.out⁻¹) (Ψ q.out⁻¹) + arcIntegral
        (Φ (q.out⁻¹ * ModularGroup.S)) (Ψ (q.out⁻¹ * ModularGroup.S))) = Dc - Da - Da := by
      rw [sub_eq_add_neg, ← e5, hDc, hDa, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [harc, hΦR]; ring
    rw [Finset.sum_add_distrib, hsum (v := fun s ↦ arcIntegral (Φ s) (Ψ s)) (fun h hh s ↦ by
      rw [hΦ.mul_left h hh, hΨ.mul_left h hh])] at h1
    linear_combination h1
  -- the vertical sides cancel
  have e7 : ∑ q : SL(2, ℤ) ⧸ H, L (q.out⁻¹ * ModularGroup.T) = ∑ q : SL(2, ℤ) ⧸ H, L q.out⁻¹ :=
    hsum (fun h hh s ↦ by simp only [hL, hΦ.mul_left h hh, hΨ.mul_left h hh]) _
  have e8 : 2 * I * ∑ q : SL(2, ℤ) ⧸ H, ∫ p in Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ),
      deriv (Φ q.out⁻¹) (arcPoint p.1 p.2) * conj (deriv (Ψ q.out⁻¹) (arcPoint p.1 p.2)) =
      ∑ q : SL(2, ℤ) ⧸ H, arcIntegral (Φ q.out⁻¹) (Ψ q.out⁻¹) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun q _ ↦ hgreen q.out⁻¹, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, e7, sub_self, mul_zero, add_zero]
  have e9 : ∑ q : SL(2, ℤ) ⧸ H, c q.out⁻¹ * conj (d (q.out⁻¹ * R) - d (q.out⁻¹ * R ^ 2)) =
      D1c - D2c := by
    rw [hD1c, hD2c, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_sub]; ring
  rw [e9]
  linear_combination 6 * e8 + 3 * e6 + e4 + 2 * e1 + 2 * e2 - 2 * e3

end IsPrimitiveFamily

end ComplementaryLemmas.Haberland
