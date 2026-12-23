/-
The addition theorem for the Weierstrass functions.
-/
import Canon.Lemmas.Elliptic.Fibres
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The addition theorem for the Weierstrass functions

For a lattice `L` in `ℂ` the map `z ↦ (℘(z), ℘'(z)/2)` is a surjective homomorphism from `ℂ` to the
points of the elliptic curve `y² = x³ - (g₂/4) x - g₃/4`, with kernel `L`.

The function `℘(z + w)` and the `x`-coordinate of the sum of the points of `z` and `w` have the same
derivative in `z`, and the same limit at `z = 0`. This gives the addition theorem except where `2z`,
`2w`, `z + w` or `z - w` is a period, and the law of the group gives the rest.

## Main definitions

* `ComplementaryLemmas.EllipticUniformization.curve L`: the elliptic curve.
* `ComplementaryLemmas.EllipticUniformization.expPoint L`: the homomorphism.

## Main results

* `ComplementaryLemmas.EllipticUniformization.expPoint_surjective`
* `ComplementaryLemmas.EllipticUniformization.expPoint_eq_zero_iff`: the kernel is the lattice.
-/

noncomputable section

open Filter Topology Bornology PeriodPair

namespace ComplementaryLemmas.EllipticUniformization

variable (L : PeriodPair) {z w : ℂ}

theorem hasDerivAt_weierstrassP (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (L.derivWeierstrassP z) z := by
  have h := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at h

theorem hasDerivAt_derivWeierstrassP (hz : z ∉ L.lattice) (hz' : L.derivWeierstrassP z ≠ 0) :
    HasDerivAt L.derivWeierstrassP (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have h := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  rwa [L.deriv_derivWeierstrassP hz hz'] at h

theorem weierstrassP_sub_ne_zero (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) : ℘[L] z - ℘[L] w ≠ 0 := fun h => by
  rcases (L.weierstrassP_eq_iff hw hz).1 (sub_eq_zero.1 h).symm with h' | h'
  · exact hsub h'
  · exact hadd h'

/-- The derivative of the formula for `℘(z + w) - ℘(z - w)`. -/
theorem derivWeierstrassP_add_sub (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hz' : L.derivWeierstrassP z ≠ 0)
    (hw' : L.derivWeierstrassP w ≠ 0) (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    (L.derivWeierstrassP (z + w) - L.derivWeierstrassP (z - w)) * (℘[L] z - ℘[L] w) ^ 3 =
      2 * L.derivWeierstrassP z ^ 2 * L.derivWeierstrassP w -
        (6 * ℘[L] z ^ 2 - L.g₂ / 2) * L.derivWeierstrassP w * (℘[L] z - ℘[L] w) := by
  have hne := weierstrassP_sub_ne_zero L hz hw hadd hsub
  have h1 := ((hasDerivAt_weierstrassP L hadd).comp_add_const z w).sub
    ((hasDerivAt_weierstrassP L hsub).comp_sub_const z w)
  have h2 := (((hasDerivAt_derivWeierstrassP L hz hz').mul_const (-L.derivWeierstrassP w)).div
    (((hasDerivAt_weierstrassP L hz).sub_const (℘[L] w)).pow 2) (pow_ne_zero 2 hne))
  have hev : (fun x => ℘[L] (x + w) - ℘[L] (x - w)) =ᶠ[𝓝 z]
      fun x => L.derivWeierstrassP x * -L.derivWeierstrassP w / (℘[L] x - ℘[L] w) ^ 2 := by
    have o1 := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have o2 := (continuous_add_const w).continuousAt.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hadd)
    have o3 := (continuous_sub_right w).continuousAt.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hsub)
    filter_upwards [o1, o2, o3] with x k1 k2 k3
    rw [eq_div_iff (pow_ne_zero 2 (weierstrassP_sub_ne_zero L k1 hw k2 k3))]
    linear_combination L.weierstrassP_add_sub_sub_identity hw hw' k1 k2 k3
  have h := h1.unique (h2.congr_of_eventuallyEq hev)
  rw [h]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-- The formula for `℘'(z + w)`. -/
theorem derivWeierstrassP_add (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hz' : L.derivWeierstrassP z ≠ 0)
    (hw' : L.derivWeierstrassP w ≠ 0) (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    2 * L.derivWeierstrassP (z + w) * (℘[L] z - ℘[L] w) ^ 3 =
      2 * L.derivWeierstrassP z * L.derivWeierstrassP w *
        (L.derivWeierstrassP z - L.derivWeierstrassP w) -
          ((6 * ℘[L] z ^ 2 - L.g₂ / 2) * L.derivWeierstrassP w +
        (6 * ℘[L] w ^ 2 - L.g₂ / 2) * L.derivWeierstrassP z) * (℘[L] z - ℘[L] w) := by
  have h1 := derivWeierstrassP_add_sub L hz hw hz' hw' hadd hsub
  have h2 := derivWeierstrassP_add_sub L hw hz hw' hz' (by rwa [add_comm])
    (fun h => hsub (by rw [← neg_sub]; exact neg_mem h))
  rw [add_comm w z, ← neg_sub z w, L.derivWeierstrassP_neg] at h2
  linear_combination h1 - h2

/-- `x`-coordinate of the sum of two points of the curve `y² = 4x³ - g₂x - g₃`. -/
def addX (w z : ℂ) : ℂ :=
  ((L.derivWeierstrassP z - L.derivWeierstrassP w) / (℘[L] z - ℘[L] w)) ^ 2 / 4 - ℘[L] z - ℘[L] w

theorem hasDerivAt_addX (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hz' : L.derivWeierstrassP z ≠ 0)
    (hw' : L.derivWeierstrassP w ≠ 0) (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    HasDerivAt (addX L w) (L.derivWeierstrassP (z + w)) z := by
  have hne := weierstrassP_sub_ne_zero L hz hw hadd hsub
  have h1 := hasDerivAt_weierstrassP L hz
  have h := ((((((hasDerivAt_derivWeierstrassP L hz hz').sub_const (L.derivWeierstrassP w)).div
    (h1.sub_const (℘[L] w)) hne).pow 2).div_const 4).sub h1).sub_const (℘[L] w)
  refine h.congr_deriv ?_
  have h2 := derivWeierstrassP_add L hz hw hz' hw' hadd hsub
  have e1 := L.derivWeierstrassP_sq z hz
  have e2 := L.derivWeierstrassP_sq w hw
  refine mul_right_cancel₀ (pow_ne_zero 3 hne) (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
  rw [← mul_assoc, ← mul_assoc, h2]
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  linear_combination (-8 * L.derivWeierstrassP z) * e1 + 8 * L.derivWeierstrassP z * e2

/-- Near `0` the `x`-coordinate of the sum tends to `℘(w)`. -/
theorem tendsto_addX (w : ℂ) : Tendsto (addX L w) (𝓝[≠] 0) (𝓝 (℘[L] w)) := by
  have h0 := L.tendsto_weierstrassP_cobounded (zero_mem L.lattice)
  have ht : Tendsto (fun z => (℘[L] z)⁻¹) (𝓝[≠] 0) (𝓝 0) := tendsto_inv₀_cobounded.comp h0
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
    simp_all
  have hne (a : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘[L] z ≠ a := h0.eventually (eventually_ne_cobounded a)
  -- `r = ℘' / ℘²` tends to zero
  have hr : Tendsto (fun z => L.derivWeierstrassP z / ℘[L] z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z => 4 * (℘[L] z)⁻¹ - L.g₂ * (℘[L] z)⁻¹ ^ 3 - L.g₃ * (℘[L] z)⁻¹ ^ 4)
        (𝓝[≠] 0) (𝓝 0) := by
      have := ((ht.const_mul 4).sub ((ht.pow 3).const_mul L.g₂)).sub ((ht.pow 4).const_mul L.g₃)
      simpa using this
    have h2 : Tendsto (fun z => ‖L.derivWeierstrassP z / ℘[L] z ^ 2‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      rw [← norm_zero (E := ℂ)]
      refine h1.norm.congr' ?_
      filter_upwards [hev, hne 0] with z k1 k2
      rw [← norm_pow, div_pow, L.derivWeierstrassP_sq z k1]
      congr 1
      field_simp
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    exact ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h2).congr
      fun z => Real.sqrt_sq (norm_nonneg _)
  have h2 : Tendsto (fun z => (4 * ℘[L] w + (4 * ℘[L] w ^ 2 - L.g₂) * (℘[L] z)⁻¹ +
      (L.derivWeierstrassP w ^ 2 - L.g₃ - 4 * ℘[L] w ^ 3) * (℘[L] z)⁻¹ ^ 2 -
        2 * L.derivWeierstrassP w * (L.derivWeierstrassP z / ℘[L] z ^ 2)) /
          (4 * (1 - ℘[L] w * (℘[L] z)⁻¹) ^ 2))
      (𝓝[≠] 0) (𝓝 (℘[L] w)) := by
    have h3 := (((ht.const_mul (4 * ℘[L] w ^ 2 - L.g₂)).const_add (4 * ℘[L] w)).add
      ((ht.pow 2).const_mul (L.derivWeierstrassP w ^ 2 - L.g₃ - 4 * ℘[L] w ^ 3))).sub
        (hr.const_mul (2 * L.derivWeierstrassP w))
    have h4 := (((ht.const_mul (℘[L] w)).const_sub 1).pow 2).const_mul 4
    have h5 := h3.div h4 (by norm_num)
    have e : (4 * ℘[L] w + (4 * ℘[L] w ^ 2 - L.g₂) * 0 +
        (L.derivWeierstrassP w ^ 2 - L.g₃ - 4 * ℘[L] w ^ 3) *
        0 ^ 2 - 2 * L.derivWeierstrassP w * 0) / (4 * (1 - ℘[L] w * 0) ^ 2) = ℘[L] w := by
      ring
    rw [e] at h5
    exact h5
  refine h2.congr' ?_
  filter_upwards [hev, hne 0, hne (℘[L] w)] with z k1 k2 k3
  have e1 := L.derivWeierstrassP_sq z k1
  have k4 : ℘[L] z - ℘[L] w ≠ 0 := sub_ne_zero.2 k3
  rw [addX]
  have k5 : 1 - ℘[L] w * (℘[L] z)⁻¹ = (℘[L] z - ℘[L] w) / ℘[L] z := by field_simp
  rw [k5]
  field_simp
  linear_combination (-1) * e1

theorem countable_affine (a b : ℂ) (ha : a ≠ 0) : {u : ℂ | a * u + b ∈ L.lattice}.Countable := by
  have h : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (inferInstance : Countable L.lattice)
  exact h.preimage fun u v huv => mul_left_cancel₀ ha (add_right_cancel huv)

/-- **The addition theorem** for `℘`, where `2z` and `2w` are no periods. -/
theorem weierstrassP_add_eq (hz : z + z ∉ L.lattice) (hw : w + w ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) : ℘[L] (z + w) = addX L w z := by
  let U : Set ℂ := ({z | z + z ∈ L.lattice} ∪ {z | z + w ∈ L.lattice} ∪ {z | z - w ∈ L.lattice})ᶜ
  have hU : ∀ z, z ∈ U ↔ z + z ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z - w ∉ L.lattice := fun z => by
    simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, and_assoc]
  have hc : ({z | z + z ∈ L.lattice} ∪ {z | z + w ∈ L.lattice} ∪
      {z | z - w ∈ L.lattice}).Countable := by
    refine ((?_ : Set.Countable _).union ?_).union ?_
    · simpa only [two_mul, add_zero] using countable_affine L 2 0 two_ne_zero
    · simpa only [one_mul] using countable_affine L 1 w one_ne_zero
    · simpa only [one_mul, ← sub_eq_add_neg] using countable_affine L 1 (-w) one_ne_zero
  have hopen : IsOpen U := by
    have h1 : IsClosed {z : ℂ | z + z ∈ L.lattice} :=
      L.isClosed_lattice.preimage (continuous_id.add continuous_id)
    have h2 : IsClosed {z : ℂ | z + w ∈ L.lattice} :=
      L.isClosed_lattice.preimage (continuous_id.add continuous_const)
    have h3 : IsClosed {z : ℂ | z - w ∈ L.lattice} :=
      L.isClosed_lattice.preimage (continuous_id.sub continuous_const)
    exact ((h1.union h2).union h3).isOpen_compl
  have hconn : IsPreconnected U := (hc.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have half {u : ℂ} (hu : u + u ∉ L.lattice) : u ∉ L.lattice := fun h => hu (add_mem h h)
  have hw0 := half hw
  have hw' : L.derivWeierstrassP w ≠ 0 := fun h => hw ((L.derivWeierstrassP_eq_zero_iff hw0).1 h)
  have hder (x : ℂ) (hx : x ∈ U) : HasDerivAt (fun t => ℘[L] (t + w) - addX L w t) 0 x := by
    obtain ⟨k1, k2, k3⟩ := (hU x).1 hx
    have k1' : L.derivWeierstrassP x ≠ 0 := fun h =>
      k1 ((L.derivWeierstrassP_eq_zero_iff (half k1)).1 h)
    have h := ((hasDerivAt_weierstrassP L k2).comp_add_const x w).sub
      (hasDerivAt_addX L (half k1) hw0 k1' hw' k2 k3)
    rwa [sub_self] at h
  have hconst (x : ℂ) (hx : x ∈ U) :
      ℘[L] (x + w) - addX L w x = ℘[L] (z + w) - addX L w z :=
    hopen.is_const_of_deriv_eq_zero hconn
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hder x hx).deriv) hx ((hU z).2 ⟨hz, hadd, hsub⟩)
  have hlim : Tendsto (fun t => ℘[L] (t + w) - addX L w t) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => ℘[L] (t + w)) (𝓝[≠] 0) (𝓝 (℘[L] w)) := by
      have h2 := (L.analyticOnNhd_weierstrassP w hw0).continuousAt
      have h3 : Tendsto (fun t : ℂ => t + w) (𝓝[≠] 0) (𝓝 w) :=
        ((continuous_add_const w).tendsto' 0 w (zero_add w)).mono_left nhdsWithin_le_nhds
      exact h2.tendsto.comp h3
    have h2 := h1.sub (tendsto_addX L w)
    rwa [sub_self] at h2
  have h0 : (0 : ℂ) ∈ closure U := (hc.dense_compl ℝ) 0
  have : (𝓝[U] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
  have hle : 𝓝[U] (0 : ℂ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx h => ((hU x).1 hx).1 (by
    rw [Set.mem_singleton_iff.1 h, add_zero]
    exact zero_mem _)
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hlim.mono_left hle))
  filter_upwards [self_mem_nhdsWithin] with x hx using (hconst x hx).symm

/-- The curve `y² = x³ - (g₂/4) x - g₃/4` of a lattice, with the points `(℘(z), ℘'(z)/2)`. -/
def curve : WeierstrassCurve ℂ := ⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩

instance isElliptic_curve : (curve L).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.2 fun h => L.g₂_cube_sub_g₃_sq_ne_zero ?_⟩
  rw [← h]
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem nonsingular (hz : z ∉ L.lattice) :
    (curve L).toAffine.Nonsingular (℘[L] z) (L.derivWeierstrassP z / 2) := by
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (curve L).isUnit_Δ.ne_zero).1 ((WeierstrassCurve.Affine.equation_iff ..).2 ?_)
  simp only [curve]
  linear_combination L.derivWeierstrassP_sq z hz / 4

open Classical in
/-- The point `(℘(z), ℘'(z)/2)`, and the origin for the periods. -/
def point (z : ℂ) : (curve L).toAffine.Point :=
  if h : z ∈ L.lattice then 0 else .some _ _ (nonsingular L h)

theorem point_of_mem (hz : z ∈ L.lattice) : point L z = 0 := dif_pos hz

theorem point_of_notMem (hz : z ∉ L.lattice) : point L z = .some _ _ (nonsingular L hz) :=
  dif_neg hz

/-- The addition theorem where `2z` and `2w` are no periods. -/
theorem point_add_aux (hz : z + z ∉ L.lattice) (hw : w + w ∉ L.lattice)
    (hadd : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    point L (z + w) = point L z + point L w := by
  have half {u : ℂ} (hu : u + u ∉ L.lattice) : u ∉ L.lattice := fun h => hu (add_mem h h)
  have hz0 := half hz
  have hw0 := half hw
  have hz' : L.derivWeierstrassP z ≠ 0 := fun h => hz ((L.derivWeierstrassP_eq_zero_iff hz0).1 h)
  have hw' : L.derivWeierstrassP w ≠ 0 := fun h => hw ((L.derivWeierstrassP_eq_zero_iff hw0).1 h)
  have hne := weierstrassP_sub_ne_zero L hz0 hw0 hadd hsub
  rw [point_of_notMem L hadd, point_of_notMem L hz0, point_of_notMem L hw0,
    WeierstrassCurve.Affine.Point.add_of_X_ne (sub_ne_zero.1 hne),
    WeierstrassCurve.Affine.Point.some.injEq]
  have hx : ℘[L] (z + w) = (curve L).toAffine.addX (℘[L] z) (℘[L] w)
      ((curve L).toAffine.slope (℘[L] z) (℘[L] w) (L.derivWeierstrassP z / 2)
        (L.derivWeierstrassP w / 2)) := by
    rw [weierstrassP_add_eq L hz hw hadd hsub,
      WeierstrassCurve.Affine.slope_of_X_ne (sub_ne_zero.1 hne), WeierstrassCurve.Affine.addX, addX]
    simp only [curve]
    ring
  refine ⟨hx, ?_⟩
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
    ← hx, WeierstrassCurve.Affine.slope_of_X_ne (sub_ne_zero.1 hne)]
  have h2 := derivWeierstrassP_add L hz0 hw0 hz' hw' hadd hsub
  have e1 := L.derivWeierstrassP_sq z hz0
  have e2 := L.derivWeierstrassP_sq w hw0
  simp only [curve]
  refine mul_right_cancel₀ (pow_ne_zero 3 hne) (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) ?_)
  rw [weierstrassP_add_eq L hz hw hadd hsub, addX]
  field_simp
  linear_combination 2 * h2 + (L.derivWeierstrassP z + L.derivWeierstrassP w) * (e1 - e2)

theorem point_add_of_mem (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) : point L (z + l) = point L z := by
  by_cases hz : z ∈ L.lattice
  · rw [point_of_mem L hz, point_of_mem L (add_mem hz hl)]
  · have hz' : z + l ∉ L.lattice := fun h => hz (by simpa using sub_mem h hl)
    rw [point_of_notMem L hz, point_of_notMem L hz', WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨L.weierstrassP_add_coe z ⟨l, hl⟩, by rw [L.derivWeierstrassP_add_coe z ⟨l, hl⟩]⟩

/-- For each `z` the addition theorem holds for all but countably many `u`. -/
theorem exists_countable_point_add (z : ℂ) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ u ∉ S, point L (z + u) = point L z + point L u := by
  by_cases hz : z ∈ L.lattice
  · exact ⟨∅, Set.countable_empty, fun u _ => by
      rw [add_comm, point_add_of_mem L u hz, point_of_mem L hz, zero_add]⟩
  have hc := ((countable_affine L 2 0 two_ne_zero).union
    (countable_affine L (-2) (2 * z) (neg_ne_zero.2 two_ne_zero))).union
      (countable_affine L (-2) z (neg_ne_zero.2 two_ne_zero))
  obtain ⟨v, hv⟩ := (hc.dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq] at hv
  obtain ⟨⟨k1, k2⟩, k3⟩ := hv
  have hv2 : v + v ∉ L.lattice := by rwa [add_zero, two_mul] at k1
  have hzv : z - v + (z - v) ∉ L.lattice := by convert k2 using 2; ring
  have hz1 := point_add_aux L hzv hv2 (by rwa [sub_add_cancel]) (by convert k3 using 2; ring)
  rw [sub_add_cancel] at hz1
  refine ⟨_, ((((countable_affine L 2 (2 * v) two_ne_zero).union (countable_affine L 1 z
    one_ne_zero)).union (countable_affine L (-1) (z - 2 * v) (neg_ne_zero.2 one_ne_zero))).union
      (countable_affine L 2 0 two_ne_zero)).union (countable_affine L (-1) v
        (neg_ne_zero.2 one_ne_zero)), fun u hu => ?_⟩
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hu
  obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩ := hu
  have h1 : v + u + (v + u) ∉ L.lattice := by convert l1 using 2; ring
  have e1 := point_add_aux L hzv h1 (by convert l2 using 2; ring) (by convert l3 using 2; ring)
  have e2 := point_add_aux L hv2 (w := u) (by rwa [add_zero, two_mul] at l4)
    (fun h => h1 (add_mem h h)) (by convert l5 using 2; ring)
  rw [show z + u = z - v + (v + u) by ring, e1, e2, hz1, add_assoc]

/-- **The map `z ↦ (℘(z), ℘'(z)/2)` is a homomorphism.** -/
theorem point_add (z w : ℂ) : point L (z + w) = point L z + point L w := by
  obtain ⟨S, hS, h⟩ := exists_countable_point_add L (z + w)
  obtain ⟨T, hT, h'⟩ := exists_countable_point_add L z
  obtain ⟨R, hR, h''⟩ := exists_countable_point_add L w
  have hc : (S ∪ (fun u => w + u) ⁻¹' T ∪ R).Countable :=
    (hS.union (hT.preimage (add_right_injective w))).union hR
  obtain ⟨u, hu⟩ := (hc.dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_preimage] at hu
  obtain ⟨⟨k1, k2⟩, k3⟩ := hu
  refine add_right_cancel (b := point L u) ?_
  rw [← h u k1, add_assoc, h' _ k2, h'' u k3, add_assoc]

/-- The homomorphism `z ↦ (℘(z), ℘'(z)/2)`. -/
def expPoint : ℂ →+ (curve L).toAffine.Point := AddMonoidHom.mk' (point L) (point_add L)

theorem expPoint_of_notMem (hz : z ∉ L.lattice) : expPoint L z = .some _ _ (nonsingular L hz) :=
  point_of_notMem L hz

/-- The kernel of the homomorphism is the lattice. -/
theorem expPoint_eq_zero_iff : expPoint L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => by_contra fun hz => ?_, point_of_mem L⟩
  rw [expPoint_of_notMem L hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

/-- The homomorphism is surjective. -/
theorem expPoint_surjective : Function.Surjective (expPoint L) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, map_zero _⟩
  obtain ⟨z, hz, rfl⟩ := L.exists_weierstrassP_eq x
  have h1 := (WeierstrassCurve.Affine.equation_iff ..).1 h.1
  simp only [curve] at h1
  have h2 : (y - L.derivWeierstrassP z / 2) * (y + L.derivWeierstrassP z / 2) = 0 := by
    linear_combination h1 - L.derivWeierstrassP_sq z hz / 4
  rcases mul_eq_zero.1 h2 with h3 | h3
  · refine ⟨z, ?_⟩
    rw [expPoint_of_notMem L hz, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, (sub_eq_zero.1 h3).symm⟩
  · have hz' : -z ∉ L.lattice := fun h => hz (by simpa using h)
    refine ⟨-z, ?_⟩
    rw [expPoint_of_notMem L hz', WeierstrassCurve.Affine.Point.some.injEq, L.weierstrassP_neg,
      L.derivWeierstrassP_neg]
    exact ⟨rfl, by linear_combination -h3⟩

end ComplementaryLemmas.EllipticUniformization

end
