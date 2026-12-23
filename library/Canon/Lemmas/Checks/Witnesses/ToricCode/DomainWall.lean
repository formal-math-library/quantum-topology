import Canon.ToricCode.RandomBond.Sanity

/-!
# The cost of a domain wall is proportional to its length

For the random-bond Ising model the free energy cost of a domain wall along a cycle of the torus is
`-log (Z_C / Z)`.  With all bonds positive it is `2 β` for every link of a shortest cycle of the
class, up to an amount that does not depend on `β`.  The shortest cycles that wind around the torus
have `L` links, so at low temperature the cost is `2 L` couplings.

* `Checks.ToricCodeDomainWall.domainWallFreeEnergy_eq`: the formula of the page.
* `Checks.ToricCodeDomainWall.abs_domainWallFreeEnergy_sub_le`: the cost by the length of the wall.
* `Checks.ToricCodeDomainWall.tendsto_domainWallFreeEnergy_div`: the straight walls.
-/

namespace Checks.ToricCodeDomainWall

open ToricCode ToricCode.RandomBondSanity ToricCode.NoisyMemorySanity CombinatorialMapB
open Filter Topology

variable {L : ℕ} [NeZero L]

/-- The cost of a domain wall is `-log (Z_C / Z)`, `Z_C` the partition function with the bonds
reversed along the wall. -/
theorem domainWallFreeEnergy_eq (p : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) (z : EdgeChain L) :
    domainWallFreeEnergy L p τ z =
      -Real.log (randomBondPartition L (nishimoriCoupling p) (τ * bondSigns L z) /
        randomBondPartition L (nishimoriCoupling p) τ) := by
  rw [Real.log_div (randomBondPartition_pos _ _).ne' (randomBondPartition_pos _ _).ne',
    domainWallFreeEnergy, neg_sub]

/-- A sign as a real number. -/
theorem coe_sign (a : ZMod 2) : (((sign a : ℤˣ) : ℤ) : ℝ) = 1 - 2 * if a = 1 then 1 else 0 := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> norm_num [sign]

/-- The energy of a spin configuration with bonds reversed along `z`: each of the `2 L²` bonds
contributes `1`, or `-1` if it is violated, and the violated bonds are `z` plus the boundary of the
set of faces with negative spin. -/
theorem sum_bonds (z : EdgeChain L) (c : ZMod L × ZMod L → ZMod 2) :
    ∑ e, (((bondSigns L z e * sign (c (edgeFaces L e).1) * sign (c (edgeFaces L e).2) : ℤˣ) : ℤ) :
        ℝ) = 2 * (L : ℝ) ^ 2 - 2 * (EdgeTrail.support (z + facesBoundary c)).card := by
  have h : ∀ e, (((bondSigns L z e * sign (c (edgeFaces L e).1) * sign (c (edgeFaces L e).2) :
      ℤˣ) : ℤ) : ℝ) = 1 - 2 * if (z + facesBoundary c) e = 1 then 1 else 0 := fun e => by
    rw [show bondSigns L z e = sign (z e) from rfl, ← sign_add, ← sign_add, coe_sign, add_assoc]
    rfl
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, EdgeTrail.support]
  simp [Fintype.card_prod, ZMod.card]
  ring

/-- The logarithm of the partition function with the bonds reversed along a chain `z` that is no
longer than any chain of its class: it is the energy of a best configuration times `β`, up to the
logarithm of the number of configurations. -/
theorem log_randomBondPartition_mem {β : ℝ} (hβ : 0 ≤ β) {z : EdgeChain L}
    (hz : ∀ w, z + w ∈ (squareTorus L).boundaries →
      (EdgeTrail.support z).card ≤ (EdgeTrail.support w).card) :
    Real.log (randomBondPartition L β (bondSigns L z)) ∈
      Set.Icc (β * (2 * (L : ℝ) ^ 2 - 2 * (EdgeTrail.support z).card))
        (β * (2 * (L : ℝ) ^ 2 - 2 * (EdgeTrail.support z).card) + (L : ℝ) ^ 2 * Real.log 2) := by
  set E : ℝ := 2 * (L : ℝ) ^ 2 - 2 * (EdgeTrail.support z).card with hE
  have hpos := randomBondPartition_pos (L := L) β (bondSigns L z)
  have hσ : ∀ σ : ZMod L × ZMod L → ℤˣ, ∃ c : ZMod L × ZMod L → ZMod 2, σ = fun f => sign (c f) :=
    fun σ => ⟨fun f => if σ f = 1 then 0 else 1, funext fun f => by
      rcases Int.units_eq_one_or (σ f) with h | h <;> simp [sign, h]⟩
  constructor
  · rw [Real.le_log_iff_exp_le hpos, randomBondPartition]
    have h := sum_bonds z (0 : ZMod L × ZMod L → ZMod 2)
    rw [show facesBoundary (0 : ZMod L × ZMod L → ZMod 2) = 0 from funext fun e => add_zero _,
      add_zero, ← hE] at h
    let F : (ZMod L × ZMod L → ℤˣ) → ℝ := fun σ => Real.exp (β * ∑ e,
      (((bondSigns L z e * σ (edgeFaces L e).1 * σ (edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ))
    let σ₀ : ZMod L × ZMod L → ℤˣ := fun f => sign ((0 : ZMod L × ZMod L → ZMod 2) f)
    have hF0 : F σ₀ = Real.exp (β * E) := by
      rw [← h]
    rw [← hF0]
    exact Finset.single_le_sum (f := F) (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  · rw [Real.log_le_iff_le_exp hpos, randomBondPartition, Real.exp_add]
    have hcard : Real.exp ((L : ℝ) ^ 2 * Real.log 2) =
        (Fintype.card (ZMod L × ZMod L → ℤˣ) : ℝ) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos]
      simp [Fintype.card_prod, ZMod.card, sq, ← Real.rpow_natCast]
    rw [hcard, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_
    obtain ⟨c, rfl⟩ := hσ σ
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ)
    rw [sum_bonds]
    have := hz (z + facesBoundary c) (by
      rw [← add_assoc, ZModModule.add_self, zero_add]
      exact (mem_boundaries_iff_exists _).2 ⟨c, rfl⟩)
    have : ((EdgeTrail.support z).card : ℝ) ≤ (EdgeTrail.support (z + facesBoundary c)).card := by
      exact_mod_cast this
    linarith

/-- **The cost of a domain wall is proportional to its length.**  With all bonds positive, the free
energy cost of a wall along a shortest chain `z` of its class is `2 β` times the number of its
links, up to `L² log 2`. -/
theorem abs_domainWallFreeEnergy_sub_le {p : ℝ} (hβ : 0 ≤ nishimoriCoupling p) {z : EdgeChain L}
    (hz : ∀ w, z + w ∈ (squareTorus L).boundaries →
      (EdgeTrail.support z).card ≤ (EdgeTrail.support w).card) :
    |domainWallFreeEnergy L p 1 z - 2 * nishimoriCoupling p * (EdgeTrail.support z).card| ≤
      (L : ℝ) ^ 2 * Real.log 2 := by
  have h₀ : EdgeTrail.support (0 : EdgeChain L) = ∅ := by
    simp [EdgeTrail.support]
  obtain ⟨h1, h2⟩ := log_randomBondPartition_mem (L := L) hβ (z := 0) fun w _ => by simp [h₀]
  obtain ⟨h3, h4⟩ := log_randomBondPartition_mem hβ hz
  rw [h₀, Finset.card_empty, Nat.cast_zero, bondSigns_zero_one.1] at h1 h2
  rw [domainWallFreeEnergy, one_mul, abs_le]
  constructor <;> linarith

/-- The straight cycles are shortest in their classes and have `L` links. -/
theorem straight_shortest :
    ((EdgeTrail.support (horizontalCycle L)).card = L ∧
      ∀ w, horizontalCycle L + w ∈ (squareTorus L).boundaries →
        (EdgeTrail.support (horizontalCycle L)).card ≤ (EdgeTrail.support w).card) ∧
    (EdgeTrail.support (verticalCycle L)).card = L ∧
      ∀ w, verticalCycle L + w ∈ (squareTorus L).boundaries →
        (EdgeTrail.support (verticalCycle L)).card ≤ (EdgeTrail.support w).card := by
  have hH : (EdgeTrail.support (horizontalCycle L)).card = L := by
    rw [show EdgeTrail.support (horizontalCycle L) =
        (Finset.univ : Finset (ZMod L)).image fun x => (x, 0, 0) by
      ext ⟨x, y, d⟩
      simp [EdgeTrail.support, horizontalCycle, Prod.ext_iff, eq_comm],
      Finset.card_image_of_injective _ fun x y h => congrArg Prod.fst h, Finset.card_univ,
      ZMod.card]
  have hV : (EdgeTrail.support (verticalCycle L)).card = L := by
    rw [show EdgeTrail.support (verticalCycle L) =
        (Finset.univ : Finset (ZMod L)).image fun y => (0, y, 1) by
      ext ⟨x, y, d⟩
      simp [EdgeTrail.support, verticalCycle, Prod.ext_iff, eq_comm],
      Finset.card_image_of_injective _ fun x y h => congrArg (fun e => e.2.1) h, Finset.card_univ,
      ZMod.card]
  have key : ∀ z : EdgeChain L, (squareTorus L).boundary z = 0 → z ∉ (squareTorus L).boundaries →
      ∀ w, z + w ∈ (squareTorus L).boundaries → L ≤ (EdgeTrail.support w).card := by
    intro z hz hnot w hw
    have hw0 : (squareTorus L).boundary w = 0 := by
      have := ((mem_boundaries_iff _).1 hw).1
      rwa [map_add, hz, zero_add] at this
    exact isLeast_nontrivial_cycle.2 ⟨w, hw0, fun h => hnot (by
      have := Submodule.add_mem _ hw h
      rwa [add_assoc, ZModModule.add_self, add_zero] at this), rfl⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := straightCycles (L := L)
  exact ⟨⟨hH, fun w hw => hH.trans_le (key _ h1 h3 w hw)⟩,
    hV, fun w hw => hV.trans_le (key _ h2 h4 w hw)⟩

/-- **A wall around the torus costs `2 L` couplings** at low temperature, for either of the two
straight cycles. -/
theorem tendsto_domainWallFreeEnergy_div {z : EdgeChain L}
    (hz : z = horizontalCycle L ∨ z = verticalCycle L) :
    Tendsto (fun p => domainWallFreeEnergy L p 1 z / nishimoriCoupling p) (𝓝[>] 0)
      (𝓝 (2 * L)) := by
  obtain ⟨hcard, hshort⟩ : (EdgeTrail.support z).card = L ∧
      ∀ w, z + w ∈ (squareTorus L).boundaries →
        (EdgeTrail.support z).card ≤ (EdgeTrail.support w).card := by
    rcases hz with rfl | rfl
    exacts [straight_shortest.1, straight_shortest.2]
  have hβ : Tendsto nishimoriCoupling (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun p : ℝ => (1 - p) / p) (𝓝[>] 0) atTop := by
      have : Tendsto (fun p : ℝ => p⁻¹ - 1) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have : p ≠ 0 := ne_of_gt hp
      field_simp
    exact (Real.tendsto_log_atTop.comp h1).atTop_div_const two_pos
  have hlim : Tendsto (fun p => (L : ℝ) ^ 2 * Real.log 2 / nishimoriCoupling p) (𝓝[>] 0) (𝓝 0) :=
    hβ.const_div_atTop _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hβ.eventually_gt_atTop 0] with p hp
  have h := abs_domainWallFreeEnergy_sub_le hp.le hshort
  rw [hcard] at h
  rw [Real.dist_eq, show domainWallFreeEnergy L p 1 z / nishimoriCoupling p - 2 * L =
    (domainWallFreeEnergy L p 1 z - 2 * nishimoriCoupling p * L) / nishimoriCoupling p by
      field_simp, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

end Checks.ToricCodeDomainWall
