import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Lane
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.OneLeg

/-!
# The curve along the lane of a leg

In a chart of least width the lane after a leg `y` returns to `y`. The numbers of the passages
of this lane through the edges are coordinates of an `A`-point with one leg: along the lane the
shear telescopes, so it is `2` at the edge after `y`, `-2` at the edge before it and zero
elsewhere.

## Main results

* `Least.exists_oneLeg`: the point with one leg along the lane of a leg.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The parts of the shear at the two ends between consecutive left turns telescope. -/
theorem endShear_add_endShear_left (Γ : TrivalentRibbonGraph E) (f : E → ℤ) (d : E × Bool) :
    endShear Γ f (otherEnd d) + endShear Γ f (Γ.left d) = f d.1 - f (Γ.left d).1 := by
  have h1 : Γ.rot (Γ.left d) = otherEnd d := rot_left Γ d
  have h2 : Γ.rot (Γ.rot (otherEnd d)) = Γ.left d := by rw [← h1, Γ.rot_rot_rot]
  unfold endShear
  rw [h1, h2, show (otherEnd d).1 = d.1 from rfl]
  ring

/-- The shear read from the two ends of an edge. -/
theorem shear_eq_endShear_otherEnd (Γ : TrivalentRibbonGraph E) (f : E → ℤ) (d : E × Bool) :
    shear Γ f d.1 = endShear Γ f d + endShear Γ f (otherEnd d) := by
  rw [shear_fst]
  unfold endShear
  ring

/-- The sum of the shear along left turns telescopes to the two outer parts. -/
theorem sum_shear_left_iterate (Γ : TrivalentRibbonGraph E) (f : E → ℤ) (d : E × Bool) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), shear Γ f ((⇑Γ.left)^[i] d).1 =
      endShear Γ f d + endShear Γ f (otherEnd ((⇑Γ.left)^[n] d)) + f d.1 -
        f ((⇑Γ.left)^[n] d).1 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Function.iterate_zero_apply, shear_eq_endShear_otherEnd]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply', shear_eq_endShear_otherEnd]
    have h := endShear_add_endShear_left Γ f ((⇑Γ.left)^[n] d)
    omega

variable [Fintype E] [DecidableEq E] {u : E → ℤ} {M : ℤ}

/-- **The lane of a leg gives a point with one leg.** -/
theorem Least.exists_oneLeg (hu : ∀ e, u e ≤ M) (hM0 : 0 < M) (h : Least Γ u) {y : E × Bool}
    (hy : u y.1 < M) (hK : u (Γ.rot y).1 = M) (hk : ¬ Γ.IsLoop (Γ.rot y).1) :
    ∃ c : E → ℤ, OneLeg Γ c (otherEnd (Γ.rot y)) 2 := by
  have P := h.tropAFlip_leg hu hM0 rfl hy hK hk
  set d := Γ.rot (Γ.rot y) with hd
  have hdy : Γ.rot d = y := Γ.rot_rot_rot y
  -- the left turns from `d` leave the edges of weight `M`
  have hex : ∃ i, u ((⇑Γ.left)^[i] d).1 < M := by
    obtain ⟨i, hi⟩ := (show Γ.left.SameCycle d (otherEnd y) from
      Equiv.Perm.SameCycle.symm ⟨1, by
        rw [zpow_one]
        apply Γ.rot.injective
        rw [rot_left, otherEnd_otherEnd_eq, hdy]⟩).exists_nat_pow_eq
    refine ⟨i, ?_⟩
    rw [← Equiv.Perm.coe_pow, hi]
    exact hy
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, Function.iterate_zero_apply, P.side_eq] at this
    omega
  have hin : ∀ i ≤ n, u ((⇑Γ.left)^[i] d).1 = M := fun i hi => by
    have h1 := Nat.find_min hex (m := i) (by omega)
    have h2 := hu ((⇑Γ.left)^[i] d).1
    omega
  have hout := hn ▸ Nat.find_spec hex
  have hend := h.left_iterate_eq_rot hu hM0 (d := d) (by rw [hdy]; exact hy) hin hout
  rw [hdy] at hend
  have hlast : otherEnd ((⇑Γ.left)^[n] d) = Γ.rot y := by
    rw [← rot_left Γ, ← Function.iterate_succ_apply' (⇑Γ.left) n d, hend]
  have hlast1 : ((⇑Γ.left)^[n] d).1 = (Γ.rot y).1 := by
    rw [← hlast]
    rfl
  refine ⟨fun e => ∑ i ∈ Finset.range (n + 1), if ((⇑Γ.left)^[i] d).1 = e then 1 else 0,
    hk, two_pos, fun e => ?_⟩
  set c : E → ℤ := fun e => ∑ i ∈ Finset.range (n + 1), if ((⇑Γ.left)^[i] d).1 = e then 1 else 0
    with hc
  have key : ∀ g : E → ℤ, pairing c g = ∑ i ∈ Finset.range (n + 1), g ((⇑Γ.left)^[i] d).1 := by
    intro g
    unfold pairing
    simp only [hc, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have h1 : shear Γ c e = pairing (Pi.single e 1) (shear Γ c) := by
    rw [pairing_comm, pairing_single, mul_one]
  have hP : Γ.rot (otherEnd (otherEnd (Γ.rot y))) = d := by rw [otherEnd_otherEnd_eq, hd]
  rw [h1, pairing_shear_comm, key, sum_shear_left_iterate, hP, hlast, hlast1]
  unfold endShear
  rw [hdy, ← hd, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm (b := e), show (otherEnd (Γ.rot y)).1 = (Γ.rot y).1 from rfl]
  split_ifs <;> omega

end ConjectureProofs.FGDuality.StableChart
