/-
The SO(3) state sums of the exteriors of the Borromean rings and their growth.
-/
import Canon.Bridge.Proofs.TuraevViro.BorromeanBracket
import Canon.Bridge.Proofs.TuraevViro.BorromeanClosure
import Canon.Bridge.Proofs.TuraevViro.CircleTubeValue
import Canon.Bridge.Proofs.TuraevViro.LinkExteriorValue
import Canon.Knot.BorromeanLink
import Canon.Lemmas.Hyperbolic.CatalanSeries
import Canon.Lemmas.Hyperbolic.RegularVolume
import Canon.Lemmas.Knot.UnorientedExterior
import Canon.Lemmas.VolumeConjecture.BorromeanGrowth

/-!
# The values of the state sums of the Borromean rings

At the level `r = 2m + 1` the value is `4 sin² (2π/r) / r` times the sum of the squares of
Habiro's sums in the dimensions `1, …, m`, so its rate of growth is twice the volume of the
regular ideal octahedron.

## Main results

* `VolumeConjecture.tendsto_log_borromeanTuraevViro`: the rate of growth of the value.
* `Knot.Link.IsBorromeanRings.invariantSO3_eq`: it is the state sum of every exterior.
-/

noncomputable section

open Filter Set Metric Finset
open Canon (SphereThree)
open scoped Manifold Real Topology

namespace VolumeConjecture

/-- `4 sin² (2π/r) / r` times the sum of the squares of Habiro's sums for the Borromean rings. -/
def borromeanTuraevViro (m : ℕ) : ℝ :=
  4 * Real.sin (2 * π / (2 * m + 1 : ℕ)) ^ 2 / (2 * m + 1 : ℕ) *
    ∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 m, borromeanSum (2 * m + 1) n ^ 2

theorem sin_two_pi_div_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Real.sin (2 * π / (2 * m + 1 : ℕ)) := by
  have h : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast show 3 ≤ 2 * m + 1 by omega
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem sum_sq_borromeanSum_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < ∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 m,
      borromeanSum (2 * m + 1) n ^ 2 := by
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨fun _ => 1, by simp [hm], ?_⟩
  rw [borromeanSum, Finset.sum_range_one, borromeanTerm_zero]
  have := sin_two_pi_div_pos hm
  push_cast at this
  simp [this.ne']

theorem borromeanTuraevViro_pos {m : ℕ} (hm : 1 ≤ m) : 0 < borromeanTuraevViro m := by
  have := sin_two_pi_div_pos hm
  exact mul_pos (by positivity) (sum_sq_borromeanSum_pos hm)

/-- **The value grows at the rate `16 Λ(π/4)`**, twice the volume of the regular ideal
octahedron. -/
theorem tendsto_log_borromeanTuraevViro :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * Real.log (borromeanTuraevViro m)) atTop
      (𝓝 (16 * Hyperbolic.lobachevsky (π / 4))) := by
  set R : ℕ → ℝ := fun m => ((2 * m + 1 : ℕ) : ℝ) with hR
  have hR' : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)
  have hc : Tendsto (fun m => 2 * π / R m * Real.log (4 * Real.sin (2 * π / R m) ^ 2 / R m))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun m => 2 * π * (6 / R m + 3 * (Real.log (R m) / R m))) atTop (𝓝 0) :=
      by simpa using ((tendsto_const_nhds.div_atTop hR').add
        ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hR').const_mul 3)).const_mul
          (2 * π)
    refine squeeze_zero_norm' ((hR'.eventually_ge_atTop 4).mono fun m hm => ?_) hbound
    have h0 : 0 < R m := by linarith
    have hx : 0 < 2 * π / R m := by positivity
    have hlow : 4 / R m ≤ Real.sin (2 * π / R m) := by
      refine le_trans (le_of_eq ?_) (Real.mul_le_sin hx.le ?_)
      · field_simp
        ring
      · rw [div_le_div_iff₀ h0 two_pos]
        nlinarith [Real.pi_pos]
    set c := 4 * Real.sin (2 * π / R m) ^ 2 / R m
    have hc0 : (R m ^ 3)⁻¹ ≤ c := by
      calc (R m ^ 3)⁻¹ ≤ 4 * (4 / R m) ^ 2 / R m := by
            field_simp
            norm_num
        _ ≤ c := by simp only [c]; gcongr
    have hc4 : c ≤ 4 := by
      rw [div_le_iff₀ h0]
      nlinarith [Real.sin_sq_le_one (2 * π / R m)]
    have hpos : 0 < c := lt_of_lt_of_le (by positivity) hc0
    have h1 : Real.log c ≤ 6 := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    have h2 := Real.log_le_log (by positivity) hc0
    rw [Real.log_inv, Real.log_pow] at h2
    push_cast at h2
    have h3 : 0 ≤ Real.log (R m) := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx, div_mul_eq_mul_div, mul_div_assoc,
      ← mul_div_assoc 3, ← add_div]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have h := hc.add tendsto_log_sum_sq_borromeanSum
  rw [zero_add] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
  have := sin_two_pi_div_pos hm
  show _ = 2 * π / R m * Real.log (borromeanTuraevViro m)
  rw [borromeanTuraevViro, Real.log_mul (by positivity)
    (sum_sq_borromeanSum_pos hm).ne', mul_add]

/-- Twice the volume of the regular ideal tetrahedron is at most the rate of growth. -/
theorem two_mul_v3_le_sixteen_mul_lobachevsky :
    2 * Hyperbolic.v3 ≤ 16 * Hyperbolic.lobachevsky (π / 4) := by
  have h3 := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds
  have h8 := abs_lt.1 Hyperbolic.abs_sixteen_mul_lobachevsky_pi_div_four_sub_lt
  rw [Hyperbolic.v3, show Hyperbolic.UpperHalfSpace.hyperbolicVolume
      Hyperbolic.v3.regularIdealTetrahedron =
        ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3)) from
      Hyperbolic.TetrahedronAux.volume_tetrahedron,
    ENNReal.toReal_ofReal (by linarith [h3.1])]
  norm_num at h3 h8
  linarith [h3.2, h8.1]

end VolumeConjecture

namespace Knot.Link.IsBorromeanRings

open Canon Canon.Borromean in
/-- **The state sums of the exteriors of the Borromean rings.** -/
theorem invariantSO3_eq
    {L : Link (𝓡 3) SphereThree 3} (hL : L.IsBorromeanRings) (T : Tube L)
    (G : TuraevViro.GluedTetrahedra ↥T.exterior) {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) :
    G.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
      (VolumeConjecture.borromeanTuraevViro (r / 2) : ℂ) := by
  classical
  obtain ⟨⟨L₀, v, hv⟩, hF, -, hD⟩ := exists_representsFramed_borromeanGraph
  obtain rfl : L₀ = borromeanGraph.toPeriodOne := hF
  have hk : borromeanGraph.toSphere.IsBorromeanRings := isBorromeanRings_borromeanGraph
  set F : Canon.SpatialFramedLink := ⟨borromeanGraph.toPeriodOne, v, hv⟩
  set A : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _) with hA
  obtain ⟨t, ht, hcore, hval⟩ := F.exists_tubes_so3TuraevViroSum_eq (show 0 < 3 by norm_num)
  obtain ⟨Tk⟩ := Tube.nonempty_sphere borromeanGraph.toSphere
  obtain ⟨g⟩ := Tube.nonempty_homeomorph_exterior_of_unorientedEquivalent
    (UnorientedEquivalent.trans hL (UnorientedEquivalent.symm hk)) T Tk
  obtain ⟨m, rfl⟩ := hodd
  rw [show (2 * m + 1) / 2 = m by omega]
  refine Tube.invariantSO3_eq_of_circleTubes (J := borromeanGraph.toSphere)
    (Link.IsotopicB.refl _) rfl Tk ht
    hcore (r := 2 * m + 1) (by omega) (A := A) (fun G' => ?_) (G.mapHomeo g)
  have hq : ((A ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, hA, Units.val_mk0, ← Complex.exp_nat_mul]
    ring_nf
  rw [hval (2 * m + 1) ⟨m, rfl⟩ hr _ A hq rfl _ hD G', LinkDiagram.so3Eta_of_eq_exp rfl,
    show (2 * m + 1 - 1) / 2 = m by omega]
  have hsum : ∑ c : word.closureDiagram.Component → Fin m,
      ‖bracketEval A (word.closureDiagram.coloredBracket fun i => (c i : ℤ))‖ ^ 2 =
      ∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc 1 m,
        VolumeConjecture.borromeanSum (2 * m + 1) n ^ 2 := by
    refine Finset.sum_bij (fun c _ i => (c (axisEquiv i) : ℕ) + 1) (fun c _ => ?_)
      (fun c _ c' _ h => ?_) (fun n hn => ?_) (fun c _ => ?_)
    · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨by omega, (c (axisEquiv i)).2⟩
    · ext i
      obtain ⟨p, rfl⟩ := axisEquiv.surjective i
      simpa using congrFun h p
    · simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hn
      have hlt : ∀ i, n (axisEquiv.symm i) - 1 < m := fun i => by
        have := hn (axisEquiv.symm i); omega
      refine ⟨fun i => ⟨n (axisEquiv.symm i) - 1, hlt i⟩, ?_, funext fun p => ?_⟩
      · simp
      · have := (hn p).1
        simp only [Equiv.symm_apply_apply]
        omega
    · have h := norm_bracketEval_coloredBracket (r := 2 * m + 1) (a := A) hr ⟨m, rfl⟩ rfl
        (fun i => (c i : ℕ) + 1) (fun i => ⟨by omega, by have := (c i).2; omega⟩)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
      rw [h, sq_abs]
      rfl
  rw [hsum, VolumeConjecture.borromeanTuraevViro, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

end Knot.Link.IsBorromeanRings

end
