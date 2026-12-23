/-
The Hopf map of the 3-sphere is not homotopic to a constant.
-/
import Canon.Lemmas.Brouwer.Sphere
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Hopf map is essential

The Hopf map sends a unit quaternion `q` to the imaginary quaternion `q̄ i q`.  A homotopy of it,
through imaginary quaternions other than zero, to the constant `i` would lift: if `i w = w p` for
imaginary units `p`, `p'` that are not opposite, then `w' = w (1 - p p')` is not zero and
`i w' = w' p'`.  Finitely many steps move the identity of the sphere into the non-zero complex
numbers, which are contractible in `ℍ ∖ 0` as they avoid `j`.

## Main results

* `Brouwer.not_homotopic_hopf_const`: no such homotopy exists.
-/

open scoped Quaternion unitInterval
open Metric Set

noncomputable section

namespace Brouwer

/-- An imaginary unit quaternion squares to `-1`. -/
theorem mul_self_eq_neg_one {p : ℍ[ℝ]} (hr : p.re = 0) (hn : ‖p‖ = 1) : p * p = -1 := by
  have hs : star p = -p := by ext <;> simp [hr]
  have h : p * star p = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn]
    norm_num
  rw [hs, mul_neg] at h
  exact neg_eq_iff_eq_neg.1 h

/-- The step of the lift is not zero on the segment from `1`. -/
theorem one_sub_smul_mul_ne_zero {p q : ℍ[ℝ]} (hp : p * p = -1) (hpn : ‖p‖ = 1) (hqn : ‖q‖ = 1)
    (hd : dist p q < 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s • (p * q) ≠ 0 := by
  intro h
  have h1 : s • (p * q) = 1 := (sub_eq_zero.1 h).symm
  have hs1 : s = 1 := by
    have := congrArg norm h1
    rwa [norm_smul, norm_mul, hpn, hqn, mul_one, mul_one, norm_one,
      Real.norm_of_nonneg hs.1] at this
  rw [hs1, one_smul] at h1
  have hq : q = -p := by
    have := congrArg (p * ·) h1
    simp only [← mul_assoc, hp, neg_mul, one_mul, mul_one] at this
    exact neg_eq_iff_eq_neg.1 this
  rw [hq, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, hpn] at hd
  norm_num at hd

/-- The Hopf map of the unit quaternions is not homotopic to the constant `i` through imaginary
quaternions other than zero. -/
theorem not_homotopic_hopf_const (H : I × sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) (hH : Continuous H)
    (hre : ∀ z, (H z).re = 0) (hne : ∀ z, H z ≠ 0) (h0 : ∀ q, H (0, q) = ⟨0, 1, 0, 0⟩)
    (h1 : ∀ q, H (1, q) = star (q : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * q) : False := by
  set e : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hen : ‖e‖ = 1 := by
    rw [← mul_self_inj (norm_nonneg _) zero_le_one, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    norm_num [e]
  let U : I × sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ] := fun z => ‖H z‖⁻¹ • H z
  have hUc : Continuous U := (hH.norm.inv₀ fun z => norm_ne_zero_iff.2 (hne z)).smul hH
  have hUn : ∀ z, ‖U z‖ = 1 := fun z => by
    simp only [U, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne z))]
  have hU2 : ∀ z, U z * U z = -1 := fun z =>
    mul_self_eq_neg_one (by simp [U, hre z]) (hUn z)
  obtain ⟨δ, hδ, hUδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hUc) 2 two_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let P : ℕ → sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ] := fun k q =>
    U (projIcc 0 1 zero_le_one (1 - k / (N + 1)), q)
  have hPd : ∀ k q, dist (P k q) (P (k + 1) q) < 2 := fun k q => hUδ <| by
    refine lt_of_le_of_lt ?_ hN
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans_eq ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, show (1 : ℝ) - (k : ℝ) / (N + 1) -
      (1 - ((k + 1 : ℕ) : ℝ) / (N + 1)) = 1 / (N + 1) by push_cast; ring,
      abs_of_pos (by positivity)]
  let W : ℕ → I × sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ] := fun k =>
    Nat.rec (fun z => (z.2 : ℍ[ℝ]))
      (fun j w z => w z * (1 - (z.1 : ℝ) • (P j z.2 * P (j + 1) z.2))) k
  have hW : ∀ k, Continuous (W k) ∧ (∀ z, W k z ≠ 0) ∧ (∀ q, W k (0, q) = q) ∧
      ∀ q, e * W k (1, q) = W k (1, q) * P k q := by
    intro k
    induction k with
    | zero =>
      refine ⟨continuous_subtype_val.comp continuous_snd,
        fun z => ne_of_mem_sphere z.2.2 one_ne_zero, fun q => rfl, fun q => ?_⟩
      have hq : ‖(q : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      have hqq : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]
        norm_num
      have hsq : ‖star (q : ℍ[ℝ]) * e * q‖ = 1 := by
        rw [norm_mul, norm_mul, norm_star, hen, hq]
        norm_num
      show e * (q : ℍ[ℝ]) = (q : ℍ[ℝ]) * U (projIcc 0 1 zero_le_one (1 - ((0 : ℕ) : ℝ) / (N + 1)), q)
      rw [Nat.cast_zero, zero_div, sub_zero, projIcc_right]
      simp only [U]
      rw [show (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) = (1 : I) from rfl, h1, hsq, inv_one, one_smul,
        ← mul_assoc, ← mul_assoc, hqq, one_mul]
    | succ k ih =>
      obtain ⟨hc, hn, hz, he⟩ := ih
      have hPc : ∀ j, Continuous fun z : I × sphere (0 : ℍ[ℝ]) 1 => P j z.2 := fun j =>
        hUc.comp (continuous_const.prodMk continuous_snd)
      refine ⟨hc.mul (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).smul
        ((hPc k).mul (hPc (k + 1))))), fun z => mul_ne_zero (hn z)
        (one_sub_smul_mul_ne_zero (hU2 _) (hUn _) (hUn _) (hPd k z.2) z.1.2),
        fun q => ?_, fun q => ?_⟩
      · show W k (0, q) * (1 - ((0 : I) : ℝ) • _) = _
        simp [hz q]
      · show e * (W k (1, q) * (1 - ((1 : I) : ℝ) • (P k q * P (k + 1) q))) =
          W k (1, q) * (1 - ((1 : I) : ℝ) • (P k q * P (k + 1) q)) * P (k + 1) q
        have hp : P k q * P k q = -1 := hU2 _
        have hp' : P (k + 1) q * P (k + 1) q = -1 := hU2 _
        rw [← mul_assoc, he q, Icc.coe_one, one_smul, mul_assoc, mul_assoc (W k (1, q)),
          mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc (P k q) (P k q), hp,
          mul_assoc (P k q) (P (k + 1) q), hp']
        simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
        rw [add_comm]
  obtain ⟨hc, hn, hz, he⟩ := hW (N + 1)
  -- at the end of the lift the values commute with `i`, so their `j`-parts vanish
  have hend : ∀ q, (W (N + 1) (1, q)).imJ = 0 := fun q => by
    have hP : P (N + 1) q = e := by
      show U (projIcc 0 1 zero_le_one (1 - ((N + 1 : ℕ) : ℝ) / (N + 1)), q) = e
      rw [Nat.cast_succ, div_self (by positivity), sub_self, projIcc_left]
      simp only [U]
      rw [show (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1) = (0 : I) from rfl, h0, hen, inv_one, one_smul]
    have hw := he q
    rw [hP] at hw
    generalize W (N + 1) (1, q) = w at hw ⊢
    have h := congrArg (fun w : ℍ[ℝ] => w.imK) hw
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at h
    simp only [e] at h
    linarith
  set j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hj : j ≠ 0 := fun h => one_ne_zero (α := ℝ) (congrArg (fun w : ℍ[ℝ] => w.imJ) h)
  refine not_nullhomotopic_sphereToComplZero (E := ℍ[ℝ]) ⟨⟨j, hj⟩, ?_⟩
  let f : C(sphere (0 : ℍ[ℝ]) 1, ({0}ᶜ : Set ℍ[ℝ])) :=
    ⟨fun q => ⟨W (N + 1) (1, q), hn _⟩,
      (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ContinuousMap.Homotopic.trans (g := f)
    ⟨{ toFun := fun z => ⟨W (N + 1) z, hn z⟩
       continuous_toFun := hc.subtype_mk _
       map_zero_left := fun q => Subtype.ext (hz q)
       map_one_left := fun _ => rfl }⟩
    ⟨{ toFun := fun z => ⟨(1 - (z.1 : ℝ)) • W (N + 1) (1, z.2) + (z.1 : ℝ) • j, fun h => ?_⟩
       continuous_toFun := Continuous.subtype_mk (((continuous_const.sub
         (continuous_subtype_val.comp continuous_fst)).smul
           (hc.comp (continuous_const.prodMk continuous_snd))).add
             ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _
       map_zero_left := fun q => Subtype.ext (by simp [f])
       map_one_left := fun q => Subtype.ext (by simp) }⟩
  rw [mem_singleton_iff] at h
  have hs := congrArg (fun w : ℍ[ℝ] => w.imJ) h
  rw [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_smul, hend, Quaternion.imJ_zero,
    show j.imJ = 1 from rfl, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add] at hs
  rw [hs, sub_zero, one_smul, zero_smul, add_zero] at h
  exact hn _ h

end Brouwer
