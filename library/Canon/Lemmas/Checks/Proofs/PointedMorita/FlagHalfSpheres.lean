import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagStrata
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Half spheres of the links of a flag

Each point of the unit sphere has an open half sphere around it that is a Euclidean space, with the
strata of a flag.

## Main results

* `Topology.exists_homeomorph_halfSphere`: the half sphere of a point, by central projection.
-/

universe u

noncomputable section

open TopologicalSpace

namespace Topology

/-- The leading coordinates of a vector vanish up to its depth. -/
theorem apply_eq_zero_of_lt_flagDepth {k n : ℕ} {x : Fin n → ℝ} {d : Fin n}
    (h : (d : ℕ) < flagDepth k x) : x d = 0 :=
  Nat.findGreatest_spec (P := fun r => ∀ d : Fin n, (d : ℕ) < r → x d = 0) (Nat.zero_le k)
    (fun _ h => absurd h (Nat.not_lt_zero _)) d h

/-- The depth is the greatest number of leading coordinates that vanish. -/
theorem le_flagDepth {k n r : ℕ} {x : Fin n → ℝ} (hr : r ≤ k)
    (h : ∀ d : Fin n, (d : ℕ) < r → x d = 0) : r ≤ flagDepth k x :=
  Nat.le_findGreatest hr h

theorem flagDepth_le (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : flagDepth k x ≤ k :=
  Nat.findGreatest_le k

/-- The first coordinate of a nonzero vector that does not vanish. -/
theorem exists_eq_flagDepth {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ j : Fin n, (j : ℕ) = flagDepth n x ∧ x j ≠ 0 := by
  have h : flagDepth n x < n := by
    refine lt_of_le_of_ne (flagDepth_le n x) fun h => hx (funext fun d => ?_)
    exact apply_eq_zero_of_lt_flagDepth (d.2.trans_eq h.symm)
  refine ⟨⟨flagDepth n x, h⟩, rfl, fun h₀ => ?_⟩
  refine (Nat.lt_succ_self (flagDepth n x)).not_ge (le_flagDepth h fun d hd => ?_)
  obtain hd | hd := Nat.lt_succ_iff_lt_or_eq.1 hd
  · exact apply_eq_zero_of_lt_flagDepth hd
  · exact (congrArg x (Fin.ext hd)).trans h₀

/-- Central projection of a half sphere respects the depth. -/
theorem flagDepth_div {k : ℕ} {j : Fin (k + 1)} {x : Fin (k + 1) → ℝ} (hj : x j ≠ 0) :
    flagDepth j (fun i => x (j.succAbove i) / |x j|) = flagDepth (k + 1) x := by
  have h : flagDepth (k + 1) x ≤ j := not_lt.1 fun h => hj (apply_eq_zero_of_lt_flagDepth h)
  refine le_antisymm (le_flagDepth ((flagDepth_le _ _).trans j.2.le) fun d hd => ?_)
    (le_flagDepth h fun d hd => ?_)
  · have hdj : (d : ℕ) < j := hd.trans_le (flagDepth_le _ _)
    have h' := apply_eq_zero_of_lt_flagDepth
      (d := (⟨d, hdj.trans_le (Nat.lt_succ_iff.1 j.2)⟩ : Fin k)) hd
    rw [Fin.succAbove_of_castSucc_lt _ _ hdj] at h'
    exact (div_eq_zero_iff.1 h').resolve_right (abs_ne_zero.2 hj)
  · rw [Fin.succAbove_of_castSucc_lt _ _ (hd.trans_le h)]
    exact div_eq_zero_iff.2 (.inl (apply_eq_zero_of_lt_flagDepth hd))

/-- **Half spheres**: each point of the unit sphere has an open half sphere around it that is a
Euclidean space with the strata of a flag. -/
theorem exists_homeomorph_halfSphere {k : ℕ} (y : FlagLink.{u} (k + 1)) :
    ∃ (H : Opens (FlagLink.{u} (k + 1))) (e : H ≃ₜ ULift.{u} (Fin k → ℝ)), y ∈ H ∧
      ∀ z : H, linkStrata (k + 1) z.1 = flagStrata k (flagDepth (k + 1) y.down.1) (e z) := by
  have hn (z : FlagLink.{u} (k + 1)) : ‖z.down.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.down.2
  obtain ⟨j, hj, hj₀⟩ := exists_eq_flagDepth (norm_ne_zero_iff.1 ((hn y).trans_ne one_ne_zero))
  have hc (i : Fin (k + 1)) : Continuous fun z : FlagLink.{u} (k + 1) => z.down.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_uliftDown)
  let H : Opens (FlagLink.{u} (k + 1)) := ⟨{z | 0 < y.down.1 j * z.down.1 j},
    isOpen_lt continuous_const (continuous_const.mul (hc j))⟩
  have hz (z : H) : 0 < y.down.1 j * z.1.down.1 j := z.2
  have hH (z : H) : z.1.down.1 j ≠ 0 := right_ne_zero_of_mul (hz z).ne'
  let σ : ℝ := y.down.1 j / |y.down.1 j|
  have hσ : |σ| = 1 := by simp [σ, abs_div, hj₀]
  have hσ' : 0 < y.down.1 j * σ := by
    rw [← mul_div_assoc]
    exact div_pos (mul_self_pos.2 hj₀) (abs_pos.2 hj₀)
  have hσz (z : H) : z.1.down.1 j / |z.1.down.1 j| = σ := by
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := pos_and_pos_or_neg_and_neg_of_mul_pos (hz z)
    · simp [σ, abs_of_pos h, abs_of_pos h', h.ne', h'.ne']
    · simp [σ, abs_of_neg h, abs_of_neg h', h.ne, h'.ne]
  let v (w : Fin k → ℝ) : Fin (k + 1) → ℝ := j.insertNth σ w
  have hvj (w : Fin k → ℝ) : v w j = σ := Fin.insertNth_apply_same _ _ _
  have hvi (w : Fin k → ℝ) (i : Fin k) : v w (j.succAbove i) = w i :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have hv (w : Fin k → ℝ) : 0 < ‖v w‖ := norm_pos_iff.2 fun h => by
    have h' := (hvj w).symm.trans (congrFun h j)
    rw [h'] at hσ
    simp at hσ
  have hvc : Continuous v := continuous_const.finInsertNth j continuous_id
  let e : H ≃ₜ ULift.{u} (Fin k → ℝ) :=
    { toFun z := ⟨fun i => z.1.down.1 (j.succAbove i) / |z.1.down.1 j|⟩
      invFun w := ⟨⟨⟨‖v w.down‖⁻¹ • v w.down, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hv _).ne'])⟩⟩, by
          change 0 < y.down.1 j * (‖v w.down‖⁻¹ * v w.down j)
          rw [hvj, mul_left_comm]
          exact mul_pos (inv_pos.2 (hv _)) hσ'⟩
      left_inv z := by
        have h : v (fun i => z.1.down.1 (j.succAbove i) / |z.1.down.1 j|) =
            |z.1.down.1 j|⁻¹ • z.1.down.1 := by
          refine funext (j.forall_iff_succAbove.2 ⟨?_, fun i => ?_⟩)
          · rw [hvj, ← hσz z, div_eq_inv_mul]
            rfl
          · rw [hvi, div_eq_inv_mul]
            rfl
        refine Subtype.ext (ULift.ext _ _ (Subtype.ext ?_))
        change ‖v _‖⁻¹ • v _ = _
        rw [h, norm_smul, hn, mul_one, norm_inv, Real.norm_eq_abs, abs_abs, inv_inv,
          smul_inv_smul₀ (abs_ne_zero.2 (hH z))]
      right_inv w := by
        refine ULift.ext _ _ (funext fun i => ?_)
        change ‖v w.down‖⁻¹ * v w.down (j.succAbove i) / |‖v w.down‖⁻¹ * v w.down j| = _
        rw [hvi, hvj, abs_mul, hσ, mul_one, abs_inv, abs_norm, mul_div_cancel_left₀ _
          (inv_ne_zero (hv _).ne')]
      continuous_toFun := by
        refine continuous_uliftUp.comp (continuous_pi fun i => .div
          ((hc _).comp continuous_subtype_val) ((hc j).comp continuous_subtype_val).abs
            fun z => abs_ne_zero.2 (hH z))
      continuous_invFun := by
        refine .subtype_mk (continuous_uliftUp.comp (.subtype_mk ?_ _)) _
        exact .smul (.inv₀ (hvc.comp continuous_uliftDown).norm fun w => (hv _).ne')
          (hvc.comp continuous_uliftDown) }
  refine ⟨H, e, mul_self_pos.2 hj₀, fun z => ?_⟩
  have h := flagDepth_div (hH z)
  rw [hj] at h
  exact congrArg (k - ·) h.symm

end Topology
