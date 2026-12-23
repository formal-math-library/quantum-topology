import Canon.AlgebraicGeometry.RigidAnalytic.DrinfeldUpperHalfSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open scoped LinearAlgebra.Projectivization

namespace Projectivization

section Field

variable {k C : Type*} [Field k] [Field C] [Algebra k C]

/-- The hyperplane equation may be tested on any representative. -/
private theorem sum_mul_mk_rep_eq_zero_iff {n : ℕ} (a : Fin n → k) (v : Fin n → C) (hv : v ≠ 0) :
    ∑ i, algebraMap k C (a i) * (mk C v hv).rep i = 0 ↔ ∑ i, algebraMap k C (a i) * v i = 0 := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep C v hv
  rw [← hc]
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
  simp_rw [mul_left_comm _ (c : C), ← Finset.mul_sum]
  simp [c.ne_zero]

/-- Membership of `[v]` in `Ω^n(C)` on the vector `v`. -/
private theorem mk_mem_drinfeldUpperHalfSpace_iff {n : ℕ} (v : Fin n → C) (hv : v ≠ 0) :
    mk C v hv ∈ drinfeldUpperHalfSpace k C n ↔
      ∀ a : Fin n → k, a ≠ 0 → ∑ i, algebraMap k C (a i) * v i ≠ 0 := by
  simp only [drinfeldUpperHalfSpace, rationalHyperplane, Set.mem_compl_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, sum_mul_mk_rep_eq_zero_iff, not_exists]

/-- `Ω^1 = ℙ⁰`: in `ℙ⁰` no point lies on a `k`-rational hyperplane. -/
theorem drinfeldUpperHalfSpace_one : drinfeldUpperHalfSpace k C 1 = Set.univ := by
  ext x
  refine Projectivization.ind (fun v hv => ?_) x
  simp only [Set.mem_univ, iff_true, mk_mem_drinfeldUpperHalfSpace_iff, Fin.sum_univ_one]
  intro a ha
  have ha0 : a 0 ≠ 0 := fun h => ha (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  exact mul_ne_zero ((map_ne_zero _).2 ha0) hv0

/-- `Ω^2 = Ω_2`: a point of `ℙ¹(C)` lies on a `k`-rational hyperplane iff it is `k`-rational. -/
theorem drinfeldUpperHalfSpace_two : drinfeldUpperHalfSpace k C 2 = drinfeldUpperHalfPlane k C := by
  ext x
  refine Projectivization.ind (fun w hw => ?_) x
  rw [mk_mem_drinfeldUpperHalfSpace_iff, drinfeldUpperHalfPlane, Set.mem_compl_iff, ← not_iff_not,
    not_not]
  simp only [not_forall, not_not, exists_prop, Fin.sum_univ_two]
  constructor
  · rintro ⟨a, ha, h⟩
    have hv : (fun i => algebraMap k C (![a 1, -a 0] i)) ≠ 0 := by
      intro h0
      apply ha
      have h0' := congrFun h0 0
      have h1' := congrFun h0 1
      simp at h0' h1'
      funext i
      fin_cases i <;> simp [h0', h1']
    refine ⟨![a 1, -a 0], hv, (mk_eq_mk_iff' C _ _ hv hw).2 ?_⟩
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun h1 => hw (funext fun i => by fin_cases i <;> simp [hw0, h1])
      have ha1 : algebraMap k C (a 1) = 0 := by
        rw [hw0, mul_zero, zero_add] at h
        exact (mul_eq_zero.1 h).resolve_right hw1
      refine ⟨-algebraMap k C (a 0) / w 1, funext fun i => ?_⟩
      fin_cases i
      · simp [hw0, ha1]
      · simp only [Pi.smul_apply, smul_eq_mul]
        simp
        field_simp
    · refine ⟨algebraMap k C (a 1) / w 0, funext fun i => ?_⟩
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul]
        simp
        field_simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        simp
        field_simp
        linear_combination h
  · rintro ⟨v, hv, hx⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' C _ _ hw hv).1 hx.symm
    refine ⟨![v 1, -v 0], fun h0 => hv ?_, ?_⟩
    · have h0' := congrFun h0 0
      have h1' := congrFun h0 1
      simp at h0' h1'
      funext i
      fin_cases i <;> simp [h0', h1']
    · rw [← hc]
      simp
      ring

/-- Over `ℚ ⊆ ℝ`, the point `[√2 : 1]` lies on no rational line: it is in `Ω^2_ℚ(ℝ)`. -/
theorem sqrt_two_mem_drinfeldUpperHalfSpace :
    mk ℝ ![√2, 1] (fun h => by simpa using congrFun h 1) ∈ drinfeldUpperHalfSpace ℚ ℝ 2 := by
  rw [mk_mem_drinfeldUpperHalfSpace_iff]
  intro a ha h
  simp only [Fin.sum_univ_two] at h
  simp at h
  by_cases ha0 : a 0 = 0
  · apply ha
    have ha1 : a 1 = 0 := by simpa [ha0] using h
    funext i
    fin_cases i <;> simp [ha0, ha1]
  · apply irrational_sqrt_two
    refine ⟨-(a 1) / a 0, ?_⟩
    have ha0' : (a 0 : ℝ) ≠ 0 := by exact_mod_cast ha0
    push_cast
    field_simp
    linear_combination -h

/-- `∞ = [1 : 0]` is `k`-rational, so it is not in `Ω_2(C)`. -/
theorem one_zero_not_mem_drinfeldUpperHalfPlane :
    mk C ![1, 0] (fun h => by simpa using congrFun h 0) ∉ drinfeldUpperHalfPlane k C := by
  rw [drinfeldUpperHalfPlane, Set.mem_compl_iff, not_not]
  have hv : (fun i => algebraMap k C (![1, 0] i)) ≠ 0 := fun h => by simpa using congrFun h 0
  exact ⟨![1, 0], hv, (mk_eq_mk_iff' C _ _ hv _).2 ⟨1, funext fun i => by fin_cases i <;> simp⟩⟩

/-- Over `C = k` every point is rational: `Ω_2(k) = ∅`. -/
theorem drinfeldUpperHalfPlane_self : drinfeldUpperHalfPlane k k = ∅ := by
  ext x
  simp only [drinfeldUpperHalfPlane, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
    not_not]
  exact ⟨x.rep, by simpa using x.rep_nonzero, by simp⟩

/-- Over `ℚ ⊆ ℝ`, `[√2 : 1]` is not rational: it is in `Ω_2(ℝ)`. -/
theorem sqrt_two_mem_drinfeldUpperHalfPlane :
    mk ℝ ![√2, 1] (fun h => by simpa using congrFun h 1) ∈ drinfeldUpperHalfPlane ℚ ℝ := by
  rw [← drinfeldUpperHalfSpace_two]
  exact sqrt_two_mem_drinfeldUpperHalfSpace

end Field

section Normed

variable {k C : Type*} [NormedField k] [NormedField C] [NormedAlgebra k C]

/-- For `r > 0`, the level set `Ω^n_{≥ r}` lies in `Ω^n(C)`. -/
theorem drinfeldUpperHalfSpaceLevel_subset {n : ℕ} {r : ℝ} (hr : 0 < r) :
    drinfeldUpperHalfSpaceLevel k C n r ⊆ drinfeldUpperHalfSpace k C n := by
  intro x hx
  simp only [drinfeldUpperHalfSpace, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  intro a ha hmem
  have h0 : ∑ i, algebraMap k C (a i) * x.rep i = 0 := hmem
  have h := hx a
  rw [h0, norm_zero] at h
  have := mul_pos hr (mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 x.rep_nonzero))
  linarith

/-- `‖f‖ = ‖f 0‖` for `f : Fin 1 → E`. -/
private theorem norm_fin_one {E : Type*} [SeminormedAddCommGroup E] (f : Fin 1 → E) : ‖f‖ = ‖f 0‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Subsingleton.elim i 0]) (norm_le_pi_norm f 0)

/-- `Ω^1_{≥ 1} = ℙ⁰`: on `ℙ⁰` the inequality `|a x| ≥ ‖a‖ ‖x‖` is an equality. -/
theorem drinfeldUpperHalfSpaceLevel_one_one : drinfeldUpperHalfSpaceLevel k C 1 1 = Set.univ := by
  ext x
  simp only [drinfeldUpperHalfSpaceLevel, Set.mem_ofPred_eq, Set.mem_univ, iff_true, one_mul]
  intro a
  rw [Fin.sum_univ_one, norm_mul, norm_algebraMap', norm_fin_one a, norm_fin_one x.rep]

/-- For `n ≥ 1` and `r > 1`, `Ω^n_{≥ r}` is empty (test `a = eⱼ`). -/
theorem drinfeldUpperHalfSpaceLevel_eq_empty {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 < r) :
    drinfeldUpperHalfSpaceLevel k C n r = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  let j : Fin n := ⟨0, hn⟩
  have h := hx (Pi.single j 1)
  have hs : ∑ i, algebraMap k C ((Pi.single j (1 : k) : Fin n → k) i) * x.rep i = x.rep j := by
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, map_one, one_mul]
  rw [hs, Pi.norm_single, norm_one, one_mul] at h
  have hxj : ‖x.rep j‖ ≤ ‖x.rep‖ := norm_le_pi_norm _ j
  have hxpos : 0 < ‖x.rep‖ := norm_pos_iff.2 x.rep_nonzero
  nlinarith

end Normed

end Projectivization
