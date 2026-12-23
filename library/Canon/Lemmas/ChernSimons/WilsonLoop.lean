/-
Lemmas for the Wilson loop observable of an `SL(2,ℂ)` connection along a knot: the equation of
parallel transport for `2 × 2` matrices of trace zero, the change of the base point on a closed
curve, gauge transformations, and explicit connections on the 3-sphere with their holonomy around
a great circle.
-/
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Manifold.ConnectionHolonomy
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Instances.Matrix

/-!
# Lemmas for the Wilson loop observable

* `ChernSimons.adjugate_mul_eq_of_hasDerivWithinAt`, `ChernSimons.eqOn_of_hasDerivWithinAt`: for
  a coefficient `c` of trace zero with values in complex `2 × 2` matrices, two solutions of
  `h' = c * h` differ by a constant factor on the right, and a solution with a given value at the
  left end point is unique; no bound on the coefficient is needed.
* `ChernSimons.exists_solution_zero_of_periodic`: for a periodic coefficient of trace zero, a
  solution on one period from any base point gives a solution on the period from `0`, with a
  conjugate value at the end.
* `ChernSimons.isHolonomy_of_trace_eq_zero`, `ChernSimons.exists_isHolonomy_zero_conj`: the same
  for the holonomy of a connection along a smooth curve of a manifold.
* `ChernSimons.exists_isHolonomy_add_iff`: along a smooth curve of period `T`, the holonomy on
  `[0, T + S]` with a value of determinant `1` at `T` exists exactly when the holonomy on
  `[0, T]` with this value at `T` does, for every connection.
* `ChernSimons.isHolonomy_gauge`, `ChernSimons.isHolonomy_gauge_symm`: the holonomy of a gauge
  transform `g Ω g⁻¹ + (dg) g⁻¹` of a connection `Ω`.
* `ChernSimons.classFunction D₀ f`: a function `f` on a group, invariant under conjugation on a
  part `D₀` stable under conjugation, as a function on the conjugacy classes of the elements of
  `D₀`.
* `ChernSimons.circleForm F`: the one-form `(x₀ dx₁ - x₁ dx₀) F` on the 3-sphere, whose
  coefficient along the great circle `t ↦ (cos t, sin t, 0, 0)` is `F`.
* `ChernSimons.isHolonomy_circleForm_diag`, `ChernSimons.isHolonomy_circleForm_parabolic`,
  `ChernSimons.isHolonomy_neg_circleForm_parabolic`: the holonomy along the great circle for a
  diagonal `F`, for an upper triangular `F` whose upper entry varies along the circle, and for
  the negative of the latter.
-/

open scoped Manifold Real ContDiff

open Set Matrix

namespace ChernSimons

section ODE

variable {c U W : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}

/-- The entries of a differentiable map with values in matrices are differentiable. -/
theorem hasDerivWithinAt_apply {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {U' : Matrix (Fin 2) (Fin 2) ℂ}
    {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt U U' s t) (i j : Fin 2) :
    HasDerivWithinAt (fun x => U x i j) (U' i j) s t := by
  have h1 : HasDerivWithinAt (fun x => (U x : Fin 2 → Fin 2 → ℂ)) U' s t := h
  exact hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 h1 i) j

/-- A map with values in matrices whose entries are differentiable is differentiable. -/
theorem hasDerivWithinAt_of_apply {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {U' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun x => U x i j) (U' i j) s t) :
    HasDerivWithinAt U U' s t := by
  have h1 : HasDerivWithinAt (fun x => (U x : Fin 2 → Fin 2 → ℂ)) U' s t :=
    hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => h i j
  exact h1

/-- For two solutions `U`, `W` of `h' = c * h` on `[a, b]` with a coefficient `c` of trace zero,
the product of the adjugate of `U` and `W` is constant. -/
theorem adjugate_mul_eq_of_hasDerivWithinAt (hc : ∀ t ∈ Icc a b, (c t).trace = 0)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (c t * U t) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (c t * W t) (Icc a b) t) :
    ∀ t ∈ Icc a b, (U t).adjugate * W t = (U a).adjugate * W a := by
  have key : ∀ i j : Fin 2, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun x => ((U x).adjugate * W x) i j) 0 (Icc a b) t := by
    intro i j t ht
    have h11 : c t 1 1 = -c t 0 0 := by
      have h := hc t ht
      rw [Matrix.trace_fin_two] at h
      linear_combination h
    have hu := fun k l => hasDerivWithinAt_apply (hU t ht) k l
    have hw := fun k l => hasDerivWithinAt_apply (hW t ht) k l
    fin_cases i <;> fin_cases j
    · have h := ((hu 1 1).mul (hw 0 0)).sub ((hu 0 1).mul (hw 1 0))
      refine (h.congr_deriv ?_).congr (fun x _ => ?_) ?_
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h11]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
    · have h := ((hu 1 1).mul (hw 0 1)).sub ((hu 0 1).mul (hw 1 1))
      refine (h.congr_deriv ?_).congr (fun x _ => ?_) ?_
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h11]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
    · have h := ((hu 0 0).mul (hw 1 0)).sub ((hu 1 0).mul (hw 0 0))
      refine (h.congr_deriv ?_).congr (fun x _ => ?_) ?_
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h11]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
    · have h := ((hu 0 0).mul (hw 1 1)).sub ((hu 1 0).mul (hw 0 1))
      refine (h.congr_deriv ?_).congr (fun x _ => ?_) ?_
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h11]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
        ring
  intro t ht
  ext i j
  refine constant_of_has_deriv_right_zero (f := fun x => ((U x).adjugate * W x) i j)
    (fun x hx => (key i j x hx).continuousWithinAt) (fun x hx => ?_) t ht
  exact (key i j x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)

/-- The determinant of a solution of `h' = c * h` on `[a, b]`, for a coefficient `c` of trace
zero, is constant. -/
theorem det_eq_of_hasDerivWithinAt (hc : ∀ t ∈ Icc a b, (c t).trace = 0)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (c t * U t) (Icc a b) t) :
    ∀ t ∈ Icc a b, (U t).det = (U a).det := by
  intro t ht
  have h := adjugate_mul_eq_of_hasDerivWithinAt hc hU hU t ht
  rw [Matrix.adjugate_mul, Matrix.adjugate_mul] at h
  simpa using congrFun (congrFun h 0) 0

/-- Two solutions of `h' = c * h` on `[a, b]`, for a coefficient `c` of trace zero, differ by
the multiplication on the right by a constant matrix, when the first has determinant `1`. -/
theorem eq_mul_adjugate_mul_of_hasDerivWithinAt (hc : ∀ t ∈ Icc a b, (c t).trace = 0)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (c t * U t) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (c t * W t) (Icc a b) t) (hdet : (U a).det = 1) :
    ∀ t ∈ Icc a b, W t = U t * ((U a).adjugate * W a) := by
  intro t ht
  rw [← adjugate_mul_eq_of_hasDerivWithinAt hc hU hW t ht, ← mul_assoc, Matrix.mul_adjugate,
    det_eq_of_hasDerivWithinAt hc hU t ht, hdet, one_smul, one_mul]

/-- Two solutions of `h' = c * h` on `[a, b]` with the value `1` at `a` agree on `[a, b]`, for
a coefficient `c` of trace zero: no bound on the coefficient is needed. -/
theorem eqOn_of_hasDerivWithinAt (hc : ∀ t ∈ Icc a b, (c t).trace = 0)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (c t * U t) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, HasDerivWithinAt W (c t * W t) (Icc a b) t) (hUa : U a = 1)
    (hWa : W a = 1) : EqOn W U (Icc a b) := by
  intro t ht
  rw [eq_mul_adjugate_mul_of_hasDerivWithinAt hc hU hW (by rw [hUa, Matrix.det_one]) t ht, hUa,
    hWa, Matrix.adjugate_one, mul_one, mul_one]

/-- Gluing of two maps with the same derivative at a common end point of two intervals. -/
theorem hasDerivWithinAt_ite_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' : F} {a m b t : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hfg : f m = g m)
    (hf : t ≤ m → HasDerivWithinAt f f' (Icc a m) t)
    (hg : m ≤ t → HasDerivWithinAt g f' (Icc m b) t) :
    HasDerivWithinAt (fun s => if s ≤ m then f s else g s) f' (Icc a b) t := by
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases htm : t ≤ m
    · exact (hf htm).congr (fun x hx => if_pos hx.2) (if_pos htm)
    · refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure ?_)
      rw [closure_Icc]
      exact fun h => htm h.2
  · by_cases hmt : m ≤ t
    · refine (hg hmt).congr (fun x hx => ?_) ?_
      · by_cases hxm : x ≤ m
        · rw [if_pos hxm, le_antisymm hxm hx.1, hfg]
        · rw [if_neg hxm]
      · by_cases htm : t ≤ m
        · rw [if_pos htm, le_antisymm htm hmt, hfg]
        · rw [if_neg htm]
    · refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (HasFDerivWithinAt.of_notMem_closure ?_)
      rw [closure_Icc]
      exact fun h => hmt h.1

section Normed

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A solution of `h' = c * h` multiplied on the right by a constant matrix is a solution. -/
theorem hasDerivWithinAt_mul_const {s : Set ℝ} {t : ℝ} {V' : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : HasDerivWithinAt U V' s t) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivWithinAt (fun x => U x * C) (V' * C) s t :=
  hU.mul_const C

/-- A derivative of a map with values in matrices within a set is one within a part of it. -/
theorem hasDerivWithinAt_subset {s s' : Set ℝ} {t : ℝ} {V' : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : HasDerivWithinAt U V' s t) (h : s' ⊆ s) : HasDerivWithinAt U V' s' t :=
  hU.mono h

/-- A translate of a solution of `h' = c * h` is a solution for the translated coefficient. -/
theorem hasDerivWithinAt_comp_add {s : Set ℝ} {t d : ℝ} {V' : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : HasDerivWithinAt U V' s (t + d)) {s' : Set ℝ} (hs : MapsTo (fun x => x + d) s' s) :
    HasDerivWithinAt (fun x => U (x + d)) V' s' t := by
  have h := HasDerivWithinAt.scomp t hU ((hasDerivWithinAt_id t s').add_const d) hs
  rw [one_smul] at h
  exact h

/-- Two solutions glued at a common end point. -/
theorem hasDerivWithinAt_ite_le_matrix {f g : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {a m b t : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hfg : f m = g m)
    (hf : t ≤ m → HasDerivWithinAt f f' (Icc a m) t)
    (hg : m ≤ t → HasDerivWithinAt g f' (Icc m b) t) :
    HasDerivWithinAt (fun s => if s ≤ m then f s else g s) f' (Icc a b) t :=
  hasDerivWithinAt_ite_le ham hmb hfg hf hg

/-- Two solutions of `h' = c * h` on adjacent intervals with the same value at the common end
point, glued. -/
theorem hasDerivWithinAt_ite_le_mul {L R : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hLR : L m = R m)
    (hL : ∀ t ∈ Icc a m, HasDerivWithinAt L (c t * L t) (Icc a m) t)
    (hR : ∀ t ∈ Icc m b, HasDerivWithinAt R (c t * R t) (Icc m b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => if s ≤ m then L s else R s)
      (c t * (if t ≤ m then L t else R t)) (Icc a b) t := by
  intro t ht
  refine hasDerivWithinAt_ite_le_matrix ham hmb hLR (fun htm => ?_) fun hmt => ?_
  · rw [if_pos htm]
    exact hL t ⟨ht.1, htm⟩
  · by_cases htm : t ≤ m
    · obtain rfl : t = m := le_antisymm htm hmt
      rw [if_pos htm, hLR]
      exact hR t ⟨le_rfl, hmb⟩
    · rw [if_neg htm]
      exact hR t ⟨hmt, ht.2⟩

/-- Continuation over a further part of a period: a solution `U` of `h' = c * h` on `[0, T]`
with the value `1` at `0`, for a coefficient `c` of period `T`, continued on `[T, T + S]` by
`t ↦ U (t - T) * U T`, is a solution on `[0, T + S]`. -/
theorem hasDerivWithinAt_continuation {T S : ℝ} (hT : 0 ≤ T) (hS0 : 0 ≤ S) (hST : S ≤ T)
    (hper : Function.Periodic c T) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (c t * U t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 (T + S), HasDerivWithinAt (fun s => if s ≤ T then U s else U (s - T) * U T)
      (c t * (if t ≤ T then U t else U (t - T) * U T)) (Icc 0 (T + S)) t := by
  refine hasDerivWithinAt_ite_le_mul (R := fun s => U (s - T) * U T) hT (by linarith)
    (by simp only [sub_self, hU0, one_mul]) hU fun t ht => ?_
  have h1 : HasDerivWithinAt U (c (t + -T) * U (t + -T)) (Icc 0 T) (t + -T) :=
    hU (t + -T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : HasDerivWithinAt (fun x => U (x + -T)) (c (t + -T) * U (t + -T))
      (Icc T (T + S)) t :=
    hasDerivWithinAt_comp_add h1 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h3 := hasDerivWithinAt_mul_const h2 (U T)
  simp only [← sub_eq_add_neg] at h3
  refine h3.congr_deriv ?_
  rw [hper.sub_eq t, mul_assoc]

/-- Uniqueness of the continuation, with no condition on the coefficient but its period `T`: if
`U` is the only solution of `h' = c * h` on `[0, T]` with the value `1` at `0`, and `U T` has
determinant `1`, then every solution on `[0, T + S]` with the value `1` at `0`, where
`0 ≤ S < T`, is the continuation of `U` by `t ↦ U (t - T) * U T`. -/
theorem eqOn_continuation {T S : ℝ} (hS0 : 0 ≤ S) (hST : S < T) (hper : Function.Periodic c T)
    (hU0 : U 0 = 1) (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (c t * U t) (Icc 0 T) t)
    (huniq : ∀ V : ℝ → Matrix (Fin 2) (Fin 2) ℂ, V 0 = 1 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt V (c t * V t) (Icc 0 T) t) → EqOn V U (Icc 0 T))
    (hdet : (U T).det = 1) (hW0 : W 0 = 1)
    (hW : ∀ t ∈ Icc 0 (T + S), HasDerivWithinAt W (c t * W t) (Icc 0 (T + S)) t) :
    EqOn W (fun s => if s ≤ T then U s else U (s - T) * U T) (Icc 0 (T + S)) := by
  have hT : 0 ≤ T := hS0.trans hST.le
  have hWU : EqOn W U (Icc 0 T) := huniq W hW0 fun t ht =>
    (hW t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc le_rfl (by linarith))
  have hadj : (U T).adjugate * U T = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  -- the value of `U` at `S` is invertible: otherwise `U` could be changed after `S`
  have hdS : (U S).det ≠ 0 := by
    intro h0
    obtain ⟨N, hN1, hN2⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℂ, U S * N = 0 ∧ N ≠ 0 := by
      by_cases hz : U S = 0
      · exact ⟨1, by rw [hz, zero_mul], one_ne_zero⟩
      · refine ⟨(U S).adjugate, by rw [Matrix.mul_adjugate, h0, zero_smul], fun h => hz ?_⟩
        have h1 := Matrix.adjugate_adjugate (U S) (by simp)
        rw [h, Matrix.adjugate_zero] at h1
        simpa using h1.symm
    have h1 := huniq (fun s => if s ≤ S then U s else U s * (1 + N))
      (by show (if (0 : ℝ) ≤ S then U 0 else _) = 1; rw [if_pos hS0, hU0])
      (hasDerivWithinAt_ite_le_mul (R := fun s => U s * (1 + N)) hS0 hST.le
        (by simp only [mul_add, mul_one, hN1, add_zero])
        (fun t ht => (hU t ⟨ht.1, by linarith [ht.2]⟩).mono (Icc_subset_Icc le_rfl hST.le))
        fun t ht => (hasDerivWithinAt_mul_const ((hU t ⟨by linarith [ht.1], ht.2⟩).mono
          (Icc_subset_Icc hS0 le_rfl)) (1 + N)).congr_deriv (mul_assoc _ _ _))
      (right_mem_Icc.2 hT)
    have h2 : U T * (1 + N) = U T := by
      have h3 : (if T ≤ S then U T else U T * (1 + N)) = U T := h1
      rwa [if_neg (not_le.2 hST)] at h3
    have h4 : U T * N = 0 := by
      rw [mul_add, mul_one] at h2
      exact left_eq_add.1 h2.symm
    apply hN2
    rw [← one_mul N, ← hadj, mul_assoc, h4, mul_zero]
  -- a solution on `[0, T]` made of the end of `W` and of a multiple of `U`
  set Q := W (S + T) * (U T).adjugate with hQ
  have hM : U S * ((U S).det⁻¹ • ((U S).adjugate * Q)) = Q := by
    rw [Matrix.mul_smul, ← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, one_mul, smul_smul,
      inv_mul_cancel₀ hdS, one_smul]
  have hX := huniq (fun s => if s ≤ S then W (s + T) * (U T).adjugate
      else U s * ((U S).det⁻¹ • ((U S).adjugate * Q)))
    (by
      show (if (0 : ℝ) ≤ S then W (0 + T) * (U T).adjugate else _) = 1
      rw [if_pos hS0, zero_add, hWU (right_mem_Icc.2 hT), Matrix.mul_adjugate, hdet, one_smul])
    (hasDerivWithinAt_ite_le_mul (L := fun s => W (s + T) * (U T).adjugate)
      (R := fun s => U s * ((U S).det⁻¹ • ((U S).adjugate * Q))) hS0 hST.le hM.symm
      (fun t ht => by
        have h1 := hW (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h2 : HasDerivWithinAt (fun x => W (x + T)) (c (t + T) * W (t + T)) (Icc 0 S) t :=
          hasDerivWithinAt_comp_add h1 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
        refine (hasDerivWithinAt_mul_const h2 (U T).adjugate).congr_deriv ?_
        rw [hper t, mul_assoc])
      fun t ht => (hasDerivWithinAt_mul_const ((hU t ⟨by linarith [ht.1], ht.2⟩).mono
        (Icc_subset_Icc hS0 le_rfl)) _).congr_deriv (mul_assoc _ _ _))
  intro t ht
  show W t = if t ≤ T then U t else U (t - T) * U T
  by_cases htT : t ≤ T
  · rw [if_pos htT]
    exact hWU ⟨ht.1, htT⟩
  · rw [if_neg htT]
    have h1 : (if t - T ≤ S then W (t - T + T) * (U T).adjugate
        else U (t - T) * ((U S).det⁻¹ • ((U S).adjugate * Q))) = U (t - T) :=
      hX ⟨by linarith [not_le.1 htT], by linarith [ht.2]⟩
    rw [if_pos (by linarith [ht.2]), sub_add_cancel] at h1
    rw [← h1, mul_assoc, hadj, mul_one]

/-- Change of the base point, for a base point of the first period: from a solution of
`h' = c * h` on `[s, s + T]` with the value `1` at `s`, for a coefficient `c` of period `T` and
trace zero, a solution on `[0, T]` with the value `1` at `0` whose value at `T` is a conjugate of
the value at `s + T` of the first. -/
theorem exists_solution_zero_of_periodic_aux {T : ℝ} (hper : Function.Periodic c T)
    (htr : ∀ t, (c t).trace = 0) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s < T) (hU0 : U s = 1)
    (hU : ∀ t ∈ Icc s (s + T), HasDerivWithinAt U (c t * U t) (Icc s (s + T)) t) :
    ∃ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ), V 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt V (c t * V t) (Icc 0 T) t) ∧ P.det = 1 ∧
      V T = P * U (s + T) * P.adjugate := by
  have hdet : (U T).det = 1 := by
    rw [det_eq_of_hasDerivWithinAt (fun t _ => htr t) hU T ⟨hsT.le, by linarith⟩, hU0,
      Matrix.det_one]
  refine ⟨fun t => if t ≤ s then U (t + T) * (U T).adjugate
    else U t * (U (s + T) * (U T).adjugate), U T, ?_, ?_, hdet, ?_⟩
  · show (if (0 : ℝ) ≤ s then U (0 + T) * (U T).adjugate else _) = 1
    rw [if_pos hs0, zero_add, Matrix.mul_adjugate, hdet, one_smul]
  · refine hasDerivWithinAt_ite_le_mul hs0 hsT.le (by rw [hU0, one_mul]) (fun t ht => ?_)
      fun t ht => ?_
    · have h1 := hU (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : HasDerivWithinAt (fun x => U (x + T)) (c (t + T) * U (t + T)) (Icc 0 s) t :=
        hasDerivWithinAt_comp_add h1 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine (hasDerivWithinAt_mul_const h2 (U T).adjugate).congr_deriv ?_
      rw [hper t, mul_assoc]
    · have h1 := (hU t ⟨ht.1, by linarith [ht.2]⟩).mono
        (Icc_subset_Icc le_rfl (by linarith : T ≤ s + T))
      refine (hasDerivWithinAt_mul_const h1 (U (s + T) * (U T).adjugate)).congr_deriv ?_
      rw [mul_assoc]
  · show (if T ≤ s then _ else U T * (U (s + T) * (U T).adjugate)) = _
    rw [if_neg (not_le.2 hsT), mul_assoc]

/-- Change of the base point: from a solution of `h' = c * h` on `[t₀, t₀ + T]` with the value
`1` at `t₀`, for a coefficient `c` of period `T` and trace zero, a solution on `[0, T]` with the
value `1` at `0` whose value at `T` is a conjugate of the value at `t₀ + T` of the first. -/
theorem exists_solution_zero_of_periodic {T : ℝ} (hT : 0 < T) (hper : Function.Periodic c T)
    (htr : ∀ t, (c t).trace = 0) {t₀ : ℝ} (hU0 : U t₀ = 1)
    (hU : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt U (c t * U t) (Icc t₀ (t₀ + T)) t) :
    ∃ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ), V 0 = 1 ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt V (c t * V t) (Icc 0 T) t) ∧ P.det = 1 ∧
      V T = P * U (t₀ + T) * P.adjugate := by
  obtain ⟨hs0, hsT⟩ := toIcoMod_mem_Ico hT 0 t₀
  have hst : toIcoMod hT 0 t₀ + toIcoDiv hT 0 t₀ • T = t₀ := toIcoMod_add_toIcoDiv_zsmul hT 0 t₀
  rw [zero_add] at hsT
  set s := toIcoMod hT 0 t₀ with hs
  set d := toIcoDiv hT 0 t₀ • T with hd
  have hperd : Function.Periodic c d := hper.zsmul _
  have h1 : ∀ t ∈ Icc s (s + T), HasDerivWithinAt (fun x => U (x + d))
      (c t * U (t + d)) (Icc s (s + T)) t := by
    intro t ht
    have h2 := hU (t + d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hperd t] at h2
    exact hasDerivWithinAt_comp_add h2 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨V, P, hV0, hV, hP, hVT⟩ := exists_solution_zero_of_periodic_aux (U := fun x => U (x + d))
    hper htr hs0 hsT (by show U (s + d) = 1; rw [hst, hU0]) h1
  refine ⟨V, P, hV0, hV, hP, ?_⟩
  rw [hVT]
  show P * U (s + T + d) * P.adjugate = _
  rw [show s + T + d = t₀ + T by linarith]

/-- The adjugate of a differentiable map with values in `2 × 2` matrices is differentiable. -/
theorem hasDerivWithinAt_adjugate {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {G' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ} (hG : HasDerivWithinAt G G' s t) :
    HasDerivWithinAt (fun x => (G x).adjugate) G'.adjugate s t := by
  refine hasDerivWithinAt_of_apply fun i j => ?_
  have hg := fun k l => hasDerivWithinAt_apply hG k l
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using hg 1 1
  · simpa [Matrix.adjugate_fin_two] using (hg 0 1).fun_neg
  · simpa [Matrix.adjugate_fin_two] using (hg 1 0).fun_neg
  · simpa [Matrix.adjugate_fin_two] using hg 0 0

/-- The derivative of the adjugate (the inverse) of a map into matrices of determinant `1`. -/
theorem adjugate_deriv_eq {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {G' : Matrix (Fin 2) (Fin 2) ℂ}
    {s : Set ℝ} {t : ℝ} (hG : HasDerivWithinAt G G' s t) (hdet : ∀ x ∈ s, (G x).det = 1)
    (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) :
    G'.adjugate = -((G t).adjugate * G' * (G t).adjugate) := by
  have hg := fun k l => hasDerivWithinAt_apply hG k l
  have h1 := ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have h2 : HasDerivWithinAt (fun x => G x 0 0 * G x 1 1 - G x 0 1 * G x 1 0) 0 s t :=
    (hasDerivWithinAt_const t s (1 : ℂ)).congr
      (fun x hx => by rw [← hdet x hx, Matrix.det_fin_two])
      (by rw [← hdet t ht, Matrix.det_fin_two])
  have hΔ := hs.eq_deriv _ h1 h2
  have hd := hdet t ht
  rw [Matrix.det_fin_two] at hd
  have e : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.adjugate 0 0 = M 1 1 ∧ M.adjugate 0 1 = -M 0 1 ∧
      M.adjugate 1 0 = -M 1 0 ∧ M.adjugate 1 1 = M 0 0 := fun M => by
    simp [Matrix.adjugate_fin_two]
  obtain ⟨a00, a01, a10, a11⟩ := e (G t)
  obtain ⟨b00, b01, b10, b11⟩ := e G'
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
      a00, a01, a10, b00]
    linear_combination (G t 1 1) * hΔ - (G' 1 1) * hd
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, a00, a01, a11, b01]
    linear_combination (-(G t 0 1)) * hΔ + (G' 0 1) * hd
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_two, a00, a10, a11, b10]
    linear_combination (-(G t 1 0)) * hΔ + (G' 1 0) * hd
  · simp only [Fin.mk_one, Fin.isValue, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
      a01, a10, a11, b11]
    linear_combination (G t 0 0) * hΔ - (G' 0 0) * hd

/-- A gauge transformation of a solution: if `U' = C U` at the time `t`, then `G U D` has the
derivative `(G C G⁻¹ + G' G⁻¹) (G U D)`, for a differentiable map `G` into matrices with
determinant `1` at `t` and a constant matrix `D`. -/
theorem hasDerivWithinAt_gauge {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {G' C : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ} (hG : HasDerivWithinAt G G' s t)
    (hU : HasDerivWithinAt U (C * U t) s t) (hdet : (G t).det = 1)
    (D : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivWithinAt (fun x => G x * U x * D)
      ((G t * C * (G t).adjugate + G' * (G t).adjugate) * (G t * U t * D)) s t := by
  have h1 : (G t).adjugate * G t = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  refine ((hG.mul hU).mul_const D).congr_deriv ?_
  have h2 : (G t * C * (G t).adjugate + G' * (G t).adjugate) * (G t * U t * D) =
      G t * C * ((G t).adjugate * G t) * U t * D + G' * ((G t).adjugate * G t) * U t * D := by
    noncomm_ring
  rw [h2, h1]
  noncomm_ring

/-- The inverse gauge transformation of a solution: if `W' = (G C G⁻¹ + G' G⁻¹) W` at the time
`t`, then `G⁻¹ W D` has the derivative `C (G⁻¹ W D)`, for a differentiable map `G` into matrices
of determinant `1` and a constant matrix `D`. -/
theorem hasDerivWithinAt_gauge_symm {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {G' C : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {t : ℝ} (hG : HasDerivWithinAt G G' s t)
    (hW : HasDerivWithinAt W ((G t * C * (G t).adjugate + G' * (G t).adjugate) * W t) s t)
    (hdet : ∀ x ∈ s, (G x).det = 1) (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (D : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivWithinAt (fun x => (G x).adjugate * W x * D) (C * ((G t).adjugate * W t * D)) s t := by
  have h1 : (G t).adjugate * G t = 1 := by rw [Matrix.adjugate_mul, hdet t ht, one_smul]
  refine (((hasDerivWithinAt_adjugate hG).mul hW).mul_const D).congr_deriv ?_
  rw [adjugate_deriv_eq hG hdet ht hs]
  have h2 : (-((G t).adjugate * G' * (G t).adjugate) * W t + (G t).adjugate *
      ((G t * C * (G t).adjugate + G' * (G t).adjugate) * W t)) * D =
      (G t).adjugate * G t * C * ((G t).adjugate * W t * D) := by
    noncomm_ring
  rw [h2, h1, one_mul]

end Normed

end ODE

/-! ### Invariant functions as functions on conjugacy classes -/

section ClassFunction

variable {G : Type*} [Group G]

/-- The function on the set of the conjugacy classes of the elements of a part `D₀` of a group
given by a function `f` on the group: its value at a class is the value of `f` at a chosen element
of the class.  For a part stable under conjugation and a function invariant under conjugation on
it, the value at the class of `g` is `f g` (`ChernSimons.classFunction_mk`). -/
noncomputable def classFunction (D₀ : Set G) (f : G → ℂ) :
    (ConjClasses.mk '' D₀ : Set (ConjClasses G)) → ℂ :=
  fun c => f (Quotient.out (c : ConjClasses G))

/-- For a part `D₀` of a group stable under conjugation, the class of an element is the class of
an element of `D₀` only if the element is in `D₀`. -/
theorem mk_mem_image_iff {D₀ : Set G} (hD : ∀ g ∈ D₀, ∀ h : G, h * g * h⁻¹ ∈ D₀) {g : G} :
    ConjClasses.mk g ∈ ConjClasses.mk '' D₀ ↔ g ∈ D₀ := by
  refine ⟨?_, fun h => Set.mem_image_of_mem _ h⟩
  rintro ⟨g₀, hg₀, h⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
  rw [← hc]
  exact hD g₀ hg₀ c

/-- For a part `D₀` of a group stable under conjugation and a function `f` invariant under
conjugation on `D₀`, the value of `classFunction D₀ f` at the class of `g` is `f g`. -/
theorem classFunction_mk {D₀ : Set G} {f : G → ℂ} (hD : ∀ g ∈ D₀, ∀ h : G, h * g * h⁻¹ ∈ D₀)
    (hf : ∀ g ∈ D₀, ∀ h : G, f (h * g * h⁻¹) = f g) {g : G}
    (hg : ConjClasses.mk g ∈ ConjClasses.mk '' D₀) :
    classFunction D₀ f ⟨ConjClasses.mk g, hg⟩ = f g := by
  have hg₀ : g ∈ D₀ := (mk_mem_image_iff hD).1 hg
  obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1
    (Quotient.out_eq (ConjClasses.mk g)))
  have h1 : Quotient.out (ConjClasses.mk g) = c⁻¹ * g * c⁻¹⁻¹ :=
    calc Quotient.out (ConjClasses.mk g)
        = c⁻¹ * (c * Quotient.out (ConjClasses.mk g) * c⁻¹) * c := by group
      _ = c⁻¹ * g * c⁻¹⁻¹ := by rw [hc, inv_inv]
  show f (Quotient.out (ConjClasses.mk g)) = f g
  rw [h1, hf g hg₀]

end ClassFunction

/-! ### Matrices of `SL(2,ℂ)` -/

section SL

open Complex

/-- Conjugate elements of `SL(2,ℂ)` have the same trace. -/
theorem trace_conj (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ((h * g * h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The conjugate of a matrix of `SL(2,ℂ)` by another, written with the adjugate, is the
conjugate in the group. -/
theorem mul_mul_adjugate_eq_coe (p g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (p : Matrix (Fin 2) (Fin 2) ℂ) * g * (p : Matrix (Fin 2) (Fin 2) ℂ).adjugate =
      ((p * g * p⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]

/-- The conjugate of a matrix of `SL(2,ℂ)` by the inverse of another, written with the adjugate,
is the conjugate in the group. -/
theorem adjugate_mul_mul_eq_coe (p g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (p : Matrix (Fin 2) (Fin 2) ℂ).adjugate * g * p =
      ((p⁻¹ * g * p⁻¹⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]

/-- The diagonal matrix with the entries `exp w`, `exp (-w)`, in `SL(2,ℂ)`. -/
noncomputable def diagSL (w : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![exp w, 0; 0, exp (-w)], by rw [Matrix.det_fin_two_of, ← exp_add]; simp⟩

/-- The matrix of `diagSL w` is the diagonal matrix with entries `exp w` and `exp (-w)`. -/
theorem coe_diagSL (w : ℂ) :
    (diagSL w : Matrix (Fin 2) (Fin 2) ℂ) = !![exp w, 0; 0, exp (-w)] := rfl

/-- The trace of `diagSL w` is `exp w + exp (-w)`. -/
theorem trace_diagSL (w : ℂ) :
    (diagSL w : Matrix (Fin 2) (Fin 2) ℂ).trace = exp w + exp (-w) := by
  simp [coe_diagSL, Matrix.trace_fin_two]

/-- The upper triangular matrix with the diagonal entries `-1` and the upper entry `b`, in
`SL(2,ℂ)`. -/
def negUnipotentSL (b : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![-1, b; 0, -1], by simp [Matrix.det_fin_two_of]⟩

/-- The matrix of `negUnipotentSL b` has rows `(-1, b)` and `(0, -1)`. -/
theorem coe_negUnipotentSL (b : ℂ) :
    (negUnipotentSL b : Matrix (Fin 2) (Fin 2) ℂ) = !![-1, b; 0, -1] := rfl

/-- The trace of `negUnipotentSL b` is `-2`. -/
theorem trace_negUnipotentSL (b : ℂ) :
    (negUnipotentSL b : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 := by
  simp [coe_negUnipotentSL, Matrix.trace_fin_two]
  norm_num

/-- The matrix `-1` is not conjugate in `SL(2,ℂ)` to the matrix `negUnipotentSL b` with
`b ≠ 0`. -/
theorem mk_negUnipotentSL_zero_ne {b : ℂ} (hb : b ≠ 0) :
    ConjClasses.mk (negUnipotentSL 0) ≠ ConjClasses.mk (negUnipotentSL b) := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
  have h0 : (negUnipotentSL 0 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [coe_negUnipotentSL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
    (g : Matrix (Fin 2) (Fin 2) ℂ)) hc
  simp only [Matrix.SpecialLinearGroup.coe_mul, h0, mul_neg, mul_one, neg_mul] at h1
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    coe_negUnipotentSL] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp at h2
  exact hb h2.symm

/-- The matrix `negUnipotentSL b` determines `b`. -/
theorem negUnipotentSL_injective : Function.Injective negUnipotentSL := by
  intro b b' h
  have h1 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simpa [coe_negUnipotentSL] using h1

/-- For `q ≠ 0` the matrices `negUnipotentSL (-(2πq exp (i a)))` with `a = π` and `a = 0` are
different. -/
theorem negUnipotentSL_exp_pi_ne {q : ℂ} (hq : q ≠ 0) :
    negUnipotentSL (-(2 * π * q * Complex.exp (π * Complex.I))) ≠
      negUnipotentSL (-(2 * π * q * Complex.exp (0 * Complex.I))) := by
  intro h
  have h1 := negUnipotentSL_injective h
  rw [Complex.exp_pi_mul_I, zero_mul, Complex.exp_zero] at h1
  have h2 : (4 : ℂ) * π * q = 0 := by linear_combination h1
  have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [hq, h3] at h2

end SL

/-! ### The equation of parallel transport along a smooth curve of a manifold -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {Ω : (x : X) → TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {B : ℝ → X} {a b : ℝ} {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}

omit [IsManifold I ∞ X] in
/-- Along a smooth curve the coefficient of the equation of parallel transport on `[a, b]` is
given by the two-sided velocity of the curve. -/
theorem apply_mfderivWithin_Icc (Ω : (x : X) → TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) =
      Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ)) := by
  rw [mfderivWithin_eq_mfderiv
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hab t ht))
    (hB.mdifferentiableAt (by simp))]

omit [IsManifold I ∞ X] in
/-- Along a smooth periodic curve the coefficient of the equation of parallel transport is
periodic. -/
theorem periodic_apply_mfderiv (Ω : (x : X) → TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) {T : ℝ} (hper : Function.Periodic B T) :
    Function.Periodic (fun t => Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ))) T := by
  intro t
  have h1 : ∀ (x y : X) (v w : E), x = y → v = w →
      Ω x (show TangentSpace I x from v) = Ω y (show TangentSpace I y from w) := by
    rintro x y v w rfl rfl
    rfl
  refine h1 _ _ _ _ (hper t) ?_
  have h2 : B = B ∘ fun x => x + T := funext fun x => (hper x).symm
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x + T) t :=
    mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
  have h4 : mfderiv 𝓘(ℝ, ℝ) I (B ∘ fun x => x + T) t =
      (mfderiv 𝓘(ℝ, ℝ) I B (t + T)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x + T) t) :=
    mfderiv_comp (x := t) (hB.mdifferentiableAt (by simp)) h3
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x + T) t (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    rfl
  have h6 : mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I (B ∘ fun x => x + T) t (1 : ℝ) := by
    rw [← h2]
  rw [h6, h4]
  show _ = mfderiv 𝓘(ℝ, ℝ) I B (t + T) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x + T) t (1 : ℝ))
  rw [h5]

/-- The holonomy along a smooth curve, in terms of the two-sided velocity of the curve. -/
theorem isHolonomy_iff_mfderiv (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) (hab : a < b) :
    Manifold.IsHolonomy I Ω a b B U ↔ U a = 1 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt U
        (Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ)) * U t) (Icc a b) t) ∧
      ∀ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ, W a = 1 →
        (∀ t ∈ Icc a b, HasDerivWithinAt W
          (Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ)) * W t) (Icc a b) t) →
        EqOn W U (Icc a b) := by
  have key : ∀ W : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t ∈ Icc a b, HasDerivWithinAt W
        (Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) * W t) (Icc a b) t) ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt W
        (Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ)) * W t) (Icc a b) t :=
    fun W => forall₂_congr fun t ht => by rw [apply_mfderivWithin_Icc Ω hB hab ht]
  constructor
  · exact fun h => ⟨h.2.2.1, (key U).1 h.2.2.2.1, fun W hW hW' => h.2.2.2.2 W hW ((key W).2 hW')⟩
  · exact fun h => ⟨hab, hB.contMDiffOn, h.1, (key U).2 h.2.1,
      fun W hW hW' => h.2.2 W hW ((key W).1 hW')⟩

/-- For a connection with values of trace zero along a smooth curve, a solution of the equation
of parallel transport with the value `1` at `a` is the holonomy: it is the only solution. -/
theorem isHolonomy_of_trace_eq_zero (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) (hab : a < b)
    (htr : ∀ t ∈ Icc a b, (Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ))).trace = 0) (h0 : U a = 1)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt U
      (Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ)) * U t) (Icc a b) t) :
    Manifold.IsHolonomy I Ω a b B U :=
  (isHolonomy_iff_mfderiv hB hab).2
    ⟨h0, hd, fun _ hW hW' => eqOn_of_hasDerivWithinAt htr hd hW' h0 hW⟩

/-- The holonomy of a connection with values of trace zero has determinant `1`. -/
theorem det_eq_one_of_isHolonomy (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B)
    (htr : ∀ t ∈ Icc a b, (Ω (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ))).trace = 0)
    (hU : Manifold.IsHolonomy I Ω a b B U) {t : ℝ} (ht : t ∈ Icc a b) : (U t).det = 1 := by
  obtain ⟨h0, hd, -⟩ := (isHolonomy_iff_mfderiv hB hU.1).1 hU
  rw [det_eq_of_hasDerivWithinAt htr hd t ht, h0, Matrix.det_one]

/-- The holonomy of the zero connection along a smooth curve is constantly `1`. -/
theorem isHolonomy_zero_matrix (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) (hab : a < b) :
    Manifold.IsHolonomy I (fun x => (0 : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) a b B
      fun _ => 1 := by
  refine isHolonomy_of_trace_eq_zero hB hab (fun t _ => by simp) rfl fun t _ => ?_
  refine hasDerivWithinAt_of_apply fun i j => ?_
  simpa using hasDerivWithinAt_const t (Icc a b) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)

/-- For a smooth curve of period `T` and `0 ≤ S < T`, the holonomy on `[0, T + S]` exists and
has a value `G` of determinant `1` at `T` if and only if the holonomy on `[0, T]` exists and has
the value `G` at `T`.  No condition on the connection is needed. -/
theorem exists_isHolonomy_add_iff (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) {T S : ℝ} (hT : 0 < T)
    (hS0 : 0 ≤ S) (hST : S < T) (hper : Function.Periodic B T)
    {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.det = 1) :
    (∃ V : ℝ → Matrix (Fin 2) (Fin 2) ℂ, Manifold.IsHolonomy I Ω 0 (T + S) B V ∧ V T = G) ↔
      ∃ U : ℝ → Matrix (Fin 2) (Fin 2) ℂ, Manifold.IsHolonomy I Ω 0 T B U ∧ U T = G := by
  have hc := periodic_apply_mfderiv Ω hB hper
  have hTS : 0 < T + S := by linarith
  constructor
  · rintro ⟨V, hV, hVG⟩
    obtain ⟨h0, hd, hu⟩ := (isHolonomy_iff_mfderiv hB hTS).1 hV
    refine ⟨V, (isHolonomy_iff_mfderiv hB hT).2 ⟨h0, fun t ht =>
      hasDerivWithinAt_subset (hd t ⟨ht.1, by linarith [ht.2]⟩)
        (Icc_subset_Icc le_rfl (by linarith : T ≤ T + S)),
      fun W hW0 hW t ht => ?_⟩, hVG⟩
    have h1 := hu _ (by show (if (0 : ℝ) ≤ T then W 0 else _) = 1; rw [if_pos hT.le, hW0])
      (hasDerivWithinAt_continuation hT.le hS0 hST.le hc hW0 hW)
    have h2 : (if t ≤ T then W t else W (t - T) * W T) = V t := h1 ⟨ht.1, by linarith [ht.2]⟩
    rwa [if_pos ht.2] at h2
  · rintro ⟨U, hU, hUG⟩
    obtain ⟨h0, hd, hu⟩ := (isHolonomy_iff_mfderiv hB hT).1 hU
    refine ⟨fun s => if s ≤ T then U s else U (s - T) * U T,
      (isHolonomy_iff_mfderiv hB hTS).2
        ⟨by show (if (0 : ℝ) ≤ T then U 0 else _) = 1; rw [if_pos hT.le, h0],
          hasDerivWithinAt_continuation hT.le hS0 hST.le hc h0 hd,
          fun W hW0 hW => eqOn_continuation hS0 hST hc h0 hd hu (by rw [hUG, hG]) hW0 hW⟩, ?_⟩
    show (if T ≤ T then U T else _) = G
    rw [if_pos le_rfl, hUG]

/-- Change of the base point on a closed curve: for a connection with values of trace zero and
a smooth curve of period `T`, if the holonomy on `[t₀, t₀ + T]` exists then so does the holonomy
on `[0, T]`, and its value at `T` is the conjugate of the value at `t₀ + T` of the first by a
matrix of determinant `1`. -/
theorem exists_isHolonomy_zero_of_isHolonomy (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic B T) (htr : ∀ x v, (Ω x v).trace = 0) {t₀ : ℝ}
    (hU : Manifold.IsHolonomy I Ω t₀ (t₀ + T) B U) :
    ∃ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
      Manifold.IsHolonomy I Ω 0 T B V ∧ P.det = 1 ∧ V T = P * U (t₀ + T) * P.adjugate := by
  obtain ⟨h0, hd, -⟩ := (isHolonomy_iff_mfderiv hB hU.1).1 hU
  obtain ⟨V, P, hV0, hV, hP, hVT⟩ := exists_solution_zero_of_periodic hT
    (periodic_apply_mfderiv Ω hB hper) (fun t => htr _ _) h0 hd
  exact ⟨V, P, isHolonomy_of_trace_eq_zero hB hT (fun t _ => htr _ _) hV0 hV, hP, hVT⟩

/-- Change of the base point on a closed curve, with the value in `SL(2,ℂ)`: for a connection
with values of trace zero and a smooth curve of period `T`, if the holonomy on `[t₀, t₀ + T]`
exists and has the value `g` at `t₀ + T`, then the holonomy on `[0, T]` exists and its value at
`T` is a conjugate of `g`. -/
theorem exists_isHolonomy_zero_conj (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic B T) (htr : ∀ x v, (Ω x v).trace = 0) {t₀ : ℝ}
    (hU : Manifold.IsHolonomy I Ω t₀ (t₀ + T) B U) {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : U (t₀ + T) = g) :
    ∃ (V : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (p : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      Manifold.IsHolonomy I Ω 0 T B V ∧
        V T = ((p * g * p⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨V, P, hV, hP, hVT⟩ := exists_isHolonomy_zero_of_isHolonomy hB hT hper htr hU
  refine ⟨V, ⟨P, hP⟩, hV, ?_⟩
  rw [hVT, hg]
  exact mul_mul_adjugate_eq_coe ⟨P, hP⟩ g

end Curve

/-! ### Gauge transformations -/

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {Ω Ω' : (x : X) → TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {B : ℝ → X} {a b : ℝ} {U V : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {g : X → Matrix (Fin 2) (Fin 2) ℂ}

omit [IsManifold I ∞ X] in
/-- The derivative along a smooth curve of a map into matrices with differentiable entries. -/
theorem hasDerivWithinAt_comp_curve (hg : ∀ i j, MDifferentiable I 𝓘(ℝ, ℂ) fun y => g y i j)
    (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun x => g (B x))
      (Matrix.of fun i j => mfderiv I 𝓘(ℝ, ℂ) (fun y => g y i j) (B t)
        (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ))) s t := by
  refine hasDerivWithinAt_of_apply fun i j => ?_
  have hBt : MDifferentiableAt 𝓘(ℝ, ℝ) I B t := hB.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ ((fun y => g y i j) ∘ B) t :=
    mdifferentiableAt_iff_differentiableAt.1 ((hg i j (B t)).comp t hBt)
  have h2 : deriv ((fun y => g y i j) ∘ B) t =
      mfderiv I 𝓘(ℝ, ℂ) (fun y => g y i j) (B t) (mfderiv 𝓘(ℝ, ℝ) I B t (1 : ℝ)) := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp t (hg i j (B t)) hBt]
    rfl
  have h3 := hd.hasDerivAt
  rw [h2] at h3
  exact h3.hasDerivWithinAt

/-- The holonomy of a gauge transform `g Ω g⁻¹ + (dg) g⁻¹` of a connection `Ω`, for a map `g`
into matrices of determinant `1` with differentiable entries: it is `g(B t) U(t) g(B a)⁻¹`,
where `U` is the holonomy of `Ω`. -/
theorem isHolonomy_gauge (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B)
    (hg : ∀ i j, MDifferentiable I 𝓘(ℝ, ℂ) fun y => g y i j) (hdet : ∀ x, (g x).det = 1)
    (hΩ' : ∀ x v, Ω' x v = g x * Ω x v * (g x).adjugate +
      (Matrix.of fun i j => mfderiv I 𝓘(ℝ, ℂ) (fun y => g y i j) x v) * (g x).adjugate)
    (hU : Manifold.IsHolonomy I Ω a b B U) :
    Manifold.IsHolonomy I Ω' a b B fun t => g (B t) * U t * (g (B a)).adjugate := by
  have hab := hU.1
  obtain ⟨h0, hd, hu⟩ := (isHolonomy_iff_mfderiv hB hab).1 hU
  refine (isHolonomy_iff_mfderiv hB hab).2 ⟨?_, fun t ht => ?_, fun W hW hW' t ht => ?_⟩
  · show g (B a) * U a * (g (B a)).adjugate = 1
    rw [h0, mul_one, Matrix.mul_adjugate, hdet, one_smul]
  · rw [hΩ']
    exact hasDerivWithinAt_gauge (hasDerivWithinAt_comp_curve hg hB _ t) (hd t ht) (hdet _) _
  · have h1 : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => (g (B x)).adjugate * W x * g (B a))
        (Ω (B x) (mfderiv 𝓘(ℝ, ℝ) I B x (1 : ℝ)) * ((g (B x)).adjugate * W x * g (B a)))
        (Icc a b) x := by
      intro x hx
      have h2 := hW' x hx
      rw [hΩ'] at h2
      exact hasDerivWithinAt_gauge_symm (hasDerivWithinAt_comp_curve hg hB _ x) h2
        (fun y _ => hdet _) hx (uniqueDiffOn_Icc hab x hx) _
    have h3 : (g (B t)).adjugate * W t * g (B a) = U t :=
      hu _ (by show (g (B a)).adjugate * W a * g (B a) = 1
               rw [hW, mul_one, Matrix.adjugate_mul, hdet, one_smul]) h1 ht
    show W t = g (B t) * U t * (g (B a)).adjugate
    rw [← h3]
    have h4 : g (B t) * ((g (B t)).adjugate * W t * g (B a)) * (g (B a)).adjugate =
        g (B t) * (g (B t)).adjugate * W t * (g (B a) * (g (B a)).adjugate) := by noncomm_ring
    rw [h4, Matrix.mul_adjugate, Matrix.mul_adjugate, hdet, hdet, one_smul, one_mul, mul_one]

/-- The holonomy of a connection `Ω` from that of a gauge transform `g Ω g⁻¹ + (dg) g⁻¹`: it is
`g(B t)⁻¹ V(t) g(B a)`, where `V` is the holonomy of the gauge transform. -/
theorem isHolonomy_gauge_symm (hB : ContMDiff 𝓘(ℝ, ℝ) I ∞ B)
    (hg : ∀ i j, MDifferentiable I 𝓘(ℝ, ℂ) fun y => g y i j) (hdet : ∀ x, (g x).det = 1)
    (hΩ' : ∀ x v, Ω' x v = g x * Ω x v * (g x).adjugate +
      (Matrix.of fun i j => mfderiv I 𝓘(ℝ, ℂ) (fun y => g y i j) x v) * (g x).adjugate)
    (hV : Manifold.IsHolonomy I Ω' a b B V) :
    Manifold.IsHolonomy I Ω a b B fun t => (g (B t)).adjugate * V t * g (B a) := by
  have hab := hV.1
  obtain ⟨h0, hd, hu⟩ := (isHolonomy_iff_mfderiv hB hab).1 hV
  refine (isHolonomy_iff_mfderiv hB hab).2 ⟨?_, fun t ht => ?_, fun W hW hW' t ht => ?_⟩
  · show (g (B a)).adjugate * V a * g (B a) = 1
    rw [h0, mul_one, Matrix.adjugate_mul, hdet, one_smul]
  · have h2 := hd t ht
    rw [hΩ'] at h2
    exact hasDerivWithinAt_gauge_symm (hasDerivWithinAt_comp_curve hg hB _ t) h2
      (fun y _ => hdet _) ht (uniqueDiffOn_Icc hab t ht) _
  · have h1 : ∀ x ∈ Icc a b, HasDerivWithinAt (fun x => g (B x) * W x * (g (B a)).adjugate)
        (Ω' (B x) (mfderiv 𝓘(ℝ, ℝ) I B x (1 : ℝ)) * (g (B x) * W x * (g (B a)).adjugate))
        (Icc a b) x := by
      intro x hx
      rw [hΩ']
      exact hasDerivWithinAt_gauge (hasDerivWithinAt_comp_curve hg hB _ x) (hW' x hx) (hdet _) _
    have h3 : g (B t) * W t * (g (B a)).adjugate = V t :=
      hu _ (by show g (B a) * W a * (g (B a)).adjugate = 1
               rw [hW, mul_one, Matrix.mul_adjugate, hdet, one_smul]) h1 ht
    show W t = (g (B t)).adjugate * V t * g (B a)
    rw [← h3]
    have h4 : (g (B t)).adjugate * (g (B t) * W t * (g (B a)).adjugate) * g (B a) =
        (g (B t)).adjugate * g (B t) * W t * ((g (B a)).adjugate * g (B a)) := by noncomm_ring
    rw [h4, Matrix.adjugate_mul, Matrix.adjugate_mul, hdet, hdet, one_smul, one_mul, mul_one]

end Gauge

/-! ### One-forms on the 3-sphere and the great circle -/

section Circle

open Complex

/-- The one-form `(x₀ dx₁ - x₁ dx₀) F` on the 3-sphere with values in matrices, for a map `F`
from the sphere to matrices: at the point `x = (x₀, x₁, x₂, x₃)` it sends a tangent vector with
the coordinates `(u₀, u₁, u₂, u₃)` in the ambient space to `(x₀ u₁ - x₁ u₀) F(x)`. -/
noncomputable def circleForm
    (F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (((x : EuclideanSpace ℝ (Fin 4)) 0 • EuclideanSpace.proj (1 : Fin 4) -
      (x : EuclideanSpace ℝ (Fin 4)) 1 • EuclideanSpace.proj (0 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight (F x)).comp
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x)

/-- The one-form `(x₀ dx₁ - x₁ dx₀) F` has values of trace zero when `F` has. -/
theorem trace_circleForm
    {F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : ∀ x, (F x).trace = 0) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : TangentSpace (𝓡 3) x) : (circleForm F x v).trace = 0 := by
  have h : ∃ r : ℝ, circleForm F x v = r • F x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := h
  rw [hr, Matrix.trace_smul, hF, smul_zero]

/-- Along the great circle `t ↦ (cos t, sin t, 0, 0)` the one-form `(x₀ dx₁ - x₁ dx₀) F` has
the coefficient `F`. -/
theorem circleForm_unknot
    (F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    circleForm F (Knot.unknot.toSphere 0 t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.toSphere 0) t (1 : ℝ)) =
      F (Knot.unknot.toSphere 0 t) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hK : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.toSphere 0) t :=
    (Knot.unknot.toSphere.contMDiff 0).mdifferentiableAt (by simp)
  have h1 := Manifold.mfderiv_coe_sphere_comp hK
  have hγ0 : (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4)) 0) = Real.cos :=
    funext fun s => by
      rw [Knot.Link.coe_unknot_toSphere_apply]
      simp
  have hγ1 : (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4)) 1) = Real.sin :=
    funext fun s => by
      rw [Knot.Link.coe_unknot_toSphere_apply]
      simp
  have hd : DifferentiableAt ℝ
      (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t :=
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)).comp t hK)
  have hi : ∀ i : Fin 4, (fderiv ℝ
      (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t (1 : ℝ)) i =
      deriv (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4)) i) t := by
    intro i
    have h2 := ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    rw [fderiv_apply_one_eq_deriv]
    exact h2.symm
  have h0 : (fderiv ℝ (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t
      (1 : ℝ)) 0 = -Real.sin t := by
    rw [hi 0, hγ0, Real.deriv_cos]
  have h1' : (fderiv ℝ (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t
      (1 : ℝ)) 1 = Real.cos t := by
    rw [hi 1, hγ1, Real.deriv_sin]
  have hx := Knot.Link.coe_unknot_toSphere_apply 0 t
  have h3 : circleForm F (Knot.unknot.toSphere 0 t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.toSphere 0) t (1 : ℝ)) =
      ((Knot.unknot.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) 0 *
        (fderiv ℝ (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t (1 : ℝ)) 1 -
        (Knot.unknot.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) 1 *
        (fderiv ℝ (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t (1 : ℝ)) 0) •
        F (Knot.unknot.toSphere 0 t) := by
    rw [h1]
    rfl
  rw [h3, h0, h1', hx]
  have h4 : (Real.cos t * Real.cos t - Real.sin t * -Real.sin t : ℝ) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h4, one_smul]

/-- On the great circle, for a map `F` with values of trace zero, a solution of `U' = F U` with
the value `1` at `a` is the holonomy of the one-form `(x₀ dx₁ - x₁ dx₀) F` on `[a, b]`. -/
theorem isHolonomy_circleForm_unknot
    {F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ}
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hab : a < b)
    (htr : ∀ t ∈ Icc a b, (F (Knot.unknot.toSphere 0 t)).trace = 0) (h0 : U a = 1)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt U (F (Knot.unknot.toSphere 0 t) * U t) (Icc a b) t) :
    Manifold.IsHolonomy (𝓡 3) (circleForm F) a b (Knot.unknot.toSphere 0) U :=
  isHolonomy_of_trace_eq_zero (Knot.unknot.toSphere.contMDiff 0) hab
    (fun t ht => by rw [circleForm_unknot]; exact htr t ht) h0
    fun t ht => by rw [circleForm_unknot]; exact hd t ht

/-- A map into `2 × 2` matrices given by four differentiable entries is differentiable. -/
theorem hasDerivWithinAt_matrix_of {u₀₀ u₀₁ u₁₀ u₁₁ : ℝ → ℂ} {d₀₀ d₀₁ d₁₀ d₁₁ : ℂ} {s : Set ℝ}
    {t : ℝ} (h₀₀ : HasDerivWithinAt u₀₀ d₀₀ s t) (h₀₁ : HasDerivWithinAt u₀₁ d₀₁ s t)
    (h₁₀ : HasDerivWithinAt u₁₀ d₁₀ s t) (h₁₁ : HasDerivWithinAt u₁₁ d₁₁ s t) :
    HasDerivWithinAt (fun x => !![u₀₀ x, u₀₁ x; u₁₀ x, u₁₁ x]) !![d₀₀, d₀₁; d₁₀, d₁₁] s t := by
  refine hasDerivWithinAt_of_apply fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa using h₀₀
  · simpa using h₀₁
  · simpa using h₁₀
  · simpa using h₁₁

/-- The derivative of `t ↦ exp (z (t - a))`. -/
theorem hasDerivAt_cexp_mul_sub (z : ℂ) (a t : ℝ) :
    HasDerivAt (fun x : ℝ => exp (z * ((x : ℂ) - a))) (z * exp (z * ((t : ℂ) - a))) t := by
  have h := ((((hasDerivAt_id t).ofReal_comp).sub_const (a : ℂ)).const_mul z).cexp
  simp only [id, ofReal_one, mul_one] at h
  rw [mul_comm]
  exact h

/-! #### A diagonal connection -/

/-- The diagonal matrix with the entries `z`, `-z`. -/
def diagCoeff (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![z, 0; 0, -z]

/-- The diagonal matrix with the entries `exp (z (t - a))`, `exp (-z (t - a))`. -/
noncomputable def diagHol (z : ℂ) (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (z * ((t : ℂ) - a)), 0; 0, exp (-z * ((t : ℂ) - a))]

/-- The diagonal coefficient matrix `diagCoeff z` has trace zero. -/
theorem trace_diagCoeff (z : ℂ) : (diagCoeff z).trace = 0 := by
  simp [diagCoeff, Matrix.trace_fin_two]

/-- At its starting time `a` the map `diagHol z a` is the identity matrix. -/
theorem diagHol_self (z : ℂ) (a : ℝ) : diagHol z a a = 1 := by
  simp [diagHol, Matrix.one_fin_two]

/-- The map `diagHol z a` solves `U' = diagCoeff z * U`. -/
theorem hasDerivWithinAt_diagHol (z : ℂ) (a t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (diagHol z a) (diagCoeff z * diagHol z a t) s t := by
  have h := hasDerivWithinAt_matrix_of (s := s) (hasDerivAt_cexp_mul_sub z a t).hasDerivWithinAt
    (hasDerivWithinAt_const t s (0 : ℂ)) (hasDerivWithinAt_const t s (0 : ℂ))
    (hasDerivAt_cexp_mul_sub (-z) a t).hasDerivWithinAt
  have e : diagCoeff z * diagHol z a t =
      !![z * exp (z * ((t : ℂ) - a)), 0; 0, -z * exp (-z * ((t : ℂ) - a))] := by
    simp [diagCoeff, diagHol]
  rw [e]
  exact h

/-- The holonomy on `[a, b]` of the one-form `(x₀ dx₁ - x₁ dx₀) diag (z, -z)` along the great
circle is `diag (exp (z (t - a)), exp (-z (t - a)))`. -/
theorem isHolonomy_circleForm_diag (z : ℂ) {a b : ℝ} (hab : a < b) :
    Manifold.IsHolonomy (𝓡 3) (circleForm fun _ => diagCoeff z) a b (Knot.unknot.toSphere 0)
      (diagHol z a) :=
  isHolonomy_circleForm_unknot hab (fun _ _ => trace_diagCoeff z) (diagHol_self z a)
    fun t _ => hasDerivWithinAt_diagHol z a t _

/-! #### A connection with parabolic holonomy -/

/-- The upper triangular matrix with the diagonal entries `i/2`, `-i/2` and the upper entry
`q (x₀ + i x₁)`, at the point `x = (x₀, x₁, x₂, x₃)` of the 3-sphere. -/
noncomputable def parabolicCoeff (q : ℂ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![I / 2, q * ((((x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
    (((x : EuclideanSpace ℝ (Fin 4)) 1 : ℝ) : ℂ) * I); 0, -(I / 2)]

/-- The upper triangular matrix with the diagonal entries `exp (i (t - a) / 2)`,
`exp (-i (t - a) / 2)` and the upper entry `q (t - a) exp (i (t + a) / 2)`. -/
noncomputable def parabolicHol (q : ℂ) (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (I / 2 * ((t : ℂ) - a)), q * ((t : ℂ) - a) * exp (I / 2 * ((t : ℂ) + a));
    0, exp (-(I / 2) * ((t : ℂ) - a))]

/-- The coefficient matrix `parabolicCoeff q x` has trace zero at every point `x`. -/
theorem trace_parabolicCoeff (q : ℂ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (parabolicCoeff q x).trace = 0 := by
  simp [parabolicCoeff, Matrix.trace_fin_two]

/-- On the great circle the upper entry of `parabolicCoeff q` is `q exp (i t)`. -/
theorem parabolicCoeff_unknot (q : ℂ) (t : ℝ) :
    parabolicCoeff q (Knot.unknot.toSphere 0 t) = !![I / 2, q * exp (t * I); 0, -(I / 2)] := by
  rw [parabolicCoeff, Knot.Link.coe_unknot_toSphere_apply, exp_mul_I]
  simp

/-- At its starting time `a` the map `parabolicHol q a` is the identity matrix. -/
theorem parabolicHol_self (q : ℂ) (a : ℝ) : parabolicHol q a a = 1 := by
  simp [parabolicHol, Matrix.one_fin_two]

/-- The map `parabolicHol q a` solves `U' = parabolicCoeff q * U` on the great circle. -/
theorem hasDerivWithinAt_parabolicHol (q : ℂ) (a t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (parabolicHol q a)
      (parabolicCoeff q (Knot.unknot.toSphere 0 t) * parabolicHol q a t) s t := by
  have h5 : HasDerivAt (fun x : ℝ => exp (I / 2 * ((x : ℂ) + a)))
      (I / 2 * exp (I / 2 * ((t : ℂ) + a))) t := by
    simpa using hasDerivAt_cexp_mul_sub (I / 2) (-a) t
  have h1 : HasDerivAt (fun x : ℝ => q * ((x : ℂ) - a) * exp (I / 2 * ((x : ℂ) + a)))
      (q * 1 * exp (I / 2 * ((t : ℂ) + a)) +
        q * ((t : ℂ) - a) * (I / 2 * exp (I / 2 * ((t : ℂ) + a)))) t := by
    have h2 : HasDerivAt (fun x : ℝ => q * ((x : ℂ) - a)) (q * 1) t := by
      have h3 := (((hasDerivAt_id t).ofReal_comp).sub_const (a : ℂ)).const_mul q
      simpa using h3
    exact h2.mul h5
  have h := hasDerivWithinAt_matrix_of (s := s)
    (hasDerivAt_cexp_mul_sub (I / 2) a t).hasDerivWithinAt h1.hasDerivWithinAt
    (hasDerivWithinAt_const t s (0 : ℂ))
    (hasDerivAt_cexp_mul_sub (-(I / 2)) a t).hasDerivWithinAt
  have h4 : exp (t * I) * exp (-(I / 2) * ((t : ℂ) - a)) = exp (I / 2 * ((t : ℂ) + a)) := by
    rw [← exp_add]
    congr 1
    ring
  have e : parabolicCoeff q (Knot.unknot.toSphere 0 t) * parabolicHol q a t =
      !![I / 2 * exp (I / 2 * ((t : ℂ) - a)), q * 1 * exp (I / 2 * ((t : ℂ) + a)) +
        q * ((t : ℂ) - a) * (I / 2 * exp (I / 2 * ((t : ℂ) + a)));
        0, -(I / 2) * exp (-(I / 2) * ((t : ℂ) - a))] := by
    rw [parabolicCoeff_unknot, parabolicHol]
    set e₁ := exp (I / 2 * ((t : ℂ) - a))
    set e₂ := exp (I / 2 * ((t : ℂ) + a))
    set e₃ := exp (-(I / 2) * ((t : ℂ) - a))
    set e₄ := exp (t * I)
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination q * h4
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact h

/-- The holonomy on `[a, b]` along the great circle of the one-form
`(x₀ dx₁ - x₁ dx₀) F`, where `F` is the matrix `parabolicCoeff q`. -/
theorem isHolonomy_circleForm_parabolic (q : ℂ) {a b : ℝ} (hab : a < b) :
    Manifold.IsHolonomy (𝓡 3) (circleForm (parabolicCoeff q)) a b (Knot.unknot.toSphere 0)
      (parabolicHol q a) :=
  isHolonomy_circleForm_unknot hab (fun _ _ => trace_parabolicCoeff q _) (parabolicHol_self q a)
    fun t _ => hasDerivWithinAt_parabolicHol q a t _

/-- The value of `diagHol z a` after the time `d`. -/
theorem diagHol_add (z : ℂ) (a d : ℝ) : diagHol z a (a + d) = diagSL (z * d) := by
  rw [coe_diagSL, diagHol]
  have h1 : (((a + d : ℝ) : ℂ) - a) = d := by push_cast; ring
  rw [h1, neg_mul]

/-- The value of `parabolicHol q a` after one period. -/
theorem parabolicHol_add_two_pi (q : ℂ) (a : ℝ) :
    parabolicHol q a (a + 2 * π) = negUnipotentSL (-(2 * π * q * exp (a * I))) := by
  rw [coe_negUnipotentSL, parabolicHol]
  have h1 : I / 2 * ((((a + 2 * π : ℝ)) : ℂ) - a) = π * I := by push_cast; ring
  have h2 : -(I / 2) * ((((a + 2 * π : ℝ)) : ℂ) - a) = -(π * I) := by push_cast; ring
  have h3 : I / 2 * ((((a + 2 * π : ℝ)) : ℂ) + a) = a * I + π * I := by push_cast; ring
  have h4 : (((a + 2 * π : ℝ)) : ℂ) - a = 2 * π := by push_cast; ring
  rw [h1, h2, h3, h4, exp_add, exp_neg, exp_pi_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-! #### The negative of the connection with parabolic holonomy -/

/-- The negative of the one-form `(x₀ dx₁ - x₁ dx₀) F` is the one-form of `-F`. -/
theorem neg_circleForm
    (F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ) :
    (fun x => -circleForm F x) = circleForm fun x => -F x := by
  funext x
  ext v : 1
  have h : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), -(r • M) = r • -M := fun r M =>
    (smul_neg r M).symm
  exact h _ _

/-- The upper triangular matrix with the diagonal entries `exp (-i t / 2)`, `exp (i t / 2)` and
the upper entry `(q i / 2) (exp (3 i t / 2) - exp (-i t / 2))`. -/
noncomputable def negParabolicHol (q : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(I / 2) * t), q * I / 2 * (exp (3 * I / 2 * t) - exp (-(I / 2) * t));
    0, exp (I / 2 * t)]

/-- At time `0` the map `negParabolicHol q` is the identity matrix. -/
theorem negParabolicHol_zero (q : ℂ) : negParabolicHol q 0 = 1 := by
  simp [negParabolicHol, Matrix.one_fin_two]

/-- The map `negParabolicHol q` solves `U' = -parabolicCoeff q * U` on the great circle. -/
theorem hasDerivWithinAt_negParabolicHol (q : ℂ) (t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (negParabolicHol q)
      (-parabolicCoeff q (Knot.unknot.toSphere 0 t) * negParabolicHol q t) s t := by
  have hexp : ∀ z : ℂ, HasDerivAt (fun x : ℝ => exp (z * x)) (z * exp (z * t)) t := fun z => by
    simpa using hasDerivAt_cexp_mul_sub z 0 t
  have h1 : HasDerivAt (fun x : ℝ => q * I / 2 * (exp (3 * I / 2 * x) - exp (-(I / 2) * x)))
      (q * I / 2 * (3 * I / 2 * exp (3 * I / 2 * t) - -(I / 2) * exp (-(I / 2) * t))) t :=
    ((hexp (3 * I / 2)).sub (hexp (-(I / 2)))).const_mul _
  have h := hasDerivWithinAt_matrix_of (s := s) (hexp (-(I / 2))).hasDerivWithinAt
    h1.hasDerivWithinAt (hasDerivWithinAt_const t s (0 : ℂ)) (hexp (I / 2)).hasDerivWithinAt
  have h4 : exp (t * I) * exp (I / 2 * t) = exp (3 * I / 2 * t) := by
    rw [← exp_add]
    congr 1
    ring
  have e : -parabolicCoeff q (Knot.unknot.toSphere 0 t) * negParabolicHol q t =
      !![-(I / 2) * exp (-(I / 2) * t),
        q * I / 2 * (3 * I / 2 * exp (3 * I / 2 * t) - -(I / 2) * exp (-(I / 2) * t));
        0, I / 2 * exp (I / 2 * t)] := by
    rw [parabolicCoeff_unknot, negParabolicHol]
    set e₁ := exp (-(I / 2) * t)
    set e₂ := exp (3 * I / 2 * t)
    set e₃ := exp (I / 2 * t)
    set e₄ := exp (t * I)
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-q) * h4 + (-q * e₂) * I_sq
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact h

/-- The holonomy on `[0, b]` along the great circle of the negative of the one-form
`(x₀ dx₁ - x₁ dx₀) F`, where `F` is the matrix `parabolicCoeff q`. -/
theorem isHolonomy_neg_circleForm_parabolic (q : ℂ) {b : ℝ} (hb : 0 < b) :
    Manifold.IsHolonomy (𝓡 3) (fun x => -circleForm (parabolicCoeff q) x) 0 b
      (Knot.unknot.toSphere 0) (negParabolicHol q) := by
  rw [neg_circleForm]
  exact isHolonomy_circleForm_unknot hb
    (fun _ _ => by rw [Matrix.trace_neg, trace_parabolicCoeff, neg_zero]) (negParabolicHol_zero q)
    fun t _ => hasDerivWithinAt_negParabolicHol q t _

/-- The value of `negParabolicHol q` after one period is the matrix `-1`. -/
theorem negParabolicHol_two_pi (q : ℂ) :
    negParabolicHol q (2 * π) = negUnipotentSL 0 := by
  rw [coe_negUnipotentSL, negParabolicHol]
  have h1 : -(I / 2) * ((2 * π : ℝ) : ℂ) = -(π * I) := by push_cast; ring
  have h2 : 3 * I / 2 * ((2 * π : ℝ) : ℂ) = π * I + 2 * π * I := by push_cast; ring
  have h3 : I / 2 * ((2 * π : ℝ) : ℂ) = π * I := by push_cast; ring
  rw [h1, h2, h3, exp_add, exp_neg, exp_pi_mul_I, exp_two_pi_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Circle

end ChernSimons
