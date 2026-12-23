/-
The parallels of two transversal branches of plane curves cross exactly once near the crossing.
-/
import Canon.Lemmas.Diagram.Parallel
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The parallels of two transversal branches

Two smooth plane curves `u`, `v` that cross transversally at the parameter `0` have parallels
that, for small levels, cross exactly once near that point, transversally and with the sign of
the crossing of `u` and `v`; along a parallel of `u` the crossings with the parallels of `v` come
in the order of their levels.

## Main results

* `Diagram.exists_parallel_crossing`: the statement above, with windows of any small radius.
-/

open scoped ContDiff NNReal

namespace Diagram

/-- A coordinate of a plane vector is bounded by its norm. -/
private theorem abs_apply_le_norm (a : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |a i| ≤ ‖a‖ := by
  have h := PiLp.norm_apply_le a i
  rwa [Real.norm_eq_abs] at h

/-- The determinant of two plane vectors is bounded by twice the product of their norms. -/
private theorem abs_planeDet_le_two_mul (a b : EuclideanSpace ℝ (Fin 2)) :
    |planeDet a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  have h0 := abs_apply_le_norm a 0
  have h1 := abs_apply_le_norm a 1
  have h2 := abs_apply_le_norm b 0
  have h3 := abs_apply_le_norm b 1
  unfold planeDet
  calc |a 0 * b 1 - a 1 * b 0| ≤ |a 0 * b 1| + |a 1 * b 0| := abs_sub _ _
    _ = |a 0| * |b 1| + |a 1| * |b 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖b‖ := by gcongr
    _ = 2 * ‖a‖ * ‖b‖ := by ring

/-- The norm of a point of `(ℝ × ℝ) × (ℝ × ℝ)` is at most `r` when its four coordinates are. -/
private theorem norm_prod_mk_le {x y s s' r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hs : |s| ≤ r)
    (hs' : |s'| ≤ r) : ‖(((x, y), (s, s')) : (ℝ × ℝ) × (ℝ × ℝ))‖ ≤ r := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨⟨hx, hy⟩, hs, hs'⟩

/-- The norm of a point of `(ℝ × ℝ) × (ℝ × ℝ)` is at most the sum of the absolute values of its
coordinates. -/
private theorem norm_prod_mk_le_sum (a b c d : ℝ) :
    ‖(((a, b), (c, d)) : (ℝ × ℝ) × (ℝ × ℝ))‖ ≤ |a| + |b| + |c| + |d| := by
  refine norm_prod_mk_le ?_ ?_ ?_ ?_ <;>
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

/-- The tangent vector of a parallel curve of a smooth curve depends continuously on the level
and the parameter. -/
private theorem continuous_deriv_parallel {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ ∞ u) : Continuous fun p : ℝ × ℝ => deriv (parallel u p.1) p.2 := by
  have hJ := contDiff_parallel hu
  have heq : (fun p : ℝ × ℝ => deriv (parallel u p.1) p.2) =
      fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => parallel u q.1 q.2) p (0, 1) := by
    funext p
    have hc : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (0, 1) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    have hF : HasFDerivAt (fun q : ℝ × ℝ => parallel u q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => parallel u q.1 q.2) p)
        ((fun t : ℝ => ((p.1, t) : ℝ × ℝ)) p.2) :=
      (hJ.differentiable (by simp) p).hasFDerivAt
    exact (hF.comp_hasDerivAt p.2 hc).deriv
  rw [heq]
  exact (hJ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The difference of the points of two parallels, as a function of the two parameters and the
two levels, is strictly differentiable at the origin, with the partial derivatives `u' 0`,
`-v' 0`, the quarter turn of `u' 0` and minus the quarter turn of `v' 0`. -/
private theorem exists_hasStrictFDerivAt_parallel_sub {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ∃ L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasStrictFDerivAt (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) L 0 ∧
      ∀ a b c d : ℝ, L ((a, b), (c, d)) =
        a • deriv u 0 - b • deriv v 0 + c • quarter (deriv u 0) - d • quarter (deriv v 0) := by
  have hΦ : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) :=
    ((contDiff_parallel hu).comp
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_fst))).sub
    ((contDiff_parallel hv).comp
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)))
  have hL := hΦ.hasStrictFDerivAt (x := 0) (by simp)
  refine ⟨_, hL, ?_⟩
  set L := fderiv ℝ (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) 0 with hLdef
  have hF : ∀ c : ℝ → (ℝ × ℝ) × (ℝ × ℝ), c 0 = 0 →
      HasFDerivAt (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) L (c 0) := by
    intro c hc
    rw [hc]
    exact hL.hasFDerivAt
  have h1 : L ((1, 0), (0, 0)) = deriv u 0 := by
    have hc : HasDerivAt (fun t : ℝ => (((t, (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ)))
        ((1, 0), (0, 0)) 0 :=
      HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))) (hasDerivAt_const (0 : ℝ) ((0, 0) : ℝ × ℝ))
    have h := (hF _ rfl).comp_hasDerivAt 0 hc
    have hfun : ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) ∘
        fun t : ℝ => (((t, (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ))) =
        fun t : ℝ => u t - v 0 := by
      funext t
      simp
    rw [hfun] at h
    have h' : HasDerivAt (fun t : ℝ => u t - v 0) (deriv u 0) 0 := by
      exact (hu.differentiable (by simp) 0).hasDerivAt.sub_const _
    exact h.unique h'
  have h2 : L ((0, 1), (0, 0)) = -deriv v 0 := by
    have hc : HasDerivAt (fun t : ℝ => ((((0 : ℝ), t), ((0 : ℝ), (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ)))
        ((0, 1), (0, 0)) 0 :=
      HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        (hasDerivAt_id (0 : ℝ))) (hasDerivAt_const (0 : ℝ) ((0, 0) : ℝ × ℝ))
    have h := (hF _ rfl).comp_hasDerivAt 0 hc
    have hfun : ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) ∘
        fun t : ℝ => ((((0 : ℝ), t), ((0 : ℝ), (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ))) =
        fun t : ℝ => u 0 - v t := by
      funext t
      simp
    rw [hfun] at h
    have h' : HasDerivAt (fun t : ℝ => u 0 - v t) (-deriv v 0) 0 := by
      exact (hv.differentiable (by simp) 0).hasDerivAt.const_sub _
    exact h.unique h'
  have h3 : L ((0, 0), (1, 0)) = quarter (deriv u 0) := by
    have hc : HasDerivAt (fun t : ℝ => ((((0 : ℝ), (0 : ℝ)), (t, (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ)))
        ((0, 0), (1, 0)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) ((0, 0) : ℝ × ℝ))
        (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have h := (hF _ rfl).comp_hasDerivAt 0 hc
    have hfun : ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) ∘
        fun t : ℝ => ((((0 : ℝ), (0 : ℝ)), (t, (0 : ℝ))) : (ℝ × ℝ) × (ℝ × ℝ))) =
        fun t : ℝ => u 0 + t • quarter (deriv u 0) - v 0 := by
      funext t
      simp [parallel]
    rw [hfun] at h
    have h' : HasDerivAt (fun t : ℝ => u 0 + t • quarter (deriv u 0) - v 0)
        (quarter (deriv u 0)) 0 := by
      have h'' := (((hasDerivAt_id (0 : ℝ)).smul_const (quarter (deriv u 0))).const_add
        (u 0)).sub_const (v 0)
      simpa using h''
    exact h.unique h'
  have h4 : L ((0, 0), (0, 1)) = -quarter (deriv v 0) := by
    have hc : HasDerivAt (fun t : ℝ => ((((0 : ℝ), (0 : ℝ)), ((0 : ℝ), t)) : (ℝ × ℝ) × (ℝ × ℝ)))
        ((0, 0), (0, 1)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) ((0, 0) : ℝ × ℝ))
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id (0 : ℝ)))
    have h := (hF _ rfl).comp_hasDerivAt 0 hc
    have hfun : ((fun w : (ℝ × ℝ) × (ℝ × ℝ) => parallel u w.2.1 w.1.1 - parallel v w.2.2 w.1.2) ∘
        fun t : ℝ => ((((0 : ℝ), (0 : ℝ)), ((0 : ℝ), t)) : (ℝ × ℝ) × (ℝ × ℝ))) =
        fun t : ℝ => u 0 - (v 0 + t • quarter (deriv v 0)) := by
      funext t
      simp [parallel]
    rw [hfun] at h
    have h' : HasDerivAt (fun t : ℝ => u 0 - (v 0 + t • quarter (deriv v 0)))
        (-quarter (deriv v 0)) 0 := by
      have h'' := (((hasDerivAt_id (0 : ℝ)).smul_const (quarter (deriv v 0))).const_add
        (v 0)).const_sub (u 0)
      simpa using h''
    exact h.unique h'
  intro a b c d
  have hsplit : (((a, b), (c, d)) : (ℝ × ℝ) × (ℝ × ℝ)) =
      a • ((1, 0), (0, 0)) + b • ((0, 1), (0, 0)) + c • ((0, 0), (1, 0)) +
        d • ((0, 0), (0, 1)) := by
    simp
  rw [hsplit, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2, h3, h4,
    smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Cramer's rule in the plane: a vector `p` is the combination of two vectors `U`, `V` with
nonzero determinant whose coefficients are quotients of determinants. -/
private theorem planeDet_div_smul_sub_eq {U V : EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    (hD : D = planeDet U V) (hd : D ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    (planeDet p V / D) • U - (-planeDet U p / D) • V = p := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div_same, div_eq_iff hd, hD]
    simp only [planeDet]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div_same, div_eq_iff hd, hD]
    simp only [planeDet]
    ring

/-- The linear algebra of a transversal crossing: for plane vectors `U`, `V` with nonzero
determinant there is a constant `c > 0` such that, whenever the vector
`a • U - b • V - d • quarter V` has norm at most `c (|a| + |b| + |d|)` and `d ≥ 0`, then
`a = b = 0` if `d = 0`, and `a` has the sign opposite to the determinant if `d > 0`. -/
private theorem exists_pos_forall_of_planeDet_ne_zero {U V : EuclideanSpace ℝ (Fin 2)}
    (hd : planeDet U V ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ 4 * c * (‖U‖ + ‖V‖ + 1) ≤ |planeDet U V| ∧ ∀ a b d : ℝ,
      ‖a • U - b • V - d • quarter V‖ ≤ c * (|a| + |b| + |d|) → 0 ≤ d →
        (d = 0 → a = 0 ∧ b = 0) ∧ (0 < d → a * planeDet U V < 0) := by
  obtain ⟨D, hD⟩ : ∃ D, D = planeDet U V := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖U‖ + ‖V‖ + 1 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = V 0 ^ 2 + V 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨ip, hip⟩ : ∃ ip, ip = U 0 * V 0 + U 1 * V 1 := ⟨_, rfl⟩
  rw [← hD, ← hM]
  have hd' : D ≠ 0 := by rw [hD]; exact hd
  have hM1 : 1 ≤ M := by
    have := norm_nonneg U
    have := norm_nonneg V
    linarith
  have hUV : ‖U‖ + ‖V‖ ≤ M := by linarith
  have hVM : ‖V‖ ≤ M := by linarith [norm_nonneg U]
  have hDabs : 0 < |D| := abs_pos.mpr hd'
  have hn₂pos : 0 < n₂ := by
    by_contra hcon
    have h0 : V 0 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
    have h1 : V 1 = 0 := by nlinarith [sq_nonneg (V 0), sq_nonneg (V 1)]
    exact hd (by simp [planeDet, h0, h1])
  obtain ⟨K, hK⟩ : ∃ K, K = (2 * (n₂ + |ip|) + 2 * |D|) / |D| := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hKD : K * |D| = 2 * (n₂ + |ip|) + 2 * |D| := by rw [hK]; field_simp
  obtain ⟨c, hc⟩ : ∃ c, c = min (|D| / (4 * M)) (n₂ / (4 * K * M)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcM : 4 * c * M ≤ |D| := by
    calc 4 * c * M ≤ 4 * (|D| / (4 * M)) * M := by
          rw [hc]
          gcongr
          exact min_le_left _ _
      _ = |D| := by field_simp
  have hcK : 4 * c * K * M ≤ n₂ := by
    calc 4 * c * K * M ≤ 4 * (n₂ / (4 * K * M)) * K * M := by
          rw [hc]
          gcongr
          exact min_le_right _ _
      _ = n₂ := by field_simp
  refine ⟨c, hc0, hcM, fun a b d hP hd0 => ?_⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = a • U - b • V - d • quarter V := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = |a| + |b| + |d| := ⟨_, rfl⟩
  rw [← hPdef, ← hm] at hP
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have e1 : planeDet P V = a * D + d * n₂ := by
    simp only [hPdef, hD, hn₂, planeDet, quarter_apply_zero, quarter_apply_one, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : planeDet U P = -(b * D + d * ip) := by
    simp only [hPdef, hD, hip, planeDet, quarter_apply_zero, quarter_apply_one, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have b1 : |a * D + d * n₂| ≤ 2 * (c * m) * ‖V‖ := by
    rw [← e1]
    calc |planeDet P V| ≤ 2 * ‖P‖ * ‖V‖ := abs_planeDet_le_two_mul P V
      _ ≤ 2 * (c * m) * ‖V‖ := by gcongr
  have b2 : |b * D + d * ip| ≤ 2 * (c * m) * ‖U‖ := by
    rw [← abs_neg, ← e2]
    calc |planeDet U P| ≤ 2 * ‖U‖ * ‖P‖ := abs_planeDet_le_two_mul U P
      _ ≤ 2 * ‖U‖ * (c * m) := by gcongr
      _ = 2 * (c * m) * ‖U‖ := by ring
  have a1 : |a| * |D| ≤ |a * D + d * n₂| + |d| * n₂ := by
    have h : a * D = (a * D + d * n₂) - d * n₂ := by ring
    calc |a| * |D| = |a * D| := (abs_mul a D).symm
      _ = |(a * D + d * n₂) - d * n₂| := by rw [← h]
      _ ≤ |a * D + d * n₂| + |d * n₂| := abs_sub _ _
      _ = |a * D + d * n₂| + |d| * n₂ := by rw [abs_mul, abs_of_pos hn₂pos]
  have a2 : |b| * |D| ≤ |b * D + d * ip| + |d| * |ip| := by
    have h : b * D = (b * D + d * ip) - d * ip := by ring
    calc |b| * |D| = |b * D| := (abs_mul b D).symm
      _ = |(b * D + d * ip) - d * ip| := by rw [← h]
      _ ≤ |b * D + d * ip| + |d * ip| := abs_sub _ _
      _ = |b * D + d * ip| + |d| * |ip| := by rw [abs_mul]
  have hcm0 : 0 ≤ c * m := mul_nonneg hc0.le hm0
  have hcmM : 2 * (c * m) * (‖U‖ + ‖V‖) ≤ m * |D| / 2 := by
    have h1 : 2 * (c * m) * (‖U‖ + ‖V‖) ≤ 2 * (c * m) * M := by gcongr
    have h2 : m * (4 * c * M) ≤ m * |D| := mul_le_mul_of_nonneg_left hcM hm0
    nlinarith
  have hmD : m * |D| = (|a| + |b|) * |D| + |d| * |D| := by rw [hm]; ring
  have main : (|a| + |b|) * |D| ≤ |d| * |D| + 2 * (|d| * (n₂ + |ip|)) := by
    have hsum : (|a| + |b|) * |D| ≤ 2 * (c * m) * (‖U‖ + ‖V‖) + |d| * (n₂ + |ip|) := by
      nlinarith
    linarith
  constructor
  · intro hd00
    rw [hd00] at main
    simp only [abs_zero, zero_mul, mul_zero, add_zero] at main
    have hab : |a| + |b| ≤ 0 := by
      by_contra h
      have h' : 0 < |a| + |b| := lt_of_not_ge h
      have := mul_pos h' hDabs
      linarith
    have ha : |a| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
    have hb : |b| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
    exact ⟨abs_eq_zero.mp ha, abs_eq_zero.mp hb⟩
  · intro hdpos
    have hdabs : |d| = d := abs_of_pos hdpos
    rw [hdabs] at main hmD
    have hmK : m ≤ K * d := by
      have h : m * |D| ≤ K * d * |D| := by
        have h' : K * d * |D| = d * (2 * (n₂ + |ip|) + 2 * |D|) := by rw [← hKD]; ring
        rw [h', hmD]
        nlinarith
      exact le_of_mul_le_mul_right h hDabs
    have hfin : a * D + d * n₂ ≤ d * n₂ / 2 := by
      calc a * D + d * n₂ ≤ |a * D + d * n₂| := le_abs_self _
        _ ≤ 2 * (c * m) * ‖V‖ := b1
        _ ≤ 2 * (c * (K * d)) * M := by gcongr
        _ = d * (4 * c * K * M) / 2 := by ring
        _ ≤ d * n₂ / 2 := by gcongr
    have := mul_pos hdpos hn₂pos
    linarith

/-- **The parallels of two transversal branches.**  Let the smooth plane curves `u` and `v` cross
transversally at the parameter `0`.  For every small radius `δ` there is a bound `ε` such that for
levels `|s|, |s'| ≤ ε` the parallel of `u` at the level `s` and the parallel of `v` at the level
`s'` meet at exactly one pair of parameters of absolute value less than `δ`; the tangent vectors
of two such parallels at parameters of the window form a pair of the same sign as the tangent
vectors of `u` and `v` at `0`; and on the parallel of `u` the parameter of the crossing with the
parallel of `v` at the level `s'` decreases in `s'` when `v' 0` points to the left of `u' 0` and
increases otherwise. -/
theorem exists_parallel_crossing {u v : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (h0 : u 0 = v 0) (hd : planeDet (deriv u 0) (deriv v 0) ≠ 0) :
    ∃ δ₁ > 0, ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ ε > 0, ∀ s s', |s| ≤ ε → |s'| ≤ ε →
      (∃! q : ℝ × ℝ, |q.1| < δ ∧ |q.2| < δ ∧ parallel u s q.1 = parallel v s' q.2) ∧
      (∀ x y, |x| < δ → |y| < δ →
        0 < planeDet (deriv (parallel u s) x) (deriv (parallel v s') y) *
          planeDet (deriv u 0) (deriv v 0)) ∧
      ∀ s₂ x₁ y₁ x₂ y₂, |s₂| ≤ ε → |x₁| < δ → |y₁| < δ → |x₂| < δ → |y₂| < δ →
        parallel u s x₁ = parallel v s' y₁ → parallel u s x₂ = parallel v s₂ y₂ → s' < s₂ →
        0 < (x₁ - x₂) * planeDet (deriv u 0) (deriv v 0) := by
  obtain ⟨L, hL, hLv⟩ := exists_hasStrictFDerivAt_parallel_sub hu hv
  obtain ⟨c, hc0, hcM, hkey⟩ := exists_pos_forall_of_planeDet_ne_zero hd
  obtain ⟨cn, hcn⟩ : ∃ cn : ℝ≥0, (cn : ℝ) = c := ⟨⟨c, hc0.le⟩, rfl⟩
  have hcn0 : 0 < cn := by
    rw [← NNReal.coe_pos, hcn]
    exact hc0
  obtain ⟨W, hW, happ⟩ := hL.approximates_deriv_on_nhds (c := cn) (Or.inr hcn0)
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  -- two zeros of the difference in the box
  have hzero : ∀ x₁ y₁ x₂ y₂ s σ₁ σ₂ : ℝ, |x₁| ≤ r₁ → |y₁| ≤ r₁ → |x₂| ≤ r₁ → |y₂| ≤ r₁ →
      |s| ≤ r₁ → |σ₁| ≤ r₁ → |σ₂| ≤ r₁ → parallel u s x₁ = parallel v σ₁ y₁ →
      parallel u s x₂ = parallel v σ₂ y₂ →
      ‖(x₂ - x₁) • deriv u 0 - (y₂ - y₁) • deriv v 0 - (σ₂ - σ₁) • quarter (deriv v 0)‖ ≤
        c * (|x₂ - x₁| + |y₂ - y₁| + |σ₂ - σ₁|) := by
    intro x₁ y₁ x₂ y₂ s σ₁ σ₂ hx₁ hy₁ hx₂ hy₂ hs hσ₁ hσ₂ e₁ e₂
    have hw₁ : (((x₁, y₁), (s, σ₁)) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ W :=
      hr₁W (mem_closedBall_zero_iff.mpr (norm_prod_mk_le hx₁ hy₁ hs hσ₁))
    have hw₂ : (((x₂, y₂), (s, σ₂)) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ W :=
      hr₁W (mem_closedBall_zero_iff.mpr (norm_prod_mk_le hx₂ hy₂ hs hσ₂))
    have h := happ _ hw₂ _ hw₁
    simp only [e₁, e₂, sub_self, Prod.mk_sub_mk, zero_sub, norm_neg, hLv, zero_smul,
      add_zero, hcn] at h
    have hn := norm_prod_mk_le_sum (x₂ - x₁) (y₂ - y₁) 0 (σ₂ - σ₁)
    rw [abs_zero, add_zero] at hn
    exact h.trans (mul_le_mul_of_nonneg_left hn hc0.le)
  -- the sign of the determinant of the tangent vectors
  have hcont : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      planeDet (deriv (parallel u w.2.1) w.1.1) (deriv (parallel v w.2.2) w.1.2) *
        planeDet (deriv u 0) (deriv v 0) := by
    have hgu : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => deriv (parallel u w.2.1) w.1.1 :=
      (continuous_deriv_parallel hu).comp
        ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))
    have hgv : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) => deriv (parallel v w.2.2) w.1.2 :=
      (continuous_deriv_parallel hv).comp
        ((continuous_snd.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
    have h0' : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := PiLp.continuous_apply 2 _ 0
    have h1' : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
    unfold planeDet
    exact (((h0'.comp hgu).mul (h1'.comp hgv)).sub ((h1'.comp hgu).mul (h0'.comp hgv))).mul
      continuous_const
  obtain ⟨r₂, hr₂, hr₂pos⟩ : ∃ r₂ > 0, ∀ w : (ℝ × ℝ) × (ℝ × ℝ), ‖w‖ ≤ r₂ →
      0 < planeDet (deriv (parallel u w.2.1) w.1.1) (deriv (parallel v w.2.2) w.1.2) *
        planeDet (deriv u 0) (deriv v 0) := by
    have hopen : IsOpen {w : (ℝ × ℝ) × (ℝ × ℝ) |
        0 < planeDet (deriv (parallel u w.2.1) w.1.1) (deriv (parallel v w.2.2) w.1.2) *
          planeDet (deriv u 0) (deriv v 0)} := isOpen_lt continuous_const hcont
    have hmem : (0 : (ℝ × ℝ) × (ℝ × ℝ)) ∈ {w : (ℝ × ℝ) × (ℝ × ℝ) |
        0 < planeDet (deriv (parallel u w.2.1) w.1.1) (deriv (parallel v w.2.2) w.1.2) *
          planeDet (deriv u 0) (deriv v 0)} := by
      have eu : parallel u 0 = u := funext (parallel_zero u)
      have ev : parallel v 0 = v := funext (parallel_zero v)
      show 0 < planeDet (deriv (parallel u 0) 0) (deriv (parallel v 0) 0) *
        planeDet (deriv u 0) (deriv v 0)
      rw [eu, ev]
      exact mul_self_pos.mpr hd
    obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
    exact ⟨r, hr, fun w hw => hrsub (mem_closedBall_zero_iff.mpr hw)⟩
  -- the constants
  obtain ⟨D, hD⟩ : ∃ D, D = planeDet (deriv u 0) (deriv v 0) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖deriv u 0‖ + ‖deriv v 0‖ + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ‖quarter (deriv u 0)‖ + ‖quarter (deriv v 0)‖ + 1 := ⟨_, rfl⟩
  rw [← hD] at hd hcM hkey hr₂pos ⊢
  rw [← hM] at hcM
  have hM1 : 1 ≤ M := by
    have := norm_nonneg (deriv u 0)
    have := norm_nonneg (deriv v 0)
    linarith
  have hN1 : 1 ≤ N := by
    have := norm_nonneg (quarter (deriv u 0))
    have := norm_nonneg (quarter (deriv v 0))
    linarith
  have hDabs : 0 < |D| := abs_pos.mpr hd
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun δ hδ hδle => ?_⟩
  have hδr₁ : δ ≤ r₁ := hδle.trans (min_le_left _ _)
  have hδr₂ : δ ≤ r₂ := hδle.trans (min_le_right _ _)
  refine ⟨min δ (|D| * δ / (8 * M * N)), lt_min hδ (by positivity), fun s s' hs hs' => ?_⟩
  have hsδ : |s| ≤ δ := hs.trans (min_le_left _ _)
  have hs'δ : |s'| ≤ δ := hs'.trans (min_le_left _ _)
  have hzero' : ∀ x₁ y₁ x₂ y₂ σ₂ : ℝ, |x₁| < δ → |y₁| < δ → |x₂| < δ → |y₂| < δ → |σ₂| ≤ δ →
      parallel u s x₁ = parallel v s' y₁ → parallel u s x₂ = parallel v σ₂ y₂ →
      ‖(x₂ - x₁) • deriv u 0 - (y₂ - y₁) • deriv v 0 - (σ₂ - s') • quarter (deriv v 0)‖ ≤
        c * (|x₂ - x₁| + |y₂ - y₁| + |σ₂ - s'|) :=
    fun x₁ y₁ x₂ y₂ σ₂ hx₁ hy₁ hx₂ hy₂ hσ₂ e₁ e₂ =>
      hzero x₁ y₁ x₂ y₂ s s' σ₂ (hx₁.le.trans hδr₁) (hy₁.le.trans hδr₁) (hx₂.le.trans hδr₁)
        (hy₂.le.trans hδr₁) (hsδ.trans hδr₁) (hs'δ.trans hδr₁) (hσ₂.trans hδr₁) e₁ e₂
  refine ⟨?_, ?_, ?_⟩
  · -- existence
    have hex : ∃ q : ℝ × ℝ, |q.1| < δ ∧ |q.2| < δ ∧ parallel u s q.1 = parallel v s' q.2 := by
      have hA : ∀ a b : ℝ, L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) (a, b) =
          a • deriv u 0 - b • deriv v 0 := by
        intro a b
        have h := hLv a b 0 0
        simp only [zero_smul, add_zero, sub_zero] at h
        exact h
      have hf : ApproximatesLinearOn (fun q : ℝ × ℝ => parallel u s q.1 - parallel v s' q.2)
          (L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))) (Metric.closedBall 0 r₁) cn := by
        intro q hq q' hq'
        have hss : ‖((s, s') : ℝ × ℝ)‖ ≤ r₁ := by
          rw [Prod.norm_def]
          exact max_le (hsδ.trans hδr₁) (hs'δ.trans hδr₁)
        have hw : ((q, (s, s')) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ W :=
          hr₁W (mem_closedBall_zero_iff.mpr (by
            rw [Prod.norm_def]
            exact max_le (mem_closedBall_zero_iff.mp hq) hss))
        have hw' : ((q', (s, s')) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ W :=
          hr₁W (mem_closedBall_zero_iff.mpr (by
            rw [Prod.norm_def]
            exact max_le (mem_closedBall_zero_iff.mp hq') hss))
        have h := happ _ hw _ hw'
        have e : ((q, (s, s')) : (ℝ × ℝ) × (ℝ × ℝ)) - (q', (s, s')) = (q - q', 0) := by
          rw [Prod.mk_sub_mk, sub_self]
        have en : ‖((q - q', 0) : (ℝ × ℝ) × (ℝ × ℝ))‖ = ‖q - q'‖ := by
          rw [Prod.norm_def, norm_zero]
          exact max_eq_left (norm_nonneg _)
        rw [e, en] at h
        exact h
      obtain ⟨Nn, hNn⟩ : ∃ Nn : ℝ≥0, (Nn : ℝ) = 2 * M / |D| :=
        ⟨⟨2 * M / |D|, by positivity⟩, rfl⟩
      have hbound : ∀ p : EuclideanSpace ℝ (Fin 2),
          ‖((planeDet p (deriv v 0) / D, -planeDet (deriv u 0) p / D) : ℝ × ℝ)‖ ≤ Nn * ‖p‖ := by
        intro p
        have h1 := abs_planeDet_le_two_mul p (deriv v 0)
        have h2 := abs_planeDet_le_two_mul (deriv u 0) p
        have hp := norm_nonneg p
        have hV : ‖deriv v 0‖ ≤ M := by linarith [norm_nonneg (deriv u 0)]
        have hU : ‖deriv u 0‖ ≤ M := by linarith [norm_nonneg (deriv v 0)]
        have e : 2 * M / |D| * ‖p‖ * |D| = 2 * M * ‖p‖ := by field_simp
        rw [Prod.norm_def, hNn, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_neg,
          max_le_iff, div_le_iff₀ hDabs, div_le_iff₀ hDabs, e]
        constructor
        · calc |planeDet p (deriv v 0)| ≤ 2 * ‖p‖ * ‖deriv v 0‖ := h1
            _ ≤ 2 * ‖p‖ * M := by gcongr
            _ = 2 * M * ‖p‖ := by ring
        · calc |planeDet (deriv u 0) p| ≤ 2 * ‖deriv u 0‖ * ‖p‖ := h2
            _ ≤ 2 * M * ‖p‖ := by gcongr
      have hright : ∀ p : EuclideanSpace ℝ (Fin 2),
          L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))
            (planeDet p (deriv v 0) / D, -planeDet (deriv u 0) p / D) = p :=
        fun p => by rw [hA, planeDet_div_smul_sub_eq hD hd]
      have hsurj := hf.surjOn_closedBall_of_nonlinearRightInverse
        { toFun := fun p => (planeDet p (deriv v 0) / D, -planeDet (deriv u 0) p / D)
          nnnorm := Nn
          bound' := hbound
          right_inv' := hright }
        (ε := δ / 2) (b := 0) (by positivity)
        (Metric.closedBall_subset_closedBall (by linarith))
      have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall
          ((fun q : ℝ × ℝ => parallel u s q.1 - parallel v s' q.2) 0)
          (((Nn : ℝ)⁻¹ - (cn : ℝ)) * (δ / 2)) := by
        rw [Metric.mem_closedBall, dist_comm, dist_zero_right, hNn, hcn]
        have hval : (fun q : ℝ × ℝ => parallel u s q.1 - parallel v s' q.2) 0 =
            s • quarter (deriv u 0) - s' • quarter (deriv v 0) := by
          show parallel u s 0 - parallel v s' 0 = _
          rw [parallel, parallel, h0]
          abel
        rw [hval]
        have hε : |D| * δ / (8 * M * N) * N = |D| * δ / (8 * M) := by field_simp
        have hsN : |s| ≤ |D| * δ / (8 * M * N) := hs.trans (min_le_right _ _)
        have hs'N : |s'| ≤ |D| * δ / (8 * M * N) := hs'.trans (min_le_right _ _)
        have hinv : (2 * M / |D|)⁻¹ = |D| / (2 * M) := by rw [inv_div]
        have hc4 : c ≤ |D| / (4 * M) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hnu := norm_nonneg (quarter (deriv u 0))
        have hnv := norm_nonneg (quarter (deriv v 0))
        calc ‖s • quarter (deriv u 0) - s' • quarter (deriv v 0)‖
            ≤ ‖s • quarter (deriv u 0)‖ + ‖s' • quarter (deriv v 0)‖ := norm_sub_le _ _
          _ = |s| * ‖quarter (deriv u 0)‖ + |s'| * ‖quarter (deriv v 0)‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ |D| * δ / (8 * M * N) * ‖quarter (deriv u 0)‖ +
              |D| * δ / (8 * M * N) * ‖quarter (deriv v 0)‖ := by gcongr
          _ ≤ |D| * δ / (8 * M * N) * N := by
              have hpos : 0 ≤ |D| * δ / (8 * M * N) := by positivity
              nlinarith
          _ = |D| * δ / (8 * M) := hε
          _ = (|D| / (2 * M) - |D| / (4 * M)) * (δ / 2) := by field_simp; ring
          _ ≤ ((2 * M / |D|)⁻¹ - c) * (δ / 2) := by
              rw [hinv]
              gcongr
      obtain ⟨q, hq, hq0⟩ := hsurj hmem
      have hqn : ‖q‖ ≤ δ / 2 := mem_closedBall_zero_iff.mp hq
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hqn
      exact ⟨q, by linarith [hqn.1], by linarith [hqn.2], sub_eq_zero.mp hq0⟩
    obtain ⟨q, hq1, hq2, hq⟩ := hex
    refine ⟨q, ⟨hq1, hq2, hq⟩, ?_⟩
    rintro q' ⟨hq'1, hq'2, hq'⟩
    have h := hzero' q.1 q.2 q'.1 q'.2 s' hq1 hq2 hq'1 hq'2 hs'δ hq hq'
    have h2 := (hkey _ _ _ h (by rw [sub_self])).1 (sub_self s')
    exact Prod.ext (sub_eq_zero.mp h2.1) (sub_eq_zero.mp h2.2)
  · intro x y hx hy
    exact hr₂pos ((x, y), (s, s')) (norm_prod_mk_le (hx.le.trans hδr₂) (hy.le.trans hδr₂)
      (hsδ.trans hδr₂) (hs'δ.trans hδr₂))
  · intro s₂ x₁ y₁ x₂ y₂ hs₂ hx₁ hy₁ hx₂ hy₂ e₁ e₂ hlt
    have hs₂δ : |s₂| ≤ δ := hs₂.trans (min_le_left _ _)
    have h := hzero' x₁ y₁ x₂ y₂ s₂ hx₁ hy₁ hx₂ hy₂ hs₂δ e₁ e₂
    have h2 := (hkey _ _ _ h (by linarith)).2 (by linarith)
    have h3 : (x₁ - x₂) * D = -((x₂ - x₁) * D) := by ring
    rw [h3]
    linarith

end Diagram
