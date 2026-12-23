/-
A periodic map of the plane that covers a large square twice near each lattice point.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs

/-!
# A periodic map of the plane with a fold round each lattice point

The piecewise-linear map `plugMap p n` of the plane is periodic under `ℤ²` and zero off small
squares round the lattice points. On the square of size `1/10` round the origin it is multiplication
by `p + n`. The ring between the squares of size `1/10` and `1/5` is turned inside out, and carried
homeomorphically onto the ring between the squares of size `p/5` and `(p + n)/10`. In the rest of
the cell the values are small.

## Main definitions

* `KirbySiebenmann.plugMap p n`.
* `KirbySiebenmann.plugRing`: its restriction to the ring.

## Main results

* `KirbySiebenmann.norm_plugMap_or_exists_isGermIso`: where the map is not small, it has local
  inverses, except at the fold, where it is large.
-/

open Set Filter Topology PLTopology

noncomputable section

namespace KirbySiebenmann

/-- The number `x`, cut off at `-N` and `N`. -/
def clip (N x : ℝ) : ℝ := max (-N) (min N x)

/-- One cell of `plugMap`. The vector `(u + v, u - v)` has the length `n min ‖t‖ (1/5 - ‖t‖)`, and a
small multiple of `t` is added to it, which is then bent down to zero. -/
def plugCell (p n : ℝ) (t : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let N := n * max 0 (min ‖t‖ (1 / 5 - ‖t‖))
  let u := clip N (n * ((t 0 + t 1) / 2))
  let v := clip (N - |u|) (n * ((t 0 - t 1) / 2))
  let h := max 0 (2 * (3 / 10 - ‖t‖))
  ![u + v + p * clip h (t 0), u - v + p * clip h (t 1)]

/-- A **periodic map of the plane**, zero off small squares round the lattice points, that covers a
large square twice near each of them. -/
def plugMap (p n : ℝ) (t : Fin 2 → ℝ) : Fin 2 → ℝ := plugCell p n fun i => t i - round (t i)

section Clip

variable {N n p x : ℝ}

private theorem clip_zero (x : ℝ) : clip 0 x = 0 := by
  unfold clip; grind

private theorem clip_of_abs_le (h : |x| ≤ N) : clip N x = x := by
  rw [clip, min_eq_right (le_of_abs_le h), max_eq_right (neg_le_of_abs_le h)]

private theorem clip_of_nonneg (hN : 0 ≤ N) (hx : 0 ≤ x) : clip N x = min N x := by
  unfold clip; grind

private theorem clip_neg (hN : 0 ≤ N) : clip N (-x) = -clip N x := by
  unfold clip; grind

private theorem abs_clip (hN : 0 ≤ N) (x : ℝ) : |clip N x| = min N |x| := by
  unfold clip; grind

private theorem abs_clip_add (hN : 0 ≤ N) (hn : 0 ≤ n) (hp : 0 ≤ p) (x : ℝ) :
    |clip N (n * x) + p * x| = |clip N (n * x)| + p * |x| := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rwa [mul_neg, mul_neg, clip_neg hN, ← neg_add, abs_neg, abs_neg, abs_neg] at this
  have h : 0 ≤ n * x := by positivity
  rw [clip_of_nonneg hN h, abs_of_nonneg (a := x) hx, abs_of_nonneg, abs_of_nonneg]
  all_goals positivity

private theorem abs_sub_clip (hN : 0 ≤ N) (hn : 0 ≤ n) (hn' : n ≤ 1) :
    |x - clip N (n * x)| = |x| - |clip N (n * x)| := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (x := -x) (by linarith)
    rwa [mul_neg, clip_neg hN, neg_sub_neg, ← neg_sub, abs_neg, abs_neg, abs_neg] at this
  have h : 0 ≤ n * x := by positivity
  rw [clip_of_nonneg hN h, abs_of_nonneg (a := x) hx, abs_of_nonneg, abs_of_nonneg (by positivity)]
  exact sub_nonneg.2 ((min_le_right _ _).trans (mul_le_of_le_one_left hx hn'))

private theorem clip_clip_add (hN : 0 ≤ N) (hp : 0 < p) (hn : 0 < n) :
    clip N (n / (n + p) * (clip N (n * x) + p * x)) = clip N (n * x) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (x := -x) (by linarith)
    rw [mul_neg, mul_neg, clip_neg hN, ← neg_add, mul_neg, clip_neg hN] at this
    exact neg_injective this
  have h1 : 0 ≤ n * x := by positivity
  rw [clip_of_nonneg hN h1, clip_of_nonneg hN (by positivity)]
  rcases le_total N (n * x) with h | h
  · rw [min_eq_left h, min_eq_left]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [min_eq_right h, min_eq_right]
    · field_simp
    · refine le_trans (le_of_eq ?_) h
      field_simp

private theorem clip_add (hN : 0 ≤ N) (hp : 0 < p) (hn : 0 < n) (h : N ≤ |n * x|) :
    clip N (clip N (n * x) + p * x) = clip N (n * x) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [mul_neg, abs_neg]) (by linarith)
    rw [mul_neg, mul_neg, clip_neg hN, ← neg_add, clip_neg hN] at this
    exact neg_injective this
  have h1 : 0 ≤ n * x := by positivity
  rw [abs_of_nonneg h1] at h
  rw [clip_of_nonneg hN h1, min_eq_left h, clip_of_nonneg hN (by positivity), min_eq_left]
  exact le_add_of_nonneg_right (by positivity)

private theorem clip_sub_clip (hN : 0 ≤ N) (hp : 0 < p) (hn : 0 < n) :
    clip N (n * ((x - clip N (n / (n + p) * x)) / p)) = clip N (n / (n + p) * x) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (x := -x) (by linarith)
    rw [mul_neg, clip_neg hN, neg_sub_neg, ← neg_sub, neg_div, mul_neg, clip_neg hN] at this
    exact neg_injective this
  rw [clip_of_nonneg hN (x := n / (n + p) * x) (by positivity)]
  rcases le_total N (n / (n + p) * x) with h | h
  · rw [min_eq_left h]
    have h1 : N ≤ n * ((x - N) / p) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
      rw [mul_div_assoc', le_div_iff₀ hp]
      linarith
    rw [clip_of_nonneg hN (hN.trans h1), min_eq_left h1]
  · rw [min_eq_right h, show n * ((x - n / (n + p) * x) / p) = n / (n + p) * x by field_simp; ring,
      clip_of_nonneg hN (by positivity), min_eq_right h]

private theorem clip_sub_clip' (hN : 0 ≤ N) (hp : 0 < p) (hn : 0 < n)
    (h : (n + p) * N ≤ n * |x|) :
    |clip N x| = N ∧ |x - clip N x| = |x| - N ∧
      clip N (n * ((x - clip N x) / p)) = clip N x := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rw [clip_neg hN, neg_sub_neg, ← neg_sub, neg_div, mul_neg, clip_neg hN, abs_neg, abs_neg,
      abs_neg] at this
    exact ⟨this.1, this.2.1, neg_injective this.2.2⟩
  rw [abs_of_nonneg hx] at h
  have h1 : N ≤ x := le_of_mul_le_mul_left (by nlinarith) hn
  have h2 : N ≤ n * ((x - N) / p) := by
    rw [mul_div_assoc', le_div_iff₀ hp]
    linarith
  rw [clip_of_nonneg hN hx, min_eq_left h1, clip_of_nonneg hN (hN.trans h2), min_eq_left h2,
    abs_of_nonneg hN, abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.2 h1)]
  exact ⟨rfl, rfl, rfl⟩

end Clip

section Norm

private theorem norm_eq_max (t : Fin 2 → ℝ) : ‖t‖ = max |t 0| |t 1| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by fin_cases i <;> simp)
    (max_le (norm_le_pi_norm t 0) (norm_le_pi_norm t 1))

private theorem abs_half_add (t : Fin 2 → ℝ) :
    |(t 0 + t 1) / 2| + |(t 0 - t 1) / 2| = ‖t‖ := by
  rw [norm_eq_max]
  grind

private theorem norm_add_sub (u v : ℝ) : ‖![u + v, u - v]‖ = |u| + |v| := by
  rw [norm_eq_max]
  simp
  grind

end Norm

section PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f N : E → ℝ} {s : Set E}

private theorem isPLOn_const_mul (c : ℝ) (hf : IsPLOn f s) : IsPLOn (fun x => c * f x) s :=
  (isPLOn_of_isLinearMap (IsLinearMap.isLinearMap_smul c) univ).comp hf fun _ _ => mem_univ _

private theorem isPLOn_abs (hf : IsPLOn f s) : IsPLOn (fun x => |f x|) s :=
  hf.max (((isPLOn_const 0 s).sub hf).congr fun x _ => (zero_sub (f x)).symm)

private theorem isPLOn_clip (hN : IsPLOn N s) (hf : IsPLOn f s) :
    IsPLOn (fun x => clip (N x) (f x)) s :=
  (((isPLOn_const 0 s).sub hN).congr fun x _ => (zero_sub (N x)).symm).max (hN.min hf)

private theorem isPLOn_norm (s : Set (Fin 2 → ℝ)) : IsPLOn (fun t => ‖t‖) s :=
  ((isPLOn_abs (isPLOn_apply 0 s)).max (isPLOn_abs (isPLOn_apply 1 s))).congr fun t _ =>
    norm_eq_max t

theorem isPLOn_plugCell (p n : ℝ) : IsPLOn (plugCell p n) univ := by
  have h0 : IsPLOn (fun t : Fin 2 → ℝ => ‖t‖) univ := isPLOn_norm _
  have hi (i) : IsPLOn (fun t : Fin 2 → ℝ => t i) univ := isPLOn_apply i _
  have hN : IsPLOn (fun t : Fin 2 → ℝ => n * max 0 (min ‖t‖ (1 / 5 - ‖t‖))) univ :=
    isPLOn_const_mul n ((isPLOn_const 0 _).max (h0.min ((isPLOn_const _ _).sub h0)))
  have hh : IsPLOn (fun t : Fin 2 → ℝ => max 0 (2 * (3 / 10 - ‖t‖))) univ :=
    (isPLOn_const 0 _).max (isPLOn_const_mul 2 ((isPLOn_const _ _).sub h0))
  have hx : IsPLOn (fun t : Fin 2 → ℝ => n * ((t 0 + t 1) / 2)) univ :=
    (isPLOn_const_mul (n / 2) ((hi 0).add (hi 1))).congr fun t _ => by ring
  have hy : IsPLOn (fun t : Fin 2 → ℝ => n * ((t 0 - t 1) / 2)) univ :=
    (isPLOn_const_mul (n / 2) ((hi 0).sub (hi 1))).congr fun t _ => by ring
  have hu := isPLOn_clip hN hx
  have hv := isPLOn_clip (hN.sub (isPLOn_abs hu)) hy
  refine isPLOn_pi fun i => ?_
  fin_cases i
  · exact (hu.add hv).add (isPLOn_const_mul p (isPLOn_clip hh (hi 0)))
  · exact (hu.sub hv).add (isPLOn_const_mul p (isPLOn_clip hh (hi 1)))

end PiecewiseLinear

variable {p n : ℝ} {t : Fin 2 → ℝ}

section Cell

theorem plugCell_eq_zero (ht : 3 / 10 ≤ ‖t‖) : plugCell p n t = 0 := by
  have h1 : max 0 (min ‖t‖ (1 / 5 - ‖t‖)) = 0 := by grind
  have h2 : max 0 (2 * (3 / 10 - ‖t‖)) = 0 := by grind
  simp only [plugCell, h1, h2, mul_zero, clip_zero, abs_zero, sub_zero, add_zero]
  ext i
  fin_cases i <;> rfl

theorem norm_plugCell_le (hp : 0 ≤ p) (ht : 1 / 5 ≤ ‖t‖) : ‖plugCell p n t‖ ≤ p / 5 := by
  have h1 : max 0 (min ‖t‖ (1 / 5 - ‖t‖)) = 0 := by grind
  have h2 (i) : |clip (max 0 (2 * (3 / 10 - ‖t‖))) (t i)| ≤ 1 / 5 := by
    rw [abs_clip (le_max_left _ _)]
    grind
  simp only [plugCell, h1, mul_zero, clip_zero, abs_zero, sub_zero, add_zero, zero_add]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h (i) := mul_le_mul_of_nonneg_left (h2 i) hp
  fin_cases i
  · simpa [abs_mul, abs_of_nonneg hp, div_eq_mul_inv] using h 0
  · simpa [abs_mul, abs_of_nonneg hp, div_eq_mul_inv] using h 1

private theorem clip_bend (ht : ‖t‖ ≤ 1 / 5) (i : Fin 2) :
    clip (max 0 (2 * (3 / 10 - ‖t‖))) (t i) = t i := by
  have := norm_le_pi_norm t i
  rw [Real.norm_eq_abs] at this
  exact clip_of_abs_le (by grind)

/-- The length of the first summand. -/
private theorem abs_clip_add_abs_clip {N : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N) (hNt : N ≤ n * ‖t‖) :
    |clip N (n * ((t 0 + t 1) / 2))| +
      |clip (N - |clip N (n * ((t 0 + t 1) / 2))|) (n * ((t 0 - t 1) / 2))| = N := by
  have h1 : |clip N (n * ((t 0 + t 1) / 2))| ≤ N := by
    rw [abs_clip hN]
    exact min_le_left _ _
  rw [abs_clip (sub_nonneg.2 h1), min_eq_left, add_sub_cancel]
  rw [abs_clip hN, abs_mul, abs_mul, abs_of_nonneg hn]
  rw [← abs_half_add t, mul_add] at hNt
  have h2 := mul_nonneg hn (abs_nonneg ((t 0 - t 1) / 2))
  rcases le_total N (n * |(t 0 + t 1) / 2|) with h3 | h3
  · rwa [min_eq_left h3, sub_self]
  · rw [min_eq_right h3]
    linarith

theorem plugCell_eq_smul (hn : 0 ≤ n) (ht : ‖t‖ ≤ 1 / 10) : plugCell p n t = (p + n) • t := by
  have h0 := norm_nonneg t
  have h1 : max 0 (min ‖t‖ (1 / 5 - ‖t‖)) = ‖t‖ := by grind
  have hu : clip (n * ‖t‖) (n * ((t 0 + t 1) / 2)) = n * ((t 0 + t 1) / 2) := by
    refine clip_of_abs_le ?_
    rw [abs_mul, abs_of_nonneg hn, ← abs_half_add t]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hn
  have hv : clip (n * ‖t‖ - |n * ((t 0 + t 1) / 2)|) (n * ((t 0 - t 1) / 2)) =
      n * ((t 0 - t 1) / 2) :=
    clip_of_abs_le (by rw [abs_mul, abs_mul, abs_of_nonneg hn, ← abs_half_add t]; linarith)
  simp only [plugCell, h1, hu, hv, clip_bend (ht.trans (by norm_num))]
  ext i
  fin_cases i <;> simp <;> ring

private theorem plugCell_of_mem_ring (ht : ‖t‖ ∈ Icc (1 / 10) (1 / 5)) {N u v : ℝ}
    (hN : N = n * (1 / 5 - ‖t‖)) (hu : u = clip N (n * ((t 0 + t 1) / 2)))
    (hv : v = clip (N - |u|) (n * ((t 0 - t 1) / 2))) :
    plugCell p n t = ![(u + p * ((t 0 + t 1) / 2)) + (v + p * ((t 0 - t 1) / 2)),
      (u + p * ((t 0 + t 1) / 2)) - (v + p * ((t 0 - t 1) / 2))] := by
  have h1 : max 0 (min ‖t‖ (1 / 5 - ‖t‖)) = 1 / 5 - ‖t‖ := by grind
  simp only [plugCell, h1, clip_bend ht.2, ← hN, ← hu, ← hv]
  congr 1
  · ring
  · congr 1
    ring

theorem norm_plugCell (hp : 0 ≤ p) (hn : 0 ≤ n) (ht : ‖t‖ ∈ Icc (1 / 10) (1 / 5)) :
    ‖plugCell p n t‖ = p * ‖t‖ + n * (1 / 5 - ‖t‖) := by
  have hN : 0 ≤ n * (1 / 5 - ‖t‖) := mul_nonneg hn (by linarith [ht.2])
  have h := abs_clip_add_abs_clip (t := t) hn hN
    (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hn)
  rw [plugCell_of_mem_ring ht rfl rfl rfl, norm_add_sub, abs_clip_add hN hn hp,
    abs_clip_add _ hn hp, ← abs_half_add t]
  · rw [← abs_half_add t] at h
    linarith
  · rw [abs_clip hN]
    exact sub_nonneg.2 (min_le_left _ _)

end Cell

section Inverse

/-- The inverse of `plugMap` on the ring. -/
def plugInv (p n : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let N := n * ((‖z‖ - p / 5) / (n - p))
  let u := clip N (n / (n + p) * ((z 0 + z 1) / 2))
  let v := clip (N - |u|) ((z 0 - z 1) / 2)
  let x := ((z 0 + z 1) / 2 - u) / p
  let y := ((z 0 - z 1) / 2 - v) / p
  ![x + y, x - y]

theorem isPLOn_plugInv (p n : ℝ) : IsPLOn (plugInv p n) univ := by
  have h0 : IsPLOn (fun t : Fin 2 → ℝ => ‖t‖) univ := isPLOn_norm _
  have hi (i) : IsPLOn (fun t : Fin 2 → ℝ => t i) univ := isPLOn_apply i _
  have hN : IsPLOn (fun t : Fin 2 → ℝ => n * ((‖t‖ - p / 5) / (n - p))) univ :=
    (isPLOn_const_mul (n / (n - p)) (h0.sub (isPLOn_const (p / 5) _))).congr fun t _ => by ring
  have hx : IsPLOn (fun t : Fin 2 → ℝ => (t 0 + t 1) / 2) univ :=
    (isPLOn_const_mul (1 / 2) ((hi 0).add (hi 1))).congr fun t _ => by ring
  have hy : IsPLOn (fun t : Fin 2 → ℝ => (t 0 - t 1) / 2) univ :=
    (isPLOn_const_mul (1 / 2) ((hi 0).sub (hi 1))).congr fun t _ => by ring
  have hu := isPLOn_clip hN (isPLOn_const_mul (n / (n + p)) hx)
  have hv := isPLOn_clip (hN.sub (isPLOn_abs hu)) hy
  have hdiv {f : (Fin 2 → ℝ) → ℝ} (hf : IsPLOn f univ) : IsPLOn (fun t => f t / p) univ :=
    (isPLOn_const_mul p⁻¹ hf).congr fun t _ => div_eq_inv_mul _ _
  refine isPLOn_pi fun i => ?_
  fin_cases i
  · exact (hdiv (hx.sub hu)).add (hdiv (hy.sub hv))
  · exact (hdiv (hx.sub hu)).sub (hdiv (hy.sub hv))

theorem plugInv_plugCell (hp : 0 < p) (hn : p < n) (ht : ‖t‖ ∈ Icc (1 / 10) (1 / 5)) :
    plugInv p n (plugCell p n t) = t := by
  have hn0 := hp.trans hn
  have hN' : n * ((‖plugCell p n t‖ - p / 5) / (n - p)) = n * (1 / 5 - ‖t‖) := by
    rw [norm_plugCell hp.le hn0.le ht]
    have := (sub_pos.2 hn).ne'
    field_simp
    ring
  have hN : 0 ≤ n * (1 / 5 - ‖t‖) := mul_nonneg hn0.le (by linarith [ht.2])
  have h3 := abs_clip_add_abs_clip (t := t) hn0.le hN
    (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hn0.le)
  have h0 := plugCell_of_mem_ring (p := p) ht (n := n) rfl rfl rfl
  generalize n * (1 / 5 - ‖t‖) = N at *
  generalize hu : clip N (n * ((t 0 + t 1) / 2)) = u at *
  generalize hv : clip (N - |u|) (n * ((t 0 - t 1) / 2)) = v at *
  have hM : 0 ≤ N - |u| := by linarith [abs_nonneg v]
  have hM' : N - |u| ≤ |n * ((t 0 - t 1) / 2)| := by
    have : |v| = N - |u| := by linarith
    rw [← hv, abs_clip hM] at this
    exact this.symm.trans_le (min_le_right _ _)
  have e1 : (plugCell p n t 0 + plugCell p n t 1) / 2 = u + p * ((t 0 + t 1) / 2) := by
    rw [h0]; simp
  have e2 : (plugCell p n t 0 - plugCell p n t 1) / 2 = v + p * ((t 0 - t 1) / 2) := by
    rw [h0]; simp
  have e3 : clip N (n / (n + p) * (u + p * ((t 0 + t 1) / 2))) = u := by
    rw [← hu]
    exact clip_clip_add hN hp hn0
  have e4 : clip (N - |u|) (v + p * ((t 0 - t 1) / 2)) = v := by
    rw [← hv]
    exact clip_add hM hp hn0 hM'
  simp only [plugInv, hN', e1, e2, e3, e4, add_sub_cancel_left]
  ext i
  fin_cases i
  · simp [hp.ne']
    ring
  · simp [hp.ne']
    ring

theorem norm_plugInv (hp : 0 < p) (hn : p < n) {z : Fin 2 → ℝ}
    (hz : ‖z‖ ∈ Icc (p / 5) ((p + n) / 10)) :
    ‖plugInv p n z‖ = 1 / 5 - (‖z‖ - p / 5) / (n - p) ∧ plugCell p n (plugInv p n z) = z := by
  have hn0 := hp.trans hn
  have hnp := sub_pos.2 hn
  have hd : 0 ≤ (‖z‖ - p / 5) / (n - p) := div_nonneg (sub_nonneg.2 hz.1) hnp.le
  have hd' : (‖z‖ - p / 5) / (n - p) ≤ 1 / 10 := by
    rw [div_le_iff₀ hnp]
    linarith [hz.2]
  have hN : 0 ≤ n * ((‖z‖ - p / 5) / (n - p)) := by positivity
  have hρ : ‖z‖ = p * (1 / 5 - (‖z‖ - p / 5) / (n - p)) + n * ((‖z‖ - p / 5) / (n - p)) := by
    field_simp
    ring
  have hXY := abs_half_add z
  generalize hNN : n * ((‖z‖ - p / 5) / (n - p)) = N at *
  generalize hdd : (‖z‖ - p / 5) / (n - p) = d at *
  generalize hX : (z 0 + z 1) / 2 = X at *
  generalize hY : (z 0 - z 1) / 2 = Y at *
  have e1 := clip_sub_clip (x := X) hN hp hn0
  have e2 := abs_sub_clip (x := X) hN (n := n / (n + p)) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith))
  have e3 : |clip N (n / (n + p) * X)| = min N (n / (n + p) * |X|) := by
    rw [abs_clip hN, abs_mul, abs_of_nonneg (a := n / (n + p)) (by positivity)]
  have hM : 0 ≤ N - |clip N (n / (n + p) * X)| := by
    rw [e3]
    exact sub_nonneg.2 (min_le_left _ _)
  have hM' : (n + p) * (N - |clip N (n / (n + p) * X)|) ≤ n * |Y| := by
    rw [e3]
    rcases le_total N (n / (n + p) * |X|) with h | h
    · rw [min_eq_left h, sub_self, mul_zero]
      positivity
    · rw [min_eq_right h, mul_sub, ← mul_assoc, mul_div_cancel₀ n (by positivity)]
      have : n * ‖z‖ = n * p * (1 / 5 - d) + n * N := by rw [hρ]; ring
      have h5 : N ≤ n * (1 / 5 - d) := by
        rw [← hNN]
        exact mul_le_mul_of_nonneg_left (by linarith) hn0.le
      nlinarith
  obtain ⟨e4, e5, e6⟩ := clip_sub_clip' hM hp hn0 hM'
  have e0 : plugInv p n z = ![(X - clip N (n / (n + p) * X)) / p +
      (Y - clip (N - |clip N (n / (n + p) * X)|) Y) / p, (X - clip N (n / (n + p) * X)) / p -
      (Y - clip (N - |clip N (n / (n + p) * X)|) Y) / p] := by
    simp only [plugInv, hdd, hNN, hX, hY]
  generalize clip N (n / (n + p) * X) = u at *
  generalize clip (N - |u|) Y = v at *
  have h0 : ‖plugInv p n z‖ = 1 / 5 - d := by
    rw [e0, norm_add_sub, abs_div, abs_div, abs_of_pos hp, e2, e5, ← add_div, div_eq_iff hp.ne']
    linarith
  refine ⟨h0, ?_⟩
  have f1 : (plugInv p n z 0 + plugInv p n z 1) / 2 = (X - u) / p := by rw [e0]; simp
  have f2 : (plugInv p n z 0 - plugInv p n z 1) / 2 = (Y - v) / p := by rw [e0]; simp
  rw [plugCell_of_mem_ring (N := N) (u := u) (v := v) (by rw [h0]; constructor <;> linarith)
    (by rw [h0, ← hNN]; ring) (by rw [f1, e1]) (by rw [f2, e6]), f1, f2, mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne', add_sub_cancel, add_sub_cancel, ← hX, ← hY]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

end Inverse

section Periodic

theorem plugMap_add (p n : ℝ) (t : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    plugMap p n (t + fun i => (m i : ℝ)) = plugMap p n t := by
  simp [plugMap, round_add_intCast]

/-- The map is zero off small squares round the lattice points. -/
theorem plugMap_eq_zero {i : Fin 2} (h : 3 / 10 ≤ |t i - round (t i)|) : plugMap p n t = 0 :=
  plugCell_eq_zero (h.trans (norm_le_pi_norm (fun i => t i - round (t i)) i))

theorem plugMap_eq_plugCell (ht : ‖t‖ < 7 / 10) : plugMap p n t = plugCell p n t := by
  by_cases h : ∀ i, round (t i) = 0
  · simp [plugMap, h]
  obtain ⟨i, hi⟩ := not_forall.1 h
  have h1 : (1 : ℝ) ≤ |(round (t i) : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 := norm_le_pi_norm t i
  have h3 := abs_sub_round (t i)
  rw [Real.norm_eq_abs] at h2
  rw [plugMap_eq_zero (i := i) (by grind), plugCell_eq_zero (by grind)]

/-- The map is piecewise linear. -/
theorem exists_isPLOn_plugMap (p n : ℝ) (t : Fin 2 → ℝ) :
    ∃ U ∈ 𝓝 t, IsPLOn (plugMap p n) U := by
  let m : Fin 2 → ℤ := fun i => round (t i)
  refine ⟨{s | ‖s - fun i => (m i : ℝ)‖ < 7 / 10},
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_, ?_⟩
  · exact ((pi_norm_le_iff_of_nonneg (r := 1 / 2) (by norm_num)).2 fun i =>
      abs_sub_round (t i)).trans_lt (by norm_num)
  · refine ((isPLOn_plugCell p n).comp ((isPLOn_id _).sub (isPLOn_const (fun i => (m i : ℝ)) _))
      fun _ _ => mem_univ _).congr fun s hs => ?_
    refine (congrArg (plugMap p n) (sub_add_cancel s fun i => (m i : ℝ)).symm).trans ?_
    exact (plugMap_add p n _ m).trans (plugMap_eq_plugCell hs)

theorem continuous_plugMap (p n : ℝ) : Continuous (plugMap p n) :=
  continuous_iff_continuousAt.2 fun t =>
    let ⟨_, hU, h⟩ := exists_isPLOn_plugMap p n t
    h.1.continuousAt hU

theorem exists_norm_plugMap_le (p n : ℝ) : ∃ C, ∀ t, ‖plugMap p n t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 2)).exists_bound_of_continuousOn
    ((isPLOn_plugCell p n).1.mono (subset_univ _))
  exact ⟨C, fun t => hC _ (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_sub_round (t i)))⟩

/-- The inner square is stretched. -/
theorem plugMap_eq_smul (hn : 0 ≤ n) (ht : ‖t‖ ≤ 1 / 10) : plugMap p n t = (p + n) • t := by
  rw [plugMap_eq_plugCell (by linarith), plugCell_eq_smul hn ht]

/-- In the ring the length of the value decreases with the distance. -/
theorem norm_plugMap (hp : 0 ≤ p) (hn : 0 ≤ n) (ht : ‖t‖ ∈ Icc (1 / 10) (1 / 5)) :
    ‖plugMap p n t‖ = p * ‖t‖ + n * (1 / 5 - ‖t‖) := by
  rw [plugMap_eq_plugCell (by linarith [ht.2]), norm_plugCell hp hn ht]

/-- In the outer part of the cell the values are small. -/
theorem norm_plugMap_le (hp : 0 ≤ p) (ht : ‖t‖ ∈ Ico (1 / 5) (7 / 10)) :
    ‖plugMap p n t‖ ≤ p / 5 := by
  rw [plugMap_eq_plugCell ht.2]
  exact norm_plugCell_le hp ht.1

/-- The **ring** round the origin, turned inside out. -/
def plugRing (hp : 0 < p) (hn : p < n) :
    OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toFun := plugMap p n
  invFun := plugInv p n
  source := {t | ‖t‖ ∈ Ioo (1 / 10) (1 / 5)}
  target := {z | ‖z‖ ∈ Ioo (p / 5) ((p + n) / 10)}
  map_source' t ht := by
    change ‖plugMap p n t‖ ∈ Ioo (p / 5) ((p + n) / 10)
    rw [norm_plugMap hp.le (hp.trans hn).le (Ioo_subset_Icc_self ht)]
    constructor <;> nlinarith [ht.1, ht.2]
  map_target' z hz := by
    have hd := sub_pos.2 hn
    change ‖plugInv p n z‖ ∈ Ioo (1 / 10) (1 / 5)
    rw [(norm_plugInv hp hn (Ioo_subset_Icc_self hz)).1]
    constructor
    · have : (‖z‖ - p / 5) / (n - p) < 1 / 10 := by
        rw [div_lt_iff₀ hd]
        linarith [hz.2]
      linarith
    · exact sub_lt_self _ (div_pos (sub_pos.2 hz.1) hd)
  left_inv' t ht := by
    rw [plugMap_eq_plugCell (by linarith [ht.2]), plugInv_plugCell hp hn (Ioo_subset_Icc_self ht)]
  right_inv' z hz := by
    have h := norm_plugInv hp hn (Ioo_subset_Icc_self hz)
    rw [plugMap_eq_plugCell, h.2]
    rw [h.1]
    linarith [div_nonneg (sub_nonneg.2 hz.1.le) (sub_pos.2 hn).le]
  open_source := isOpen_Ioo.preimage continuous_norm
  open_target := isOpen_Ioo.preimage continuous_norm
  continuousOn_toFun := (continuous_plugMap p n).continuousOn
  continuousOn_invFun := (isPLOn_plugInv p n).1.mono (subset_univ _)

/-- A local inverse near a point of the cell at the origin gives local inverses near the translates
of the point. -/
private theorem exists_isGermIso_plugMap {ψ : (Fin 2 → ℝ) → Fin 2 → ℝ} (m : Fin 2 → ℤ)
    (hψ : ∃ U ∈ 𝓝 (plugMap p n t), IsPLOn ψ U) (hl : ∀ᶠ s in 𝓝 t, ψ (plugMap p n s) = s)
    (hr : ∀ᶠ z in 𝓝 (plugMap p n t), plugMap p n (ψ z) = z) :
    ∃ ψ', IsGermIso (plugMap p n) ψ' univ (t + fun i => (m i : ℝ)) univ
      (plugMap p n (t + fun i => (m i : ℝ))) := by
  refine ⟨fun z => ψ z + fun i => (m i : ℝ), .of_affine (mem_univ _) rfl
    (exists_isPLOn_plugMap p n _) ?_ ?_ ?_⟩
  · rw [plugMap_add]
    exact hψ.imp fun U hU => ⟨hU.1, hU.2.add (isPLOn_const _ _)⟩
  · have h : Tendsto (fun s : Fin 2 → ℝ => s - fun i => (m i : ℝ))
        (𝓝 (t + fun i => (m i : ℝ))) (𝓝 t) := by
      have : Continuous fun s : Fin 2 → ℝ => s - fun i => (m i : ℝ) := by fun_prop
      simpa using this.tendsto (t + fun i => (m i : ℝ))
    filter_upwards [h.eventually hl] with s hs _
    refine ⟨mem_univ _, ?_⟩
    have := plugMap_add p n (s - fun i => (m i : ℝ)) m
    rw [sub_add_cancel] at this
    rw [this, hs, sub_add_cancel]
  · rw [plugMap_add]
    filter_upwards [hr] with z hz _
    exact ⟨mem_univ _, (plugMap_add p n _ m).trans hz⟩

/-- **Where the map is not small it has local inverses**, except at the fold, where it is large. -/
theorem norm_plugMap_or_exists_isGermIso (hp : 0 < p) (hn : p < n) (t : Fin 2 → ℝ) :
    ‖plugMap p n t‖ ≤ p / 5 ∨ ‖plugMap p n t‖ = (p + n) / 10 ∨
      ∃ ψ, IsGermIso (plugMap p n) ψ univ t univ (plugMap p n t) := by
  have hn0 := hp.trans hn
  let m : Fin 2 → ℤ := fun i => round (t i)
  obtain ⟨s, hs1, hs⟩ : ∃ s : Fin 2 → ℝ, ‖s‖ ≤ 1 / 2 ∧ s + (fun i => (m i : ℝ)) = t :=
    ⟨t - fun i => (m i : ℝ), (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i =>
      abs_sub_round (t i), sub_add_cancel _ _⟩
  rw [← hs]
  rcases lt_trichotomy ‖s‖ (1 / 10) with h | h | h
  · refine .inr (.inr (exists_isGermIso_plugMap (ψ := fun z => (p + n)⁻¹ • z) m
      ⟨univ, univ_mem, isPLOn_of_isLinearMap (IsLinearMap.isLinearMap_smul _) _⟩ ?_ ?_))
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with r hr
      rw [plugMap_eq_smul hn0.le hr.le, inv_smul_smul₀ (by positivity)]
    · have : Tendsto (fun z : Fin 2 → ℝ => (p + n)⁻¹ • z) (𝓝 (plugMap p n s)) (𝓝 s) := by
        have := (continuous_const_smul (p + n)⁻¹).tendsto (plugMap p n s)
        rwa [plugMap_eq_smul hn0.le h.le, inv_smul_smul₀ (by positivity),
          ← plugMap_eq_smul hn0.le h.le] at this
      filter_upwards [this ((isOpen_lt continuous_norm continuous_const).mem_nhds h)] with z hz
      rw [plugMap_eq_smul hn0.le (le_of_lt hz), smul_inv_smul₀ (by positivity)]
  · rw [plugMap_add, plugMap_eq_smul hn0.le h.le, norm_smul, h, Real.norm_of_nonneg (by positivity)]
    exact .inr (.inl (by ring))
  rcases lt_or_ge ‖s‖ (1 / 5) with h' | h'
  · have hmem : s ∈ (plugRing hp hn).source := ⟨h, h'⟩
    exact .inr (.inr (exists_isGermIso_plugMap (ψ := plugInv p n) m
      ⟨univ, univ_mem, isPLOn_plugInv p n⟩ ((plugRing hp hn).eventually_left_inverse hmem)
      ((plugRing hp hn).eventually_right_inverse' hmem)))
  · rw [plugMap_add]
    exact .inl (norm_plugMap_le hp.le ⟨h', by linarith⟩)

end Periodic

end KirbySiebenmann
