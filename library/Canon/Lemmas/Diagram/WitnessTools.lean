/-
Tools for writing down explicit plane diagrams: curves given by two coordinate functions, diagrams
whose overcrossings are read off a height function, arcs of the circle.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Tools for explicit plane diagrams

* `Diagram.Witness.planeCurve x y`: the plane curve `t ↦ (x t, y t)`, with its smoothness, its
  derivative and the criterion for two of its points to coincide.
* `Diagram.Witness.linearIndependent_of_planeDet_ne_zero`: two plane vectors with non-zero
  determinant are linearly independent.
* `Diagram.Witness.ofHeight`: the plane diagram made of a generic family of closed curves and of a
  height function on the circles, the overcrossing at a double point being the branch of larger
  height (the picture of a link seen from above).
* `Diagram.Witness.exists_int_add_mem_Icc_iff`, `Diagram.Witness.exists_int_add_mem_Ioo_iff`: a
  point of the circle `ℝ / 2πℤ` lies on the arc of half-width `α` around `0` exactly if its cosine
  is at least (more than) `cos α`.
-/

open scoped ContDiff

noncomputable section

namespace Diagram

namespace Witness

/-! ### Plane curves given by coordinates -/

/-- The plane curve with coordinate functions `x` and `y`. -/
def planeCurve (x y : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x t, y t]

/-- The first coordinate of `planeCurve x y`. -/
theorem planeCurve_apply_zero (x y : ℝ → ℝ) (t : ℝ) : planeCurve x y t 0 = x t := rfl

/-- The second coordinate of `planeCurve x y`. -/
theorem planeCurve_apply_one (x y : ℝ → ℝ) (t : ℝ) : planeCurve x y t 1 = y t := rfl

/-- Two points of curves given by coordinates coincide exactly if both coordinates agree. -/
theorem planeCurve_eq_iff {x y x' y' : ℝ → ℝ} {s t : ℝ} :
    planeCurve x y s = planeCurve x' y' t ↔ x s = x' t ∧ y s = y' t := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h⟩
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i
    · exact h1
    · exact h2

/-- A curve with smooth coordinates is smooth. -/
theorem contDiff_planeCurve {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (planeCurve x y) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- A curve with periodic coordinates is periodic. -/
theorem periodic_planeCurve {x y : ℝ → ℝ} {T : ℝ} (hx : Function.Periodic x T)
    (hy : Function.Periodic y T) : Function.Periodic (planeCurve x y) T := fun t =>
  planeCurve_eq_iff.2 ⟨hx t, hy t⟩

/-- The derivative of a curve given by coordinates is taken coordinate by coordinate. -/
theorem hasDerivAt_planeCurve {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : HasDerivAt (planeCurve x y) !₂[x', y'] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- The derivative of a curve given by coordinates is taken coordinate by coordinate. -/
theorem deriv_planeCurve {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) : deriv (planeCurve x y) t = !₂[x', y'] :=
  (hasDerivAt_planeCurve hx hy).deriv

/-- The determinant of two plane vectors given by coordinates. -/
theorem planeDet_mk (a b c d : ℝ) : planeDet !₂[a, b] !₂[c, d] = a * d - b * c := rfl

/-- A plane vector given by coordinates vanishes only if both coordinates do. -/
theorem mk_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h1 : a = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
  have h2 : b = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
  rcases h with h | h
  · exact h h1
  · exact h h2

/-- The squared distance of two points of the plane given by coordinates. -/
theorem dist_sq_mk (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A point of the plane given by coordinates lies in a closed disc exactly if its squared distance
to the centre is at most the squared radius. -/
theorem mk_mem_closedBall_iff {a b c d r : ℝ} (hr : 0 ≤ r) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall !₂[c, d] r ↔
      (a - c) ^ 2 + (b - d) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← dist_sq_mk]
  constructor
  · intro h
    exact pow_le_pow_left₀ dist_nonneg h 2
  · intro h
    exact le_of_sq_le_sq h hr

/-- A point of the plane given by coordinates lies in an open disc exactly if its squared distance
to the centre is less than the squared radius. -/
theorem mk_mem_ball_iff {a b c d r : ℝ} (hr : 0 ≤ r) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball !₂[c, d] r ↔
      (a - c) ^ 2 + (b - d) ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, ← dist_sq_mk]
  constructor
  · intro h
    exact pow_lt_pow_left₀ h dist_nonneg two_ne_zero
  · intro h
    exact lt_of_pow_lt_pow_left₀ 2 hr h

/-- Two plane vectors with non-zero determinant are linearly independent. -/
theorem linearIndependent_of_planeDet_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet u v ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a * u 0 + b * v 0 = 0 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hab
  have h1 : a * u 1 + b * v 1 = 0 := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hab
  simp only [planeDet] at h
  have ha : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
  have hb : b * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right h, (mul_eq_zero.1 hb).resolve_right h⟩

/-! ### Diagrams from a height function -/

section OfHeight

variable {n : ℕ}

/-- The same point of the circles has the same height, for a periodic height function. -/
theorem height_eq_of_sameParam {h : Fin n → ℝ → ℝ}
    (hhp : ∀ i, Function.Periodic (h i) (2 * Real.pi)) {i j : Fin n} {s t : ℝ}
    (e : SameParam i j s t) : h i s = h j t := by
  obtain ⟨rfl, k, hk⟩ := e
  have hs : s = t + k * (2 * Real.pi) := by linarith
  rw [hs]
  exact (hhp i).int_mul k t

/-- The plane diagram made of a generic family `c` of closed curves and of a height function `h` on
the circles which takes different values at the two parameter points of every double point: the
overcrossing is the branch of larger height.  This is the picture, seen from above, of the link
whose `i`-th component is `t ↦ (c i t, h i t)`. -/
def ofHeight (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (h : Fin n → ℝ → ℝ)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hp : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hd : ∀ i t, deriv (c i) t ≠ 0)
    (ht : ∀ i j s t, c i s = c j t → ¬ SameParam i j s t →
      planeDet (deriv (c i) s) (deriv (c j) t) ≠ 0)
    (h3 : ∀ i j k s t u, c i s = c j t → c j t = c k u →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    (hhp : ∀ i, Function.Periodic (h i) (2 * Real.pi))
    (hh : ∀ i j s t, c i s = c j t → ¬ SameParam i j s t → h i s ≠ h j t) : PlaneDiagram n where
  toFun := c
  contDiff' := hc
  periodic' := hp
  deriv_ne_zero' := hd
  transversal' i j s t e ne := linearIndependent_of_planeDet_ne_zero (ht i j s t e ne)
  no_triple' := h3
  IsOver i s := ∃ j t, c i s = c j t ∧ ¬ SameParam i j s t ∧ h j t < h i s
  isOver_periodic' i t := by
    have e1 : ∀ j u, SameParam i j (t + 2 * Real.pi) u ↔ SameParam i j t u := by
      intro j u
      constructor
      · rintro ⟨rfl, k, hk⟩
        exact ⟨rfl, k - 1, by push_cast; linarith⟩
      · rintro ⟨rfl, k, hk⟩
        exact ⟨rfl, k + 1, by push_cast; linarith⟩
    simp only [hp i t, hhp i t, e1]
  isOver_crossing' i s := fun ⟨j, t, e, ne, _⟩ => ⟨j, t, e, ne⟩
  isOver_xor' i j s t e ne := by
    have ne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact ne ⟨rfl, -k, by push_cast; linarith⟩
    constructor
    · rintro ⟨j', t', e', ne1, hlt⟩ ⟨i', s', e'', ne2, hlt'⟩
      -- the partner of `(i, s)` is `(j, t)` and the partner of `(j, t)` is `(i, s)`
      have h1 : SameParam j' j t' t := by
        rcases h3 j' i j t' s t e'.symm e with h | h | h
        · exact absurd ⟨h.1.symm, by
            obtain ⟨k, hk⟩ := h.2
            exact ⟨-k, by push_cast; linarith⟩⟩ ne1
        · exact absurd h ne
        · exact h
      have h2 : SameParam i' i s' s := by
        rcases h3 i' j i s' t s e''.symm e.symm with h | h | h
        · exact absurd ⟨h.1.symm, by
            obtain ⟨k, hk⟩ := h.2
            exact ⟨-k, by push_cast; linarith⟩⟩ ne2
        · exact absurd h ne'
        · exact h
      rw [height_eq_of_sameParam hhp h1] at hlt
      rw [height_eq_of_sameParam hhp h2] at hlt'
      exact lt_asymm hlt hlt'
    · intro hno
      refine ⟨j, t, e, ne, ?_⟩
      rcases lt_trichotomy (h j t) (h i s) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm (hh i j s t e ne)
      · exact absurd ⟨i, s, e.symm, ne', hgt⟩ hno

/-- The curves of `ofHeight c h` are the curves `c`. -/
theorem ofHeight_apply (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (h : Fin n → ℝ → ℝ)
    (hc hp hd ht h3 hhp hh) (i : Fin n) (t : ℝ) :
    ofHeight c h hc hp hd ht h3 hhp hh i t = c i t := rfl

/-- The overcrossings of `ofHeight c h`: a branch is chosen when it passes a double point at which
the other branch is lower. -/
theorem ofHeight_isOver_iff (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (h : Fin n → ℝ → ℝ)
    (hc hp hd ht h3 hhp hh) (i : Fin n) (s : ℝ) :
    (ofHeight c h hc hp hd ht h3 hhp hh).IsOver i s ↔
      ∃ j t, c i s = c j t ∧ ¬ SameParam i j s t ∧ h j t < h i s := Iff.rfl

/-- At a double point of `ofHeight c h` the branch through `(i, s)` is the overcrossing exactly if
it is higher than the other branch. -/
theorem ofHeight_isOver_iff_lt (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (h : Fin n → ℝ → ℝ)
    (hc hp hd ht h3 hhp hh) {i j : Fin n} {s t : ℝ} (e : c i s = c j t)
    (ne : ¬ SameParam i j s t) :
    (ofHeight c h hc hp hd ht h3 hhp hh).IsOver i s ↔ h j t < h i s := by
  constructor
  · rintro ⟨j', t', e', ne1, hlt⟩
    have h1 : SameParam j' j t' t := by
      rcases h3 j' i j t' s t e'.symm e with h | h | h
      · exact absurd ⟨h.1.symm, by
          obtain ⟨k, hk⟩ := h.2
          exact ⟨-k, by push_cast; linarith⟩⟩ ne1
      · exact absurd h ne
      · exact h
    rwa [height_eq_of_sameParam hhp h1] at hlt
  · intro hlt
    exact ⟨j, t, e, ne, hlt⟩

end OfHeight

/-! ### Arcs of the circle -/

/-- A point `u` of the circle `ℝ / 2πℤ` lies on the closed arc `[-α, α]`, for `0 ≤ α ≤ π`, exactly
if `cos α ≤ cos u`. -/
theorem exists_int_add_mem_Icc_iff {α u : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-α) α) ↔ Real.cos α ≤ Real.cos u := by
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hcos : Real.cos u = Real.cos |u + k * (2 * Real.pi)| := by
      rw [Real.cos_abs, Real.cos_add_int_mul_two_pi]
    rw [hcos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ (abs_le.2 ⟨hk1, hk2⟩)
  · intro h
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc hp (-Real.pi) u
    have e : toIocMod hp (-Real.pi) u = u + (-(toIocDiv hp (-Real.pi) u) : ℤ) * (2 * Real.pi) := by
      rw [toIocMod]
      push_cast
      simp only [zsmul_eq_mul]
      ring
    refine ⟨-(toIocDiv hp (-Real.pi) u), ?_⟩
    rw [← e]
    set v := toIocMod hp (-Real.pi) u with hv
    have hcos : Real.cos u = Real.cos |v| := by
      rw [Real.cos_abs, e, Real.cos_add_int_mul_two_pi]
    have hvπ : |v| ≤ Real.pi := abs_le.2 ⟨h1.le, by linarith⟩
    have hle : |v| ≤ α := by
      by_contra hlt
      rw [not_le] at hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 hvπ hlt
      linarith
    exact abs_le.1 hle

/-- A point `u` of the circle `ℝ / 2πℤ` lies on the open arc `(-α, α)`, for `0 ≤ α ≤ π`, exactly
if `cos α < cos u`. -/
theorem exists_int_add_mem_Ioo_iff {α u : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-α) α) ↔ Real.cos α < Real.cos u := by
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hcos : Real.cos u = Real.cos |u + k * (2 * Real.pi)| := by
      rw [Real.cos_abs, Real.cos_add_int_mul_two_pi]
    rw [hcos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ (abs_lt.2 ⟨hk1, hk2⟩)
  · intro h
    have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc hp (-Real.pi) u
    have e : toIocMod hp (-Real.pi) u = u + (-(toIocDiv hp (-Real.pi) u) : ℤ) * (2 * Real.pi) := by
      rw [toIocMod]
      push_cast
      simp only [zsmul_eq_mul]
      ring
    refine ⟨-(toIocDiv hp (-Real.pi) u), ?_⟩
    rw [← e]
    set v := toIocMod hp (-Real.pi) u with hv
    have hcos : Real.cos u = Real.cos |v| := by
      rw [Real.cos_abs, e, Real.cos_add_int_mul_two_pi]
    have hvπ : |v| ≤ Real.pi := abs_le.2 ⟨h1.le, by linarith⟩
    have hlt : |v| < α := by
      by_contra hle
      rw [not_lt] at hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi h0 hvπ hle
      exact h.not_ge (hcos.trans_le this)
    exact abs_lt.1 hlt

/-- A point `u` of the circle lies on the closed arc of half-width `α` around `θ` exactly if
`cos α ≤ cos (u - θ)`. -/
theorem exists_int_add_mem_Icc_sub_add_iff {α θ u : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (θ - α) (θ + α)) ↔
      Real.cos α ≤ Real.cos (u - θ) := by
  rw [← exists_int_add_mem_Icc_iff h0 hπ]
  refine exists_congr fun k => ?_
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- A point `u` of the circle lies on the open arc of half-width `α` around `θ` exactly if
`cos α < cos (u - θ)`. -/
theorem exists_int_add_mem_Ioo_sub_add_iff {α θ u : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (θ - α) (θ + α)) ↔
      Real.cos α < Real.cos (u - θ) := by
  rw [← exists_int_add_mem_Ioo_iff h0 hπ]
  refine exists_congr fun k => ?_
  simp only [Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Two parameters of an arc shorter than the whole circle which are the same point of the circle
are equal. -/
theorem eq_of_mem_Icc_of_sub_eq {a b s t : ℝ} (hab : b - a < 2 * Real.pi) (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) {k : ℤ} (hk : s - t = k * (2 * Real.pi)) : s = t := by
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have h1 : |s - t| < 2 * Real.pi := by
    rw [abs_lt]
    constructor
    · linarith [hs.1, ht.2]
    · linarith [hs.2, ht.1]
  rw [hk, abs_mul, abs_of_pos hp] at h1
  have h2 : |(k : ℝ)| < 1 := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have h3 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [h3] at hk
  simp at hk
  exact sub_eq_zero.1 hk

/-- Two parameters of an arc shorter than the whole circle with the same sine and the same cosine
are equal. -/
theorem eq_of_sin_eq_of_cos_eq_of_mem {a b s t : ℝ} (hab : b - a < 2 * Real.pi)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (h1 : Real.sin s = Real.sin t)
    (h2 : Real.cos s = Real.cos t) : s = t := by
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h2 h1
  exact eq_of_mem_Icc_of_sub_eq hab hs ht hk

/-- Two parameter points are the same point of the circles exactly if they lie on the same circle
and have the same sine and cosine. -/
theorem sameParam_iff_sin_cos {n : ℕ} {i j : Fin n} {s t : ℝ} :
    SameParam i j s t ↔ i = j ∧ Real.sin s = Real.sin t ∧ Real.cos s = Real.cos t := by
  constructor
  · rintro ⟨h, k, hk⟩
    have e : s = t + k * (2 * Real.pi) := by linarith
    rw [e]
    exact ⟨h, Real.sin_add_int_mul_two_pi t k, Real.cos_add_int_mul_two_pi t k⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h2 h1⟩

/-- The arcsine of a number of `[0, 1]` lies in `[0, π/2]`. -/
theorem arcsin_mem_of_mem {σ : ℝ} (h0 : 0 ≤ σ) :
    0 ≤ Real.arcsin σ ∧ Real.arcsin σ ≤ Real.pi / 2 :=
  ⟨Real.arcsin_nonneg.2 h0, Real.arcsin_le_pi_div_two σ⟩

/-- The squared cosine of the arcsine of a number of `[0, 1]`. -/
theorem cos_arcsin_sq {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    Real.cos (Real.arcsin σ) ^ 2 = 1 - σ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (Real.arcsin σ)
  rw [Real.sin_arcsin (by linarith) h1] at h
  linarith

/-- A point `u` of the circle lies on the closed arc `[-arcsin σ, arcsin σ]`, for `0 ≤ σ ≤ 1`,
exactly if its cosine is nonnegative and its sine is at most `σ` in absolute value. -/
theorem exists_int_add_mem_Icc_arcsin_iff {σ u : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-Real.arcsin σ) (Real.arcsin σ)) ↔
      0 ≤ Real.cos u ∧ |Real.sin u| ≤ σ := by
  obtain ⟨ha0, ha1⟩ := arcsin_mem_of_mem h0
  have hc0 : 0 ≤ Real.cos (Real.arcsin σ) := Real.cos_arcsin_nonneg σ
  have hc2 := cos_arcsin_sq h0 h1
  have hu := Real.sin_sq_add_cos_sq u
  rw [exists_int_add_mem_Icc_iff ha0 (by linarith [Real.pi_pos])]
  constructor
  · intro h
    have hcu : 0 ≤ Real.cos u := le_trans hc0 h
    refine ⟨hcu, abs_le_of_sq_le_sq ?_ h0⟩
    nlinarith
  · rintro ⟨hcu, hs⟩
    have hs2 : Real.sin u ^ 2 ≤ σ ^ 2 := by
      rw [← sq_abs (Real.sin u)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    exact le_of_sq_le_sq (by nlinarith) hcu

/-- A point `u` of the circle lies on the open arc `(-arcsin σ, arcsin σ)`, for `0 ≤ σ ≤ 1`,
exactly if its cosine is positive and its sine is less than `σ` in absolute value. -/
theorem exists_int_add_mem_Ioo_arcsin_iff {σ u : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-Real.arcsin σ) (Real.arcsin σ)) ↔
      0 < Real.cos u ∧ |Real.sin u| < σ := by
  obtain ⟨ha0, ha1⟩ := arcsin_mem_of_mem h0
  have hc0 : 0 ≤ Real.cos (Real.arcsin σ) := Real.cos_arcsin_nonneg σ
  have hc2 := cos_arcsin_sq h0 h1
  have hu := Real.sin_sq_add_cos_sq u
  rw [exists_int_add_mem_Ioo_iff ha0 (by linarith [Real.pi_pos])]
  constructor
  · intro h
    have hcu : 0 < Real.cos u := lt_of_le_of_lt hc0 h
    refine ⟨hcu, abs_lt_of_sq_lt_sq ?_ h0⟩
    nlinarith
  · rintro ⟨hcu, hs⟩
    have hs2 : Real.sin u ^ 2 < σ ^ 2 := by
      rw [← sq_abs (Real.sin u)]
      exact pow_lt_pow_left₀ hs (abs_nonneg _) two_ne_zero
    exact lt_of_pow_lt_pow_left₀ 2 hcu.le (by nlinarith)

/-- A parameter of the arc `[-arcsin σ, arcsin σ]` is the arcsine of its sine. -/
theorem eq_arcsin_of_mem_Icc {σ s v : ℝ} (h0 : 0 ≤ σ)
    (hs : s ∈ Set.Icc (-Real.arcsin σ) (Real.arcsin σ)) (h : Real.sin s = v) :
    s = Real.arcsin v := by
  obtain ⟨ha0, ha1⟩ := arcsin_mem_of_mem h0
  rw [← h, Real.arcsin_sin (by linarith [hs.1]) (hs.2.trans ha1)]

/-- The arcsine of a number of absolute value at most `σ` lies on the arc
`[-arcsin σ, arcsin σ]`. -/
theorem arcsin_mem_Icc {σ v : ℝ} (h : |v| ≤ σ) :
    Real.arcsin v ∈ Set.Icc (-Real.arcsin σ) (Real.arcsin σ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · rw [← Real.arcsin_neg]
    exact Real.monotone_arcsin h1
  · exact Real.monotone_arcsin h2

/-- Minus the arcsine of a number of absolute value at most `σ` lies on the arc
`[-arcsin σ, arcsin σ]`. -/
theorem neg_arcsin_mem_Icc {σ v : ℝ} (h : |v| ≤ σ) :
    -Real.arcsin v ∈ Set.Icc (-Real.arcsin σ) (Real.arcsin σ) := by
  have h' : |-v| ≤ σ := by rwa [abs_neg]
  have h2 := arcsin_mem_Icc h'
  rwa [Real.arcsin_neg] at h2

end Witness

end Diagram
