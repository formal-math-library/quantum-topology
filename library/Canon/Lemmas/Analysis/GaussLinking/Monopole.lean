/-
Monopole potentials of the solid-angle form and the integrality of their differences along
closed curves.
-/
import Canon.Lemmas.Analysis.GaussLinking
import Canon.Lemmas.Analysis.WindingIntegral

/-!
# Monopole potentials of the solid-angle form

The solid-angle form `det (ξ, η, r) / |r|³` of `ℝ × ℝ × ℝ` minus the origin is not exact, but it
is exact away from any half-line `{-t n | t ≥ 0}`, `n` a unit vector: there it is the exterior
derivative of the one-form

`GaussLinking.monopole n r ξ = det (n, r, ξ) / (|r| (|r| + n · r))`.

Two such potentials, for unit vectors `n` and `n'` with `n' ≠ -n`, differ by twice the
differential of the argument of the function `Ψ = (|r| (1 + n · n') + n · r + n' · r) +
i det (n, n', r)`, which has no zeros where both potentials are defined.  Consequently the
integrals of the two potentials along a closed curve differ by an integer multiple of `4π`
(`GaussLinking.exists_int_integral_monopole_sub`).
-/

open MeasureTheory intervalIntegral

namespace GaussLinking

/-- The scalar product on `ℝ × ℝ × ℝ` is symmetric. -/
theorem dot3_comm (a b : ℝ × ℝ × ℝ) : dot3 a b = dot3 b a := by
  simp only [dot3]; ring

/-- Exchanging the last two arguments of the determinant changes its sign. -/
theorem det3_swap_right (a b c : ℝ × ℝ × ℝ) : det3 a c b = -det3 a b c := by
  simp only [det3]; ring

/-- Exchanging the first two arguments of the determinant changes its sign. -/
theorem det3_swap_left (a b c : ℝ × ℝ × ℝ) : det3 b a c = -det3 a b c := by
  simp only [det3]; ring

/-- The determinant vanishes when its last two arguments coincide. -/
theorem det3_self_right (a b : ℝ × ℝ × ℝ) : det3 a b b = 0 := by
  simp only [det3]; ring

/-- The relation between the four maximal minors of four vectors `a`, `b`, `c`, `d` of
three-space: the alternating sum of `det` of three of them times the scalar product of the
fourth with any vector `e` vanishes. -/
theorem det3_plucker (a b c d e : ℝ × ℝ × ℝ) :
    det3 b c d * dot3 a e - det3 a c d * dot3 b e + det3 a b d * dot3 c e
      - det3 a b c * dot3 d e = 0 := by
  simp only [det3, dot3]; ring

/-- The square of the determinant of three vectors is their Gram determinant. -/
theorem det3_sq (a b c : ℝ × ℝ × ℝ) :
    det3 a b c ^ 2 = dot3 a a * dot3 b b * dot3 c c + 2 * dot3 a b * dot3 b c * dot3 a c
      - dot3 a a * dot3 b c ^ 2 - dot3 b b * dot3 a c ^ 2 - dot3 c c * dot3 a b ^ 2 := by
  simp only [det3, dot3]; ring

/-- The monopole potential with unit vector `n`, at the point `r`, evaluated on the vector `ξ`:
`det (n, r, ξ) / (|r| (|r| + n · r))`.  It is a primitive of the solid-angle form on the
complement of the half-line spanned by `-n`. -/
noncomputable def monopole (n r ξ : ℝ × ℝ × ℝ) : ℝ :=
  det3 n r ξ / (Real.sqrt (dot3 r r) * (Real.sqrt (dot3 r r) + dot3 n r))

/-- A vector `r` with `|r| + n · r > 0` is not zero. -/
theorem dot3_self_pos_of_pos {n r : ℝ × ℝ × ℝ} (h : 0 < Real.sqrt (dot3 r r) + dot3 n r) :
    0 < dot3 r r := by
  by_contra h0
  have hr : r = 0 := by
    by_contra hr
    exact h0 (dot3_self_pos hr)
  subst hr
  simp [dot3] at h

/-- The real part of the function `Ψ` comparing the monopole potentials of `n` and `n'`. -/
noncomputable def psiRe (n n' r : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (dot3 r r) * (1 + dot3 n n') + dot3 n r + dot3 n' r

/-- The squared modulus of `Ψ`. -/
theorem psiRe_sq_add {n n' r : ℝ × ℝ × ℝ} (hn : dot3 n n = 1) (hn' : dot3 n' n' = 1) :
    psiRe n n' r ^ 2 + det3 n n' r ^ 2 =
      2 * (1 + dot3 n n') * (Real.sqrt (dot3 r r) + dot3 n r)
        * (Real.sqrt (dot3 r r) + dot3 n' r) := by
  have hρ : Real.sqrt (dot3 r r) ^ 2 = dot3 r r := Real.sq_sqrt (by
    simp only [dot3]; nlinarith [sq_nonneg r.1, sq_nonneg r.2.1, sq_nonneg r.2.2])
  have hg := det3_sq n n' r
  rw [dot3_comm n' r] at hg
  unfold psiRe
  generalize Real.sqrt (dot3 r r) = ρ at hρ
  rw [dot3_comm n' r]
  linear_combination hg + (dot3 n n' ^ 2 - 1) * hρ
    + (dot3 r r * dot3 n' n' - dot3 r n' ^ 2) * hn + (dot3 r r - dot3 n r ^ 2) * hn'

/-- The difference of two monopole potentials is twice the differential of the argument
of `Ψ`. -/
theorem monopole_sub_monopole {n n' r : ℝ × ℝ × ℝ} (hn : dot3 n n = 1) (hn' : dot3 n' n' = 1)
    (hc : dot3 n n' ≠ -1) (h1 : 0 < Real.sqrt (dot3 r r) + dot3 n r)
    (h2 : 0 < Real.sqrt (dot3 r r) + dot3 n' r) (ξ : ℝ × ℝ × ℝ) :
    monopole n r ξ - monopole n' r ξ =
      2 * ((psiRe n n' r * det3 n n' ξ
          - det3 n n' r * (dot3 r ξ / Real.sqrt (dot3 r r) * (1 + dot3 n n') + dot3 n ξ
              + dot3 n' ξ))
        / (psiRe n n' r ^ 2 + det3 n n' r ^ 2)) := by
  have hpos := dot3_self_pos_of_pos h1
  have hρpos : 0 < Real.sqrt (dot3 r r) := Real.sqrt_pos.mpr hpos
  have hρ : Real.sqrt (dot3 r r) ^ 2 = dot3 r r := Real.sq_sqrt hpos.le
  have hc' : 1 + dot3 n n' ≠ 0 := fun h => hc (by linarith)
  rw [psiRe_sq_add hn hn']
  unfold monopole psiRe
  -- the two instances of the relation between minors
  have p1 := det3_plucker n n' r ξ n
  have p2 := det3_plucker n n' r ξ n'
  have p3 := det3_plucker n n' r ξ r
  rw [dot3_comm n' n] at p1
  rw [dot3_comm r n, dot3_comm ξ n] at p1
  rw [dot3_comm r n', dot3_comm ξ n'] at p2
  rw [dot3_comm n r, dot3_comm n' r, dot3_comm ξ r] at p3
  generalize Real.sqrt (dot3 r r) = ρ at hρ hρpos h1 h2 ⊢
  have hρ0 : ρ ≠ 0 := hρpos.ne'
  have h1' : ρ + dot3 n r ≠ 0 := h1.ne'
  have h2' : ρ + dot3 n' r ≠ 0 := h2.ne'
  field_simp
  rw [dot3_comm n r, dot3_comm n' r] at *
  linear_combination (-ρ) * p1 + (-ρ) * p2 + ρ * det3 n' r ξ * hn - ρ * det3 n r ξ * hn'
    - (1 + dot3 n n') * p3 - (1 + dot3 n n') * det3 n n' ξ * hρ

/-! ### Continuity and derivatives along curves -/

section Curves

variable {α : Type*} [TopologicalSpace α]

/-- The scalar product of two continuous maps is continuous. -/
theorem continuous_dot3 {f g : α → ℝ × ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun s => dot3 (f s) (g s) := by
  unfold dot3
  fun_prop

/-- The determinant of three continuous maps is continuous. -/
theorem continuous_det3 {f g h : α → ℝ × ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun s => det3 (f s) (g s) (h s) := by
  unfold det3
  fun_prop

/-- The monopole potential is continuous along continuous maps `r`, `ξ` as long as `r` stays
off the half-line spanned by `-n`. -/
theorem continuous_monopole {n : ℝ × ℝ × ℝ} {r ξ : α → ℝ × ℝ × ℝ} (hr : Continuous r)
    (hξ : Continuous ξ) (h : ∀ s, 0 < Real.sqrt (dot3 (r s) (r s)) + dot3 n (r s)) :
    Continuous fun s => monopole n (r s) (ξ s) := by
  unfold monopole
  have hρ : Continuous fun s => Real.sqrt (dot3 (r s) (r s)) :=
    Real.continuous_sqrt.comp (continuous_dot3 hr hr)
  refine (continuous_det3 continuous_const hr hξ).div
    (hρ.mul (hρ.add (continuous_dot3 continuous_const hr))) fun s => ?_
  exact mul_ne_zero (Real.sqrt_pos.mpr (dot3_self_pos_of_pos (h s))).ne' (h s).ne'

end Curves

/-- Derivative of the scalar product of a constant vector with a path. -/
theorem hasDerivAt_dot3_const {n : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} {x' : ℝ × ℝ × ℝ} {s : ℝ}
    (hx : HasDerivAt x x' s) : HasDerivAt (fun s => dot3 n (x s)) (dot3 n x') s := by
  have d1 := hasDerivAt_c1 hx; have d2 := hasDerivAt_c2 hx; have d3 := hasDerivAt_c3 hx
  unfold dot3
  exact ((d1.const_mul n.1).fun_add (d2.const_mul n.2.1)).fun_add (d3.const_mul n.2.2)

/-- Derivative of the determinant of two constant vectors and a path. -/
theorem hasDerivAt_det3_const {n n' : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} {x' : ℝ × ℝ × ℝ} {s : ℝ}
    (hx : HasDerivAt x x' s) : HasDerivAt (fun s => det3 n n' (x s)) (det3 n n' x') s := by
  have h := hasDerivAt_det3 (hasDerivAt_const s n) (hasDerivAt_const s n') hx
  refine h.congr_deriv ?_
  simp only [det3, Prod.fst_zero, Prod.snd_zero]
  ring

/-- Derivative of the Euclidean length of a path that does not pass through the origin. -/
theorem hasDerivAt_sqrt_dot3_self {x : ℝ → ℝ × ℝ × ℝ} {x' : ℝ × ℝ × ℝ} {s : ℝ}
    (hx : HasDerivAt x x' s) (h0 : 0 < dot3 (x s) (x s)) :
    HasDerivAt (fun s => Real.sqrt (dot3 (x s) (x s)))
      (dot3 (x s) x' / Real.sqrt (dot3 (x s) (x s))) s := by
  have h := (hasDerivAt_dot3_self hx).sqrt h0.ne'
  refine h.congr_deriv ?_
  have : Real.sqrt (dot3 (x s) (x s)) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  field_simp

/-- For unit vectors `n ≠ -n'` the number `1 + n · n'` is positive. -/
theorem one_add_dot3_pos {n n' : ℝ × ℝ × ℝ} (hn : dot3 n n = 1) (hn' : dot3 n' n' = 1)
    (hc : dot3 n n' ≠ -1) : 0 < 1 + dot3 n n' := by
  have h : 0 ≤ dot3 (n + n') (n + n') := by
    simp only [dot3]
    nlinarith [sq_nonneg (n + n').1, sq_nonneg (n + n').2.1, sq_nonneg (n + n').2.2]
  have h2 : dot3 (n + n') (n + n') = dot3 n n + 2 * dot3 n n' + dot3 n' n' := by
    simp only [dot3, Prod.fst_add, Prod.snd_add]; ring
  rw [h2, hn, hn'] at h
  rcases (show 0 ≤ 1 + dot3 n n' by linarith).lt_or_eq with h3 | h3
  · exact h3
  · exact absurd (by linarith) hc

/-- **Integrality of the difference of two monopole potentials.** Let `x` be a closed
continuously differentiable curve in `ℝ × ℝ × ℝ` that stays off the half-lines spanned by `-n`
and by `-n'`, for unit vectors `n`, `n'` with `n' ≠ -n`.  Then the integrals along `x` of the
monopole potentials of `n` and of `n'` differ by an integer multiple of `4π`. -/
theorem exists_int_integral_monopole_sub_of_ne {x x' : ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    {n n' : ℝ × ℝ × ℝ} (hx : ∀ s, HasDerivAt x (x' s) s) (hx' : Continuous x')
    (hT : x T = x 0) (hn : dot3 n n = 1) (hn' : dot3 n' n' = 1) (hc : dot3 n n' ≠ -1)
    (h1 : ∀ s, 0 < Real.sqrt (dot3 (x s) (x s)) + dot3 n (x s))
    (h2 : ∀ s, 0 < Real.sqrt (dot3 (x s) (x s)) + dot3 n' (x s)) :
    ∃ k : ℤ, (∫ s in (0:ℝ)..T, monopole n (x s) (x' s))
      - ∫ s in (0:ℝ)..T, monopole n' (x s) (x' s) = k * (4 * Real.pi) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun s => (hx s).continuousAt
  have hpos : ∀ s, 0 < dot3 (x s) (x s) := fun s => dot3_self_pos_of_pos (h1 s)
  have hρpos : ∀ s, 0 < Real.sqrt (dot3 (x s) (x s)) := fun s => Real.sqrt_pos.mpr (hpos s)
  have hρc : Continuous fun s => Real.sqrt (dot3 (x s) (x s)) :=
    Real.continuous_sqrt.comp (continuous_dot3 hxc hxc)
  have hcpos := one_add_dot3_pos hn hn' hc
  -- the curve `Ψ ∘ x` in the plane
  set X : ℝ → ℝ := fun s => psiRe n n' (x s) with hX
  set Y : ℝ → ℝ := fun s => det3 n n' (x s) with hY
  set X' : ℝ → ℝ := fun s => dot3 (x s) (x' s) / Real.sqrt (dot3 (x s) (x s)) * (1 + dot3 n n')
    + dot3 n (x' s) + dot3 n' (x' s) with hX'
  set Y' : ℝ → ℝ := fun s => det3 n n' (x' s) with hY'
  have hXd : ∀ s, HasDerivAt X (X' s) s := by
    intro s
    have a1 := (hasDerivAt_sqrt_dot3_self (hx s) (hpos s)).mul_const (1 + dot3 n n')
    have a2 := hasDerivAt_dot3_const (n := n) (hx s)
    have a3 := hasDerivAt_dot3_const (n := n') (hx s)
    exact (a1.fun_add a2).fun_add a3
  have hYd : ∀ s, HasDerivAt Y (Y' s) s := fun s => hasDerivAt_det3_const (hx s)
  have hX'c : Continuous X' := by
    refine (((continuous_dot3 hxc hx').div hρc fun s => (hρpos s).ne').mul continuous_const).add
      (continuous_dot3 continuous_const hx') |>.add (continuous_dot3 continuous_const hx')
  have hY'c : Continuous Y' := continuous_det3 continuous_const continuous_const hx'
  have hsq : ∀ s, X s ^ 2 + Y s ^ 2 = 2 * (1 + dot3 n n')
      * (Real.sqrt (dot3 (x s) (x s)) + dot3 n (x s))
      * (Real.sqrt (dot3 (x s) (x s)) + dot3 n' (x s)) := fun s => psiRe_sq_add hn hn'
  have hsqpos : ∀ s, 0 < X s ^ 2 + Y s ^ 2 := by
    intro s
    rw [hsq s]
    exact mul_pos (mul_pos (mul_pos two_pos hcpos) (h1 s)) (h2 s)
  have h0 : ∀ s, X s ≠ 0 ∨ Y s ≠ 0 := by
    intro s
    by_contra hcon
    push Not at hcon
    have := hsqpos s
    rw [hcon.1, hcon.2] at this
    norm_num at this
  have hXT : X T = X 0 := by simp only [hX, hT]
  have hYT : Y T = Y 0 := by simp only [hY, hT]
  obtain ⟨k, hk⟩ := WindingIntegral.exists_int_integral_eq hXd hYd hX'c hY'c h0 hXT hYT
  refine ⟨k, ?_⟩
  have hm1 : Continuous fun s => monopole n (x s) (x' s) := continuous_monopole hxc hx' h1
  have hm2 : Continuous fun s => monopole n' (x s) (x' s) := continuous_monopole hxc hx' h2
  rw [← integral_sub (hm1.intervalIntegrable 0 T) (hm2.intervalIntegrable 0 T)]
  have hpt : ∀ s, monopole n (x s) (x' s) - monopole n' (x s) (x' s) =
      2 * ((X s * Y' s - Y s * X' s) / (X s ^ 2 + Y s ^ 2)) := fun s =>
    monopole_sub_monopole hn hn' hc (h1 s) (h2 s) (x' s)
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, hk]
  ring
