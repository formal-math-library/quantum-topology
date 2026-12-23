/-
Periodic diagrams of torus knots.
-/
import Canon.Knot.RotationSymmetry
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Knot.StandardCurves

/-!
# Periodic diagrams of torus knots

Seen from above, the torus knot of type `(m, n)` turns `m` times about the origin while its
distance from the origin goes up and down `n` times.  This gives a plane diagram for all coprime
positive numbers `m` and `n`, which is periodic of period `d` exactly if `d` divides `n`.  The torus
knot of type `(n, m)` is the same knot, so that it has periodic diagrams for the divisors of `m`
too.  For `m = 3` and `n = 4` this is the diagram of period four that the source shows.
-/

noncomputable section

open Real Diagram
open scoped ContDiff

namespace Checks.TorusPeriod

section Dvd

/-- The rotation of the plane by the angle `θ`. -/
def turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos θ * x 0 - sin θ * x 1, sin θ * x 0 + cos θ * x 1]

/-- Rotations add up. -/
theorem turn_add (θ φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    turn (θ + φ) x = turn θ (turn φ x) := by
  ext j
  fin_cases j <;> simp [turn, cos_add, sin_add] <;> ring

/-- The rotation by the angle zero. -/
theorem turn_zero (x : EuclideanSpace ℝ (Fin 2)) : turn 0 x = x := by
  ext j
  fin_cases j <;> simp [turn]

/-- A rotation is linear. -/
theorem turn_smul (θ r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : turn θ (r • x) = r • turn θ x := by
  ext j
  fin_cases j <;> simp [turn] <;> ring

/-- A rotation turns the tangent vectors of a curve. -/
theorem hasDerivAt_turn (θ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => turn θ (f u)) (turn θ f') t := by
  rw [Knot.hasDerivAt_euclidean_iff] at h ⊢
  intro j
  fin_cases j
  · exact ((h 0).const_mul _).sub ((h 1).const_mul _)
  · exact ((h 0).const_mul _).add ((h 1).const_mul _)

/-- A periodic diagram is periodic for every divisor of the period. -/
theorem isRotationInvariant_of_dvd {k p d : ℕ} {D : PlaneDiagram k} (h : D.IsRotationInvariant p)
    (hd : d ∣ p) : D.IsRotationInvariant d := by
  obtain ⟨hp, h0, h⟩ := h
  obtain ⟨c, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right hp
  have hc0 : 0 < c := Nat.pos_of_mul_pos_left hp
  have hD (i : Fin k) (t : ℝ) : HasDerivAt (D i) (deriv (D i) t) t :=
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  have key (e : ℕ) : ∀ i t, ∃ (j : Fin k) (s : ℝ),
      turn (e * (2 * π / (d * c : ℕ))) (D i t) = D j s ∧
      (D.IsOver j s ↔ D.IsOver i t) ∧ ∃ r : ℝ, 0 < r ∧
        turn (e * (2 * π / (d * c : ℕ))) (deriv (D i) t) = r • deriv (D j) s := by
    induction e with
    | zero =>
      intro i t
      rw [Nat.cast_zero, zero_mul, turn_zero, turn_zero]
      exact ⟨i, t, rfl, Iff.rfl, 1, one_pos, (one_smul ℝ _).symm⟩
    | succ e ih =>
      intro i t
      obtain ⟨j, s, h1, h2, r, hr, h3⟩ := ih i t
      obtain ⟨j', s', h1', h2', r', hr', h3'⟩ := h j s
      have h3'' := (hasDerivAt_turn (2 * π / (d * c : ℕ)) (hD j s)).deriv.symm.trans h3'
      refine ⟨j', s', ?_, h2'.trans h2, r * r', mul_pos hr hr', ?_⟩
      · rw [Nat.cast_succ, add_one_mul, add_comm, turn_add, h1]
        exact h1'
      · rw [Nat.cast_succ, add_one_mul, add_comm, turn_add, h3, turn_smul, h3'', smul_smul]
  have hcd : (c : ℝ) * (2 * π / (d * c : ℕ)) = 2 * π / d := by
    have : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc0.ne'
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
    push_cast
    field_simp
  refine ⟨hd0, h0, fun i t => ?_⟩
  obtain ⟨j, s, h1, h2, r, hr, h3⟩ := key c i t
  rw [hcd] at h1 h3
  exact ⟨j, s, h1, h2, r, hr, (hasDerivAt_turn _ (hD i t)).deriv.trans h3⟩

end Dvd

section Torus

variable (m n : ℕ)

/-- The torus knot of type `(m, n)` seen from above. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(2 + cos (n * t)) * cos (m * t), (2 + cos (n * t)) * sin (m * t)]

/-- The cosine and the sine of `n t` have period `2π`. -/
theorem periodic_trig (t : ℝ) : cos (n * (t + 2 * π)) = cos (n * t) ∧
    sin (n * (t + 2 * π)) = sin (n * t) := by
  rw [mul_add]
  exact ⟨cos_add_nat_mul_two_pi _ n, sin_add_nat_mul_two_pi _ n⟩

/-- The picture is a closed curve. -/
theorem periodic_curve : Function.Periodic (curve m n) (2 * π) := fun t => by
  simp only [curve, periodic_trig]

/-- The tangent vectors of the picture. -/
theorem deriv_curve (t : ℝ) : deriv (curve m n) t =
    !₂[-(n * sin (n * t)) * cos (m * t) - m * (2 + cos (n * t)) * sin (m * t),
      -(n * sin (n * t)) * sin (m * t) + m * (2 + cos (n * t)) * cos (m * t)] := by
  refine HasDerivAt.deriv ?_
  rw [Knot.hasDerivAt_euclidean_iff]
  have hn := (Knot.hasDerivAt_cos_mul n t).const_add 2
  intro j
  fin_cases j
  · exact (hn.mul (Knot.hasDerivAt_cos_mul m t)).congr_deriv (by simp; ring)
  · exact (hn.mul (Knot.hasDerivAt_sin_mul m t)).congr_deriv (by simp; ring)

variable {m n}

/-- Two branches through one point of the picture have opposite, non-zero heights. -/
theorem curve_double_point (hmn : Nat.Coprime m n) {s t : ℝ} (h : curve m n s = curve m n t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    cos (n * s) = cos (n * t) ∧ cos (m * s) = cos (m * t) ∧ sin (m * s) = sin (m * t) ∧
      sin (n * s) = -sin (n * t) ∧ sin (n * t) ≠ 0 := by
  have hx : (2 + cos (n * s)) * cos (m * s) = (2 + cos (n * t)) * cos (m * t) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have hy : (2 + cos (n * s)) * sin (m * s) = (2 + cos (n * t)) * sin (m * t) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have ps := neg_one_le_cos (n * s)
  have pt := neg_one_le_cos (n * t)
  have hc : cos (n * s) = cos (n * t) := by
    have e : (2 + cos (n * s)) ^ 2 = (2 + cos (n * t)) ^ 2 := by
      calc (2 + cos (n * s)) ^ 2 = ((2 + cos (n * s)) * cos (m * s)) ^ 2 +
            ((2 + cos (n * s)) * sin (m * s)) ^ 2 := by
            linear_combination -(2 + cos (n * s)) ^ 2 * sin_sq_add_cos_sq (m * s)
        _ = (2 + cos (n * t)) ^ 2 := by
            rw [hx, hy]; linear_combination (2 + cos (n * t)) ^ 2 * sin_sq_add_cos_sq (m * t)
    nlinarith
  rw [hc] at hx hy
  have cm := mul_left_cancel₀ (by linarith) hx
  have sm := mul_left_cancel₀ (by linarith) hy
  have key : sin (n * s) ≠ sin (n * t) := fun e => hne (by
    obtain ⟨a, ha⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj cm sm)
    obtain ⟨b, hb⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc e)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hmn
    have huv' : (u : ℝ) * m + v * n = 1 := mod_cast huv
    refine ⟨u * a + v * b, ?_⟩
    push_cast
    linear_combination u * ha + v * hb - (s - t) * huv')
  have hsq : sin (n * s) ^ 2 = sin (n * t) ^ 2 := by rw [sin_sq, sin_sq, hc]
  have hopp := (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left key
  exact ⟨hc, cm, sm, hopp, fun h0 => key (by rw [hopp, h0, neg_zero])⟩

/-- The parameter `t` is at a double point of the picture. -/
def IsCrossing (m n : ℕ) (t : ℝ) : Prop :=
  ∃ u, curve m n t = curve m n u ∧ ¬ ∃ k : ℤ, t - u = k * (2 * π)

/-- The plane diagram of the torus knot of type `(m, n)`, for coprime positive `m` and `n`: at a
double point the branch with the greater height `sin (n t)` passes over. -/
def diagram (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) : PlaneDiagram 1 where
  toFun _ := curve m n
  contDiff' _ := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [curve] <;> fun_prop
  periodic' _ := periodic_curve m n
  deriv_ne_zero' _ t h := by
    rw [deriv_curve] at h
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at a b
    have q : m * (2 + cos (n * t)) = 0 := by
      linear_combination cos (m * t) * b - sin (m * t) * a -
        m * (2 + cos (n * t)) * sin_sq_add_cos_sq (m * t)
    have := (mul_eq_zero.1 q).resolve_left (Nat.cast_ne_zero.2 hm.ne')
    linarith [neg_one_le_cos (n * t)]
  transversal' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨cn, cm, sm, hopp, h0⟩ := curve_double_point hmn h hne'
    refine linearIndependent_of_planeDet_ne_zero ?_
    have hd : planeDet (deriv (curve m n) s) (deriv (curve m n) t) =
        2 * m * n * (2 + cos (n * t)) * sin (n * t) := by
      rw [deriv_curve, deriv_curve]
      simp [planeDet, cn, cm, sm, hopp]
      linear_combination
        2 * m * n * (2 + cos (n * t)) * sin (n * t) * sin_sq_add_cos_sq (m * t)
    rw [hd]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have : 2 + cos (n * t) ≠ 0 := by linarith [neg_one_le_cos (n * t)]
    positivity
  no_triple' i j k s t u h h' := by
    by_contra hc
    simp only [SameParam, Subsingleton.elim i j, Subsingleton.elim j k, true_and, not_or] at hc
    obtain ⟨-, -, -, e1, h0⟩ := curve_double_point hmn h hc.1
    obtain ⟨-, -, -, e2, -⟩ := curve_double_point hmn h' hc.2.1
    obtain ⟨-, -, -, e3, h3⟩ := curve_double_point hmn (h.trans h') hc.2.2
    exact h3 (by linarith)
  IsOver _ t := IsCrossing m n t ∧ 0 < sin (n * t)
  isOver_periodic' _ t := by
    refine and_congr (exists_congr fun u => and_congr (by rw [periodic_curve m n t])
      (not_congr ⟨?_, ?_⟩)) (by rw [(periodic_trig n t).2])
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by push_cast; linarith⟩
  isOver_crossing' i s h := by
    obtain ⟨⟨u, hu, hne⟩, -⟩ := h
    exact ⟨i, u, hu, fun h' => hne h'.2⟩
  isOver_xor' i j s t h hne := by
    have hne' : ¬ ∃ k : ℤ, s - t = k * (2 * π) := fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    obtain ⟨-, -, -, hopp, h0⟩ := curve_double_point hmn h hne'
    have cs : IsCrossing m n s := ⟨t, h, hne'⟩
    have ct : IsCrossing m n t :=
      ⟨s, h.symm, fun ⟨k, hk⟩ => hne' ⟨-k, by push_cast; linarith⟩⟩
    simp only [cs, ct, true_and, hopp]
    rcases lt_or_gt_of_ne h0 with h | h <;> simp [h, h.le]

/-- The rotation by `2π / n` moves the picture along itself. -/
theorem exists_turn_curve (hn : 0 < n) (hmn : Nat.Coprime m n) : ∃ (a : ℤ) (τ : ℝ),
    n * τ = a * (2 * π) ∧ ∀ t, turn (2 * π / n) (curve m n t) = curve m n (t + τ) := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hmn
  have hab' : (a : ℝ) * m + b * n = 1 := mod_cast hab
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : n * (a * (2 * π) / n) = a * (2 * π) := by field_simp
  have h2 : m * (a * (2 * π) / n) = 2 * π / n - b * (2 * π) := by
    field_simp
    linear_combination hab'
  refine ⟨a, a * (2 * π) / n, h1, fun t => ?_⟩
  have e : m * (t + a * (2 * π) / n) = m * t + 2 * π / n - b * (2 * π) := by rw [mul_add, h2]; ring
  have e1 : cos (n * (t + a * (2 * π) / n)) = cos (n * t) := by
    rw [mul_add, h1, cos_add_int_mul_two_pi]
  have e2 : cos (m * (t + a * (2 * π) / n)) = cos (m * t + 2 * π / n) := by
    rw [e, cos_sub_int_mul_two_pi]
  have e3 : sin (m * (t + a * (2 * π) / n)) = sin (m * t + 2 * π / n) := by
    rw [e, sin_sub_int_mul_two_pi]
  ext j
  fin_cases j <;> simp [turn, curve, e1, e2, e3] <;> simp only [cos_add, sin_add] <;> ring

/-- A rotation that moves the picture along itself carries double points to double points. -/
theorem isCrossing_add {θ τ : ℝ} (h : ∀ t, turn θ (curve m n t) = curve m n (t + τ)) (t : ℝ) :
    IsCrossing m n (t + τ) ↔ IsCrossing m n t := by
  have inj {x y} (hxy : turn θ x = turn θ y) : x = y := by
    rw [← turn_zero x, ← turn_zero y, ← neg_add_cancel θ, turn_add, hxy, turn_add]
  constructor
  · rintro ⟨u, hu, hne⟩
    refine ⟨u - τ, inj ?_, fun ⟨k, hk⟩ => hne ⟨k, by linarith⟩⟩
    rw [h, h, sub_add_cancel, hu]
  · rintro ⟨u, hu, hne⟩
    exact ⟨u + τ, by rw [← h, ← h, hu], fun ⟨k, hk⟩ => hne ⟨k, by linarith⟩⟩

/-- **The periods of the diagrams of torus knots.**  The diagram of the torus knot of type `(m, n)`
that turns `m` times about the origin is periodic exactly for the divisors of `n`. -/
theorem isRotationInvariant_diagram_iff (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (d : ℕ) :
    (diagram hm hn hmn).IsRotationInvariant d ↔ d ∣ n := by
  constructor
  · rintro ⟨hd, -, h⟩
    obtain ⟨j, s, hs, -⟩ := h 0 0
    have a : (2 + 1) * cos (2 * π / d) = (2 + cos (n * s)) * cos (m * s) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
      simp [planeTurnBy, diagram, curve] at this
      linarith
    have b : (2 + 1) * sin (2 * π / d) = (2 + cos (n * s)) * sin (m * s) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
      simp [planeTurnBy, diagram, curve] at this
      linarith
    have hr : (2 + cos (n * s)) ^ 2 = (2 + 1) ^ 2 := by
      linear_combination -(2 + cos (n * s)) ^ 2 * sin_sq_add_cos_sq (m * s) +
        (2 + 1) ^ 2 * sin_sq_add_cos_sq (2 * π / d) -
        ((cos (2 * π / d) * (2 + 1)) + (2 + cos (n * s)) * cos (m * s)) * a -
        ((sin (2 * π / d) * (2 + 1)) + (2 + cos (n * s)) * sin (m * s)) * b
    have h1 : cos (n * s) = 1 := by nlinarith [neg_one_le_cos (n * s)]
    rw [h1] at a b
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h1
    obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ (by norm_num) a) (mul_left_cancel₀ (by norm_num) b))
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    refine Int.natCast_dvd_natCast.1 ⟨m * k + l * n, ?_⟩
    have hl' : 2 * π - d * (m * s) = d * (2 * π * l) := by rw [← hl]; field_simp
    have : (n : ℝ) = d * (m * k + l * n) := by
      refine mul_left_cancel₀ two_pi_pos.ne' ?_
      linear_combination n * hl' - d * m * hk
    exact_mod_cast this
  · refine isRotationInvariant_of_dvd ?_
    obtain ⟨a, τ, hτ, h⟩ := exists_turn_curve hn hmn
    refine ⟨hn, fun i t h0 => ?_, fun i t => ⟨i, t + τ, h t, ?_, 1, one_pos, ?_⟩⟩
    · have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      have := neg_one_le_cos (n * t)
      simp [diagram, curve] at a b
      rcases a with a | a <;> rcases b with b | b <;> nlinarith [sin_sq_add_cos_sq (m * t)]
    · refine and_congr (isCrossing_add h t) ?_
      rw [mul_add, hτ, sin_add_int_mul_two_pi]
    · rw [one_smul, show (fun u => planeTurnBy n (diagram hm hn hmn i u)) =
        fun u => diagram hm hn hmn i (u + τ) from funext h]
      exact deriv_comp_add_const _ _ _

end Torus

end Checks.TorusPeriod
