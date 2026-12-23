/-
The Goldman pairing of the group of the surface of genus two at a quaternion representation.
-/
import Canon.Lemmas.Matrix.PairSum
import Canon.Lemmas.SU2Rep.QuaternionConj
import Canon.Lemmas.SU2Rep.TraceFrame
import Canon.Lemmas.SU2Rep.TwistPairing

/-!
# The Goldman pairing at a quaternion representation in genus two

Let a group have two pairs of elements `a 0`, `b 0` and `a 1`, `b 1`, and a representation `ρ` in
`SU(2)` that sends them to the quaternion units `i`, `j` and `j`, `i`.  This file computes the
Goldman pairing `SU2Rep.goldmanForm` of two crossed homomorphisms at this representation from
the coordinates of their values on the four elements, and then, when the product of the two
commutators is trivial, from their derivatives of the trace functions of the six elements
`a 0 * b 0`, `a 0 * a 1`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1`; the derivative of
the trace function of `δ` along `u` is `Re tr (u δ * ρ δ)`.  In these six linear forms
`ℓ 1, …, ℓ 6` the pairing is `-(ℓ 1 ∧ ℓ 2) / 2 + (ℓ 3 ∧ ℓ 6) / 2 + (ℓ 4 ∧ ℓ 5) / 2`.  So the third
exterior power of the pairing is a negative multiple of `ℓ 1 ∧ ⋯ ∧ ℓ 6`, and on a symplectic
basis the six forms have determinant `-8`: the six trace functions are a negatively oriented
system of coordinates for the symplectic orientation, and they become positively oriented when
the first two are exchanged.

## Main results

* `Casson.goldmanForm_quaternion`: the pairing as a bilinear form in the twelve coordinates.
* `Casson.crossed_commutatorProd_quaternion`: the value of a crossed homomorphism on the product
  of the two commutators.
* `Casson.re_trace_quaternion`: the derivatives of the six trace functions.
* `Casson.goldmanForm_quaternion_eq_re_trace`: the pairing in terms of these derivatives.
* `Casson.pairSum_goldmanForm_quaternion`: for six crossed homomorphisms, the pair sum of the
  matrix of their pairings is `-6` times the determinant of the matrix of their derivatives.
* `Casson.det_re_trace_of_symplectic_quaternion`: on a symplectic basis this determinant is
  `-8`, and `8` after the first two trace functions are exchanged;
  `Casson.det_re_trace_of_neg_symplectic_quaternion`: the signs are reversed on a basis with
  the opposite values.
* `Casson.exists_cocycle_surfaceGroup_two`, `Casson.exists_symplectic_frame_surfaceGroup_two`:
  the crossed homomorphisms of the group of the surface of genus two at such a representation,
  and a symplectic basis of them modulo the coboundaries.
-/

open Matrix

namespace Casson

open SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The Goldman pairing at a representation with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i` of
two functions `u`, `v`, the first a crossed homomorphism, whose values on `a 0`, `b 0`, `a 1`,
`b 1` have the coordinates `x 0`, `x 1`, `x 2`, `x 3` and `y 0`, `y 1`, `y 2`, `y 3`. -/
theorem goldmanForm_quaternion (a b : Fin 2 → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ g h : Γ, u (g * h) = u g + (ρ g).1 * u h * (ρ g)⁻¹.1)
    (x y : Fin 4 → Fin 3 → ℝ)
    (hx0 : u (a 0) = su2Mat (x 0 0) (x 0 1) (x 0 2))
    (hx1 : u (b 0) = su2Mat (x 1 0) (x 1 1) (x 1 2))
    (hx2 : u (a 1) = su2Mat (x 2 0) (x 2 1) (x 2 2))
    (hx3 : u (b 1) = su2Mat (x 3 0) (x 3 1) (x 3 2))
    (hy0 : v (a 0) = su2Mat (y 0 0) (y 0 1) (y 0 2))
    (hy1 : v (b 0) = su2Mat (y 1 0) (y 1 1) (y 1 2))
    (hy2 : v (a 1) = su2Mat (y 2 0) (y 2 1) (y 2 2))
    (hy3 : v (b 1) = su2Mat (y 3 0) (y 3 1) (y 3 2)) :
    goldmanForm a b ρ u v =
      4 * x 0 0 * y 0 0 - 2 * x 0 0 * y 1 0 - 8 * x 0 0 * y 3 0 - 2 * x 0 1 * y 1 1
        + 4 * x 0 2 * y 0 2 - 6 * x 0 2 * y 1 2 + 8 * x 0 2 * y 2 2 - 8 * x 0 2 * y 3 2
        + 2 * x 1 0 * y 0 0 + 2 * x 1 1 * y 0 1 + 4 * x 1 1 * y 1 1 - 8 * x 1 1 * y 2 1
        - 2 * x 1 2 * y 0 2 + 4 * x 1 2 * y 1 2 - 8 * x 1 2 * y 2 2 + 8 * x 1 2 * y 3 2
        - 2 * x 2 0 * y 3 0 + 4 * x 2 1 * y 2 1 - 2 * x 2 1 * y 3 1 + 4 * x 2 2 * y 2 2
        - 6 * x 2 2 * y 3 2 + 2 * x 3 0 * y 2 0 + 4 * x 3 0 * y 3 0 + 2 * x 3 1 * y 2 1
        - 2 * x 3 2 * y 2 2 + 4 * x 3 2 * y 3 2 := by
  have hu1 : u 1 = 0 := crossed_one ρ hu
  have hC0 : commutatorProd a b ((0 : Fin 2) : ℕ) = 1 := by
    simp [commutatorProd]
  have hC1 : commutatorProd a b ((1 : Fin 2) : ℕ) = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ := by
    simp [commutatorProd, List.ofFn_succ]
  simp only [goldmanForm, Fin.sum_univ_two, hC0, hC1, cupForm, one_mul]
  simp only [(mul_assoc : ∀ p q r : Γ, p * q * r = p * (q * r))]
  simp only [hu, hu1, crossed_inv ρ hu, conj_map_mul ρ, map_one, map_inv, inv_inv, inv_one,
    OneMemClass.coe_one, one_mul, mul_one, hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, ha0, hb0,
    ha1, hb1, diagI_conj_su2Mat, inv_diagI_conj_su2Mat, rotJ_conj_su2Mat, inv_rotJ_conj_su2Mat,
    su2Mat_add, su2Mat_neg, zero_mul, Matrix.trace_zero, Complex.zero_re,
    re_trace_su2Mat_mul]
  ring

/-- The value on `⁅a 0, b 0⁆ ⁅a 1, b 1⁆` of a crossed homomorphism at a representation with
`a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`, from the coordinates `x 0`, `x 1`, `x 2`, `x 3` of
its values on `a 0`, `b 0`, `a 1`, `b 1`. -/
theorem crossed_commutatorProd_quaternion (a b : Fin 2 → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ g h : Γ, u (g * h) = u g + (ρ g).1 * u h * (ρ g)⁻¹.1)
    (x : Fin 4 → Fin 3 → ℝ)
    (hx0 : u (a 0) = su2Mat (x 0 0) (x 0 1) (x 0 2))
    (hx1 : u (b 0) = su2Mat (x 1 0) (x 1 1) (x 1 2))
    (hx2 : u (a 1) = su2Mat (x 2 0) (x 2 1) (x 2 2))
    (hx3 : u (b 1) = su2Mat (x 3 0) (x 3 1) (x 3 2)) :
    u (commutatorProd a b 2) =
      su2Mat (2 * (x 0 0 - x 3 0)) (2 * (x 2 1 - x 1 1))
        (2 * (x 0 2 - x 1 2 + x 2 2 - x 3 2)) := by
  have hC2 : commutatorProd a b 2 =
      a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * (a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹) := by
    simp [commutatorProd, List.ofFn_succ]
  rw [hC2]
  simp only [(mul_assoc : ∀ p q r : Γ, p * q * r = p * (q * r))]
  simp only [hu, crossed_inv ρ hu, map_inv, inv_inv, hx0, hx1, hx2, hx3, ha0, hb0, ha1, hb1,
    diagI_conj_su2Mat, inv_diagI_conj_su2Mat, rotJ_conj_su2Mat, inv_rotJ_conj_su2Mat,
    su2Mat_add, su2Mat_neg]
  congr 1 <;> ring

/-- The derivatives `Re tr (u δ * ρ δ)` of the trace functions of `δ = a 0 * b 0`, `a 0 * a 1`,
`b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` at a representation `ρ` with `a 0 ↦ i`,
`b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`, along a crossed homomorphism `u` whose values on `a 0`, `b 0`,
`a 1`, `b 1` have the coordinates `x 0`, `x 1`, `x 2`, `x 3`. -/
theorem re_trace_quaternion (a b : Fin 2 → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ∀ g h : Γ, u (g * h) = u g + (ρ g).1 * u h * (ρ g)⁻¹.1)
    (x : Fin 4 → Fin 3 → ℝ)
    (hx0 : u (a 0) = su2Mat (x 0 0) (x 0 1) (x 0 2))
    (hx1 : u (b 0) = su2Mat (x 1 0) (x 1 1) (x 1 2))
    (hx2 : u (a 1) = su2Mat (x 2 0) (x 2 1) (x 2 2))
    (hx3 : u (b 1) = su2Mat (x 3 0) (x 3 1) (x 3 2)) :
    (Matrix.trace (u (a 0 * b 0) * (ρ (a 0 * b 0)).1)).re = -2 * x 0 2 + 2 * x 1 2 ∧
      (Matrix.trace (u (a 0 * a 1) * (ρ (a 0 * a 1)).1)).re = -2 * x 0 2 + 2 * x 2 2 ∧
      (Matrix.trace (u (b 0) * (ρ (b 0)).1)).re = -2 * x 1 1 ∧
      (Matrix.trace (u (a 0) * (ρ (a 0)).1)).re = -2 * x 0 0 ∧
      (Matrix.trace (u (a 0 * b 0 * a 1) * (ρ (a 0 * b 0 * a 1)).1)).re =
        2 * x 0 0 + 2 * x 1 0 - 2 * x 2 0 ∧
      (Matrix.trace (u (a 0 * b 0 * b 1) * (ρ (a 0 * b 0 * b 1)).1)).re =
        -2 * x 0 1 + 2 * x 1 1 + 2 * x 3 1 := by
  have hk : diagI.1 * rotJ.1 = su2Mat 0 0 1 := by
    rw [coe_diagI, coe_rotJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hkj : su2Mat 0 0 1 * rotJ.1 = su2Mat (-1) 0 0 := by
    rw [coe_rotJ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hki : su2Mat 0 0 1 * diagI.1 = su2Mat 0 1 0 := by
    rw [coe_diagI]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have w0 : (ρ (a 0 * b 0)).1 = su2Mat 0 0 1 := by
    rw [map_mul, ha0, hb0, Submonoid.coe_mul, hk]
  have w1 : (ρ (a 0 * a 1)).1 = su2Mat 0 0 1 := by
    rw [map_mul, ha0, ha1, Submonoid.coe_mul, hk]
  have w2 : (ρ (b 0)).1 = su2Mat 0 1 0 := by rw [hb0, coe_rotJ_eq_su2Mat]
  have w3 : (ρ (a 0)).1 = su2Mat 1 0 0 := by rw [ha0, coe_diagI_eq_su2Mat]
  have w4 : (ρ (a 0 * b 0 * a 1)).1 = su2Mat (-1) 0 0 := by
    rw [map_mul, map_mul, ha0, hb0, ha1, Submonoid.coe_mul, Submonoid.coe_mul, hk, hkj]
  have w5 : (ρ (a 0 * b 0 * b 1)).1 = su2Mat 0 1 0 := by
    rw [map_mul, map_mul, ha0, hb0, hb1, Submonoid.coe_mul, Submonoid.coe_mul, hk, hki]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [w0, hu, hx0, hx1, ha0, diagI_conj_su2Mat, su2Mat_add, re_trace_su2Mat_mul]
    ring
  · simp only [w1, hu, hx0, hx2, ha0, diagI_conj_su2Mat, su2Mat_add, re_trace_su2Mat_mul]
    ring
  · simp only [w2, hx1, re_trace_su2Mat_mul]
    ring
  · simp only [w3, hx0, re_trace_su2Mat_mul]
    ring
  · simp only [w4]
    simp only [(mul_assoc : ∀ p q r : Γ, p * q * r = p * (q * r))]
    simp only [hu, hx0, hx1, hx2, ha0, hb0, diagI_conj_su2Mat, rotJ_conj_su2Mat, su2Mat_add,
      re_trace_su2Mat_mul]
    ring
  · simp only [w5]
    simp only [(mul_assoc : ∀ p q r : Γ, p * q * r = p * (q * r))]
    simp only [hu, hx0, hx1, hx3, ha0, hb0, diagI_conj_su2Mat, rotJ_conj_su2Mat, su2Mat_add,
      re_trace_su2Mat_mul]
    ring

/-- The Goldman pairing of two crossed homomorphisms `u`, `v` of a group in which
`⁅a 0, b 0⁆ ⁅a 1, b 1⁆ = 1`, at a representation `ρ` with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`,
`b 1 ↦ i`, in terms of the derivatives `ℓ 1, …, ℓ 6` of the trace functions of `a 0 * b 0`,
`a 0 * a 1`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1`, written `ℓ u = Re tr (u δ * ρ δ)`
for the element `δ`: it is `-(ℓ 1 ∧ ℓ 2) / 2 + (ℓ 3 ∧ ℓ 6) / 2 + (ℓ 4 ∧ ℓ 5) / 2`. -/
theorem goldmanForm_quaternion_eq_re_trace (a b : Fin 2 → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) (hR : commutatorProd a b 2 = 1)
    {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ)
    (ℓ : Fin 6 → (Γ → Matrix (Fin 2) (Fin 2) ℂ) → ℝ)
    (hℓ : ∀ i w, ℓ i w =
      (Matrix.trace (w (![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i) *
        (ρ (![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i)).1)).re) :
    goldmanForm a b ρ u v =
      -(1 / 2) * (ℓ 0 u * ℓ 1 v - ℓ 1 u * ℓ 0 v) + 1 / 2 * (ℓ 2 u * ℓ 5 v - ℓ 5 u * ℓ 2 v)
        + 1 / 2 * (ℓ 3 u * ℓ 4 v - ℓ 4 u * ℓ 3 v) := by
  set x : Fin 4 → Fin 3 → ℝ := fun g k => su2Coord (u (![a 0, b 0, a 1, b 1] g)) k with hx
  set y : Fin 4 → Fin 3 → ℝ := fun g k => su2Coord (v (![a 0, b 0, a 1, b 1] g)) k with hy
  have hx0 : u (a 0) = su2Mat (x 0 0) (x 0 1) (x 0 2) := (su2Mat_su2Coord (hu.1 _)).symm
  have hx1 : u (b 0) = su2Mat (x 1 0) (x 1 1) (x 1 2) := (su2Mat_su2Coord (hu.1 _)).symm
  have hx2 : u (a 1) = su2Mat (x 2 0) (x 2 1) (x 2 2) := (su2Mat_su2Coord (hu.1 _)).symm
  have hx3 : u (b 1) = su2Mat (x 3 0) (x 3 1) (x 3 2) := (su2Mat_su2Coord (hu.1 _)).symm
  have hy0 : v (a 0) = su2Mat (y 0 0) (y 0 1) (y 0 2) := (su2Mat_su2Coord (hv.1 _)).symm
  have hy1 : v (b 0) = su2Mat (y 1 0) (y 1 1) (y 1 2) := (su2Mat_su2Coord (hv.1 _)).symm
  have hy2 : v (a 1) = su2Mat (y 2 0) (y 2 1) (y 2 2) := (su2Mat_su2Coord (hv.1 _)).symm
  have hy3 : v (b 1) = su2Mat (y 3 0) (y 3 1) (y 3 2) := (su2Mat_su2Coord (hv.1 _)).symm
  -- the relation, in coordinates
  have hRu := crossed_commutatorProd_quaternion a b ρ ha0 hb0 ha1 hb1 hu.2 x hx0 hx1 hx2 hx3
  have hRv := crossed_commutatorProd_quaternion a b ρ ha0 hb0 ha1 hb1 hv.2 y hy0 hy1 hy2 hy3
  rw [hR, crossed_one ρ hu.2] at hRu
  rw [hR, crossed_one ρ hv.2] at hRv
  have hcu := congrArg su2Coord hRu
  have hcv := congrArg su2Coord hRv
  rw [su2Coord_zero, su2Coord_su2Mat] at hcu hcv
  have hu0 := congrFun hcu 0
  have hu1 := congrFun hcu 1
  have hu2 := congrFun hcu 2
  have hv0 := congrFun hcv 0
  have hv1 := congrFun hcv 1
  have hv2 := congrFun hcv 2
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hu0 hu1 hu2 hv0 hv1 hv2
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ :=
    re_trace_quaternion a b ρ ha0 hb0 ha1 hb1 hu.2 x hx0 hx1 hx2 hx3
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ :=
    re_trace_quaternion a b ρ ha0 hb0 ha1 hb1 hv.2 y hy0 hy1 hy2 hy3
  have hℓu : ℓ 0 u = -2 * x 0 2 + 2 * x 1 2 ∧ ℓ 1 u = -2 * x 0 2 + 2 * x 2 2 ∧
      ℓ 2 u = -2 * x 1 1 ∧ ℓ 3 u = -2 * x 0 0 ∧ ℓ 4 u = 2 * x 0 0 + 2 * x 1 0 - 2 * x 2 0 ∧
      ℓ 5 u = -2 * x 0 1 + 2 * x 1 1 + 2 * x 3 1 :=
    ⟨(hℓ 0 u).trans p1, (hℓ 1 u).trans p2, (hℓ 2 u).trans p3, (hℓ 3 u).trans p4,
      (hℓ 4 u).trans p5, (hℓ 5 u).trans p6⟩
  have hℓv : ℓ 0 v = -2 * y 0 2 + 2 * y 1 2 ∧ ℓ 1 v = -2 * y 0 2 + 2 * y 2 2 ∧
      ℓ 2 v = -2 * y 1 1 ∧ ℓ 3 v = -2 * y 0 0 ∧ ℓ 4 v = 2 * y 0 0 + 2 * y 1 0 - 2 * y 2 0 ∧
      ℓ 5 v = -2 * y 0 1 + 2 * y 1 1 + 2 * y 3 1 :=
    ⟨(hℓ 0 v).trans q1, (hℓ 1 v).trans q2, (hℓ 2 v).trans q3, (hℓ 3 v).trans q4,
      (hℓ 4 v).trans q5, (hℓ 5 v).trans q6⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hℓu
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hℓv
  rw [goldmanForm_quaternion a b ρ ha0 hb0 ha1 hb1 hu.2 x y hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3,
    a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
  have e1 : x 3 0 = x 0 0 := by linarith
  have e2 : x 2 1 = x 1 1 := by linarith
  have e3 : x 3 2 = x 0 2 - x 1 2 + x 2 2 := by linarith
  have f1 : y 3 0 = y 0 0 := by linarith
  have f2 : y 2 1 = y 1 1 := by linarith
  have f3 : y 3 2 = y 0 2 - y 1 2 + y 2 2 := by linarith
  rw [e1, e2, e3, f1, f2, f3]
  ring

/-- Twice the matrix of the Goldman pairing at the quaternion representation of the group of the
surface of genus two, in the six derivatives of trace functions of
`goldmanForm_quaternion_eq_re_trace`. -/
def quaternionGoldmanMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, -1, 0, 0, 0]

set_option maxRecDepth 1000000 in
/-- The pair sum of `quaternionGoldmanMatrix` is `-48`: the third exterior power of
`-(ℓ 1 ∧ ℓ 2) + (ℓ 3 ∧ ℓ 6) + (ℓ 4 ∧ ℓ 5)` is `-6 (ℓ 1 ∧ ⋯ ∧ ℓ 6)`, and the pair sum is `2 ^ 3`
times its coefficient. -/
theorem pairSum_quaternionGoldmanMatrix : Matrix.pairSum quaternionGoldmanMatrix = -48 := by
  decide

/-- The matrix of a symplectic form of rank six in a symplectic basis `e 0, f 0, e 1, f 1, e 2,
f 2`: the pairs `e i`, `f i` have the value `1`. -/
def darbouxMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0]

set_option maxRecDepth 1000000 in
/-- The pair sum of `darbouxMatrix` is `48`, that is `2 ^ 3 * 3!`. -/
theorem pairSum_darbouxMatrix : Matrix.pairSum darbouxMatrix = 48 := by
  decide

/-- For six crossed homomorphisms `u 0, …, u 5` of a group in which `⁅a 0, b 0⁆ ⁅a 1, b 1⁆ = 1`,
at a representation `ρ` with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`: the pair sum of the
matrix of their Goldman pairings (the value on them of the third exterior power of the pairing)
is `-6` times the determinant of the matrix of the derivatives `Re tr (u j (γ i) * ρ (γ i))`
along them of the trace functions of `γ = (a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1,
a 0 * b 0 * b 1)`. -/
theorem pairSum_goldmanForm_quaternion (a b : Fin 2 → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) (hR : commutatorProd a b 2 = 1)
    {u : Fin 6 → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ j, u j ∈ cocycles ρ) {γ : Fin 6 → Γ}
    (hγ : γ = ![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1]) :
    Matrix.pairSum (Matrix.of fun j k : Fin 6 => goldmanForm a b ρ (u j) (u k)) =
      -6 * Matrix.det (Matrix.of fun i j : Fin 6 =>
        (Matrix.trace (u j (γ i) * (ρ (γ i)).1)).re) := by
  set D : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j : Fin 6 =>
    (Matrix.trace (u j (γ i) * (ρ (γ i)).1)).re with hD
  set C : Matrix (Fin 6) (Fin 6) ℝ :=
    (1 / 2 : ℝ) • quaternionGoldmanMatrix.map (Int.castRingHom ℝ) with hC
  have hG : (Matrix.of fun j k : Fin 6 => goldmanForm a b ρ (u j) (u k)) = Dᵀ * C * D := by
    ext j k
    rw [Matrix.of_apply, goldmanForm_quaternion_eq_re_trace a b ρ ha0 hb0 ha1 hb1 hR (hu j)
      (hu k) (fun i w => (Matrix.trace (w (γ i) * (ρ (γ i)).1)).re) (fun i w => by rw [hγ])]
    simp only [Matrix.mul_apply, Fin.sum_univ_six, Matrix.transpose_apply, hD, hC,
      Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, quaternionGoldmanMatrix,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_zero, Int.cast_one, Int.cast_neg]
    ring
  have hP : Matrix.pairSum C = -6 := by
    rw [hC, Matrix.pairSum_smul, Matrix.pairSum_map, pairSum_quaternionGoldmanMatrix]
    norm_num
  rw [hG, Matrix.pairSum_transpose_mul_mul (by decide), hP]
  ring

/-- The same with the first two trace functions exchanged: the pair sum of the matrix of the
Goldman pairings of six crossed homomorphisms is `6` times the determinant of the matrix of the
derivatives along them of the trace functions of `γ = (a 0 * a 1, a 0 * b 0, b 0, a 0,
a 0 * b 0 * a 1, a 0 * b 0 * b 1)`. -/
theorem pairSum_goldmanForm_quaternion_swap (a b : Fin 2 → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) (hR : commutatorProd a b 2 = 1)
    {u : Fin 6 → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ j, u j ∈ cocycles ρ) {γ : Fin 6 → Γ}
    (hγ : γ = ![a 0 * a 1, a 0 * b 0, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1]) :
    Matrix.pairSum (Matrix.of fun j k : Fin 6 => goldmanForm a b ρ (u j) (u k)) =
      6 * Matrix.det (Matrix.of fun i j : Fin 6 =>
        (Matrix.trace (u j (γ i) * (ρ (γ i)).1)).re) := by
  rw [pairSum_goldmanForm_quaternion a b ρ ha0 hb0 ha1 hb1 hR hu (γ := γ ∘ Equiv.swap 0 1) (by
    rw [hγ]
    funext i
    fin_cases i <;> rfl)]
  have h : (Matrix.of fun i j : Fin 6 => (Matrix.trace (u j ((γ ∘ Equiv.swap 0 1) i) *
      (ρ ((γ ∘ Equiv.swap 0 1) i)).1)).re) =
      (Matrix.of fun i j : Fin 6 => (Matrix.trace (u j (γ i) * (ρ (γ i)).1)).re).submatrix
        (Equiv.swap (0 : Fin 6) 1) id := rfl
  rw [h, Matrix.det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

/-- On a symplectic basis `u 0, …, u 5` for the Goldman pairing (the pairs `u 0, u 1`, `u 2, u 3`
and `u 4, u 5` have the value `1`) at a representation `ρ` with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`,
`b 1 ↦ i` of a group in which `⁅a 0, b 0⁆ ⁅a 1, b 1⁆ = 1`, the matrix of the derivatives of the
trace functions of `a 0 * b 0`, `a 0 * a 1`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1`
has determinant `-8`, and with the first two exchanged it has determinant `8`. -/
theorem det_re_trace_of_symplectic_quaternion (a b : Fin 2 → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) (hR : commutatorProd a b 2 = 1)
    {u : Fin 6 → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ j, u j ∈ cocycles ρ)
    (hG : (Matrix.of fun j k : Fin 6 => goldmanForm a b ρ (u j) (u k)) =
      darbouxMatrix.map (Int.castRingHom ℝ)) :
    Matrix.det (Matrix.of fun i j : Fin 6 =>
        (Matrix.trace (u j (![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i) *
          (ρ (![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i)).1)).re) =
        -8 ∧
      Matrix.det (Matrix.of fun i j : Fin 6 =>
        (Matrix.trace (u j (![a 0 * a 1, a 0 * b 0, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i) *
          (ρ (![a 0 * a 1, a 0 * b 0, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i)).1)).re) =
        8 := by
  have h1 := pairSum_goldmanForm_quaternion a b ρ ha0 hb0 ha1 hb1 hR hu rfl
  have h2 := pairSum_goldmanForm_quaternion_swap a b ρ ha0 hb0 ha1 hb1 hR hu rfl
  rw [hG, Matrix.pairSum_map, pairSum_darbouxMatrix] at h1 h2
  simp only [Int.coe_castRingHom, Int.cast_ofNat] at h1 h2
  constructor <;> linarith

/-- On a basis `u 0, …, u 5` of crossed homomorphisms on which the Goldman pairing has the
opposite of the values of a symplectic basis (the pairs `u 0, u 1`, `u 2, u 3` and `u 4, u 5`
have the value `-1`), at a representation `ρ` with `a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i` of
a group in which `⁅a 0, b 0⁆ ⁅a 1, b 1⁆ = 1`, the matrix of the derivatives of the trace
functions of `a 0 * b 0`, `a 0 * a 1`, `b 0`, `a 0`, `a 0 * b 0 * a 1`, `a 0 * b 0 * b 1` has
determinant `8`, and with the first two exchanged it has determinant `-8`: the signs are those
of a symplectic basis reversed, the pairing being taken three times. -/
theorem det_re_trace_of_neg_symplectic_quaternion (a b : Fin 2 → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (a 0) = diagI) (hb0 : ρ (b 0) = rotJ) (ha1 : ρ (a 1) = rotJ)
    (hb1 : ρ (b 1) = diagI) (hR : commutatorProd a b 2 = 1)
    {u : Fin 6 → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : ∀ j, u j ∈ cocycles ρ)
    (hG : (Matrix.of fun j k : Fin 6 => goldmanForm a b ρ (u j) (u k)) =
      (-darbouxMatrix).map (Int.castRingHom ℝ)) :
    Matrix.det (Matrix.of fun i j : Fin 6 =>
        (Matrix.trace (u j (![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i) *
          (ρ (![a 0 * b 0, a 0 * a 1, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i)).1)).re) =
        8 ∧
      Matrix.det (Matrix.of fun i j : Fin 6 =>
        (Matrix.trace (u j (![a 0 * a 1, a 0 * b 0, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i) *
          (ρ (![a 0 * a 1, a 0 * b 0, b 0, a 0, a 0 * b 0 * a 1, a 0 * b 0 * b 1] i)).1)).re) =
        -8 := by
  have h1 := pairSum_goldmanForm_quaternion a b ρ ha0 hb0 ha1 hb1 hR hu rfl
  have h2 := pairSum_goldmanForm_quaternion_swap a b ρ ha0 hb0 ha1 hb1 hR hu rfl
  rw [hG, Matrix.pairSum_map, Matrix.pairSum_neg, pairSum_darbouxMatrix] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-! ### The group of the surface of genus two -/

/-- The group of the surface of genus two has a representation by quaternion units, with
`a 0 ↦ i`, `b 0 ↦ j`, `a 1 ↦ j`, `b 1 ↦ i`. -/
theorem exists_quaternionRep_surfaceGroup_two :
    ∃ ρ : SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ,
      ρ (surfaceA 0) = diagI ∧ ρ (surfaceB 0) = rotJ ∧ ρ (surfaceA 1) = rotJ ∧
        ρ (surfaceB 1) = diagI := by
  obtain ⟨ρ, hA, hB⟩ := exists_surfaceGroup_hom (g := 2) ![diagI, rotJ] ![rotJ, diagI] (by
    simp only [commutatorProd, List.ofFn_succ, List.ofFn_zero, List.take, List.prod_cons,
      List.prod_nil, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    group)
  exact ⟨ρ, hA 0, hB 0, hA 1, hB 1⟩

/-- At a quaternion representation of the group of the surface of genus two, the crossed
homomorphisms are given by the coordinates `x 0`, `x 1`, `x 2`, `x 3` of their values on `a 0`,
`b 0`, `a 1`, `b 1`, subject to the three linear equations of the relation. -/
theorem exists_cocycle_surfaceGroup_two (ρ : SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) (x : Fin 4 → Fin 3 → ℝ) (h0 : x 0 0 = x 3 0)
    (h1 : x 2 1 = x 1 1) (h2 : x 0 2 - x 1 2 + x 2 2 - x 3 2 = 0) :
    ∃ f ∈ cocycles ρ, f (surfaceA 0) = su2Mat (x 0 0) (x 0 1) (x 0 2) ∧
      f (surfaceB 0) = su2Mat (x 1 0) (x 1 1) (x 1 2) ∧
      f (surfaceA 1) = su2Mat (x 2 0) (x 2 1) (x 2 2) ∧
      f (surfaceB 1) = su2Mat (x 3 0) (x 3 1) (x 3 2) := by
  set X : Fin 2 ⊕ Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    Sum.elim (fun j => su2Mat (x (![0, 2] j) 0) (x (![0, 2] j) 1) (x (![0, 2] j) 2))
      (fun j => su2Mat (x (![1, 3] j) 0) (x (![1, 3] j) 1) (x (![1, 3] j) 2)) with hX
  have hXm : ∀ i, X i ∈ su2 := by
    rintro (j | j) <;> exact su2Mat_mem _ _ _
  obtain ⟨f, hf, hfX⟩ := exists_cocycle_presentedGroup ρ hXm (by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr]
    rw [crossed_commutatorProd_quaternion
      (fun j : Fin 2 => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin 2 ⊕ Fin 2)))
      (fun j : Fin 2 => FreeGroup.of (Sum.inr j)) _ ha0 hb0 ha1 hb1
      (freeCocycle_mul _ X) x (freeCocycle_of _ X _) (freeCocycle_of _ X _)
      (freeCocycle_of _ X _) (freeCocycle_of _ X _), su2Mat_eq_zero_iff]
    refine ⟨by linarith, by linarith, by linarith⟩)
  have hv : ∀ i, f (PresentedGroup.of i) = X i := fun i =>
    (congrFun hfX (FreeGroup.of i)).trans (freeCocycle_of _ X i)
  exact ⟨f, hf, hv (Sum.inl 0), hv (Sum.inr 0), hv (Sum.inl 1), hv (Sum.inr 1)⟩

/-- At a quaternion representation of the group of the surface of genus two there is a
symplectic basis `u 0, …, u 5` of crossed homomorphisms for the Goldman pairing: the pairs
`u 0, u 1`, `u 2, u 3` and `u 4, u 5` have the value `1`, and the other pairs the value `0`. -/
theorem exists_symplectic_frame_surfaceGroup_two
    (ρ : SurfaceGroup 2 →* specialUnitaryGroup (Fin 2) ℂ)
    (ha0 : ρ (surfaceA 0) = diagI) (hb0 : ρ (surfaceB 0) = rotJ) (ha1 : ρ (surfaceA 1) = rotJ)
    (hb1 : ρ (surfaceB 1) = diagI) :
    ∃ u : Fin 6 → SurfaceGroup 2 → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, u j ∈ cocycles ρ) ∧
      (Matrix.of fun j k : Fin 6 => goldmanForm surfaceA surfaceB ρ (u j) (u k)) =
        darbouxMatrix.map (Int.castRingHom ℝ) := by
  set T : Fin 6 → Fin 4 → Fin 3 → ℝ :=
    ![![![0, 0, 1 / 2], ![0, 0, 1], ![0, 0, 1 / 2], ![0, 0, 0]],
      ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 1 / 2, 0], ![0, 1 / 2, 0], ![0, 1 / 2, 0], ![0, 0, 0]],
      ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 0, 0], ![1 / 2, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 0], ![1, 0, 0]]] with hT
  have hex : ∀ j, ∃ f ∈ cocycles ρ, f (surfaceA 0) = su2Mat (T j 0 0) (T j 0 1) (T j 0 2) ∧
      f (surfaceB 0) = su2Mat (T j 1 0) (T j 1 1) (T j 1 2) ∧
      f (surfaceA 1) = su2Mat (T j 2 0) (T j 2 1) (T j 2 2) ∧
      f (surfaceB 1) = su2Mat (T j 3 0) (T j 3 1) (T j 3 2) := by
    intro j
    refine exists_cocycle_surfaceGroup_two ρ ha0 hb0 ha1 hb1 (T j) ?_ ?_ ?_ <;>
      fin_cases j <;> simp [hT]
    norm_num
  choose u hu h0 h1 h2 h3 using hex
  refine ⟨u, hu, ?_⟩
  ext j k
  rw [Matrix.of_apply, goldmanForm_quaternion surfaceA surfaceB ρ ha0 hb0 ha1 hb1 (hu j).2
    (T j) (T k) (h0 j) (h1 j) (h2 j) (h3 j) (h0 k) (h1 k) (h2 k) (h3 k)]
  fin_cases j <;> fin_cases k <;> simp [hT, darbouxMatrix] <;> norm_num

end Casson
