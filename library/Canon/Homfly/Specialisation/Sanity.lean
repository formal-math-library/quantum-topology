/-
Tests for the specialisation `X_N` of the framed Homfly polynomial.
-/
import Canon.Homfly.Specialisation
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.CoreValue

/-!
# Tests for `X_N`

Examples: the empty link has the value `1`, the trivial circle the quantum dimension
`(s^N - s^(-N)) / (s - s⁻¹)` with `s = t^N`, and every link has a value.  Non-examples: an element
with a pole at the substitution, and parameters that are not indeterminates.  The variables take
the values `t⁻¹`, `t^(-N²)`, `t^N`, the value is unique, additive and multiplicative in the
coefficient.
-/

namespace Homfly.SpecialisationSanity

noncomputable section

open MvPolynomial Set

/-- The indeterminate `t = s^(1/N)`. -/
abbrev T : RatFunc ℚ := RatFunc.X

/-- A power of `t` is not `1`. -/
theorem X_pow_ne_one {m : ℕ} (hm : 0 < m) : T ^ m ≠ 1 := by
  intro h
  change (RatFunc.X : RatFunc ℚ) ^ m = 1 at h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← (algebraMap (Polynomial ℚ) (RatFunc ℚ)).map_one] at h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at this
  omega

section

variable {F : Type*} [Field F] {x v s : Fˣ}

/-- The empty link of three-space in the skein. -/
abbrev emptyClass (x v s : Fˣ) :
    ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) :=
  ClosedSkein.mk x v _ (ClosedLink.empty univ)

/-- Independent parameters have `s - s⁻¹` invertible. -/
theorem isUnit_z (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    IsUnit ((s : F) - ((s⁻¹ : Fˣ) : F)) := by
  rw [isUnit_iff_ne_zero, sub_ne_zero]
  intro e
  have h2 : (s : F) * s = 1 := by
    nth_rw 1 [e]
    exact Units.inv_mul s
  have := h.eq_zero_of_aeval_eq_zero (X 2 * X 2 - 1) (by simp [h2])
  have := congrArg (eval fun _ => (0 : ℤ)) this
  simp at this

/-- The empty link is not a torsion element: a coefficient on it is unique. -/
theorem smul_empty_inj (h : AlgebraicIndependent ℤ ![(x : F), v, s]) {c c' : F}
    (e : c • emptyClass x v s = c' • emptyClass x v s) : c = c' := by
  have := congrArg (planeValue x v (isUnit_z h)) e
  simpa [planeValue_empty] using this

/-- A coefficient written as a fraction has the value of that fraction. -/
theorem value_smul_empty (h : AlgebraicIndependent ℤ ![(x : F), v, s]) {N : ℕ} {c : F}
    (p q : MvPolynomial (Fin 3) ℤ) (hq : rankSubstitution N q ≠ 0)
    (hc : c * aeval ![(x : F), v, s] q = aeval ![(x : F), v, s] p) :
    IsSpecialisedFramedHomfly x v s N (c • emptyClass x v s)
      (rankSubstitution N p / rankSubstitution N q) :=
  ⟨h, c, p, q, hq, rfl, hc, rfl⟩

/-- The value is unique. -/
theorem value_unique {N : ℕ} {a : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F))}
    {y y' : RatFunc ℚ} (hy : IsSpecialisedFramedHomfly x v s N a y)
    (hy' : IsSpecialisedFramedHomfly x v s N a y') : y = y' := by
  obtain ⟨h, c, p, q, hq, rfl, hc, rfl⟩ := hy
  obtain ⟨-, c', p', q', hq', he, hc', rfl⟩ := hy'
  obtain rfl := smul_empty_inj h he
  have : p * q' = p' * q := h (by
    simp only [map_mul]
    rw [← hc, ← hc']
    ring)
  rw [div_eq_div_iff hq hq', ← map_mul, ← map_mul, this]

/-- The value is additive. -/
theorem value_add {N : ℕ} {a b : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F))}
    {y y' : RatFunc ℚ} (hy : IsSpecialisedFramedHomfly x v s N a y)
    (hy' : IsSpecialisedFramedHomfly x v s N b y') :
    IsSpecialisedFramedHomfly x v s N (a + b) (y + y') := by
  obtain ⟨h, c, p, q, hq, rfl, hc, rfl⟩ := hy
  obtain ⟨-, c', p', q', hq', rfl, hc', rfl⟩ := hy'
  refine ⟨h, c + c', p * q' + q * p', q * q', ?_, (add_smul c c' _).symm, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hq hq'
  · simp only [map_mul, map_add]
    rw [← hc, ← hc']
    ring
  · rw [div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

/-- The value is multiplicative in the coefficient. -/
theorem value_mul {N : ℕ} {c c' : F} {y y' : RatFunc ℚ}
    (hy : IsSpecialisedFramedHomfly x v s N (c • emptyClass x v s) y)
    (hy' : IsSpecialisedFramedHomfly x v s N (c' • emptyClass x v s) y') :
    IsSpecialisedFramedHomfly x v s N ((c * c') • emptyClass x v s) (y * y') := by
  obtain ⟨h, c₀, p, q, hq, he, hc, rfl⟩ := hy
  obtain ⟨-, c₁, p', q', hq', he', hc', rfl⟩ := hy'
  obtain rfl := smul_empty_inj h he
  obtain rfl := smul_empty_inj h he'
  refine ⟨h, _, p * p', q * q', ?_, rfl, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hq hq'
  · simp only [map_mul]
    rw [← hc, ← hc']
    ring
  · rw [div_mul_div_comm, map_mul, map_mul]

variable (h : AlgebraicIndependent ℤ ![(x : F), v, s]) (N : ℕ)
include h

/-- The empty link has the value `1`. -/
theorem value_empty : IsSpecialisedFramedHomfly x v s N (emptyClass x v s) 1 := by
  have := value_smul_empty h (c := 1) (N := N) 1 1 (by simp) (by simp)
  simpa using this

/-- An integer has itself as value. -/
theorem value_intCast (n : ℤ) :
    IsSpecialisedFramedHomfly x v s N ((n : F) • emptyClass x v s) n := by
  have := value_smul_empty h (c := (n : F)) (N := N) (C n) 1 (by simp) (by simp)
  simpa using this

/-- `x` becomes `s^(-1/N) = t⁻¹`. -/
theorem value_x : IsSpecialisedFramedHomfly x v s N ((x : F) • emptyClass x v s) T⁻¹ := by
  have := value_smul_empty h (c := (x : F)) (N := N) (X 0) 1 (by simp) (by simp)
  simpa [rankSubstitution] using this

/-- `v` becomes `s^(-N) = t^(-N²)`. -/
theorem value_v : IsSpecialisedFramedHomfly x v s N ((v : F) • emptyClass x v s) (T ^ (N * N))⁻¹ := by
  have := value_smul_empty h (c := (v : F)) (N := N) (X 1) 1 (by simp) (by simp)
  simpa [rankSubstitution] using this

/-- `s` becomes `t^N`. -/
theorem value_s : IsSpecialisedFramedHomfly x v s N ((s : F) • emptyClass x v s) (T ^ N) := by
  have := value_smul_empty h (c := (s : F)) (N := N) (X 2) 1 (by simp) (by simp)
  simpa [rankSubstitution] using this

/-- The equations of the substitution: `x^N s` and `v s^N` become `1`. -/
theorem value_relations :
    IsSpecialisedFramedHomfly x v s N (((x : F) ^ N * s) • emptyClass x v s) 1 ∧
      IsSpecialisedFramedHomfly x v s N (((v : F) * (s : F) ^ N) • emptyClass x v s) 1 := by
  have h1 := value_smul_empty h (c := (x : F) ^ N * s) (N := N) (X 0 ^ N * X 2) 1 (by simp)
    (by simp)
  have h2 := value_smul_empty h (c := (v : F) * (s : F) ^ N) (N := N) (X 1 * X 2 ^ N) 1 (by simp)
    (by simp)
  constructor
  · simpa [rankSubstitution, RatFunc.X_ne_zero] using h1
  · simpa [rankSubstitution, RatFunc.X_ne_zero, ← pow_mul] using h2

/-- The factor `x v⁻¹` of a positive curl becomes `t^(N² - 1)`. -/
theorem value_curl :
    IsSpecialisedFramedHomfly x v s N (((x : F) * ((v⁻¹ : Fˣ) : F)) • emptyClass x v s)
      (T⁻¹ * T ^ (N * N)) := by
  have := value_smul_empty h (c := (x : F) * ((v⁻¹ : Fˣ) : F)) (N := N) (X 0) (X 1)
    (by simp [rankSubstitution, RatFunc.X_ne_zero]) (by simp)
  simpa [rankSubstitution, div_eq_mul_inv] using this

omit N in
/-- The trivial circle has the quantum dimension of the vector module of `sl_N` as value. -/
theorem value_trivialCircle {N : ℕ} (hN : 1 ≤ N) (O : ClosedLink (univ : Set ℂ))
    (hO : O.1.points = trivialCircle) :
    IsSpecialisedFramedHomfly x v s N (ClosedSkein.mk x v _ O)
      ((T ^ (N * N) - (T ^ (N * N))⁻¹) / (T ^ N - (T ^ N)⁻¹)) := by
  have hu := isUnit_z h
  obtain ⟨c, hc⟩ : ∃ c : F, c * ((s : F) - ((s⁻¹ : Fˣ) : F)) = ((v⁻¹ : Fˣ) : F) - v :=
    ⟨_, div_mul_cancel₀ _ hu.ne_zero⟩
  have he : ClosedSkein.mk x v _ O = c • emptyClass x v s := by
    refine hu.smul_left_cancel.1 ?_
    rw [z_smul_mk_eq_of_points_eq x v _ O hO, smul_smul, mul_comm, hc]
  have hT := RatFunc.X_ne_zero (K := ℚ)
  have h2 : (T ^ N) ^ 2 - 1 ≠ 0 := by
    rw [← pow_mul, sub_ne_zero]
    exact X_pow_ne_one (by omega)
  have := value_smul_empty h (c := c) (N := N) ((1 - X 1 ^ 2) * X 2) (X 1 * (X 2 ^ 2 - 1))
    (by simp [rankSubstitution, hT, h2]) (by
      simp
      linear_combination ((v : F) * s) * hc + (c * (v : F)) * s.mul_inv + (s : F) * v.mul_inv)
  rw [he]
  convert this using 1
  simp [rankSubstitution]
  field_simp

omit N in
/-- For `sl_2` the trivial circle has the value `s + s⁻¹ = t² + t⁻²`. -/
theorem value_trivialCircle_two (O : ClosedLink (univ : Set ℂ)) (hO : O.1.points = trivialCircle) :
    IsSpecialisedFramedHomfly x v s 2 (ClosedSkein.mk x v _ O) (T ^ 2 + (T ^ 2)⁻¹) := by
  have h2 : (T ^ 2) ^ 2 - 1 ≠ 0 := by
    rw [← pow_mul, sub_ne_zero]
    exact X_pow_ne_one (by omega)
  have hT := RatFunc.X_ne_zero (K := ℚ)
  convert value_trivialCircle h one_le_two O hO using 1
  have h3 : T ^ 2 - (T ^ 2)⁻¹ ≠ 0 := fun e => h2 (by
    field_simp at e
    linear_combination e)
  rw [eq_div_iff h3]
  field_simp
  ring

omit N in
/-- Every link has a value. -/
theorem exists_value_mk {N : ℕ} (hN : 1 ≤ N) (L : ClosedLink (univ : Set ℂ)) :
    ∃ y, IsSpecialisedFramedHomfly x v s N (ClosedSkein.mk x v _ L) y := by
  have hu := isUnit_z h
  obtain ⟨c, hc, hL⟩ := exists_mem_closure_mk_eq_smul_empty x v _
    (inv_mul_cancel₀ hu.ne_zero) L
  rw [hL]
  clear hL
  induction hc using Subring.closure_induction with
  | mem c hc =>
    have hT := RatFunc.X_ne_zero (K := ℚ)
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, value_x h N⟩
    · exact ⟨_, value_smul_empty h 1 (X 0) (by simp [rankSubstitution, hT]) (by simp)⟩
    · exact ⟨_, value_v h N⟩
    · exact ⟨_, value_smul_empty h 1 (X 1) (by simp [rankSubstitution, hT]) (by simp)⟩
    · exact ⟨_, value_smul_empty h (X 2 ^ 2 - 1) (X 2) (by simp [rankSubstitution, hT])
        (by simp; field_simp)⟩
    · refine ⟨_, value_smul_empty h (X 2) (X 2 ^ 2 - 1) ?_ ?_⟩
      · have : (T ^ N) ^ 2 - 1 ≠ 0 := by
          rw [← pow_mul, sub_ne_zero]
          exact X_pow_ne_one (by omega)
        simpa [rankSubstitution] using this
      · have hz : (s : F) ^ 2 - 1 ≠ 0 := fun e => hu.ne_zero (by
          have h1 : (s : F) * s = 1 := by linear_combination e
          linear_combination ((s⁻¹ : Fˣ) : F) * h1 - (s : F) * s.inv_mul)
        simp
        field_simp
  | zero => exact ⟨_, by simpa using value_intCast h N 0⟩
  | one => exact ⟨_, by simpa using value_intCast h N 1⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨y', hy'⟩ := hb
    exact ⟨_, add_smul a b (emptyClass x v s) ▸ value_add hy hy'⟩
  | neg a _ ha =>
    obtain ⟨y, hy⟩ := ha
    exact ⟨_, by simpa using value_mul (value_intCast h N (-1)) hy⟩
  | mul a b _ _ ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨y', hy'⟩ := hb
    exact ⟨_, value_mul hy hy'⟩

/-- Non-example: a coefficient with a pole at the substitution has no value. -/
theorem not_value_pole (y : RatFunc ℚ) :
    ¬ IsSpecialisedFramedHomfly x v s N (((v : F) * (s : F) ^ N - 1)⁻¹ • emptyClass x v s) y := by
  rintro ⟨-, c, p, q, hq, he, hc, -⟩
  obtain rfl := smul_empty_inj h he
  rcases eq_or_ne ((v : F) * (s : F) ^ N - 1) 0 with h0 | h0
  · have := congrArg (eval fun _ => (0 : ℤ))
      (h.eq_zero_of_aeval_eq_zero (X 1 * X 2 ^ N - 1) (by simpa using h0))
    simp at this
  · have : q = p * (X 1 * X 2 ^ N - 1) := h (by
      simp
      rw [inv_mul_eq_iff_eq_mul₀ h0] at hc
      rw [hc, mul_comm])
    refine hq ?_
    simp [this, rankSubstitution, RatFunc.X_ne_zero, ← pow_mul]

end

/-- Non-example: parameters that are not indeterminates give no value. -/
theorem not_value_of_one {F : Type*} [Field F] (v s : Fˣ) (N : ℕ)
    (a : ClosedSkein (univ : Set ℂ) (1 : Fˣ) v ((s : F) - ((s⁻¹ : Fˣ) : F))) (y : RatFunc ℚ) :
    ¬ IsSpecialisedFramedHomfly 1 v s N a y := fun h => by
  have := congrArg (eval fun _ => (0 : ℤ)) (h.1.eq_zero_of_aeval_eq_zero (X 0 - 1) (by simp))
  simp at this

/-- The variable `x` at `N = 1`: it becomes `t⁻¹`. -/
theorem value_x_one (F : Type) [Field F] (x v s : Fˣ)
    (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    IsSpecialisedFramedHomfly x v s 1
      ((x : F) • ClosedSkein.mk x v _ (ClosedLink.empty univ)) (RatFunc.X : RatFunc ℚ)⁻¹ :=
  value_x h 1

/-- The variable `v` at `N = 2`: it becomes `t⁻⁴`. -/
theorem value_v_two (F : Type) [Field F] (x v s : Fˣ)
    (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    IsSpecialisedFramedHomfly x v s 2
      ((v : F) • ClosedSkein.mk x v _ (ClosedLink.empty univ))
      ((RatFunc.X : RatFunc ℚ) ^ 4)⁻¹ :=
  value_v h 2

/-- The variable `s` at `N = 2`: it becomes `t²`. -/
theorem value_s_two (F : Type) [Field F] (x v s : Fˣ)
    (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    IsSpecialisedFramedHomfly x v s 2
      ((s : F) • ClosedSkein.mk x v _ (ClosedLink.empty univ)) ((RatFunc.X : RatFunc ℚ) ^ 2) :=
  value_s h 2

/-- The empty element has the value `0`. -/
theorem value_zero (F : Type) [Field F] (x v s : Fˣ)
    (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    IsSpecialisedFramedHomfly x v s 2
      ((0 : F) • ClosedSkein.mk x v _ (ClosedLink.empty univ)) 0 := by
  simpa using value_intCast h 2 0

/-- Non-example: `1 / (v s - 1)` has a pole at `N = 1`. -/
theorem not_value_pole_one (F : Type) [Field F] (x v s : Fˣ)
    (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    ¬ IsSpecialisedFramedHomfly x v s 1
      (((v : F) * (s : F) - 1)⁻¹ • ClosedSkein.mk x v _ (ClosedLink.empty univ)) 0 := by
  simpa using not_value_pole h 1 0

/-- The field of rational functions in the three indeterminates. -/
abbrev K : Type := FractionRing (MvPolynomial (Fin 3) ℤ)

/-- An indeterminate, as a unit. -/
def var (i : Fin 3) : Kˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin 3) ℤ) K (X i))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i))

/-- The images of the three variables in a field of fractions are indeterminates. -/
theorem independent_of_isFractionRing {F : Type*} [Field F]
    [Algebra (MvPolynomial (Fin 3) ℤ) F] [IsFractionRing (MvPolynomial (Fin 3) ℤ) F]
    (f : Fin 3 → F) (hf : ∀ i, f i = algebraMap (MvPolynomial (Fin 3) ℤ) F (X i)) :
    AlgebraicIndependent ℤ f := by
  have e : (aeval f).toRingHom = algebraMap (MvPolynomial (Fin 3) ℤ) F := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => by simp [hf]
    exact RingHom.congr_fun (RingHom.ext_int ((aeval f).toRingHom.comp C)
      ((algebraMap (MvPolynomial (Fin 3) ℤ) F).comp C)) r
  intro p p' hp
  refine IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) F ?_
  rwa [← e]

/-- The trivial circle of three-space over `ℚ(x, v, s)` is an example. -/
theorem value_circle :
    IsSpecialisedFramedHomfly (var 0) (var 1) (var 2) 2
      (ClosedSkein.mk _ _ _ ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩)
      (T ^ 2 + (T ^ 2)⁻¹) :=
  value_trivialCircle_two (independent_of_isFractionRing _ fun i => by fin_cases i <;> rfl) _ PlaneCircle.points_circle

end

end Homfly.SpecialisationSanity
