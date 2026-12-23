import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceFunction
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Representations of algebras with a Cayley–Hamilton trace of degree two

The older theorem gives a multiplicative map.  Here the map is an algebra homomorphism.  When
every quadratic polynomial has a double root it is the scalar half trace; otherwise some element
gives an idempotent of trace one, and pairs of row and column vectors at this idempotent give
matrix coefficients that are linear by construction.  A trace with the Cayley–Hamilton identity
passes to the quotient by the two-sided ideal of the elements orthogonal to everything, where the
trace form is non-degenerate.
-/

namespace Export

open Canon.CharacterVariety

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {t : A →ₗ[k] k}

/-- Two rows `r` and two columns `p` at an idempotent `e` of trace one, with `Σ p i * r i = 1` and
`r i * p i = e`, give an algebra homomorphism to matrices with entries `t (r i * x * p j)`, which
has trace `t`. -/
theorem exists_algHom_of_rows (h : IsDegreeTwoTrace t) {e : A} (he : e * e = e) (hte : t e = 1)
    (r p : Fin 2 → A) (hr : ∀ i, e * r i = r i) (hp : ∀ j, p j * e = p j)
    (hrp : ∀ i j, t (r i * p j) = (1 : Matrix (Fin 2) (Fin 2) k) i j)
    (hsum : ∑ i, p i * r i = 1) :
    ∃ φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k, ∀ x, (φ x).trace = t x := by
  let L : A →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun x => Matrix.of fun i j => t (r i * x * p j)
      map_add' := fun x y => by ext; simp [mul_add, add_mul]
      map_smul' := fun c x => by ext; simp }
  have hL : ∀ i j x, r i * x * p j = L x i j • e := by
    intro i j x
    have h0 : e * (r i * x * p j) = r i * x * p j := by rw [← mul_assoc, ← mul_assoc, hr]
    have h1 : r i * x * p j * e = r i * x * p j := by rw [mul_assoc _ (p j), hp]
    calc r i * x * p j = e * (r i * x * p j) * e := by rw [h0, h1]
      _ = L x i j • e := by rw [h.corner_eq_smul he hte, h0]; rfl
  refine ⟨AlgHom.ofLinearMap L ?_ ?_, fun x => ?_⟩
  · ext i j
    simpa [L] using hrp i j
  · intro x y
    ext i j
    calc L (x * y) i j = t (∑ l, r i * x * p l * (r l * y * p j)) := by
          have : ∑ l, r i * x * p l * (r l * y * p j) = r i * (x * y) * p j := by
            calc ∑ l, r i * x * p l * (r l * y * p j)
                = r i * x * (∑ l, p l * r l) * (y * p j) := by
                  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              _ = r i * (x * y) * p j := by rw [hsum, mul_one]; simp only [mul_assoc]
          rw [this]
          rfl
      _ = ∑ l, L x i l * L y l j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hL, hL, smul_mul_smul_comm, he, map_smul, hte, smul_eq_mul, mul_one]
      _ = (L x * L y) i j := (Matrix.mul_apply).symm
  · calc (L x).trace = t (r 0 * x * p 0) + t (r 1 * x * p 1) := Matrix.trace_fin_two _
      _ = t (x * ∑ i, p i * r i) := by
          rw [h.comm (r 0 * x), h.comm (r 1 * x), ← map_add, Fin.sum_univ_two, ← mul_assoc,
            ← mul_assoc, h.comm x, map_add, add_mul, map_add]
      _ = t x := by rw [hsum, mul_one]

/-- An idempotent of trace one gives a two by two representation with the trace. -/
theorem exists_algHom_of_idempotent (h : IsDegreeTwoTrace t) {e : A} (he : e * e = e)
    (hte : t e = 1) : ∃ φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k, ∀ x, (φ x).trace = t x := by
  have hfe : (1 - e) * (1 - e) = 1 - e := by simp [mul_sub, sub_mul, he]
  have htf : t (1 - e) = 1 := by rw [map_sub, h.map_one, hte]; ring
  by_cases hex : ∃ x y, t (e * x * (1 - e) * y) ≠ 0
  · obtain ⟨x, y, hxy⟩ := hex
    let u := (t (e * x * (1 - e) * y))⁻¹ • (e * x * (1 - e))
    let v := (1 - e) * y * e
    have heu : e * u = u := by simp only [u, mul_smul_comm, ← mul_assoc, he]
    have hve : v * e = v := by simp only [v, mul_assoc, he]
    have huf : u * (1 - e) = u := by simp only [u, smul_mul_assoc, mul_assoc, hfe]
    have hfv : (1 - e) * v = v := by simp only [v, ← mul_assoc, hfe]
    have hue : u * e = 0 := by rw [← huf, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
    have hev : e * v = 0 := by rw [← hfv, ← mul_assoc, mul_sub, mul_one, he, sub_self, zero_mul]
    have htuv : t (u * v) = 1 := by
      have : t (e * x * (1 - e) * v) = t (e * x * (1 - e) * y) := by
        rw [show e * x * (1 - e) * v = e * x * ((1 - e) * v) by rw [mul_assoc], hfv,
          show e * x * v = e * x * (1 - e) * y * e by simp only [v, mul_assoc],
          h.comm _ e, ← mul_assoc, ← mul_assoc, ← mul_assoc, he]
      rw [show u * v = (t (e * x * (1 - e) * y))⁻¹ • (e * x * (1 - e) * v) from smul_mul_assoc ..,
        map_smul, smul_eq_mul, this, inv_mul_cancel₀ hxy]
    have hvu : v * u = 1 - e := by
      have h1 : (1 - e) * (v * u) = v * u := by rw [← mul_assoc, hfv]
      rw [← huf, ← mul_assoc, ← h1, h.corner_eq_smul hfe htf, h1, h.comm, htuv, one_smul]
    refine exists_algHom_of_rows h he hte ![e, u] ![e, v] ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp [he, heu]
    · intro j; fin_cases j <;> simp [he, hve]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [he, hte, hev, hue, htuv]
    · simp [Fin.sum_univ_two, he, hvu]
  · push Not at hex
    have hoff : ∀ x, e * x * (1 - e) = 0 := fun x => h.nondegenerate _ (hex x)
    have hoff' : ∀ x, (1 - e) * x * e = 0 := fun x => h.nondegenerate _ fun y => by
      rw [mul_assoc ((1 - e) * x), h.comm, ← mul_assoc]
      exact hex y x
    have hexe : ∀ x, e * x = e * x * e := fun x => by
      rw [← sub_eq_zero, ← hoff x, mul_sub, mul_one]
    have hfxf : ∀ x, (1 - e) * x = (1 - e) * x * (1 - e) := fun x => by
      rw [mul_sub ((1 - e) * x), mul_one, hoff' x, sub_zero]
    have hmul : ∀ f : A, f * f = f → t f = 1 → (∀ x, f * x = f * x * f) →
        ∀ x y, t (f * (x * y)) = t (f * x) * t (f * y) := fun f hf htf hff x y => by
      conv_lhs =>
        rw [← mul_assoc, hff x, h.corner_eq_smul hf htf, smul_mul_assoc, map_smul, smul_eq_mul]
    let χ : Fin 2 → A →ₗ[k] k :=
      ![t ∘ₗ LinearMap.mulLeft k e, t ∘ₗ LinearMap.mulLeft k (1 - e)]
    refine ⟨(Matrix.diagonalAlgHom k).comp (AlgHom.pi fun i =>
      AlgHom.ofLinearMap (χ i) ?_ ?_), fun x => ?_⟩
    · fin_cases i
      · simp [χ, hte]
      · simpa [χ] using htf
    · intro x y
      fin_cases i
      · simpa [χ] using hmul e he hte hexe x y
      · simpa [χ] using hmul (1 - e) hfe htf hfxf x y
    · simp [χ, sub_mul]

/-- When two is invertible, an algebra over an algebraically closed field with a non-degenerate
trace of degree two has a two by two representation with that trace. -/
theorem exists_algHom_of_isDegreeTwoTrace [IsAlgClosed k] [NeZero (2 : k)]
    (h : IsDegreeTwoTrace t) :
    ∃ φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k, ∀ x, (φ x).trace = t x := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  by_cases hsq : ∀ x c, x * x = t x • x - c • (1 : A) → t x ^ 2 = 4 * c
  · refine ⟨(Algebra.ofId k (Matrix (Fin 2) (Fin 2) k)).comp
      (AlgHom.ofLinearMap ((2 : k)⁻¹ • t) ?_ fun x y => ?_), fun x => ?_⟩
    · simp [h.map_one, inv_mul_cancel₀ h2]
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      field_simp
      refine mul_left_cancel₀ h2 ?_
      linear_combination h.trace_mul_of_forall_sq hsq x y
    · rw [AlgHom.comp_apply, AlgHom.ofLinearMap_apply, Algebra.ofId_apply]
      simp [Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply, -map_mul]
      field_simp
      ring
  · push Not at hsq
    obtain ⟨x, c, hx, hne⟩ := hsq
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t x ^ 2 - 4 * c) two_pos
    have hs0 : s ≠ 0 := fun h0 => hne (by linear_combination -hs + s * h0)
    refine exists_algHom_of_idempotent h
      (e := s⁻¹ • x + ((1 - t x / s) / 2) • (1 : A)) ?_ ?_
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hx]
      match_scalars
      · field_simp
        ring
      · field_simp
        linear_combination -hs
    · simp [h.map_one]
      field_simp
      ring

omit [Ring A] [Algebra k A] in
/-- The determinant of a two by two matrix from the traces of the matrix and its square. -/
theorem two_mul_det_fin_two (M : Matrix (Fin 2) (Fin 2) k) :
    2 * M.det = M.trace ^ 2 - (M * M).trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply]
  ring

/-- Over an algebraically closed field in which two is invertible, an algebra with a symmetric
linear form that is two at one, in which every element is killed by a quadratic polynomial with
its value of the form as linear coefficient, has a representation by two by two matrices, linear
and multiplicative, with this trace; it has determinant one where the identity has constant term
one. -/
theorem exists_algHom_of_cayleyHamilton [IsAlgClosed k] [NeZero (2 : k)] (t : A →ₗ[k] k)
    (h1 : t 1 = 2) (hcomm : ∀ x y, t (x * y) = t (y * x))
    (hCH : ∀ x, ∃ c : k, x * x = t x • x - c • (1 : A)) :
    ∃ φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k, (∀ x, (φ x).trace = t x) ∧
      ∀ x, x * x = t x • x - 1 → (φ x).det = 1 := by
  let I : Ideal A :=
    { carrier := {x | ∀ y, t (x * y) = 0}
      zero_mem' := fun y => by rw [zero_mul, map_zero]
      add_mem' := fun ha hb y => by rw [add_mul, map_add, ha y, hb y, add_zero]
      smul_mem' := fun c x hx y => by rw [smul_eq_mul, mul_assoc, hcomm, mul_assoc, hx] }
  have : I.IsTwoSided := ⟨fun {a} b ha y => by rw [mul_assoc]; exact ha (b * y)⟩
  have hle : Submodule.restrictScalars k I ≤ LinearMap.ker t := fun x hx => by
    simpa using hx 1
  let s : (A ⧸ I) →ₗ[k] k :=
    (Submodule.liftQ (Submodule.restrictScalars k I) t hle).comp
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  have hs : ∀ x, s (Ideal.Quotient.mkₐ k I x) = t x := fun x => rfl
  have hdeg : IsDegreeTwoTrace s := by
    refine ⟨?_, fun x y => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [← map_one (Ideal.Quotient.mkₐ k I), hs, h1]
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
      rw [← map_mul, ← map_mul, hs, hs, hcomm]
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
      refine Ideal.Quotient.eq_zero_iff_mem.2 fun b => ?_
      rw [← hs, map_mul]
      exact hx _
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
      obtain ⟨c, hc⟩ := hCH a
      exact ⟨c, by rw [hs, ← map_mul, hc, map_sub, map_smul, map_smul, map_one]⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isDegreeTwoTrace hdeg
  let ψ := φ.comp (Ideal.Quotient.mkₐ k I)
  have hψ : ∀ x, (ψ x).trace = t x := fun x => (hφ _).trans (hs x)
  refine ⟨ψ, hψ, fun x hx => mul_left_cancel₀ (two_ne_zero (α := k)) ?_⟩
  rw [two_mul_det_fin_two, ← map_mul, hψ, hψ, hx, map_sub, map_smul, h1, smul_eq_mul]
  ring

end Export
