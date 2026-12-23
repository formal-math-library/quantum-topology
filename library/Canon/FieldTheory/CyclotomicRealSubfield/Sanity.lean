import Canon.FieldTheory.CyclotomicRealSubfield
import Canon.FieldTheory.MaxCyclotomicReal.Sanity
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for the fixed field of complex conjugation in the maximal cyclotomic subfield

`cyclotomicRealSubfield k` is the subfield `k_cyc^ℝ` of `k_cyc = maxCyclotomic k`.

* Its members are the elements fixed by `cyclotomicConj k`; its image in `k` is
  `maxCyclotomicReal k`, the same field seen as a subfield of `k`.
* The source's description: in characteristic zero it is the largest totally real subfield of
  `k_cyc`: it is totally real, it contains every totally real subfield, and it is Mathlib's
  `NumberField.maximalRealSubfield`; an element belongs to it exactly when every ring
  homomorphism from `k_cyc` to `ℂ` sends it to a real number.
* Sums `z + z̄` and products `z z̄` belong to it; for a root of unity `ζ`, the element
  `ζ + ζ⁻¹` belongs to it, and `ζ` itself only if `ζ² = 1`.
* Over `ℂ` its members are the real numbers of `ℂ_cyc`: `√2` is one, `i` is not, so it is neither
  all of `ℂ_cyc` nor the prime field.
* Over `ℝ`, and in the default case of `ZMod 5`, where the conjugation is the identity, it is all
  of `k_cyc`.
-/

namespace cyclotomicRealSubfield

/-! ### Membership and the link with `maxCyclotomicReal` -/

section Membership

variable {k : Type*} [Field k]

/-- The members of `cyclotomicRealSubfield k` are the elements of `maxCyclotomic k` fixed by
`cyclotomicConj k`. -/
theorem mem_iff (z : maxCyclotomic k) :
    z ∈ cyclotomicRealSubfield k ↔ cyclotomicConj k z = z :=
  Iff.rfl

/-- Link with `maxCyclotomicReal`: the image of `cyclotomicRealSubfield k` in `k` is
`maxCyclotomicReal k`. -/
theorem map_subtype (k : Type*) [Field k] :
    (cyclotomicRealSubfield k).map (maxCyclotomic k).subtype = maxCyclotomicReal k :=
  rfl

/-- Link with `maxCyclotomicReal`: an element of `maxCyclotomic k` belongs to
`cyclotomicRealSubfield k` exactly when it lies, as an element of `k`, in
`maxCyclotomicReal k`. -/
theorem mem_iff_coe_mem (z : maxCyclotomic k) :
    z ∈ cyclotomicRealSubfield k ↔ (z : k) ∈ maxCyclotomicReal k :=
  (maxCyclotomicReal.coe_mem_iff z).symm

/-- Link with `maxCyclotomicReal`: `cyclotomicRealSubfield k` is the preimage of
`maxCyclotomicReal k` in `maxCyclotomic k`. -/
theorem eq_comap (k : Type*) [Field k] :
    cyclotomicRealSubfield k = (maxCyclotomicReal k).comap (maxCyclotomic k).subtype :=
  Subfield.ext fun z => mem_iff_coe_mem z

/-- The sum `z + z̄` of an element of `maxCyclotomic k` and its conjugate belongs to
`cyclotomicRealSubfield k`. -/
theorem add_conj_mem (z : maxCyclotomic k) :
    z + cyclotomicConj k z ∈ cyclotomicRealSubfield k := by
  rw [mem_iff, map_add, cyclotomicConj.apply_apply, add_comm]

/-- The product `z z̄` of an element of `maxCyclotomic k` and its conjugate belongs to
`cyclotomicRealSubfield k`. -/
theorem mul_conj_mem (z : maxCyclotomic k) :
    z * cyclotomicConj k z ∈ cyclotomicRealSubfield k := by
  rw [mem_iff, map_mul, cyclotomicConj.apply_apply, mul_comm]

/-- Complex conjugation maps `cyclotomicRealSubfield k` to itself. -/
theorem conj_mem_iff (z : maxCyclotomic k) :
    cyclotomicConj k z ∈ cyclotomicRealSubfield k ↔ z ∈ cyclotomicRealSubfield k := by
  rw [mem_iff, mem_iff, cyclotomicConj.apply_apply]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end Membership

/-! ### Characteristic zero: the largest totally real subfield -/

section CharZero

variable {k : Type*} [Field k] [CharZero k]

/-- In characteristic zero an element of `maxCyclotomic k` belongs to `cyclotomicRealSubfield k`
exactly when it is totally real: every ring homomorphism from `maxCyclotomic k` to `ℂ` sends it
to a real number. -/
theorem mem_iff_forall_im_eq_zero (z : maxCyclotomic k) :
    z ∈ cyclotomicRealSubfield k ↔ ∀ ι : maxCyclotomic k →+* ℂ, (ι z).im = 0 := by
  rw [mem_iff, cyclotomicConj.apply_eq_self_iff]
  exact forall_congr' fun ι => Complex.conj_eq_iff_im

/-- Link with Mathlib: in characteristic zero `cyclotomicRealSubfield k` is the maximal real
subfield `NumberField.maximalRealSubfield` of `maxCyclotomic k`. -/
theorem eq_maximalRealSubfield (k : Type*) [Field k] [CharZero k] :
    cyclotomicRealSubfield k = NumberField.maximalRealSubfield (maxCyclotomic k) :=
  Subfield.ext fun z => cyclotomicConj.apply_eq_self_iff z

/-- The source's description, first half: in characteristic zero `cyclotomicRealSubfield k` is
a totally real field. -/
theorem isTotallyReal (k : Type*) [Field k] [CharZero k] :
    NumberField.IsTotallyReal (cyclotomicRealSubfield k) := by
  have : Algebra.IsAlgebraic ℚ (maxCyclotomic k) := RootsOfUnityClosure.isAlgebraic_closure k
  rw [eq_maximalRealSubfield]
  infer_instance

/-- The source's description, second half: in characteristic zero a subfield of
`maxCyclotomic k` is contained in `cyclotomicRealSubfield k` exactly when it is totally real.
So `cyclotomicRealSubfield k` is the largest totally real subfield of `maxCyclotomic k`. -/
theorem le_iff_isTotallyReal (F : Subfield (maxCyclotomic k)) :
    F ≤ cyclotomicRealSubfield k ↔ NumberField.IsTotallyReal F := by
  have : Algebra.IsAlgebraic ℚ (maxCyclotomic k) := RootsOfUnityClosure.isAlgebraic_closure k
  rw [eq_maximalRealSubfield]
  exact NumberField.isTotallyReal_iff_le_maximalRealSubfield.symm

/-- For a root of unity `ζ` of a field of characteristic zero, the element `ζ + ζ⁻¹` belongs to
`cyclotomicRealSubfield k`. -/
theorem add_inv_mem {ζ : maxCyclotomic k} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    ζ + ζ⁻¹ ∈ cyclotomicRealSubfield k := by
  have h2 : ζ⁻¹ ^ n = 1 := by rw [inv_pow, h, inv_one]
  rw [mem_iff, map_add, cyclotomicConj.apply_of_pow_eq_one hn h,
    cyclotomicConj.apply_of_pow_eq_one hn h2, inv_inv, add_comm]

/-- A root of unity of a field of characteristic zero belongs to `cyclotomicRealSubfield k`
exactly when it is its own inverse, that is when its square is `1`. -/
theorem mem_iff_sq_eq_one {ζ : maxCyclotomic k} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    ζ ∈ cyclotomicRealSubfield k ↔ ζ ^ 2 = 1 := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at h
    exact zero_ne_one h
  rw [mem_iff, cyclotomicConj.apply_of_pow_eq_one hn h, inv_eq_iff_eq_inv, sq]
  constructor
  · intro h4
    nth_rewrite 2 [h4]
    exact mul_inv_cancel₀ h0
  · exact eq_inv_of_mul_eq_one_left

/-- A primitive root of unity of order greater than two of a field of characteristic zero does
not belong to `cyclotomicRealSubfield k`. -/
theorem not_mem_of_isPrimitiveRoot {ζ : maxCyclotomic k} {n : ℕ} (hn : 2 < n)
    (h : IsPrimitiveRoot ζ n) : ζ ∉ cyclotomicRealSubfield k := by
  intro hmem
  have h2 := (mem_iff_sq_eq_one (by omega : n ≠ 0) h.pow_eq_one).1 hmem
  have := Nat.le_of_dvd (by norm_num) (h.dvd_of_pow_eq_one 2 h2)
  omega

end CharZero

/-! ### Values -/

section Values

/-- The members of `cyclotomicRealSubfield ℂ` are the real numbers of `maxCyclotomic ℂ`. -/
theorem complex_mem_iff (z : maxCyclotomic ℂ) :
    z ∈ cyclotomicRealSubfield ℂ ↔ (z : ℂ).im = 0 := by
  rw [mem_iff_coe_mem, maxCyclotomicReal.complex_mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩

/-- **Example.**  The square root of two, an element of `maxCyclotomic ℂ`, belongs to
`cyclotomicRealSubfield ℂ`. -/
theorem complex_sqrt_two_mem :
    ∃ z : maxCyclotomic ℂ, (z : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ∧ z ∈ cyclotomicRealSubfield ℂ :=
  ⟨⟨_, maxCyclotomic.complex_sqrt_two_mem⟩, rfl,
    (complex_mem_iff _).2 (Complex.ofReal_im _)⟩

/-- **Non-example.**  The imaginary unit, an element of `maxCyclotomic ℂ`, does not belong to
`cyclotomicRealSubfield ℂ`. -/
theorem complex_I_not_mem (z : maxCyclotomic ℂ) (hz : (z : ℂ) = Complex.I) :
    z ∉ cyclotomicRealSubfield ℂ := by
  rw [complex_mem_iff, hz, Complex.I_im]
  exact one_ne_zero

/-- `cyclotomicRealSubfield ℂ` is not all of `maxCyclotomic ℂ`. -/
theorem complex_ne_top : cyclotomicRealSubfield ℂ ≠ ⊤ := fun h =>
  complex_I_not_mem ⟨Complex.I, maxCyclotomic.complex_I_mem⟩ rfl (h ▸ Subfield.mem_top _)

/-- `cyclotomicRealSubfield ℂ` is not the prime field: it contains the irrational number
`√2`. -/
theorem complex_ne_bot : cyclotomicRealSubfield ℂ ≠ ⊥ := by
  intro h
  obtain ⟨z, hz, hmem⟩ := complex_sqrt_two_mem
  rw [h, Subfield.bot_eq_of_charZero] at hmem
  obtain ⟨q, hq⟩ := hmem
  have h1 : ((q : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← hz, ← hq]
    simp
  exact irrational_sqrt_two.ne_rat q (Complex.ofReal_injective h1).symm

/-- Over the real numbers, whose roots of unity are `1` and `-1`, the conjugation is the
identity and `cyclotomicRealSubfield ℝ` is all of `maxCyclotomic ℝ`, the prime field. -/
theorem real_eq_top : cyclotomicRealSubfield ℝ = ⊤ := by
  refine Subfield.ext fun z => ⟨fun _ => Subfield.mem_top _, fun _ => ?_⟩
  rw [mem_iff, cyclotomicConj.real_eq_refl]
  rfl

/-- The default: over `ZMod 5` no automorphism inverts the roots of unity, `cyclotomicConj` is
the identity, and `cyclotomicRealSubfield` is all of `maxCyclotomic`. -/
theorem zmod_five_eq_top [Fact (Nat.Prime 5)] : cyclotomicRealSubfield (ZMod 5) = ⊤ := by
  refine Subfield.ext fun z => ⟨fun _ => Subfield.mem_top _, fun _ => ?_⟩
  rw [mem_iff, cyclotomicConj.zmod_five_eq_refl]
  rfl

end Values

end cyclotomicRealSubfield
