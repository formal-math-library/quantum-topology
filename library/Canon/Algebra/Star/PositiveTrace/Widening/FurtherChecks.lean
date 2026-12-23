import Canon.Algebra.Star.PositiveTrace

open scoped ComplexOrder ComplexConjugate

namespace LinearMap.IsPositiveTrace

section Hermitian

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- In a unital `*`-algebra over `ℂ`, a linear functional `l` with `0 < l (a * star a)` for every
`a ≠ 0` is Hermitian: `l (star a) = conj (l a)`. So the Hermitian field of a positive trace
follows from positivity (the trace property is not needed for it).
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Definition 3.7.1 (the Hermitian
condition `l(a*) = conj (l a)`, derived here from positivity).
Catalogue: qt-def-positive-trace. -/
theorem map_star_of_pos (l : A →ₗ[ℂ] ℂ) (hpos : ∀ a : A, a ≠ 0 → 0 < l (a * star a))
    (a : A) : l (star a) = conj (l a) := by
  have him : ∀ x : A, (l (x * star x)).im = 0 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_mul, map_zero, Complex.zero_im]
    · exact ((Complex.pos_iff.mp (hpos x hx)).2).symm
  have e1 : (1 + a) * star (1 + a) = 1 + star a + a + a * star a := by
    rw [star_add, star_one, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
    abel
  have e2 : (1 + Complex.I • a) * star (1 + Complex.I • a) =
      1 + (-Complex.I) • star a + Complex.I • a + a * star a := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add, mul_add,
      one_mul, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    abel
  have h0 := him 1
  have h1 := him (1 + a)
  have h2 := him (1 + Complex.I • a)
  rw [star_one, mul_one] at h0
  rw [e1, map_add, map_add, map_add, Complex.add_im, Complex.add_im, Complex.add_im, him a,
    h0] at h1
  rw [e2, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Complex.add_im, Complex.add_im, Complex.add_im, him a, h0, Complex.mul_im, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- In a unital `*`-algebra over `ℂ`, a linear functional `l` is a positive trace exactly when
it has the trace property `l (a * b) = l (b * a)` and is positive definite,
`0 < l (a * star a)` for `a ≠ 0`: the Hermitian field follows (`map_star_of_pos`).
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Definition 3.7.1.
Catalogue: qt-def-positive-trace. -/
theorem iff_map_mul_comm_and_pos (l : A →ₗ[ℂ] ℂ) :
    LinearMap.IsPositiveTrace l ↔
      (∀ a b : A, l (a * b) = l (b * a)) ∧ ∀ a : A, a ≠ 0 → 0 < l (a * star a) :=
  ⟨fun h => ⟨h.map_mul_comm, h.pos⟩, fun h => ⟨h.1, map_star_of_pos l h.2, h.2⟩⟩

end Hermitian

section StarModule

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- On a `ℂ`-algebra `A` with a `StarRing` structure, with `StarModule ℂ A` NOT assumed, a linear
functional with the three fields of a positive trace (trace property, Hermitian, positive
definite) forces `star (z • a) = conj z • star a`, that is `StarModule ℂ A`: the anti-linearity
of the source's `*`-algebra is then a consequence of the fields.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, Definition 3.7.1 (the anti-linearity
`(λa)* = λ̄a*` of a `*`-algebra, derived here from the fields of a positive trace).
Catalogue: qt-def-positive-trace. -/
theorem starModule_of_fields (l : A →ₗ[ℂ] ℂ) (hcomm : ∀ a b : A, l (a * b) = l (b * a))
    (hstar : ∀ a : A, l (star a) = conj (l a)) (hpos : ∀ a : A, a ≠ 0 → 0 < l (a * star a)) :
    StarModule ℂ A := by
  have key : ∀ z : ℂ, star (algebraMap ℂ A z) = algebraMap ℂ A (conj z) := by
    intro z
    have hx : ∀ x : A,
        l (x * (star (algebraMap ℂ A z) - algebraMap ℂ A (conj z))) = 0 := by
      intro x
      have e : x * star (algebraMap ℂ A z) = star (algebraMap ℂ A z * star x) := by
        rw [star_mul, star_star]
      rw [mul_sub, map_sub, e, hstar (algebraMap ℂ A z * star x), ← Algebra.smul_def, map_smul,
        smul_eq_mul, map_mul, hstar x, Complex.conj_conj, ← Algebra.commutes, ← Algebra.smul_def,
        map_smul, smul_eq_mul, sub_self]
    by_contra hne
    have h := hpos _ (sub_ne_zero.mpr hne)
    rw [hcomm, hx] at h
    exact lt_irrefl _ h
  refine ⟨fun z a => ?_⟩
  rw [Algebra.smul_def, star_mul, key, ← Algebra.commutes, ← Algebra.smul_def, Complex.star_def]

end StarModule

end LinearMap.IsPositiveTrace
