/-
Surfaces in space as symplectic varieties.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.ComplementaryLemmas.RegularRing.Quotient
import Canon.Lemmas.FurtherTheory.PoissonSubvariety
import Canon.Lemmas.RingTheory.Jacobian.Cotangent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Surfaces in space

A polynomial `f` in three variables gives a Poisson bracket on space: the bracket of two functions
is the determinant of the gradients of `f` and the two functions.  It restricts to the surface
`f = 0`, and it is nondegenerate at the smooth points of this surface.

## Main definitions

* `PoissonAlgebra.jacobian f`: the bracket on space.
* `PoissonAlgebra.SurfaceRing f`: the functions on the surface `f = 0`.
* `PoissonAlgebra.surface f`: the bracket on this surface.

## Main results

* `PoissonAlgebra.isHolomorphicSymplecticVariety_surface`: a reduced surface in space is a
  holomorphic symplectic variety.
-/

noncomputable section

open MvPolynomial

namespace PoissonAlgebra

section Bracket

variable {R : Type*} [CommRing R] (f : MvPolynomial (Fin 3) R)

/-- The Jacobian bracket of a polynomial `f` in three variables: `{a, b}` is the determinant of the
gradients of `f`, `a` and `b`. -/
def jacobian : PoissonAlgebra R (MvPolynomial (Fin 3) R) where
  bracket := LinearMap.mk₂ R
    (fun a b ↦ pderiv 0 f * (pderiv 1 a * pderiv 2 b - pderiv 2 a * pderiv 1 b) +
      pderiv 1 f * (pderiv 2 a * pderiv 0 b - pderiv 0 a * pderiv 2 b) +
        pderiv 2 f * (pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b))
    (fun a a' b ↦ by simp only [map_add]; ring)
    (fun r a b ↦ by simp only [Derivation.map_smul]; simp only [smul_eq_C_mul]; ring)
    (fun a b b' ↦ by simp only [map_add]; ring)
    (fun r a b ↦ by simp only [Derivation.map_smul]; simp only [smul_eq_C_mul]; ring)
  bracket_self a := by rw [LinearMap.mk₂_apply]; ring
  jacobi a b c := by
    simp only [LinearMap.mk₂_apply]
    simp only [Derivation.leibniz, map_sub, map_add, smul_eq_mul,
      pderiv_pderiv_swap (1 : Fin 3) 0, pderiv_pderiv_swap (2 : Fin 3) 0,
      pderiv_pderiv_swap (2 : Fin 3) 1]
    ring
  leibniz a b c := by
    simp only [LinearMap.mk₂_apply, Derivation.leibniz, smul_eq_mul]
    ring

theorem jacobian_apply (a b : MvPolynomial (Fin 3) R) : (jacobian f).bracket a b =
    pderiv 0 f * (pderiv 1 a * pderiv 2 b - pderiv 2 a * pderiv 1 b) +
      pderiv 1 f * (pderiv 2 a * pderiv 0 b - pderiv 0 a * pderiv 2 b) +
        pderiv 2 f * (pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b) :=
  rfl

/-- The brackets of the coordinates are the partial derivatives of `f`. -/
theorem jacobian_X (i : Fin 3) : (jacobian f).bracket (X (i + 1)) (X (i + 2)) = pderiv i f := by
  fin_cases i <;> simp [jacobian_apply, pderiv_X]

/-- The polynomial `f` is a Casimir function, so its multiples are stable under brackets. -/
theorem jacobian_mem (a b : MvPolynomial (Fin 3) R) (hb : b ∈ Ideal.span {f}) :
    (jacobian f).bracket a b ∈ Ideal.span {f} := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine Ideal.mem_span_singleton'.mpr ⟨(jacobian f).bracket a c, ?_⟩
  rw [(jacobian f).leibniz, jacobian_apply f a f]
  ring

/-- The functions on the surface `f = 0` in space. -/
abbrev SurfaceRing : Type _ :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {f}

/-- The Poisson bracket on the surface `f = 0` in space. -/
def surface : PoissonAlgebra R (SurfaceRing f) :=
  FurtherTheory.PoissonLeaf.quotient (jacobian f) _ (jacobian_mem f)

theorem surface_mk (a b : MvPolynomial (Fin 3) R) :
    (surface f).bracket (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ ((jacobian f).bracket a b) :=
  FurtherTheory.PoissonLeaf.quotient_bracket_mk ..

end Bracket

variable {f : MvPolynomial (Fin 3) ℂ}

open IsLocalRing ComplementaryLemmas in
/-- At a smooth point of the surface `f = 0` the gradient of `f` is not zero. -/
theorem exists_eval_pderiv_ne_zero (hf : f ≠ 0) {m : Ideal (SurfaceRing f)} [m.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime m)) {x : Fin 3 → ℂ}
    (hx : m.comap (Ideal.Quotient.mk _) = vanishingIdeal ℂ {x}) :
    ∃ i, eval x (pderiv i f) ≠ 0 := by
  by_contra! h
  have hfm : f ∈ m.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact m.zero_mem
  refine notMem_sq_of_isRegularLocalRing_quotient
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ (m.comap (Ideal.Quotient.mk _)) f).mpr hfm)
    (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ (IsLocalization.injective _
      (m.comap (Ideal.Quotient.mk _)).primeCompl_le_nonZeroDivisors)).mpr hf))
    (IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv f m).symm) ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (m.comap (Ideal.Quotient.mk (Ideal.span {f}))),
    ← Ideal.map_pow]
  refine Ideal.mem_map_of_mem _ ?_
  have hfx := hfm
  rw [hx, mem_vanishingIdeal_singleton_iff, aeval_eq_eval] at hfx
  simpa [hx, hfx, h, linearFormAt_apply, pow_two] using sub_linearFormAt_mem_sq_vanishingIdeal x f

/-- **A reduced surface in space is a holomorphic symplectic variety.** -/
theorem isHolomorphicSymplecticVariety_surface (hf : Squarefree f) :
    (surface f).IsHolomorphicSymplecticVariety := by
  refine ⟨inferInstance, (Ideal.isRadical_iff_quotient_reduced _).mp
    (isRadical_iff_span_singleton.mp hf.isRadical), fun m hm hreg a ha hab ↦ ?_⟩
  obtain ⟨x, hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp
    (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {f}))
      Ideal.Quotient.mk_surjective (K := m))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have key : ∀ b, Ideal.Quotient.mk (Ideal.span {f}) b ∈ m ↔ eval x b = 0 := fun b ↦ by
    rw [← Ideal.mem_comap, hx, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  have hf0 : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
  -- the gradients of `a` and `f` are parallel
  have hgrad : ∀ i j, eval x (pderiv i f) * eval x (pderiv j a) =
      eval x (pderiv j f) * eval x (pderiv i a) := by
    have h : ∀ i, eval x ((jacobian f).bracket a (X i)) = 0 := fun i ↦ by
      rw [← key, ← surface_mk]
      exact hab _
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [jacobian_apply, pderiv_X] at h0 h1 h2
    intro i j
    fin_cases i <;> fin_cases j <;> grind
  obtain ⟨i, hi⟩ := exists_eval_pderiv_ne_zero hf.ne_zero hreg hx
  set c := eval x (pderiv i a) / eval x (pderiv i f)
  have hc : ∀ j, eval x (pderiv j a) = c * eval x (pderiv j f) := fun j ↦ by
    simp only [c]
    field_simp
    linear_combination hgrad i j
  have h := sub_linearFormAt_mem_sq_vanishingIdeal x (a - C c * f)
  simp [(key a).mp ha, (key f).mp (hf0 ▸ m.zero_mem), linearFormAt_apply, hc] at h
  rw [← hx, ← pow_two] at h
  have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span {f})) h
  rwa [Ideal.map_pow, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, map_sub,
    map_mul, hf0, mul_zero, sub_zero] at h2

end PoissonAlgebra
