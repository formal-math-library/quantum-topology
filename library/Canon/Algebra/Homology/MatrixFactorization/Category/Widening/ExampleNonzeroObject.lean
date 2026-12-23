import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.LinearCombination

universe u

open CategoryTheory

noncomputable section

namespace HmfNonzeroObjects

open MatrixFactorization

/-- The rank-one factorization `R --x--> R --y--> R` of `w = x y`: `M⁰ = M¹ = R`, `d⁰` is
multiplication by `x` and `d¹` multiplication by `y`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
def lineFactorization {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w) :
    MatrixFactorization.{u} R w :=
  ⟨{ X₀ := ModuleCat.of R R
     X₁ := ModuleCat.of R R
     d₀ := x • LinearMap.id
     d₁ := y • LinearMap.id
     d₁_comp_d₀ := LinearMap.ext fun a => show y • x • a = w • a by rw [smul_smul, mul_comm, h]
     d₀_comp_d₁ := LinearMap.ext fun a => show x • y • a = w • a by rw [smul_smul, h] },
    Module.Free.self R, Module.Free.self R⟩

/-- The rank-one factorization `R --x--> R --y--> R` is of finite rank: `M⁰ = M¹ = R`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem isFiniteRank_lineFactorization {R : Type u} [CommRing R] (x y : R) {w : R}
    (h : x * y = w) : IsFiniteRank (lineFactorization x y h) :=
  ⟨Module.Finite.self R, Module.Finite.self R⟩

/-- The rank-one factorization `R --x--> R --y--> R` as an object of HMF'_w.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
def lineObject {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w) :
    FiniteRankHomotopyCategory.{u} R w :=
  ⟨(Quotient.functor homotopic).obj (lineFactorization x y h), isFiniteRank_lineFactorization x y h⟩

/-- If `1` does not lie in the ideal `(x, y)`, no homotopy joins the identity of
`R --x--> R --y--> R` to `0`: its first equation at `1` would read `1 = x h¹(1) + y h⁰(1)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem isEmpty_homotopy_id_zero {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w)
    (hxy : (1 : R) ∉ Ideal.span {x, y}) :
    IsEmpty (Homotopy (𝟙 (lineFactorization x y h)) 0) :=
  ⟨fun H => hxy <| by
    let h₁ : R →ₗ[R] R := H.h₁
    let h₀ : R →ₗ[R] R := H.h₀
    have e : (1 : R) - 0 = h₁ (x • (1 : R)) + y • h₀ (1 : R) := LinearMap.congr_fun H.eq₀ (1 : R)
    rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul, sub_zero] at e
    rw [Ideal.mem_span_pair]
    exact ⟨h₁ 1, h₀ 1, by linear_combination -e⟩⟩

/-- If `1` does not lie in the ideal `(x, y)`, the object `R --x--> R --y--> R` of HMF'_w is not a
zero object.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem not_isZero_lineObject {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w)
    (hxy : (1 : R) ∉ Ideal.span {x, y}) : ¬ Limits.IsZero (lineObject x y h) := fun hz => by
  have e := congrArg (fun f => f.hom)
    (hz.eq_of_src (𝟙 (lineObject x y h))
      (ObjectProperty.homMk (0 : (lineObject x y h).obj ⟶ (lineObject x y h).obj)))
  change 𝟙 ((Quotient.functor homotopic).obj (lineFactorization x y h)) = 0 at e
  rw [← CategoryTheory.Functor.map_id,
    ← (Quotient.functor homotopic).map_zero (lineFactorization x y h) (lineFactorization x y h),
    Quotient.functor_map_eq_iff] at e
  obtain ⟨H⟩ := e
  exact (isEmpty_homotopy_id_zero x y h hxy).false H

/-- If `x` is a unit, the object `R --x--> R --y--> R` of HMF'_w is a zero object: `(0, x⁻¹)` is a
homotopy from its identity to `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem isZero_lineObject_of_isUnit {R : Type u} [CommRing R] (x y : R) {w : R} (h : x * y = w)
    (hx : IsUnit x) : Limits.IsZero (lineObject x y h) := by
  obtain ⟨u, rfl⟩ := hx
  refine (Limits.IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_)
  change 𝟙 ((Quotient.functor homotopic).obj (lineFactorization (u : R) y h)) =
    (0 : (Quotient.functor homotopic).obj (lineFactorization (u : R) y h) ⟶ _)
  rw [← CategoryTheory.Functor.map_id,
    ← (Quotient.functor homotopic).map_zero (lineFactorization (u : R) y h)
      (lineFactorization (u : R) y h)]
  refine CategoryTheory.Quotient.sound _ ⟨{
    h₀ := 0
    h₁ := ((u⁻¹ : Rˣ) : R) • LinearMap.id
    eq₀ := ?_
    eq₁ := ?_ }⟩
  · refine LinearMap.ext fun (a : R) => ?_
    change a - 0 = ((u⁻¹ : Rˣ) : R) • ((u : R) • a) + y • (0 : R)
    simp
  · refine LinearMap.ext fun (a : R) => ?_
    change a - 0 = (0 : R) + (u : R) • (((u⁻¹ : Rˣ) : R) • a)
    simp

/-- The factorization `ℤ --2--> ℤ --2--> ℤ` of `w = 4`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev twoByTwo : MatrixFactorization.{0} ℤ 4 := lineFactorization 2 2 (by norm_num)

/-- The factorization `ℤ --2--> ℤ --2--> ℤ` as an object of the homotopy category of finite rank
factorizations of `4` over `ℤ` (`FiniteRankHomotopyCategory`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev twoByTwoObject : FiniteRankHomotopyCategory.{0} ℤ 4 := lineObject 2 2 (by norm_num)

/-- `1` does not lie in the ideal `(2, 2) = 2ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem one_not_mem_span_two_two : (1 : ℤ) ∉ Ideal.span {(2 : ℤ), 2} := by
  rw [Ideal.mem_span_pair]
  rintro ⟨a, b, hab⟩
  omega

/-- The object `ℤ --2--> ℤ --2--> ℤ` of HMF'_4 is not a zero object.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem not_isZero_twoByTwoObject : ¬ Limits.IsZero twoByTwoObject :=
  not_isZero_lineObject 2 2 _ one_not_mem_span_two_two

/-- In HMF'_4 the identity of `ℤ --2--> ℤ --2--> ℤ` is not `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem id_twoByTwoObject_ne_zero : 𝟙 twoByTwoObject ≠ 0 := fun h =>
  not_isZero_twoByTwoObject ((Limits.IsZero.iff_id_eq_zero _).2 h)

/-- In MF^all_4, before the quotient by homotopy, `𝟙 + 𝟙 ≠ 0` on `ℤ --2--> ℤ --2--> ℤ`: its
component on `M⁰ = ℤ` is multiplication by `2`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem id_add_id_twoByTwo_ne_zero : 𝟙 twoByTwo + 𝟙 twoByTwo ≠ 0 := fun h => by
  have e := LinearMap.congr_fun (congrArg (fun f => f.hom.f₀) h) (1 : ℤ)
  change (1 : ℤ) + 1 = 0 at e
  omega

/-- In HMF'_4, `𝟙 + 𝟙 = 0` on `ℤ --2--> ℤ --2--> ℤ`: the map `2 · id` is homotopic to `0` via
`h = (0, id)`. So the endomorphisms of this object in HMF'_4 differ from those in MF^all_4.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem id_add_id_twoByTwoObject : 𝟙 twoByTwoObject + 𝟙 twoByTwoObject = 0 := by
  refine ObjectProperty.hom_ext _ ?_
  change (Quotient.functor homotopic).map (𝟙 twoByTwo) +
      (Quotient.functor homotopic).map (𝟙 twoByTwo) = (Quotient.functor homotopic).map 0
  rw [← (Quotient.functor homotopic).map_add]
  refine CategoryTheory.Quotient.sound _ ⟨{ h₀ := 0, h₁ := LinearMap.id, eq₀ := ?_, eq₁ := ?_ }⟩
  · refine LinearMap.ext fun (a : ℤ) => ?_
    change (a + a) - 0 = (2 : ℤ) • a + (2 : ℤ) • (0 : ℤ)
    simp only [sub_zero, smul_eq_mul]
    ring
  · refine LinearMap.ext fun (a : ℤ) => ?_
    change (a + a) - 0 = (0 : ℤ) + (2 : ℤ) • a
    simp only [sub_zero, zero_add, smul_eq_mul]
    ring

/-- The contractible factorization `ℤ --1--> ℤ --4--> ℤ` of `4`, as an object of the homotopy
category `FiniteRankHomotopyCategory ℤ 4` of finite rank factorizations of `4` over `ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev oneByFourObject : FiniteRankHomotopyCategory.{0} ℤ 4 := lineObject 1 4 (one_mul 4)

/-- The contractible `ℤ --1--> ℤ --4--> ℤ` is a zero object of the homotopy category
`FiniteRankHomotopyCategory ℤ 4` of finite rank factorizations of `4` over `ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem isZero_oneByFourObject : Limits.IsZero oneByFourObject :=
  isZero_lineObject_of_isUnit 1 4 _ isUnit_one

/-- In HMF'_4, `ℤ --2--> ℤ --2--> ℤ` is not isomorphic to the contractible `ℤ --1--> ℤ --4--> ℤ`:
the two factorizations of `4` are distinct objects of the homotopy category
`FiniteRankHomotopyCategory ℤ 4` of finite rank factorizations of `4` over `ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem not_nonempty_iso_twoByTwoObject_oneByFourObject :
    ¬ Nonempty (twoByTwoObject ≅ oneByFourObject) := fun ⟨e⟩ =>
  not_isZero_twoByTwoObject (isZero_oneByFourObject.of_iso e)

/-- The countable direct sum of copies of `ℤ --2--> ℤ --2--> ℤ`: `M⁰ = M¹ = ℤ^(ℕ)`, with
`d⁰ = d¹ = 2`; a factorization of `4` of infinite rank.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
def twoByTwoSum : MatrixFactorization.{0} ℤ 4 :=
  ⟨{ X₀ := ModuleCat.of ℤ (ℕ →₀ ℤ)
     X₁ := ModuleCat.of ℤ (ℕ →₀ ℤ)
     d₀ := (2 : ℤ) • LinearMap.id
     d₁ := (2 : ℤ) • LinearMap.id
     d₁_comp_d₀ := LinearMap.ext fun a =>
       show (2 : ℤ) • (2 : ℤ) • a = (4 : ℤ) • a by rw [smul_smul]; norm_num
     d₀_comp_d₁ := LinearMap.ext fun a =>
       show (2 : ℤ) • (2 : ℤ) • a = (4 : ℤ) • a by rw [smul_smul]; norm_num },
    (inferInstance : Module.Free ℤ (ℕ →₀ ℤ)), (inferInstance : Module.Free ℤ (ℕ →₀ ℤ))⟩

/-- The countable sum of copies of `ℤ --2--> ℤ --2--> ℤ` is not of finite rank, so it is an
object of HMF^all_4 that HMF'_4 leaves out.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem not_isFiniteRank_twoByTwoSum : ¬ IsFiniteRank twoByTwoSum := by
  rintro ⟨h₀, -⟩
  have : Module.Finite ℤ (ℕ →₀ ℤ) := h₀
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact not_finite ℕ

/-- The factorization `R --x₀--> R --x₁--> R` of `w = x₀ x₁` over `R = ℤ[x₀, x₁]`, as an object
of HMF'_w.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev variablesObject :
    FiniteRankHomotopyCategory.{0} (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0 * MvPolynomial.X 1) :=
  lineObject (MvPolynomial.X 0) (MvPolynomial.X 1) rfl

/-- `1` does not lie in the ideal `(x₀, x₁)` of `ℤ[x₀, x₁]`: every element of that ideal has
constant coefficient `0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose).

Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem one_not_mem_span_variables :
    (1 : MvPolynomial (Fin 2) ℤ) ∉ Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := by
  rw [Ideal.mem_span_pair]
  rintro ⟨a, b, hab⟩
  have c := congrArg MvPolynomial.constantCoeff hab
  simp at c

/-- The object `x₀ · x₁` of HMF'_w, for `w = x₀ x₁` over `ℤ[x₀, x₁]`, is not a zero object.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
theorem not_isZero_variablesObject : ¬ Limits.IsZero variablesObject :=
  not_isZero_lineObject _ _ _ one_not_mem_span_variables

end HmfNonzeroObjects

end
