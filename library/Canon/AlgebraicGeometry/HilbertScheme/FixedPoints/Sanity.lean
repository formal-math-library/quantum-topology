/-
Tests of the Euler characteristics at the fixed points of the Hilbert scheme of the plane.
-/
import Canon.AlgebraicGeometry.HilbertScheme.FixedPoints
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the exterior Euler series

* the monomial ideal of a diagram with `d` boxes is a point of the Hilbert scheme of `d` points,
  fixed by the torus, and a monomial of a box is multiplied by its character;
* the series of one skyscraper class: `1`, `1 - a`, `(1 - a)(1 - q a)`, `(1 - a)(1 - t a)`;
* its coefficient of `a^i` is `(-1)^i` times the `i`-th elementary function of the characters;
* the constant coefficient is the Euler characteristic, the sum of the coefficients of the class;
* the series of a row at `(q, t) = (2, 3)` is not that of a column.
-/

noncomputable section

namespace HilbertScheme.FixedPointTests

open Polynomial YoungDiagram

/-- The exponent of the monomial `x^j y^i` of the box `(i, j)`. -/
def boxExponent (b : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![b.2, b.1]

/-- The monomial ideal of a diagram: it is spanned by the monomials outside the diagram. -/
def monomialIdeal (k : Type*) [Field k] (μ : YoungDiagram) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span ((fun s => MvPolynomial.monomial s 1) '' {s | (s 1, s 0) ∉ μ})

variable {k : Type*} [Field k] (μ : YoungDiagram)

/-- A polynomial lies in the ideal when no monomial of a box occurs in it. -/
theorem mem_monomialIdeal (f : MvPolynomial (Fin 2) k) :
    f ∈ monomialIdeal k μ ↔ ∀ b ∈ μ.cells, MvPolynomial.coeff (boxExponent b) f = 0 := by
  rw [monomialIdeal, MvPolynomial.mem_ideal_span_monomial_image]
  constructor
  · intro h b hb
    by_contra hne
    obtain ⟨s, hs, hle⟩ := h _ (MvPolynomial.mem_support_iff.2 hne)
    exact hs (μ.up_left_mem (by simpa [boxExponent] using hle 1)
      (by simpa [boxExponent] using hle 0) ((mem_cells _).1 hb))
  · intro h e he
    refine ⟨e, fun hmem => ?_, le_rfl⟩
    refine MvPolynomial.mem_support_iff.1 he ?_
    convert h _ ((mem_cells _).2 hmem)
    ext i
    fin_cases i <;> simp [boxExponent]

/-- Example: the quotient by the ideal of a diagram with `d` boxes has dimension `d`, so the ideal
is a point of the Hilbert scheme of `d` points. -/
theorem rank_quotient_monomialIdeal {k : Type} [Field k] (μ : YoungDiagram) :
    Module.rank k (MvPolynomial (Fin 2) k ⧸ monomialIdeal k μ) = μ.cells.card := by
  let L : MvPolynomial (Fin 2) k →ₗ[k] (μ.cells → k) :=
    LinearMap.pi fun b : μ.cells => MvPolynomial.lcoeff k (boxExponent b.1)
  have hL : Function.Surjective L := fun w =>
    ⟨∑ b : μ.cells, MvPolynomial.monomial (boxExponent b.1) (w b), funext fun c => by
      simp only [L, LinearMap.pi_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single c (fun b _ hb => if_neg fun e => hb ?_) (by simp), if_pos rfl]
      have e0 := DFunLike.congr_fun e 0
      have e1 := DFunLike.congr_fun e 1
      exact Subtype.ext (Prod.ext (by simpa [boxExponent] using e1)
        (by simpa [boxExponent] using e0))⟩
  have hker : (monomialIdeal k μ).restrictScalars k = L.ker := by
    ext f
    simp [L, mem_monomialIdeal, funext_iff]
  rw [← ((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (Submodule.Quotient.restrictScalarsEquiv k _)).rank_eq,
    (L.quotKerEquivOfSurjective hL).rank_eq, rank_fun', Fintype.card_coe]

/-- Example: the torus scales the monomial of a box by its character, and fixes the ideal. -/
theorem torus_monomialIdeal (a b : k) :
    (∀ c : ℕ × ℕ, MvPolynomial.aeval
        ![MvPolynomial.C a * MvPolynomial.X 0, MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)]
        (MvPolynomial.monomial (boxExponent c) (1 : k)) =
      MvPolynomial.monomial (boxExponent c) (a ^ c.2 * b ^ c.1)) ∧
    (monomialIdeal k μ).map (MvPolynomial.aeval
        ![MvPolynomial.C a * MvPolynomial.X 0, MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)] :
          MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) ≤ monomialIdeal k μ := by
  have h : ∀ c : ℕ × ℕ, MvPolynomial.aeval
        ![MvPolynomial.C a * MvPolynomial.X 0, MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)]
        (MvPolynomial.monomial (boxExponent c) (1 : k)) =
      MvPolynomial.monomial (boxExponent c) (a ^ c.2 * b ^ c.1) := fun c => by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [boxExponent, Fin.prod_univ_two, mul_pow]
    ring
  refine ⟨h, ?_⟩
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ ⟨s, hs, rfl⟩
  have es : s = boxExponent (s 1, s 0) := by ext i; fin_cases i <;> simp [boxExponent]
  refine Ideal.mem_comap.2 ((mem_monomialIdeal μ _).2 fun c hc => ?_)
  rw [es, h, MvPolynomial.coeff_monomial, if_neg]
  intro e
  refine hs ?_
  rw [← es] at e
  subst e
  simpa [boxExponent] using (mem_cells _).1 hc

variable {K : Type*} [CommRing K]

/-- Values: the series of the skyscraper classes of the diagrams with at most two boxes. -/
theorem exteriorEulerSeries_values (q t w : K) :
    exteriorEulerSeries q t (Finsupp.single ⊥ w) = C w ∧
    exteriorEulerSeries q t (Finsupp.single (ofRowLens [1] (by decide)) w) = C w * (1 - X) ∧
    exteriorEulerSeries q t (Finsupp.single (ofRowLens [2] (by decide)) w) =
      C w * ((1 - X) * (1 - C q * X)) ∧
    exteriorEulerSeries q t (Finsupp.single (ofRowLens [1, 1] (by decide)) w) =
      C w * ((1 - X) * (1 - C t * X)) := by
  have h1 : (ofRowLens [1] (by decide)).cells = {(0, 0)} := by decide
  have h2 : (ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by decide
  have h3 : (ofRowLens [1, 1] (by decide)).cells = {(0, 0), (1, 0)} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [exteriorEulerSeries, h1, h2, h3, smul_eq_C_mul]

/-- Value: the coefficient of `a^i` is `(-1)^i` times the `i`-th elementary symmetric function of
the characters of the boxes, the trace of the torus on `Λ^i V^∨` at the fixed point. -/
theorem coeff_exteriorEulerSeries_single (q t : K) (i : ℕ) :
    (exteriorEulerSeries q t (Finsupp.single μ 1)).coeff i =
      (-1) ^ i * ∑ s ∈ μ.cells.powersetCard i, ∏ b ∈ s, q ^ b.2 * t ^ b.1 := by
  have h : ∏ b ∈ μ.cells, (1 - C (q ^ b.2 * t ^ b.1) * X) =
      ∑ s ∈ μ.cells.powerset,
        C ((-1) ^ s.card * ∏ b ∈ s, q ^ b.2 * t ^ b.1) * X ^ s.card := by
    rw [Finset.prod_congr rfl (fun b _ => show (1 : K[X]) - C (q ^ b.2 * t ^ b.1) * X =
      1 + C (-(q ^ b.2 * t ^ b.1)) * X by rw [map_neg]; ring), Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.prod_neg]
  rw [exteriorEulerSeries, Finsupp.linearCombination_single, one_smul, h,
    Polynomial.finsetSum_coeff, Finset.mul_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂
  · rw [h₁]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

/-- Value: the constant coefficient is the Euler characteristic of the class, the sum of the
coefficients of its fixed points. -/
theorem coeff_zero_exteriorEulerSeries (q t : K) (c : YoungDiagram →₀ K) :
    (exteriorEulerSeries q t c).coeff 0 = c.sum fun _ w => w := by
  simp [exteriorEulerSeries, Finsupp.linearCombination_apply, Finsupp.sum,
    Polynomial.coeff_zero_prod]

/-- Law: for an orthogonal pairing with norms `g μ`, the pairing with the class
`∑ (I_μ / g μ) ∏ (1 - χ a)`, the sum over any set of diagrams that holds the support, is the
series. -/
theorem exteriorEulerSeries_eq_pairing {K : Type*} [Field K] (q t : K) (g : YoungDiagram → K)
    (hg : ∀ μ, g μ ≠ 0) (c : YoungDiagram →₀ K) (S : Finset YoungDiagram) (hS : c.support ⊆ S) :
    exteriorEulerSeries q t c =
      ∑ μ ∈ S, C (c μ * g μ) *
        (C (g μ)⁻¹ * ∏ b ∈ μ.cells, (1 - C (q ^ b.2 * t ^ b.1) * X)) := by
  rw [exteriorEulerSeries, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset c hS
      (fun μ a => a • ∏ b ∈ μ.cells, (1 - C (q ^ b.2 * t ^ b.1) * X))
      (fun μ _ => zero_smul K _)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel_right₀ (hg μ)]

/-- Failing example: at `(2, 3)` the series of a row is not that of a column. -/
theorem exteriorEulerSeries_row_ne_column :
    exteriorEulerSeries (2 : ℚ) 3 (Finsupp.single (ofRowLens [2] (by decide)) 1) ≠
      exteriorEulerSeries (2 : ℚ) 3 (Finsupp.single (ofRowLens [1, 1] (by decide)) 1) := by
  rw [(exteriorEulerSeries_values (2 : ℚ) 3 1).2.2.1, (exteriorEulerSeries_values (2 : ℚ) 3 1).2.2.2]
  intro h
  have e := congrArg (Polynomial.eval (2 : ℚ)) h
  norm_num at e

end HilbertScheme.FixedPointTests

end
