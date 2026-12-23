/-
The weights of graphs as monomials in the formal Planck constant.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.ConfigurationForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport

/-!
# Weights of graphs

The weight of a graph is the monomial in `ħ` of a constant times an integral.  The operators act
on the coefficients of the state through constants and signs, collected here.

## Main definitions

* `BVBFV.graphConstant`, `BVBFV.graphExponent`: the constant and the power of `ħ` of a graph.

## Main results

* `BVBFV.graphWeight_eq`, `BVBFV.coeff_feynmanState`
* `BVBFV.coeff_constantCoefficient_mul`, `BVBFV.coeff_koszulSign_mul`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- Monomials multiply. -/
theorem hbarMonomial_mul (a b : ℂ) (e f : ℤ) :
    hbarMonomial a e * hbarMonomial b f = hbarMonomial (a * b) (e + f) := by
  rw [hbarMonomial, hbarMonomial, hbarMonomial, map_mul, LaurentPolynomial.T_add,
    mul_mul_mul_comm]

/-- A scalar goes into the constant. -/
theorem smul_hbarMonomial (a b : ℂ) (e : ℤ) :
    a • hbarMonomial b e = hbarMonomial (a * b) e := by
  rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, hbarMonomial, hbarMonomial, map_mul,
    mul_assoc]

/-- A finite sum goes into the constant. -/
theorem hbarMonomial_sum {J : Type*} (s : Finset J) (a : J → ℂ) (e : ℤ) :
    hbarMonomial (∑ j ∈ s, a j) e = ∑ j ∈ s, hbarMonomial (a j) e := by
  simp only [hbarMonomial, map_sum, Finset.sum_mul]

/-- The monomial with constant zero. -/
theorem hbarMonomial_zero (e : ℤ) : hbarMonomial 0 e = 0 := by
  simp [hbarMonomial]

/-- A constant series multiplies every coefficient. -/
theorem coeff_constantCoefficient_mul (a : ℂ) (e : ℤ) (F : StateRing) (K : ℕ) :
    PowerSeries.coeff K (constantCoefficient a e * F) =
      hbarMonomial a e * PowerSeries.coeff K F :=
  PowerSeries.coeff_C_mul K F _

/-- A Koszul sign multiplies every coefficient. -/
theorem coeff_koszulSign_mul (a b : ℤ) (F : StateRing) (K : ℕ) :
    PowerSeries.coeff K (koszulSign StateRing a b * F) =
      hbarMonomial (((a * b).negOnePow : ℤ) : ℂ) 0 * PowerSeries.coeff K F := by
  rw [koszulSign, ← map_intCast (PowerSeries.C (R := LaurentPolynomial ℂ)),
    PowerSeries.coeff_C_mul, hbarMonomial, map_intCast, LaurentPolynomial.T_zero, mul_one]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The constant of a graph: of its bulk vertices, boundary vertices and edges. -/
def graphConstant (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℂ :=
  Complex.I ^ k * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
    ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l P

/-- The power of `ħ` of a graph. -/
def graphExponent (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℤ :=
  (edgeCount V G τ l P : ℤ) - k - ∑ b, ((blockAt G l b).2.length : ℤ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constants of the boundary vertices of corresponding lists. -/
theorem prod_blockConstant_relabel {l' : List (G.variables ι).Point}
    {f : Fin l.length → Fin l'.length}
    (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
    (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1) :
    (∏ b, blockConstant n (blockAt G l' b).1 (blockAt G l' b).2.length) =
        ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length ∧
      (∑ b, ((blockAt G l' b).2.length : ℤ)) = ∑ b, ((blockAt G l b).2.length : ℤ) := by
  constructor
  · refine (Fintype.prod_equiv (finCongr (boundaryCount_relabel hf).symm) _ _ fun b => ?_).symm
    rw [finCongr_apply, blockAt_relabel hf hblock]
  · refine (Fintype.sum_equiv (finCongr (boundaryCount_relabel hf).symm) _ _ fun b => ?_).symm
    rw [finCongr_apply, blockAt_relabel hf hblock]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- **The weight of a graph** as a monomial. -/
theorem graphWeight_eq (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    graphWeight V G oM oN τ l P =
      hbarMonomial (graphConstant P * configurationIntegral oM oN (graphIntegrand V G τ l P))
        (graphExponent P) :=
  rfl

open Classical in
/-- The coefficients of the state. -/
theorem coeff_feynmanState (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (feynmanState V G oM oN l) = (K.factorial : ℂ)⁻¹ •
      ∑ τ : Fin K → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsGraph V G τ l), graphWeight V G oM oN τ l P :=
  PowerSeries.coeff_mk K _

/-- An integral of a multiple of the integrand. -/
theorem configurationIntegral_mul_left {m : ℕ} (c : ℂ)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    configurationIntegral oM oN (fun x y w => c * F x y w) =
      c * configurationIntegral oM oN F :=
  Supplements.configurationIntegral_const_mul c F

/-- A multiple of an integrable integrand is integrable. -/
theorem IsConfigurationIntegrable.mul_left {m : ℕ} {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
    {oN : Manifold.Orientation (𝓡 n) N} (a : ℂ)
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (h : IsConfigurationIntegrable oM oN F) :
    IsConfigurationIntegrable oM oN fun x y w => a * F x y w :=
  Supplements.isConfigurationIntegrable_const_mul a h

end BVBFV
