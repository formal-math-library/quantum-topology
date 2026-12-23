import Canon.AlgebraicTopology.TQFT.TwoDim.Frobenius
import Canon.AlgebraicTopology.TQFT.LinearRepresentation.BasedOn
import Canon.QT.Bordism.Combinatorial
import Canon.TensorCat.Verlinde.Sanity
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Matrix
open scoped TensorProduct

universe u v u₁ v₁

section StructureConstants

/-- Expansion: `p(φ_i, φ_j) = ∑_k c_{ij}^k φ_k`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem Module.Basis.sum_fusionCoeff_smul {R ι M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] (b : Module.Basis ι R M) (p : M →ₗ[R] M →ₗ[R] M) (i j : ι) :
    ∑ k, b.fusionCoeff p i j k • b k = p (b i) (b j) :=
  b.sum_repr _

/-- Matrix units, product in order: `E₀₁ E₁₀ = E₀₀`, so `c_{(01)(10)}^{(00)} = 1`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem Matrix.stdBasis_fusionCoeff_mul_01_10 :
    (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).fusionCoeff (LinearMap.mul ℚ _) (0, 1) (1, 0) (0, 0) =
      1 := by
  have h : Matrix.stdBasis ℚ (Fin 2) (Fin 2) (0, 1) * Matrix.stdBasis ℚ (Fin 2) (Fin 2) (1, 0) =
      Matrix.stdBasis ℚ (Fin 2) (Fin 2) (0, 0) := by
    simp only [Matrix.stdBasis_eq_single, Matrix.single_mul_single_same, mul_one]
  simp only [Module.Basis.fusionCoeff, LinearMap.mul_apply', h, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Matrix units, the other order: `E₁₀ E₀₁ = E₁₁`, so `c_{(10)(01)}^{(00)} = 0`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem Matrix.stdBasis_fusionCoeff_mul_10_01 :
    (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).fusionCoeff (LinearMap.mul ℚ _) (1, 0) (0, 1) (0, 0) =
      0 := by
  have h : Matrix.stdBasis ℚ (Fin 2) (Fin 2) (1, 0) * Matrix.stdBasis ℚ (Fin 2) (Fin 2) (0, 1) =
      Matrix.stdBasis ℚ (Fin 2) (Fin 2) (1, 1) := by
    simp only [Matrix.stdBasis_eq_single, Matrix.single_mul_single_same, mul_one]
  simp [Module.Basis.fusionCoeff, h, Module.Basis.repr_self]

end StructureConstants

namespace FusionZ2

/-- `c_{ij}^k` of `ℚ[ℤ/2]` in the basis `φ₀ = 1`, `φ₁ = 2g` (`φ₁ φ₁ = 4 φ₀`). -/
def coeff : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![1, 0], ![0, 1]], ![![0, 1], ![4, 0]]]

/-- `c_{ijk} = τ(φ_i φ_j φ_k)` for `τ(1) = 1`, `τ(g) = 0`. -/
def threePoint : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![1, 0], ![0, 4]], ![![0, 4], ![4, 0]]]

/-- The metric `g_{ij} = τ(φ_i φ_j)`. -/
def metric : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 4]

/-- The inverse metric `g^{ij}`. -/
def invMetric : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1 / 4]

/-- The diagonalising matrix, `S_j^n = λ_j^{(n)}`. -/
def smat : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 2, -2]

/-- Its inverse. -/
def smatInv : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 1 / 4; 1 / 2, -1 / 4]

/-- The eigenvalues `λ^{(0)} = (1, 2)`, `λ^{(1)} = (1, -2)`. -/
def eigen : Fin 2 → Fin 2 → ℚ := ![![1, 2], ![1, -2]]

/-- The basis `φ₀ = 1 = (1, 1)`, `φ₁ = 2g = (2, -2)` of `ℚ[ℤ/2] ≅ ℚ × ℚ`. -/
def basis : Fin 2 → ℚ × ℚ := ![(1, 1), (2, -2)]

/-- `S⁻¹`. -/
theorem smat_inv : smat⁻¹ = smatInv := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [smat, smatInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The metric of the three-point functions at the unit `φ₀ = 1` is `g_{ij} = τ(φ_i φ_j)`. -/
theorem pantsMetric_threePoint : pantsMetric threePoint ![1, 0] = metric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pantsMetric, threePoint, metric, Fin.sum_univ_two]

/-- The inverse metric of `ℚ[ℤ/2]`. -/
theorem pantsMetric_threePoint_inv : (pantsMetric threePoint ![1, 0])⁻¹ = invMetric := by
  rw [pantsMetric_threePoint]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [metric, invMetric, Matrix.mul_apply, Fin.sum_univ_two]

/-- `ℚ[ℤ/2]` with the unit `φ₀` satisfies duality (3.26).
Catalogue: qt-def-duality-factorization-independence-of-pants-decomposition. -/
theorem satisfiesPantsDuality : SatisfiesPantsDuality threePoint ![1, 0] := by
  refine ⟨?_, fun i j k l => ?_⟩
  · rw [pantsMetric_threePoint, Matrix.det_fin_two]
    norm_num [metric]
  · rw [pantsMetric_threePoint_inv]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [threePoint, invMetric, Fin.sum_univ_two]

/-- Non-instance: `ℚ[ℤ/2]` with the state `φ₀ + φ₁ / 2 = 1 + g`, which is not invertible, taken for
the unit.  The metric is degenerate, so there is no duality.
Catalogue: qt-def-duality-factorization-independence-of-pants-decomposition. -/
theorem not_satisfiesPantsDuality_degenerate :
    ¬ SatisfiesPantsDuality threePoint ![1, 1 / 2] := by
  intro h
  have h' := h.1.ne_zero
  norm_num [pantsMetric, threePoint, Matrix.det_fin_two, Fin.sum_univ_two] at h'

/-- Non-instance with a nondegenerate metric: two basis vectors with the unit `φ₀`, whose
three-point coefficients are `c_{000} = c_{011} = c_{100} = 1` and `0` otherwise: the metric is
the identity, but the product they give is not associative.
Catalogue: qt-def-duality-factorization-independence-of-pants-decomposition. -/
theorem not_satisfiesPantsDuality_asymmetric :
    ¬ SatisfiesPantsDuality
      (![![![1, 0], ![0, 1]], ![![1, 0], ![0, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℚ) ![1, 0] := by
  have hg : pantsMetric (![![![1, 0], ![0, 1]], ![![1, 0], ![0, 0]]] :
      Fin 2 → Fin 2 → Fin 2 → ℚ) ![1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pantsMetric, Fin.sum_univ_two]
  intro h
  have h' := h.2 1 0 1 1
  rw [hg, inv_one] at h'
  norm_num [Fin.sum_univ_two, Matrix.one_apply] at h'

/-- Both eigenvalue rows of `S` are characters of `ℚ[ℤ/2]`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem isFusionCharacter_eigen (n : Fin 2) : IsFusionCharacter coeff (eigen n) := by
  refine ⟨fun h => ?_, fun i j => ?_⟩
  · have h0 := congrFun h 0
    fin_cases n <;> simp [eigen] at h0
  · fin_cases n <;> fin_cases i <;> fin_cases j <;> norm_num [coeff, eigen, Fin.sum_univ_two]

/-- Non-instance: the zero functional solves `χ_i χ_j = ∑ c_{ij}^k χ_k` but is not a character.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem not_isFusionCharacter_zero : ¬ IsFusionCharacter coeff 0 :=
  fun h => h.1 rfl

/-- The Verlinde basis of `ℚ[ℤ/2]` is `(1 + g)/2 = (1, 0)`, `(1 - g)/2 = (0, 1)`.
Catalogue: qt-con-idempotent-verlinde-basis-of-a-semisimple-commutative-algebr. -/
theorem verlindeBasis_eq : verlindeBasis basis smat = ![(1, 0), (0, 1)] := by
  funext n
  rw [verlindeBasis, smat_inv]
  fin_cases n <;> norm_num [basis, smatInv, Fin.sum_univ_two, Prod.ext_iff]

/-- The Verlinde basis is idempotent and orthogonal: `φ̃₀ φ̃₀ = φ̃₀`, `φ̃₀ φ̃₁ = 0` (`S₀ₙ = 1`).
Catalogue: qt-con-idempotent-verlinde-basis-of-a-semisimple-commutative-algebr. -/
theorem verlindeBasis_mul :
    verlindeBasis basis smat 0 * verlindeBasis basis smat 0 = verlindeBasis basis smat 0 ∧
      verlindeBasis basis smat 0 * verlindeBasis basis smat 1 = 0 := by
  rw [verlindeBasis_eq]
  simp [Prod.ext_iff]

end FusionZ2

namespace FusionFibonacci

/-- `N_{ab}^c` of the Fibonacci fusion ring, `τ × τ = 1 + τ`. -/
def coeff : Fin 2 → Fin 2 → Fin 2 → ℝ := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 1]]]

/-- `(1, x)` is a fusion character whenever `x² = x + 1`. -/
theorem isFusionCharacter_of_sq {x : ℝ} (hx : x ^ 2 = x + 1) : IsFusionCharacter coeff ![1, x] := by
  refine ⟨fun h => by simpa using congrFun h 0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [coeff, Fin.sum_univ_two]
  nlinarith [hx]

/-- Test (Kitaev, Eq. 201): the quantum dimensions `d_1 = 1`, `d_τ = φ` form a fusion character.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem isFusionCharacter_quantumDimension :
    IsFusionCharacter coeff ![1, Real.goldenRatio] :=
  isFusionCharacter_of_sq Real.goldenRatio_sq

end FusionFibonacci

namespace LeftZero

/-- The left-zero product `φ_i × φ_j = φ_i` on two basis vectors (associative, not
commutative), with the pairing in which the basis is orthonormal: `c_{ij}^k = c_{ijk} = δ_{ik}`,
not symmetric in `i`, `j`. -/
def coeff : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![1, 0], ![1, 0]], ![![0, 1], ![0, 1]]]

/-- The identity as the inverse metric. -/
def invMetric : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]

/-- The left-zero product is associative but has no nondegenerate metric of the form
`∑ n, e n * c n i j`: for no unit state do its coefficients satisfy duality.
Catalogue: qt-def-duality-factorization-independence-of-pants-decomposition. -/
theorem not_satisfiesPantsDuality (e : Fin 2 → ℚ) : ¬ SatisfiesPantsDuality coeff e := by
  intro h
  have h' := h.1.ne_zero
  refine h' ?_
  rw [Matrix.det_fin_two]
  simp [pantsMetric, coeff, Fin.sum_univ_two]
  ring

end LeftZero

section PantsDualityProperties

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The source's case.**  In an algebra with a linear form `τ` whose metric `τ(φ_i φ_j)` is
nondegenerate, the three-point functions `c_{ijk} = τ(φ_i φ_j φ_k)` satisfy duality at the
coordinates of `1`.  No commutativity is asked.
Catalogue: qt-def-duality-factorization-independence-of-pants-decomposition. -/
theorem satisfiesPantsDuality_threePointFunction {A : Type*} [Ring A] [Algebra K A]
    (b : Module.Basis ι K A) (τ : A →ₗ[K] K)
    (hτ : IsUnit (Matrix.of fun i j => τ (b i * b j)).det) :
    SatisfiesPantsDuality (fun i j k => τ (b i * b j * b k)) (fun n => b.repr 1 n) := by
  set g : Matrix ι ι K := Matrix.of fun i j => τ (b i * b j) with hg
  have hmetric : pantsMetric (fun i j k => τ (b i * b j * b k)) (fun n => b.repr 1 n) = g := by
    ext i j
    have h : τ ((∑ n, b.repr 1 n • b n) * b i * b j) =
        ∑ n, b.repr 1 n * τ (b n * b i * b j) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    rw [b.sum_repr, one_mul] at h
    simpa [pantsMetric, hg] using h.symm
  have key : ∀ (x : A) (n : ι), ∑ m, τ (x * b m) * g⁻¹ m n = b.repr x n := by
    intro x n
    have hx : ∀ m, τ (x * b m) = ∑ p, b.repr x p * g p m := fun m => by
      have h : τ ((∑ p, b.repr x p • b p) * b m) = ∑ p, b.repr x p * τ (b p * b m) := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      rw [b.sum_repr] at h
      simpa [hg] using h
    simp only [hx, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hτ,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨by rw [hmetric]; exact hτ, fun i j k l => ?_⟩
  rw [hmetric, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, key]
  have h1 : τ ((∑ n, b.repr (b i * b j) n • b n) * (b k * b l)) =
      ∑ n, b.repr (b i * b j) n * τ (b n * b k * b l) := by
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, mul_assoc]
  have h2 : τ (b i * (∑ n, b.repr (b j * b k) n • b n) * b l) =
      ∑ n, b.repr (b j * b k) n * τ (b i * b n * b l) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
  rw [b.sum_repr] at h1 h2
  rw [← h1, ← h2, ← mul_assoc (b i) (b j) (b k), ← mul_assoc (b i * b j) (b k) (b l)]

/-- Duality is associativity of the product whose structure constants are
`c_{ij}^k = ∑ m, c_{ijm} g^{mk}`.
Catalogue: qt-def-duality-factorization-independence-of-pants-decomposition. -/
theorem SatisfiesPantsDuality.assoc {c : ι → ι → ι → K} {e : ι → K}
    (h : SatisfiesPantsDuality c e) (i j k l : ι) :
    ∑ n, (∑ m, c i j m * (pantsMetric c e)⁻¹ m n) *
        (∑ p, c n k p * (pantsMetric c e)⁻¹ p l) =
      ∑ n, (∑ m, c j k m * (pantsMetric c e)⁻¹ m n) *
        (∑ p, c i n p * (pantsMetric c e)⁻¹ p l) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [h.2 i j k p]

end PantsDualityProperties

section FusionCharacterProperties

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- A fusion character takes the value `1` on a left unit: if `∑ i, e i • φ_i` is a left unit for
the product with structure constants `c`, then `∑ i, e i * χ i = 1`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem IsFusionCharacter.sum_unit_mul [DecidableEq ι] {c : ι → ι → ι → K} {χ : ι → K}
    (h : IsFusionCharacter c χ) {e : ι → K}
    (he : ∀ j k, ∑ i, e i * c i j k = if j = k then 1 else 0) : ∑ i, e i * χ i = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, χ j ≠ 0 := Function.ne_iff.mp h.1
  have key : (∑ i, e i * χ i) * χ j = χ j := by
    calc (∑ i, e i * χ i) * χ j = ∑ i, e i * (χ i * χ j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i, ∑ k, e i * c i j k * χ k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h.2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
      _ = ∑ k, (∑ i, e i * c i j k) * χ k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = χ j := by simp [he]
  exact mul_right_cancel₀ hj (by rw [key, one_mul])

/-- A fusion character is a simultaneous eigenvector of the matrices `(i, k) ↦ c_{ij}^k` of
`× φ_j`, with eigenvalue its own value at `j`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem IsFusionCharacter.mulVec_eq_smul {c : ι → ι → ι → K} {χ : ι → K}
    (h : IsFusionCharacter c χ) (j : ι) : (of fun i k => c i j k) *ᵥ χ = χ j • χ := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, h.2]
  rfl

/-- Distinct fusion characters of the same structure constants are linearly independent
(Dedekind–Artin); neither associativity nor a unit is used.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem linearIndependent_isFusionCharacter (c : ι → ι → ι → K) :
    LinearIndependent K (fun χ : {χ : ι → K // IsFusionCharacter c χ} => (χ : ι → K)) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro g hg
    have hs : ∀ χ ∈ s, g χ = 0 := by
      intro χ hχ
      obtain ⟨j, hj⟩ : ∃ j, (χ : ι → K) j ≠ (a : ι → K) j :=
        Function.ne_iff.mp fun h => has (Subtype.ext h ▸ hχ)
      have h1 : ∑ ψ ∈ insert a s, g ψ • ((ψ : ι → K) j • (ψ : ι → K)) = 0 := by
        have := congrArg (Matrix.mulVecLin (of fun i k => c i j k)) hg
        simpa only [map_sum, map_smul, map_zero, Matrix.mulVecLin_apply,
          fun ψ : {χ : ι → K // IsFusionCharacter c χ} => ψ.2.mulVec_eq_smul j] using this
      have h2 : ∑ ψ ∈ insert a s, g ψ • ((a : ι → K) j • (ψ : ι → K)) = 0 := by
        have := congrArg (fun v => (a : ι → K) j • v) hg
        simpa only [Finset.smul_sum, smul_zero, smul_comm ((a : ι → K) j)] using this
      have h0 : ∑ ψ ∈ s, (g ψ * ((ψ : ι → K) j - (a : ι → K) j)) • (ψ : ι → K) = 0 := by
        have h3 := congrArg₂ (· - ·) h1 h2
        simp only [sub_zero, ← Finset.sum_sub_distrib, ← sub_smul, smul_smul, ← mul_sub] at h3
        rwa [Finset.sum_insert has, sub_self, mul_zero, zero_smul, zero_add] at h3
      exact (mul_eq_zero.mp (ih _ h0 χ hχ)).resolve_right (sub_ne_zero.mpr hj)
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχ
    · rw [Finset.sum_insert has, Finset.sum_eq_zero (fun ψ hψ => by rw [hs ψ hψ, zero_smul]),
        add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right χ.2.1
    · exact hs χ hχ

/-- There are at most `dim H` fusion characters.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem card_isFusionCharacter_le (c : ι → ι → ι → K) :
    Nat.card {χ : ι → K // IsFusionCharacter c χ} ≤ Fintype.card ι := by
  have h := linearIndependent_isFusionCharacter c
  have : Finite {χ : ι → K // IsFusionCharacter c χ} := h.finite
  have : Fintype {χ : ι → K // IsFusionCharacter c χ} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  simpa using h.fintype_card_le_finrank

/-- For the structure constants of an algebra `A` in a basis `b`, the fusion characters are the
algebra homomorphisms `A → K`, the one-dimensional representations of `A`, read in the basis.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem isFusionCharacter_fusionCoeff_mul_iff {A : Type*} [Ring A] [Algebra K A]
    (b : Module.Basis ι K A) (χ : ι → K) :
    IsFusionCharacter (b.fusionCoeff (LinearMap.mul K A)) χ ↔
      ∃ f : A →ₐ[K] K, ∀ i, f (b i) = χ i := by
  constructor
  · intro h
    have hmul : ∀ x y : A, b.constr K χ (x * y) = b.constr K χ x * b.constr K χ y := by
      intro x y
      have hbil : (LinearMap.mul K A).compr₂ (b.constr K χ) =
          (LinearMap.mul K K).compl₁₂ (b.constr K χ) (b.constr K χ) := by
        refine b.ext fun i => b.ext fun j => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          Module.Basis.constr_basis]
        rw [h.2, ← LinearMap.mul_apply' (R := K) (b i) (b j),
          ← b.sum_fusionCoeff_smul (LinearMap.mul K A) i j, map_sum]
        simp only [map_smul, Module.Basis.constr_basis, smul_eq_mul]
      exact congrArg (fun f => f x y) hbil
    obtain ⟨j, hj⟩ : ∃ j, χ j ≠ 0 := Function.ne_iff.mp h.1
    have hone : b.constr K χ 1 = 1 := by
      have := hmul 1 (b j)
      rw [one_mul, Module.Basis.constr_basis] at this
      exact mul_right_cancel₀ hj (by rw [one_mul, ← this])
    exact ⟨AlgHom.ofLinearMap (b.constr K χ) hone hmul, fun i => b.constr_basis K χ i⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun h0 => ?_, fun i j => ?_⟩
    · have h1 : f 1 = 0 := by
        rw [← b.sum_repr 1, map_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hf, h0, Pi.zero_apply, smul_zero]
      rw [map_one] at h1
      exact one_ne_zero h1
    · rw [← hf i, ← hf j, ← map_mul, ← LinearMap.mul_apply' (R := K) (b i) (b j),
        ← b.sum_fusionCoeff_smul (LinearMap.mul K A) i j, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hf, smul_eq_mul]

end FusionCharacterProperties

namespace FusionZ2

/-- `φ₀ = 1` is a left unit of `ℚ[ℤ/2]`. -/
theorem sum_unit_mul_coeff (j k : Fin 2) :
    ∑ i, (![1, 0] : Fin 2 → ℚ) i * coeff i j k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [coeff, Fin.sum_univ_two]

/-- The two characters of `ℚ[ℤ/2] ≅ ℚ × ℚ` are the two coordinate projections, its
one-dimensional representations, read in the basis `φ₀ = (1, 1)`, `φ₁ = (2, -2)`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem fst_basis_snd_basis (i : Fin 2) :
    AlgHom.fst ℚ ℚ ℚ (basis i) = eigen 0 i ∧ AlgHom.snd ℚ ℚ ℚ (basis i) = eigen 1 i := by
  fin_cases i <;> simp [basis, eigen]

end FusionZ2

namespace FusionFibonacci

/-- The Fibonacci fusion ring has exactly two real characters, `(1, φ)` and `(1, ψ)`, with `φ` and
`ψ` the two roots of `x² = x + 1`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem isFusionCharacter_iff (χ : Fin 2 → ℝ) :
    IsFusionCharacter coeff χ ↔ χ = ![1, Real.goldenRatio] ∨ χ = ![1, Real.goldenConj] := by
  constructor
  · intro h
    have h00 := h.2 0 0
    have h01 := h.2 0 1
    have h11 := h.2 1 1
    simp only [coeff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      zero_mul, add_zero, zero_add] at h00 h01 h11
    have h0 : χ 0 = 1 := by
      by_contra hne
      have hz : χ 0 = 0 :=
        (mul_eq_zero.mp (show χ 0 * (χ 0 - 1) = 0 by
          rw [mul_sub, h00, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hne)
      rw [hz, zero_mul] at h01
      exact h.1 (funext fun i => by fin_cases i <;> simp [hz, ← h01])
    rw [h0] at h11
    have hroot : (χ 1 - Real.goldenRatio) * (χ 1 - Real.goldenConj) = 0 := by
      have h1 := Real.goldenRatio_add_goldenConj
      have h2 := Real.goldenRatio_mul_goldenConj
      linear_combination h11 - χ 1 * h1 + h2
    rcases mul_eq_zero.mp hroot with h | h
    · exact Or.inl (funext fun i => by fin_cases i <;> simp [h0, sub_eq_zero.mp h])
    · exact Or.inr (funext fun i => by fin_cases i <;> simp [h0, sub_eq_zero.mp h])
  · rintro (rfl | rfl)
    · exact isFusionCharacter_of_sq Real.goldenRatio_sq
    · exact isFusionCharacter_of_sq Real.goldenConj_sq

end FusionFibonacci

namespace FusionDualNumber

/-- `c_{ij}^k` of the dual numbers `ℚ[ε]/(ε²)` in the basis `φ₀ = 1`, `φ₁ = ε`, a
commutative unital algebra which is not semisimple. -/
def coeff : Fin 2 → Fin 2 → Fin 2 → ℚ := ![![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]]]

/-- Non-instance of the count: the dual numbers, not being semisimple, have the single character
`(1, 0)`, fewer than `dim H = 2`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem isFusionCharacter_iff (χ : Fin 2 → ℚ) : IsFusionCharacter coeff χ ↔ χ = ![1, 0] := by
  constructor
  · intro h
    have h00 := h.2 0 0
    have h11 := h.2 1 1
    simp only [coeff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      zero_mul, add_zero] at h00 h11
    have h1 : χ 1 = 0 := mul_self_eq_zero.mp h11
    have h0 : χ 0 = 1 := by
      by_contra hne
      have hz : χ 0 = 0 :=
        (mul_eq_zero.mp (show χ 0 * (χ 0 - 1) = 0 by
          rw [mul_sub, h00, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hne)
      exact h.1 (funext fun i => by fin_cases i <;> simp [hz, h1])
    exact funext fun i => by fin_cases i <;> simp [h0, h1]
  · rintro rfl
    refine ⟨fun h => by simpa using congrFun h 0, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [coeff, Fin.sum_univ_two]

end FusionDualNumber

namespace LeftZero

/-- Without a left unit the rows of eigenvalues need not be distinct: for the left-zero product
both rows are the character `(1, 1)`.
Catalogue: qt-def-characters-of-a-semisimple-commutative-algebra. -/
theorem isFusionCharacter_one_not_injective :
    IsFusionCharacter coeff (fun _ => 1) ∧
      ¬ Function.Injective (fun _ _ => 1 : Fin 2 → Fin 2 → ℚ) := by
  refine ⟨⟨fun h => by simpa using congrFun h 0, fun i j => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [coeff, Fin.sum_univ_two]
  · exact absurd (@h 0 1 rfl) (by decide)

end LeftZero

section StructureConstantsMetric

variable {R ι M : Type*} [Fintype ι]

/-- Lowering an index: `∑_l c_{ij}^l g_{lk} = g(φ_i × φ_j, φ_k)`, the fully lowered structure
constant `c_{ijk}`, for any bilinear form `g`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem Module.Basis.sum_fusionCoeff_mul_bilin [CommSemiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (p : M →ₗ[R] M →ₗ[R] M) (g : M →ₗ[R] M →ₗ[R] R) (i j k : ι) :
    ∑ l, b.fusionCoeff p i j l * g (b l) (b k) = g (p (b i) (b j)) (b k) := by
  conv_rhs => rw [← b.sum_fusionCoeff_smul p i j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Raising an index: when the matrix `g_{lk} = g(φ_l, φ_k)` of a bilinear form is invertible, the
structure constants are `c_{ij}^k = ∑_l c_{ijl} g^{lk}` with `c_{ijl} = g(φ_i × φ_j, φ_l)` and
`g^{lk}` the inverse matrix.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem Module.Basis.fusionCoeff_eq_sum_mul_inv [CommRing R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (b : Module.Basis ι R M) (p : M →ₗ[R] M →ₗ[R] M) (g : M →ₗ[R] M →ₗ[R] R)
    (hg : IsUnit (Matrix.of fun l k => g (b l) (b k)).det) (i j k : ι) :
    b.fusionCoeff p i j k =
      ∑ l, g (p (b i) (b j)) (b l) * (Matrix.of fun l k => g (b l) (b k))⁻¹ l k := by
  have h : ∀ l, g (p (b i) (b j)) (b l) =
      ∑ n, b.fusionCoeff p i j n * (Matrix.of fun l k => g (b l) (b k)) n l := fun l =>
    (b.sum_fusionCoeff_mul_bilin p g i j l).symm
  simp only [h, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hg, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end StructureConstantsMetric

namespace FusionZ2

/-- The coordinates of `ℚ[ℤ/2] ≅ ℚ × ℚ` in the basis `φ₀ = (1, 1)`, `φ₁ = (2, -2)`. -/
def coordEquiv : (ℚ × ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![(x.1 + x.2) / 2, (x.1 - x.2) / 4]
  invFun v := (v 0 + 2 * v 1, v 0 - 2 * v 1)
  map_add' x y := by
    ext i
    fin_cases i
    · show (x.1 + y.1 + (x.2 + y.2)) / 2 = (x.1 + x.2) / 2 + (y.1 + y.2) / 2
      ring
    · show (x.1 + y.1 - (x.2 + y.2)) / 4 = (x.1 - x.2) / 4 + (y.1 - y.2) / 4
      ring
  map_smul' c x := by
    ext i
    fin_cases i
    · show (c * x.1 + c * x.2) / 2 = c * ((x.1 + x.2) / 2)
      ring
    · show (c * x.1 - c * x.2) / 4 = c * ((x.1 - x.2) / 4)
      ring
  left_inv x := by
    refine Prod.ext ?_ ?_
    · show (x.1 + x.2) / 2 + 2 * ((x.1 - x.2) / 4) = x.1
      ring
    · show (x.1 + x.2) / 2 - 2 * ((x.1 - x.2) / 4) = x.2
      ring
  right_inv v := by
    ext i
    fin_cases i
    · show (v 0 + 2 * v 1 + (v 0 - 2 * v 1)) / 2 = v 0
      ring
    · show (v 0 + 2 * v 1 - (v 0 - 2 * v 1)) / 4 = v 1
      ring

/-- `φ₀ = (1, 1)`, `φ₁ = (2, -2)` as a basis of `ℚ × ℚ`. -/
noncomputable def moduleBasis : Module.Basis (Fin 2) ℚ (ℚ × ℚ) :=
  Module.Basis.ofEquivFun coordEquiv

/-- The Frobenius form of `ℚ[ℤ/2]`, `τ(1) = 1` and `τ(g) = 0`: the mean of the two
coordinates of `ℚ × ℚ`. -/
def frobeniusForm : ℚ × ℚ →ₗ[ℚ] ℚ :=
  (1 / 2 : ℚ) • (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)

/-- The vectors of `moduleBasis`. -/
theorem moduleBasis_apply (i : Fin 2) : moduleBasis i = basis i := by
  rw [moduleBasis, Module.Basis.coe_ofEquivFun]
  fin_cases i <;> ext <;> simp [coordEquiv, basis]

/-- A bulk algebra of a two-dimensional theory: the structure constants of `ℚ[ℤ/2]` in the basis
`φ₀ = 1`, `φ₁ = 2g` are `φ₀ φ_j = φ_j` and `φ₁ φ₁ = 4 φ₀`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem fusionCoeff_moduleBasis (i j k : Fin 2) :
    moduleBasis.fusionCoeff (LinearMap.mul ℚ (ℚ × ℚ)) i j k = coeff i j k := by
  rw [Module.Basis.fusionCoeff, moduleBasis_apply, moduleBasis_apply, LinearMap.mul_apply',
    moduleBasis, Module.Basis.ofEquivFun_repr_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [coordEquiv, basis, coeff]

/-- The three-point functions of `ℚ[ℤ/2]`: `c_{ijk} = τ(φ_i φ_j φ_k)`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem frobeniusForm_mul_mul (i j k : Fin 2) :
    frobeniusForm (moduleBasis i * moduleBasis j * moduleBasis k) = threePoint i j k := by
  simp only [moduleBasis_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [frobeniusForm, basis, threePoint]

/-- The metric of `ℚ[ℤ/2]`: `g_{ij} = τ(φ_i φ_j)`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem frobeniusForm_mul (i j : Fin 2) :
    frobeniusForm (moduleBasis i * moduleBasis j) = metric i j := by
  simp only [moduleBasis_apply]
  fin_cases i <;> fin_cases j <;> norm_num [frobeniusForm, basis, metric]

/-- `invMetric` is the inverse of `metric`. -/
theorem metric_inv : metric⁻¹ = invMetric := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [metric, invMetric, Matrix.mul_apply, Fin.sum_univ_two]

/-- The source's definition on `ℚ[ℤ/2]`: the structure constants are the three-point functions
with the last index raised by the inverse metric, `c_{ij}^k = ∑_l τ(φ_i φ_j φ_l) g^{lk}`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem fusionCoeff_moduleBasis_eq_sum (i j k : Fin 2) :
    moduleBasis.fusionCoeff (LinearMap.mul ℚ (ℚ × ℚ)) i j k =
      ∑ l, frobeniusForm (moduleBasis i * moduleBasis j * moduleBasis l) * invMetric l k := by
  simp only [fusionCoeff_moduleBasis, frobeniusForm_mul_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [coeff, threePoint, invMetric, Fin.sum_univ_two]

/-- Conversely the three-point functions of `ℚ[ℤ/2]` are the structure constants with the upper
index lowered by the metric, `c_{ijk} = ∑_l c_{ij}^l g_{lk}`.
Catalogue: qt-def-structure-constants-of-a-frobenius-algebra-tqft-fusion-ope-c. -/
theorem frobeniusForm_mul_mul_eq_sum (i j k : Fin 2) :
    frobeniusForm (moduleBasis i * moduleBasis j * moduleBasis k) =
      ∑ l, moduleBasis.fusionCoeff (LinearMap.mul ℚ (ℚ × ℚ)) i j l *
        frobeniusForm (moduleBasis l * moduleBasis k) := by
  simp only [fusionCoeff_moduleBasis, frobeniusForm_mul_mul, frobeniusForm_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [coeff, threePoint, metric, Fin.sum_univ_two]

end FusionZ2

section FusionCategory

universe w

/-- Link.  The fusion characters of a fusion category with values in a field
(`TensorCat.IsFusionCharacter`) are the fusion characters of its fusion multiplicities, taken as
structure constants on the classes of simple objects: a function on the classes with the product
rule takes the value `1` at the unit class exactly when it is not the zero function. -/
theorem isFusionCharacter_fusionCoeff_iff_tensorCat {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [TensorCat.IsFusion k C] [Fintype (TensorCat.SimpleClass C)] {K : Type*} [Field K]
    (χ : TensorCat.SimpleClass C → K) :
    IsFusionCharacter
        (fun a b c : TensorCat.SimpleClass C =>
          (TensorCat.fusionCoeff k a.out b.out c.out : K)) χ ↔
      TensorCat.IsFusionCharacter k χ :=
  (TensorCat.isFusionCharacter_iff_ne_zero k χ).symm

end FusionCategory
