import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.TrueHomotopyGroups
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic

open CategoryTheory OnePoint
open scoped Matrix Kronecker

universe u

namespace PeriodicThomSpectrum

variable (𝕜 : Type) [CommRing 𝕜] [StarRing 𝕜]

/-- The `n`-th space `MUP(ℂⁿ)` (`MOP(ℝⁿ)` for `𝕜 = ℝ`): the Thom space (one-point compactification,
based at `∞`) of the tautological bundle over `Gr(𝕜ⁿ ⊕ 𝕜ⁿ)`, whose points are the `(P, x)`, `P` a
star projection onto `U` (any dimension `0, …, 2n`) and `x ∈ U` (`P x = x`).
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
abbrev level (n : ℕ) : Type :=
  OnePoint {q : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 × (Fin n × Fin 2 → 𝕜) //
    IsStarProjection q.1 ∧ q.1 *ᵥ q.2 = q.2}

variable {𝕜}

/-- The action of `A ∈ U(n)` (`O(n)` for `𝕜 = ℝ`) on `level 𝕜 n` through `D = A ⊕ A`:
`(U, x) ↦ (D U, D x)`, i.e. `(P, x) ↦ (D P D*, D x)`, fixing `∞`.
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def act {n : ℕ} (A : unitary (Matrix (Fin n) (Fin n) 𝕜)) : level 𝕜 n → level 𝕜 n :=
  have hA : (A : Matrix (Fin n) (Fin n) 𝕜)ᴴ * A = 1 := Unitary.star_mul_self_of_mem A.2
  let D : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 := Matrix.blockDiagonal fun _ => A
  have h1 : star D * D = 1 := by
    show star (Matrix.blockDiagonal fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)) *
      Matrix.blockDiagonal (fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)) = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul]
    simp only [hA]; exact Matrix.blockDiagonal_one
  OnePoint.map fun q => ⟨(D * q.1.1 * star D, D *ᵥ q.1.2), by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [IsIdempotentElem, mul_assoc]
      rw [← mul_assoc (star D) D, h1, one_mul, ← mul_assoc q.1.1 q.1.1,
        q.2.1.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, star_mul, star_mul, star_star, q.2.1.isSelfAdjoint.star_eq, mul_assoc]
    · dsimp only
      rw [Matrix.mulVec_mulVec, mul_assoc _ (star D), h1, mul_one, ← Matrix.mulVec_mulVec, q.2.2]⟩

/-- The multiplication `MUP(V) ∧ MUP(W) → MUP(V ⊕ W)`, `(U, x) ∧ (U', x') ↦ (κ(U ⊕ U'), κ(x, x'))`
for `κ : (V ⊕ V) ⊕ (W ⊕ W) ≅ (V ⊕ W) ⊕ (V ⊕ W)`, `V = 𝕜ⁿ`, `W = 𝕜ᵐ`, `V ⊕ W = 𝕜ᵏ` (`n + m = k`);
`∞` is absorbing.
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def mul (n m k : ℕ) (h : n + m = k) : level 𝕜 n → level 𝕜 m → level 𝕜 k
  | OnePoint.some q, OnePoint.some q' =>
    let κ : (Fin n × Fin 2) ⊕ (Fin m × Fin 2) ≃ Fin k × Fin 2 :=
      (Equiv.sumProdDistrib _ _ _).symm.trans
        ((finSumFinEquiv.trans (finCongr h)).prodCongr (Equiv.refl _))
    OnePoint.some ⟨((Matrix.fromBlocks q.1.1 0 0 q'.1.1).submatrix κ.symm κ.symm,
      Sum.elim q.1.2 q'.1.2 ∘ κ.symm), by
      have hP : q.1.1ᴴ = q.1.1 := q.2.1.isSelfAdjoint
      have hP' : q'.1.1ᴴ = q'.1.1 := q'.2.1.isSelfAdjoint
      have hB : IsStarProjection (Matrix.fromBlocks q.1.1 0 0 q'.1.1) :=
        ⟨by simp only [IsIdempotentElem, Matrix.fromBlocks_multiply, q.2.1.isIdempotentElem.eq,
            q'.2.1.isIdempotentElem.eq, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add],
          by simp only [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
            Matrix.fromBlocks_conjTranspose, hP, hP', Matrix.conjTranspose_zero]⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [IsIdempotentElem, Matrix.submatrix_mul_equiv, hB.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
          ← Matrix.star_eq_conjTranspose, hB.isSelfAdjoint.star_eq]
      · simp only [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
          Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add, q.2.2, q'.2.2]⟩
  | _, _ => ∞

/-- The degree-`j` summand `MUP^{(j)}(𝕜ⁿ) ⊆ MUP(𝕜ⁿ)`: `∞` and the `(U, x)` with
`dim U = rank P = n + j`; `level 𝕜 n` is the one-point union of these for `-n ≤ j ≤ n`.
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def summand (n : ℕ) (j : ℤ) : Set (level 𝕜 n) :=
  {z | ∀ q, z = OnePoint.some q → (q.1.1.rank : ℤ) = n + j}

end PeriodicThomSpectrum

/-- The unit map `S^V → MUP(V)` of periodic complex cobordism, `V = ℂᵐ`: `v ↦ (Δ(V), (v, v))`,
`Δ(V) ⊆ V ⊕ V` the diagonal (projection `1 ⊗ J`, `J = ½[[1, 1], [1, 1]]`); `∞ ↦ ∞`.
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
noncomputable def PeriodicComplexCobordism.unit (m : ℕ) :
    OnePoint (Fin m → ℂ) → PeriodicThomSpectrum.level ℂ m :=
  OnePoint.map fun v => ⟨((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ !![(2⁻¹ : ℂ), 2⁻¹; 2⁻¹, 2⁻¹],
    fun i => v i.1), by
    have hJ : IsStarProjection !![(2⁻¹ : ℂ), 2⁻¹; 2⁻¹, 2⁻¹] :=
      ⟨by rw [IsIdempotentElem, Matrix.mul_fin_two,
          show (2⁻¹ : ℂ) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ by ring], by
        rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, star_inv₀, star_ofNat, Fin.mk_one, Matrix.cons_val_one]⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [IsIdempotentElem, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJ.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.star_eq_conjTranspose, hJ.isSelfAdjoint.star_eq]
    · ext ⟨i, a⟩
      fin_cases a <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, ite_mul, one_mul, zero_mul,
          Fintype.sum_prod_type_right, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Fin.sum_univ_two, Matrix.cons_val_one, Fin.mk_one] <;> ring⟩

/-- The unit map `S^V → MOP(V)` of periodic unoriented cobordism, `V = ℝᵐ`:
`v ↦ ((v, 0), V ⊕ 0)` (projection `diag(1, 0)`); `∞ ↦ ∞`. The rest of `MOP` is
`PeriodicThomSpectrum` at `𝕜 = ℝ`, `MOP[k] = summand ℝ · k`.
See more: Schwede, Global homotopy theory, Example 6.1.7.
See more: Schwede, Symmetric spectra, p. 147, unnumbered (end of section 7.2).
Catalogue: ht-con-periodic-unoriented-cobordism-spectrum-mop. -/
def PeriodicUnorientedCobordism.unit (m : ℕ) :
    OnePoint (Fin m → ℝ) → PeriodicThomSpectrum.level ℝ m :=
  OnePoint.map fun v => ⟨(Matrix.diagonal fun i => if i.2 = 0 then 1 else 0,
    fun i => if i.2 = 0 then v i.1 else 0), by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; split_ifs <;> simp only [mul_one, mul_zero]
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial]
    · funext i; rw [Matrix.mulVec_diagonal]; by_cases h : i.2 = 0 <;> simp only [h, Fin.isValue,
        ↓reduceIte, one_mul, mul_zero]⟩

namespace PeriodicThomSpectrum

open Topology Filter

namespace Aux

/-- The finite points `(P, x)` of `level 𝕜 n` (total space of the tautological bundle).
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
abbrev Fib (𝕜 : Type) [CommRing 𝕜] [StarRing 𝕜] (n : ℕ) : Type :=
  {q : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 × (Fin n × Fin 2 → 𝕜) //
    IsStarProjection q.1 ∧ q.1 *ᵥ q.2 = q.2}

variable {𝕜 : Type} [RCLike 𝕜]

/-- The shuffle `κ : (𝕜ⁿ ⊕ 𝕜ⁿ) ⊕ (𝕜ᵐ ⊕ 𝕜ᵐ) ≅ 𝕜ᵏ ⊕ 𝕜ᵏ` on coordinates, as in `mul`.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def κ (n m k : ℕ) (h : n + m = k) : (Fin n × Fin 2) ⊕ (Fin m × Fin 2) ≃ Fin k × Fin 2 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans
    ((finSumFinEquiv.trans (finCongr h)).prodCongr (Equiv.refl _))

/-- The finite point `(0, 0)`; at level `0` it is the unit `ι`.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def zeroFib (n : ℕ) : Fib 𝕜 n := ⟨(0, 0), IsStarProjection.zero _, Matrix.zero_mulVec _⟩

/-- The action `act A` on finite points.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def actFin {n : ℕ} (A : unitary (Matrix (Fin n) (Fin n) 𝕜)) (q : Fib 𝕜 n) : Fib 𝕜 n :=
  (act A (q : level 𝕜 n)).elim q id

/-- The product `mul` on finite points.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def mulFin {n m k : ℕ} (h : n + m = k) (q : Fib 𝕜 n) (q' : Fib 𝕜 m) : Fib 𝕜 k :=
  (mul n m k h (q : level 𝕜 n) (q' : level 𝕜 m)).elim (zeroFib k) id

/-- The unit `v ↦ (1 ⊗ J₀, (c_a v_i))` on finite points, for a projection `J₀` of `𝕜²` fixing `c`.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def unitFin (J₀ : Matrix (Fin 2) (Fin 2) 𝕜) (c : Fin 2 → 𝕜) (hJ : IsStarProjection J₀)
    (hc : J₀ *ᵥ c = c) (m : ℕ) (v : Fin m → 𝕜) : Fib 𝕜 m :=
  ⟨((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ J₀, fun i => c i.2 * v i.1), by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [IsIdempotentElem, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJ.isIdempotentElem.eq]
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.star_eq_conjTranspose, hJ.isSelfAdjoint.star_eq]
    · funext ⟨i, a⟩
      have := congrFun hc a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this ⊢
      rw [← this]
      ring⟩

end Aux

variable {𝕜 : Type} [RCLike 𝕜]

open Aux in
/-- The ring spectrum with `G n`-symmetry (`U(n)`, resp. `O(n)` at `𝕜 = ℝ`) on the levels
`level 𝕜 n`: action `act`, product `μ = mul`, unit `ι = (0, 0) ∈ level 𝕜 0`, and
`σ(x, v) = mul x (u v)` for a unit `u` of the form `v ↦ (1 ⊗ J₀, (c_a v_i))` (`J₀` a projection
of `𝕜²` with `J₀ c = c`, `c 0 = 1`). Every law of `MatrixGroupRingSpectrum` is proved.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
noncomputable def ringSpectrum (J₀ : Matrix (Fin 2) (Fin 2) 𝕜) (c : Fin 2 → 𝕜)
    (hJ : IsStarProjection J₀) (hc : J₀ *ᵥ c = c) (hc0 : c 0 = 1)
    (u : ∀ m, OnePoint (Fin m → 𝕜) → level 𝕜 m)
    (hu : ∀ m, u m = OnePoint.map (Aux.unitFin J₀ c hJ hc m)) :
    MatrixGroupRingSpectrum.{0} 𝕜 fun n => Matrix.unitaryGroup (Fin n) 𝕜 :=
  have continuous_of_proper_right : ∀ {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X]
      [TopologicalSpace Y] {F : W × OnePoint X → OnePoint Y} {f : W × X → Y} (hf : Continuous f) (hF
      : ∀ w (x : X), F (w, (x : OnePoint X)) = f (w, x)) (hF' : ∀ w, F (w, ∞) = ∞) (hK : ∀ K : Set
      Y, IsCompact K → ∃ K' : Set X, IsClosed K' ∧ IsCompact K' ∧ ∀ w x, f (w, x) ∈ K → x ∈ K'),
      Continuous F := by
    intro W X Y _ _ _ F f hf hF hF' hK
    rw [continuous_iff_continuousAt]
    rintro ⟨w, x⟩
    induction x using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF', hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K', hK'c, hK'k, hK'⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK'c, hK'k⟩)]
      rintro ⟨w', x'⟩ hx
      induction x' using OnePoint.rec with
      | infty => exact Or.inr (hF' w')
      | coe x' =>
        refine Or.inl ⟨f (w', x'), fun h => ?_, (hF w' x').symm⟩
        rcases hx with ⟨y, hy, hyx⟩ | hx
        · exact hy (by rw [OnePoint.coe_injective hyx]; exact hK' w' x' h)
        · exact OnePoint.coe_ne_infty x' hx
    | coe x =>
      have hc : ContinuousAt (F ∘ Prod.map id ((↑) : X → OnePoint X)) (w, x) := by
        have : F ∘ Prod.map id ((↑) : X → OnePoint X) = (↑) ∘ f := funext fun p => hF p.1 p.2
        rw [this]
        exact (continuous_coe.comp hf).continuousAt
      exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff).mp hc
  have continuous_of_proper_prod : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] {F : OnePoint X × OnePoint Y → OnePoint Z} {f : X × Y → Z} (hf :
      Continuous f) (hF : ∀ (x : X) (y : Y), F ((x : OnePoint X), (y : OnePoint Y)) = f (x, y)) (hF₁
      : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞) (hK : ∀ K : Set Z, IsCompact K → ∃ K₁ : Set X,
      ∃ K₂ : Set Y, IsClosed K₁ ∧ IsCompact K₁ ∧ IsClosed K₂ ∧ IsCompact K₂ ∧ ∀ x y, f (x, y) ∈ K →
      x ∈ K₁ ∧ y ∈ K₂), Continuous F := by
    intro X Y Z _ _ _ F f hf hF hF₁ hF₂ hK
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b⟩
    induction a using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₁, hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
      rintro ⟨a', b'⟩ ha
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
          rcases ha with ⟨x', hx', hxx⟩ | ha
          · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
          · exact OnePoint.coe_ne_infty x ha
    | coe x =>
      induction b using OnePoint.rec with
      | infty =>
        rw [ContinuousAt, hF₂, hasBasis_nhds_infty.tendsto_right_iff]
        rintro s ⟨-, hs⟩
        obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
        rintro ⟨a', b'⟩ hb
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ a')
        | coe y =>
          induction a' using OnePoint.rec with
          | infty => exact Or.inr (hF₁ _)
          | coe x' =>
            refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
            rcases hb with ⟨y', hy', hyy⟩ | hb
            · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
            · exact OnePoint.coe_ne_infty y hb
      | coe y =>
        have hc : ContinuousAt (F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y))
            (x, y) := by
          have : F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y) = (↑) ∘ f :=
            funext fun p => hF p.1 p.2
          rw [this]
          exact (continuous_coe.comp hf).continuousAt
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff).mp hc
  have isClosedEmbedding_val : ∀ (n : ℕ), IsClosedEmbedding (Subtype.val : Fib 𝕜 n → _) := by
    intro n
    have hcl : IsClosed (({q : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 × (Fin n × Fin 2 → 𝕜) |
        q.1 * q.1 = q.1} ∩ {q | star q.1 = q.1}) ∩ {q | q.1 *ᵥ q.2 = q.2}) :=
      ((isClosed_eq (continuous_fst.matrix_mul continuous_fst) continuous_fst).inter
        (isClosed_eq continuous_fst.star continuous_fst)).inter
        (isClosed_eq (continuous_fst.matrix_mulVec continuous_snd) continuous_snd)
    have : {q : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 × (Fin n × Fin 2 → 𝕜) |
        IsStarProjection q.1 ∧ q.1 *ᵥ q.2 = q.2} =
        ({q | q.1 * q.1 = q.1} ∩ {q | star q.1 = q.1}) ∩ {q | q.1 *ᵥ q.2 = q.2} := by
      ext q
      exact ⟨fun ⟨h, h'⟩ => ⟨⟨h.isIdempotentElem.eq, h.isSelfAdjoint.star_eq⟩, h'⟩,
        fun ⟨⟨h₁, h₂⟩, h'⟩ => ⟨⟨h₁, h₂⟩, h'⟩⟩
    rw [← this] at hcl
    exact IsClosed.isClosedEmbedding_subtypeVal hcl
  have act_coe : ∀ {n : ℕ} (A : unitary (Matrix (Fin n) (Fin n) 𝕜)) (q : Fib 𝕜 n), act A (q : level
      𝕜 n) = (actFin A q : level 𝕜 n) := by
    intro n A q
    exact rfl
  have actFin_val : ∀ {n : ℕ} (A : unitary (Matrix (Fin n) (Fin n) 𝕜)) (q : Fib 𝕜 n), (actFin A q).1
      = (Matrix.blockDiagonal (fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)) * q.1.1 * star
      (Matrix.blockDiagonal fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)), Matrix.blockDiagonal
      (fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)) *ᵥ q.1.2) := by
    intro n A q
    exact rfl
  have mul_coe : ∀ {n m k : ℕ} (h : n + m = k) (q : Fib 𝕜 n) (q' : Fib 𝕜 m), mul n m k h (q : level
      𝕜 n) (q' : level 𝕜 m) = (mulFin h q q' : level 𝕜 k) := by
    intro n m k h q q'
    exact rfl
  have mulFin_val : ∀ {n m k : ℕ} (h : n + m = k) (q : Fib 𝕜 n) (q' : Fib 𝕜 m), (mulFin h q q').1 =
      ((Matrix.fromBlocks q.1.1 0 0 q'.1.1).submatrix (κ n m k h).symm (κ n m k h).symm, Sum.elim
      q.1.2 q'.1.2 ∘ (κ n m k h).symm) := by
    intro n m k h q q'
    exact rfl
  have mul_infty_left : ∀ {n m k : ℕ} (h : n + m = k) (y : level 𝕜 m), mul n m k h ∞ y = ∞ := by
    intro n m k h y
    exact rfl
  have mul_infty_right : ∀ {n m k : ℕ} (h : n + m = k) (x : level 𝕜 n), mul n m k h x ∞ = ∞ := by
    intro n m k h x
    induction x using OnePoint.rec <;> rfl
  have fib_ext : ∀ {n : ℕ} {q q' : Fib 𝕜 n} (h₁ : q.1.1 = q'.1.1) (h₂ : q.1.2 = q'.1.2), q = q' :=
      by
    intro n q q' h₁ h₂
    exact Subtype.ext (Prod.ext h₁ h₂)
  have κ_inl : ∀ {n m k : ℕ} (h : n + m = k) (i : Fin n) (a : Fin 2), κ n m k h (Sum.inl (i, a)) =
      (Fin.cast h (Fin.castAdd m i), a) := by
    intro n m k h i a
    exact rfl
  have κ_inr : ∀ {n m k : ℕ} (h : n + m = k) (i : Fin m) (a : Fin 2), κ n m k h (Sum.inr (i, a)) =
      (Fin.cast h (Fin.natAdd n i), a) := by
    intro n m k h i a
    exact rfl
  have κ_cases : ∀ {n m k : ℕ} (h : n + m = k) (I : Fin k × Fin 2), (∃ u, I = κ n m k h (Sum.inl u))
      ∨ ∃ u, I = κ n m k h (Sum.inr u) := by
    intro n m k h I
    obtain ⟨u | u, rfl⟩ := (κ n m k h).surjective I
    exacts [Or.inl ⟨u, rfl⟩, Or.inr ⟨u, rfl⟩]
  have actFin_one : ∀ {n : ℕ} (q : Fib 𝕜 n), actFin 1 q = q := by
    intro n q
    have hD : Matrix.blockDiagonal (fun _ : Fin 2 =>
        ((1 : unitary (Matrix (Fin n) (Fin n) 𝕜)) : Matrix (Fin n) (Fin n) 𝕜)) = 1 :=
      Matrix.blockDiagonal_one
    refine fib_ext ?_ ?_ <;>
      simp only [actFin_val, hD, star_one, one_mul, mul_one, Matrix.one_mulVec]
  have actFin_mul : ∀ {n : ℕ} (A B : unitary (Matrix (Fin n) (Fin n) 𝕜)) (q : Fib 𝕜 n), actFin (A *
      B) q = actFin A (actFin B q) := by
    intro n A B q
    have hD : Matrix.blockDiagonal (fun _ : Fin 2 => ((A * B : unitary (Matrix (Fin n) (Fin n) 𝕜)) :
        Matrix (Fin n) (Fin n) 𝕜)) = Matrix.blockDiagonal (fun _ : Fin 2 =>
          (A : Matrix (Fin n) (Fin n) 𝕜)) * Matrix.blockDiagonal (fun _ : Fin 2 =>
          (B : Matrix (Fin n) (Fin n) 𝕜)) :=
      Matrix.blockDiagonal_mul _ _
    refine fib_ext ?_ ?_
    · simp only [actFin_val, hD, star_mul, mul_assoc]
    · simp only [actFin_val, hD, Matrix.mulVec_mulVec]
  have mulFin_assoc : ∀ {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : n + (m + p) = l) (x
      : Fib 𝕜 n) (y : Fib 𝕜 m) (z : Fib 𝕜 p), mulFin h₂ (mulFin h₁ x y) z = mulFin h₃ x (mulFin rfl
      y z) := by
    intro n m p k l h₁ h₂ h₃ x y z
    have I1 : ∀ u, (κ n (m + p) l h₃).symm (κ k p l h₂ (Sum.inl (κ n m k h₁ (Sum.inl u)))) =
        Sum.inl u := fun ⟨i, a⟩ => by
      rw [Equiv.symm_apply_eq]; exact Prod.ext (Fin.ext rfl) rfl
    have I2 : ∀ u, (κ n (m + p) l h₃).symm (κ k p l h₂ (Sum.inl (κ n m k h₁ (Sum.inr u)))) =
        Sum.inr (κ m p (m + p) rfl (Sum.inl u)) := fun ⟨i, a⟩ => by
      rw [Equiv.symm_apply_eq]; exact Prod.ext (Fin.ext rfl) rfl
    have I3 : ∀ u, (κ n (m + p) l h₃).symm (κ k p l h₂ (Sum.inr u)) =
        Sum.inr (κ m p (m + p) rfl (Sum.inr u)) := fun ⟨i, a⟩ => by
      rw [Equiv.symm_apply_eq]
      refine Prod.ext (Fin.ext ?_) rfl
      simp only [κ_inr, Fin.val_cast, Fin.val_natAdd]
      omega
    have hc : ∀ I : Fin l × Fin 2, (∃ u, I = κ k p l h₂ (Sum.inl (κ n m k h₁ (Sum.inl u)))) ∨
        (∃ u, I = κ k p l h₂ (Sum.inl (κ n m k h₁ (Sum.inr u)))) ∨
        ∃ u, I = κ k p l h₂ (Sum.inr u) := fun I => by
      rcases κ_cases h₂ I with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rcases κ_cases h₁ u with ⟨v, rfl⟩ | ⟨v, rfl⟩
        exacts [Or.inl ⟨v, rfl⟩, Or.inr (Or.inl ⟨v, rfl⟩)]
      · exact Or.inr (Or.inr ⟨u, rfl⟩)
    refine fib_ext ?_ ?_
    · ext I J
      rcases hc I with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
        rcases hc J with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
        simp only [mulFin_val, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, I1, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, I2, I3,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · funext I
      rcases hc I with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
        simp only [mulFin_val, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, I1,
            Sum.elim_inr, I2, I3]
  have mulFin_equivariant : ∀ {n m k : ℕ} (h : n + m = k) (A : unitary (Matrix (Fin n) (Fin n) 𝕜))
      (B : unitary (Matrix (Fin m) (Fin m) 𝕜)) (C : unitary (Matrix (Fin k) (Fin k) 𝕜)) (hC : (C :
      Matrix (Fin k) (Fin k) 𝕜) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1)) (x : Fib 𝕜 n) (y : Fib 𝕜
      m), mulFin h (actFin A x) (actFin B y) = actFin C (mulFin h x y) := by
    intro n m k h A B C hC x y
    have hD : Matrix.blockDiagonal (fun _ : Fin 2 => (C : Matrix (Fin k) (Fin k) 𝕜)) =
        (Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜))
          0 0 (Matrix.blockDiagonal fun _ : Fin 2 => (B : Matrix (Fin m) (Fin m) 𝕜))).submatrix
          (κ n m k h).symm (κ n m k h).symm := by
      ext I J
      rcases κ_cases h I with ⟨⟨i, a⟩, rfl⟩ | ⟨⟨i, a⟩, rfl⟩ <;>
        rcases κ_cases h J with ⟨⟨j, b⟩, rfl⟩ | ⟨⟨j, b⟩, rfl⟩ <;>
        simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] <;>
        simp only [hC, Matrix.reindex_apply, Equiv.symm_trans, finCongr_symm, Equiv.coe_trans,
            κ_inl, Matrix.blockDiagonal_apply, Matrix.submatrix_apply, Function.comp_apply,
            finCongr_apply,
            Fin.cast_cast, Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd,
            Matrix.fromBlocks_apply₁₁, κ_inr, finSumFinEquiv_symm_apply_natAdd,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_self, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂]
    refine fib_ext ?_ ?_
    · simp only [mulFin_val, actFin_val, Matrix.star_eq_conjTranspose,
        Matrix.blockDiagonal_conjTranspose, hD, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
        Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
    · simp only [mulFin_val, actFin_val, hD, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
        CompTriple.comp_eq, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, zero_add]
  have mulFin_comm : ∀ {n : ℕ} (C : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (hC : (C :
      Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = (finRotate (n + 1)).permMatrix 𝕜) (x : Fib 𝕜 n) (u :
      Fib 𝕜 1), mulFin rfl x u = actFin C (mulFin (Nat.add_comm 1 n) u x) := by
    intro n C hC x u
    let τ : Equiv.Perm (Fin (n + 1) × Fin 2) := (finRotate (n + 1)).prodCongr (Equiv.refl _)
    have hD : Matrix.blockDiagonal (fun _ : Fin 2 => (C : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) =
        τ.permMatrix 𝕜 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [hC, Matrix.blockDiagonal_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          finRotate_apply, Option.mem_def, Option.some.injEq, Equiv.prodCongr_apply, Equiv.coe_refl,
          Prod.map_apply, id_eq, Prod.mk.injEq, ite_and, τ]
      split_ifs <;> rfl
    have J1 : ∀ (i : Fin n) (a : Fin 2), (κ 1 n (n + 1) (Nat.add_comm 1 n)).symm
        (τ (κ n 1 (n + 1) rfl (Sum.inl (i, a)))) = Sum.inr (i, a) := fun i a => by
      rw [Equiv.symm_apply_eq]
      refine Prod.ext (Fin.ext ?_) rfl
      have hi : (Fin.castAdd 1 i : Fin (n + 1)) ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_last] at this
        omega
      have h1 := coe_finRotate_of_ne_last hi
      simp only [τ, κ_inl, κ_inr, Equiv.prodCongr_apply, Prod.map_apply, Fin.cast_eq_self,
        Fin.val_cast, Fin.val_natAdd, h1, Fin.val_castAdd]
      omega
    have J2 : ∀ (w : Fin 1) (a : Fin 2), (κ 1 n (n + 1) (Nat.add_comm 1 n)).symm
        (τ (κ n 1 (n + 1) rfl (Sum.inr (w, a)))) = Sum.inl (w, a) := fun w a => by
      rw [Equiv.symm_apply_eq]
      obtain rfl : w = 0 := Subsingleton.elim _ _
      refine Prod.ext ?_ rfl
      have : (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      simp only [Fin.isValue, κ_inr, this, Fin.cast_eq_self, Equiv.prodCongr_apply, Equiv.coe_refl,
          Prod.map_apply, finRotate_apply, Fin.last_add_one, id_eq, κ_inl, τ]
      exact Fin.ext (by simp)
    refine fib_ext ?_ ?_
    · have hM : ∀ M : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) 𝕜,
          τ.permMatrix 𝕜 * M * star (τ.permMatrix 𝕜) = M.submatrix τ τ := fun M => by
        ext I J
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, Matrix.mul_apply,
            PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.Perm.coe_inv,
            Equiv.symm_apply_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Matrix.submatrix_apply]
      rw [actFin_val, hD, hM]
      ext I J
      rcases κ_cases rfl I with ⟨⟨i, a⟩, rfl⟩ | ⟨⟨i, a⟩, rfl⟩ <;>
        rcases κ_cases rfl J with ⟨⟨j, b⟩, rfl⟩ | ⟨⟨j, b⟩, rfl⟩ <;>
        simp only [mulFin_val, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₁, J1, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, J2, Matrix.fromBlocks_apply₂₁]
    · rw [actFin_val, hD, Matrix.permMatrix_mulVec]
      funext I
      rcases κ_cases rfl I with ⟨⟨i, a⟩, rfl⟩ | ⟨⟨i, a⟩, rfl⟩ <;>
        simp only [mulFin_val, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, J1,
            Sum.elim_inr, J2]
  have mulFin_zero_left : ∀ {n : ℕ} (ι : Fib 𝕜 0) (x : Fib 𝕜 n), mulFin (Nat.zero_add n) ι x = x :=
      by
    intro n ι x
    have hI : ∀ (i : Fin n) (a : Fin 2), (κ 0 n n (Nat.zero_add n)).symm (i, a) = Sum.inr (i, a) :=
      fun i a => by rw [Equiv.symm_apply_eq]; exact Prod.ext (Fin.ext (Nat.zero_add _).symm) rfl
    refine fib_ext ?_ ?_
    · ext ⟨i, a⟩ ⟨j, b⟩
      simp only [mulFin_val, Matrix.submatrix_apply, hI, Matrix.fromBlocks_apply₂₂]
    · funext ⟨i, a⟩
      simp only [mulFin_val, Function.comp_apply, hI, Sum.elim_inr]
  have mulFin_zero_right : ∀ {n : ℕ} (ι : Fib 𝕜 0) (x : Fib 𝕜 n), mulFin (k := n) rfl x ι = x := by
    intro n ι x
    have hI : ∀ (i : Fin n) (a : Fin 2), (κ n 0 n rfl).symm (i, a) = Sum.inl (i, a) :=
      fun i a => by rw [Equiv.symm_apply_eq]; exact Prod.ext (Fin.ext rfl) rfl
    refine fib_ext ?_ ?_
    · ext ⟨i, a⟩ ⟨j, b⟩
      simp only [mulFin_val, Matrix.submatrix_apply, hI, Matrix.fromBlocks_apply₁₁]
    · funext ⟨i, a⟩
      simp only [mulFin_val, Function.comp_apply, hI, Sum.elim_inl]
  have actFin_unitFin : ∀ {m : ℕ} (B : unitary (Matrix (Fin m) (Fin m) 𝕜)) (v : Fin m → 𝕜), actFin B
      (unitFin J₀ c hJ hc m v) = unitFin J₀ c hJ hc m ((B : Matrix (Fin m) (Fin m) 𝕜) *ᵥ v) := by
    intro m B v
    have hD : Matrix.blockDiagonal (fun _ : Fin 2 => (B : Matrix (Fin m) (Fin m) 𝕜)) =
        (B : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
          mul_one, mul_zero]
    have hB : (B : Matrix (Fin m) (Fin m) 𝕜) * star (B : Matrix (Fin m) (Fin m) 𝕜) = 1 :=
      Unitary.mul_star_self_of_mem B.2
    refine fib_ext ?_ ?_
    · rw [actFin_val, hD]
      show ((B : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) *
        ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ J₀) * star ((B : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) 𝕜)) = (1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ J₀
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hB]
    · rw [actFin_val, hD]
      funext ⟨i, a⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
          mul_one, mul_zero, unitFin, ite_mul, zero_mul, Fintype.sum_prod_type, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have mulFin_unitFin : ∀ {m p : ℕ} (a : Fin m → 𝕜) (b : Fin p → 𝕜), mulFin rfl (unitFin J₀ c hJ hc
      m a) (unitFin J₀ c hJ hc p b) = unitFin J₀ c hJ hc (m + p) (Fin.append a b) := by
    intro m p a b
    refine fib_ext ?_ ?_
    · ext I J
      rcases κ_cases rfl I with ⟨⟨i, a'⟩, rfl⟩ | ⟨⟨i, a'⟩, rfl⟩ <;>
        rcases κ_cases rfl J with ⟨⟨j, b'⟩, rfl⟩ | ⟨⟨j, b'⟩, rfl⟩ <;>
        simp only [mulFin_val, Matrix.submatrix_apply, Equiv.symm_apply_apply] <;>
        simp only [unitFin, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fin.ext_iff, ite_mul, one_mul, zero_mul, κ_inl, Fin.cast_eq_self, Fin.val_castAdd,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, κ_inr, Fin.val_natAdd, right_eq_ite_iff,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Nat.add_left_cancel_iff]
      all_goals (intro h; have := i.isLt; have := j.isLt; omega)
    · funext I
      rcases κ_cases rfl I with ⟨⟨i, a'⟩, rfl⟩ | ⟨⟨i, a'⟩, rfl⟩ <;>
        simp only [mulFin_val, Function.comp_apply, Equiv.symm_apply_apply] <;>
        simp only [unitFin, Sum.elim_inl, κ_inl, Fin.cast_eq_self, Fin.append_left, Sum.elim_inr,
            κ_inr, Fin.append_right]
  have isCompact_unitary : ∀ (n : ℕ), IsCompact (unitary (Matrix (Fin n) (Fin n) 𝕜) : Set (Matrix
      (Fin n) (Fin n) 𝕜)) := by
    intro n
    have hcl : IsClosed (unitary (Matrix (Fin n) (Fin n) 𝕜) : Set (Matrix (Fin n) (Fin n) 𝕜)) :=
      (isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const)
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : 𝕜) 1) hcl fun U hU i _ j _ => ?_
    exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)
  have continuous_act : ∀ (n : ℕ), Continuous fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × level 𝕜 n
      => act p.1 p.2 := by
    intro n
    have hD : Continuous fun B : unitary (Matrix (Fin n) (Fin n) 𝕜) =>
        Matrix.blockDiagonal fun _ : Fin 2 => (B : Matrix (Fin n) (Fin n) 𝕜) :=
      Continuous.matrix_blockDiagonal (continuous_pi fun _ => continuous_subtype_val)
    have h1 : Continuous fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × Fib 𝕜 n =>
        Matrix.blockDiagonal fun _ : Fin 2 => (p.1 : Matrix (Fin n) (Fin n) 𝕜) :=
      hD.comp continuous_fst
    have h2 : Continuous fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × Fib 𝕜 n => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hf : Continuous fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × Fib 𝕜 n =>
        actFin p.1 p.2 :=
      continuous_induced_rng.2 <|
        ((h1.matrix_mul h2.fst).matrix_mul h1.star).prodMk (h1.matrix_mulVec h2.snd)
    have : CompactSpace (unitary (Matrix (Fin n) (Fin n) 𝕜)) :=
      isCompact_iff_compactSpace.mp (isCompact_unitary n)
    refine continuous_of_proper_right
      (F := fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × level 𝕜 n => act p.1 p.2) hf
      (fun A x => act_coe A x) (fun _ => rfl) fun K hK => ?_
    obtain ⟨K', hK'c, hK'⟩ : ∃ K' : Set (Fib 𝕜 n), IsCompact K' ∧
        ∀ (B : unitary (Matrix (Fin n) (Fin n) 𝕜)) y, actFin B y ∈ K → y ∈ K' := by
      refine ⟨(fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × Fib 𝕜 n => actFin p.1 p.2) ''
        ((fun p : unitary (Matrix (Fin n) (Fin n) 𝕜) × Fib 𝕜 n =>
          ((⟨star (p.1 : Matrix (Fin n) (Fin n) 𝕜), Unitary.star_mem p.1.2⟩ :
            unitary (Matrix (Fin n) (Fin n) 𝕜)), p.2)) '' (Set.univ ×ˢ K)), ?_, ?_⟩
      · refine ((isCompact_univ.prod hK).image (Continuous.prodMk ?_ continuous_snd)).image hf
        exact continuous_induced_rng.2 (continuous_star.comp (continuous_subtype_val.comp
          continuous_fst))
      · intro B y hy
        refine ⟨_, ⟨(B, actFin B y), ⟨Set.mem_univ _, hy⟩, rfl⟩, ?_⟩
        have hB : (⟨star (B : Matrix (Fin n) (Fin n) 𝕜), Unitary.star_mem B.2⟩ :
            unitary (Matrix (Fin n) (Fin n) 𝕜)) * B = 1 :=
          Subtype.ext (Unitary.star_mul_self_of_mem B.2)
        change actFin _ (actFin B y) = y
        rw [← actFin_mul, hB, actFin_one]
    exact ⟨K', hK'c.isClosed, hK'c, fun B y hy => hK' B y hy⟩
  have continuous_mul : ∀ {n m k : ℕ} (h : n + m = k), Continuous fun p : level 𝕜 n × level 𝕜 m =>
      mul n m k h p.1 p.2 := by
    intro n m k h
    have hf : Continuous fun p : Fib 𝕜 n × Fib 𝕜 m => mulFin h p.1 p.2 := by
      refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
      · exact (Continuous.matrix_fromBlocks (continuous_subtype_val.comp continuous_fst).fst
          continuous_const continuous_const
          (continuous_subtype_val.comp continuous_snd).fst).matrix_submatrix _ _
      · refine continuous_pi fun I => ?_
        rcases hI : (κ n m k h).symm I with u | u
        · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_fst).snd).congr
            fun p : Fib 𝕜 n × Fib 𝕜 m => (by simp only [Function.comp_apply, hI, Sum.elim_inl] :
              p.1.1.2 u = (Sum.elim p.1.1.2 p.2.1.2 ∘ (κ n m k h).symm) I)
        · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd).snd).congr
            fun p : Fib 𝕜 n × Fib 𝕜 m => (by simp only [Function.comp_apply, hI, Sum.elim_inr] :
              p.2.1.2 u = (Sum.elim p.1.1.2 p.2.1.2 ∘ (κ n m k h).symm) I)
    refine continuous_of_proper_prod (F := fun p : level 𝕜 n × level 𝕜 m => mul n m k h p.1 p.2) hf
      (fun x y => mul_coe h x y) (fun _ => rfl)
      (fun x => mul_infty_right h x) fun K hK => ?_
    let r₁ : Matrix (Fin k × Fin 2) (Fin k × Fin 2) 𝕜 × (Fin k × Fin 2 → 𝕜) →
        Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 × (Fin n × Fin 2 → 𝕜) := fun q =>
      (q.1.submatrix (κ n m k h ∘ Sum.inl) (κ n m k h ∘ Sum.inl), q.2 ∘ κ n m k h ∘ Sum.inl)
    let r₂ : Matrix (Fin k × Fin 2) (Fin k × Fin 2) 𝕜 × (Fin k × Fin 2 → 𝕜) →
        Matrix (Fin m × Fin 2) (Fin m × Fin 2) 𝕜 × (Fin m × Fin 2 → 𝕜) := fun q =>
      (q.1.submatrix (κ n m k h ∘ Sum.inr) (κ n m k h ∘ Sum.inr), q.2 ∘ κ n m k h ∘ Sum.inr)
    have hr₁ : Continuous r₁ := (continuous_fst.matrix_submatrix _ _).prodMk
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)
    have hr₂ : Continuous r₂ := (continuous_fst.matrix_submatrix _ _).prodMk
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)
    have hK₁ := (isClosedEmbedding_val n).isCompact_preimage
      ((hK.image continuous_subtype_val).image hr₁)
    have hK₂ := (isClosedEmbedding_val m).isCompact_preimage
      ((hK.image continuous_subtype_val).image hr₂)
    refine ⟨_, _, hK₁.isClosed, hK₁, hK₂.isClosed, hK₂, fun x y hxy =>
      ⟨⟨_, ⟨_, hxy, rfl⟩, ?_⟩, ⟨_, ⟨_, hxy, rfl⟩, ?_⟩⟩⟩
    · refine Prod.ext (Matrix.ext fun I J => ?_) (funext fun I => ?_) <;>
        simp only [r₁, mulFin_val, Matrix.submatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Sum.elim_inl]
    · refine Prod.ext (Matrix.ext fun I J => ?_) (funext fun I => ?_) <;>
        simp only [r₂, mulFin_val, Matrix.submatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Sum.elim_inr]
  have continuous_unit : ∀ (hc0 : c 0 = 1) (m : ℕ), Continuous (OnePoint.map (unitFin J₀ c hJ hc m))
      := by
    intro hc0 m
    have hf : Continuous (unitFin J₀ c hJ hc m) := continuous_induced_rng.2
      (continuous_const.prodMk (continuous_pi fun _ => continuous_const.mul (continuous_apply _)))
    have := continuous_of_proper_right (W := Unit) (F := fun p => OnePoint.map
        (unitFin J₀ c hJ hc m) p.2) (f := fun p => unitFin J₀ c hJ hc m p.2)
      (hf.comp continuous_snd) (fun _ _ => rfl) (fun _ => rfl) fun K hK => by
        have hc' : IsCompact ((fun q : Fib 𝕜 m => fun i => q.1.2 (i, 0)) '' K) :=
          hK.image (continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val.snd)
        refine ⟨_, hc'.isClosed, hc', fun _ v hv => ⟨_, hv, ?_⟩⟩
        funext i
        simp only [unitFin, hc0, one_mul]
    exact this.comp (f := fun v => ((), v)) (continuous_const.prodMk continuous_id)
  have mul_zero_left : ∀ {m : ℕ} (h : 0 + m = m) (y : level 𝕜 m), mul 0 m m h ((zeroFib 0 : Fib 𝕜 0)
      : level 𝕜 0) y = y := by
    intro m h y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe q => exact congrArg OnePoint.some (mulFin_zero_left _ q)
  { X := level 𝕜
    base _ := ∞
    act _ := act
    σ n m k h x v := mul n m k h x (u m v)
    μ := mul
    ι := ((zeroFib 0 : Fib 𝕜 0) : level 𝕜 0)
    act_one n x := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q => exact congrArg OnePoint.some (actFin_one q)
    act_mul n A B x := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q => exact congrArg OnePoint.some (actFin_mul A B q)
    act_base _ _ := rfl
    continuous_act n := continuous_act n
    continuous_σ n m k h := (continuous_mul h).comp (continuous_fst.prodMk
      ((hu m ▸ continuous_unit hc0 m).comp continuous_snd))
    σ_base _ _ _ _ _ := rfl
    σ_infty n m k h x := by rw [hu]; exact mul_infty_right h x
    σ_zero n x := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q => rw [hu]; exact congrArg OnePoint.some (mulFin_zero_right _ q)
    σ_assoc n m p k l h₁ h₂ x a b := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q =>
        rw [hu, hu, hu]
        exact congrArg OnePoint.some ((mulFin_assoc h₁ h₂ _ q _ _).trans
          (congrArg _ (mulFin_unitFin a b)))
    σ_equivariant n m k h A B C hC x v := by
      rw [hu]
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q =>
        induction v using OnePoint.rec with
        | infty => rfl
        | coe w =>
          refine congrArg OnePoint.some ?_
          change mulFin h (actFin A q) (unitFin J₀ c hJ hc m (B.1 *ᵥ w)) =
            actFin C (mulFin h q (unitFin J₀ c hJ hc m w))
          rw [← actFin_unitFin, mulFin_equivariant h A B C hC]
    continuous_μ n m k h := continuous_mul h
    μ_base n m k h x y := ⟨rfl, mul_infty_right h x⟩
    μ_equivariant n m k h A B C hC x y := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q =>
        induction y using OnePoint.rec with
        | infty => rfl
        | coe r => exact congrArg OnePoint.some (mulFin_equivariant h A B C hC q r)
    μ_assoc n m p k l h₁ h₂ x y z := by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q =>
        induction y using OnePoint.rec with
        | infty => rfl
        | coe r =>
          induction z using OnePoint.rec with
          | infty => rfl
          | coe t => exact congrArg OnePoint.some (mulFin_assoc h₁ h₂ _ q r t)
    μ_unit n x := ⟨mul_zero_left _ x, by
      induction x using OnePoint.rec with
      | infty => rfl
      | coe q => exact congrArg OnePoint.some (mulFin_zero_right _ q)⟩
    σ_eq_μ n m k h x v := by rw [mul_zero_left]
    central n C hC x t := by
      rw [mul_zero_left]
      generalize u 1 t = y
      induction y using OnePoint.rec with
      | infty =>
        exact (mul_infty_right _ x).trans (congrArg (act C) (mul_infty_left _ x)).symm
      | coe r =>
        induction x using OnePoint.rec with
        | infty => rfl
        | coe q => exact congrArg OnePoint.some (mulFin_comm C hC q r) }

/-- The degree-`k` summand `MUP^{(k)}` (`MOP[k]` at `𝕜 = ℝ`) as a subspectrum of `ringSpectrum`:
`X n = summand n k` (`∞` and the `(U, x)` with `dim U = n + k`), with the restricted action and
structure maps. It is closed under both: conjugation by `A ⊕ A` keeps `dim U`, and
`σ(x, v) = mul x (u v)` adds the `m`-dimensional `U` of the unit (`trace J₀ = 1`).
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Schwede, Global homotopy theory, Example 6.1.7.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
noncomputable def summandSpectrum (J₀ : Matrix (Fin 2) (Fin 2) 𝕜) (c : Fin 2 → 𝕜)
    (hJ : IsStarProjection J₀) (hc : J₀ *ᵥ c = c) (hc0 : c 0 = 1)
    (u : ∀ m, OnePoint (Fin m → 𝕜) → level 𝕜 m)
    (hu : ∀ m, u m = OnePoint.map (Aux.unitFin J₀ c hJ hc m)) (hJ₁ : J₀.trace = 1) (k : ℤ) :
    MatrixGroupSpectrum.{0} 𝕜 fun n => Matrix.unitaryGroup (Fin n) 𝕜 :=
  let R := ringSpectrum J₀ c hJ hc hc0 u hu
  have rank_eq_trace : ∀ {n : ℕ} (P : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜),
      IsIdempotentElem P → (P.rank : 𝕜) = P.trace := by
    intro n P hP
    have he : IsIdempotentElem P.mulVecLin := by
      show P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin
      rw [← Matrix.mulVecLin_mul, hP.eq]
    rw [Matrix.rank, ← ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace,
      LinearMap.trace_eq_matrix_trace 𝕜 (Pi.basisFun 𝕜 _), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have mem_act : ∀ n (A : Matrix.unitaryGroup (Fin n) 𝕜) (x : level 𝕜 n),
      x ∈ summand n k → R.act n A x ∈ summand n k := by
    intro n A x hx q hq
    induction x using OnePoint.rec with
    | infty => exact absurd hq (OnePoint.infty_ne_coe q)
    | coe r =>
      obtain rfl := OnePoint.coe_injective hq
      rw [← hx r rfl, Nat.cast_inj]
      let D : Matrix (Fin n × Fin 2) (Fin n × Fin 2) 𝕜 :=
        Matrix.blockDiagonal fun _ => (A : Matrix (Fin n) (Fin n) 𝕜)
      have hD : star D * D = 1 := by
        show star (Matrix.blockDiagonal fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)) *
          Matrix.blockDiagonal (fun _ : Fin 2 => (A : Matrix (Fin n) (Fin n) 𝕜)) = 1
        rw [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
          ← Matrix.blockDiagonal_mul, ← Matrix.star_eq_conjTranspose,
          Unitary.star_mul_self_of_mem A.2]
        exact Matrix.blockDiagonal_one
      have hI : IsIdempotentElem (D * r.1.1 * star D) := by
        simp only [IsIdempotentElem, mul_assoc]
        rw [← mul_assoc (star D) D, hD, one_mul, ← mul_assoc r.1.1 r.1.1,
          r.2.1.isIdempotentElem.eq]
      refine Nat.cast_injective (R := 𝕜) ?_
      show ((D * r.1.1 * star D).rank : 𝕜) = _
      rw [rank_eq_trace _ hI, rank_eq_trace _ r.2.1.isIdempotentElem, Matrix.trace_mul_cycle,
        hD, one_mul]
  have mem_σ : ∀ n m l (h : n + m = l) (x : level 𝕜 n) (v : OnePoint (Fin m → 𝕜)),
      x ∈ summand n k → R.σ n m l h x v ∈ summand l k := by
    intro n m l h x v hx q hq
    change mul n m l h x (u m v) = _ at hq
    rw [hu] at hq
    induction x using OnePoint.rec with
    | infty => exact absurd hq (OnePoint.infty_ne_coe q)
    | coe r =>
      induction v using OnePoint.rec with
      | infty => exact absurd hq (OnePoint.infty_ne_coe q)
      | coe w =>
        obtain rfl := OnePoint.coe_injective hq
        have hr := hx r rfl
        show (((Matrix.fromBlocks r.1.1 0 0 ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ J₀)).submatrix
          (Aux.κ n m l h).symm (Aux.κ n m l h).symm).rank : ℤ) = l + k
        generalize Aux.κ n m l h = κ
        generalize hM : Matrix.fromBlocks r.1.1 0 0 ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ J₀) = M
        have hMi : IsIdempotentElem M := by
          rw [← hM, IsIdempotentElem, Matrix.fromBlocks_multiply, r.2.1.isIdempotentElem.eq,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJ.isIdempotentElem.eq]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        have hS : IsIdempotentElem (M.submatrix κ.symm κ.symm) := by
          rw [IsIdempotentElem, Matrix.submatrix_mul_equiv, hMi.eq]
        have hrank : (M.submatrix κ.symm κ.symm).rank = r.1.1.rank + m := by
          have h1 : (M.submatrix κ.symm κ.symm).trace = M.trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
            exact κ.symm.sum_comp (fun i => M i i)
          have h2 : M.trace = r.1.1.trace + ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ J₀).trace := by
            rw [← hM]
            simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
          refine Nat.cast_injective (R := 𝕜) ?_
          rw [rank_eq_trace _ hS, Nat.cast_add, rank_eq_trace _ r.2.1.isIdempotentElem, h1, h2,
            Matrix.trace_kronecker, Matrix.trace_one, hJ₁, Fintype.card_fin, mul_one]
        rw [hrank]
        push_cast
        omega
  { X := fun n => ↥(summand (𝕜 := 𝕜) n k)
    top := fun _ => instTopologicalSpaceSubtype
    base := fun _ => ⟨∞, fun q hq => absurd hq (OnePoint.infty_ne_coe q)⟩
    act := fun n A x => ⟨R.act n A x.1, mem_act n A x.1 x.2⟩
    σ := fun n m l h x v => ⟨R.σ n m l h x.1 v, mem_σ n m l h x.1 v x.2⟩
    act_one := fun n x => Subtype.ext (R.act_one n x.1)
    act_mul := fun n A B x => Subtype.ext (R.act_mul n A B x.1)
    act_base := fun n A => Subtype.ext (R.act_base n A)
    continuous_act := fun n => by
      refine continuous_induced_rng.2 ?_
      exact (R.continuous_act n).comp (continuous_fst.prodMk
        (continuous_induced_dom.comp continuous_snd :
          Continuous fun p : Matrix.unitaryGroup (Fin n) 𝕜 × summand (𝕜 := 𝕜) n k => p.2.1))
    continuous_σ := fun n m l h => by
      refine continuous_induced_rng.2 ?_
      exact (R.continuous_σ n m l h).comp ((continuous_induced_dom.comp continuous_fst :
        Continuous fun p : summand (𝕜 := 𝕜) n k × OnePoint (Fin m → 𝕜) => p.1.1).prodMk
          continuous_snd)
    σ_base := fun n m l h v => Subtype.ext (R.σ_base n m l h v)
    σ_infty := fun n m l h x => Subtype.ext (R.σ_infty n m l h x.1)
    σ_zero := fun n x => Subtype.ext (R.σ_zero n x.1)
    σ_assoc := fun n m p l l' h₁ h₂ x a b => Subtype.ext (R.σ_assoc n m p l l' h₁ h₂ x.1 a b)
    σ_equivariant := fun n m l h A B C hC x v =>
      Subtype.ext (R.σ_equivariant n m l h A B C hC x.1 v) }

/-- The inclusion `MUP^{(k)} → MUP` (`MOP[k] → MOP` at `𝕜 = ℝ`) of the degree-`k` subspectrum.
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Schwede, Global homotopy theory, Example 6.1.7.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
def summandInclusion (J₀ : Matrix (Fin 2) (Fin 2) 𝕜) (c : Fin 2 → 𝕜)
    (hJ : IsStarProjection J₀) (hc : J₀ *ᵥ c = c) (hc0 : c 0 = 1)
    (u : ∀ m, OnePoint (Fin m → 𝕜) → level 𝕜 m)
    (hu : ∀ m, u m = OnePoint.map (Aux.unitFin J₀ c hJ hc m)) (hJ₁ : J₀.trace = 1) (k : ℤ) :
    summandSpectrum J₀ c hJ hc hc0 u hu hJ₁ k ⟶
      (ringSpectrum J₀ c hJ hc hc0 u hu).toMatrixGroupSpectrum where
  f _ := Subtype.val
  continuous_f _ := continuous_subtype_val
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

end PeriodicThomSpectrum

/-- Periodic complex cobordism `MUP` as a unitary ring spectrum: levels `MUP(ℂⁿ) = level ℂ n`,
`U(n)` acting by `act`, `μ = mul`, `ι` the finite point of `MUP(ℂ⁰) = S⁰`, and
`σ(x, v) = mul x (PeriodicComplexCobordism.unit v)`.
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
noncomputable def PeriodicComplexCobordism.ringSpectrum : UnitaryRingSpectrum.{0} :=
  PeriodicThomSpectrum.ringSpectrum !![(2⁻¹ : ℂ), 2⁻¹; 2⁻¹, 2⁻¹] ![1, 1]
    ⟨by rw [IsIdempotentElem, Matrix.mul_fin_two, show (2⁻¹ : ℂ) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ by ring],
      by
        rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, star_inv₀, star_ofNat, Fin.mk_one, Matrix.cons_val_one]⟩
    (by ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, mul_one, Matrix.cons_val_one, Fin.mk_one] <;> ring) rfl
    PeriodicComplexCobordism.unit fun m => by
      funext v
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext rfl (funext fun i => ?_)))
        obtain ⟨i, a⟩ := i
        fin_cases a <;> simp only [PeriodicThomSpectrum.Aux.unitFin, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, one_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The degree-`k` summand `MUP^{(k)}` of periodic complex cobordism as a unitary spectrum:
`MUP^{(k)}(ℂⁿ) = summand ℂ n k`, the Thom space over the subspaces of `ℂⁿ ⊕ ℂⁿ` of dimension
`n + k`, with the restricted `U(n)`-action and structure maps; `MUP^{(0)}` is `MU` (Schwede).
See more: Schwede, Symmetric spectra, Example 7.8.
See more: Behrens, Topological modular and automorphic forms, §1.6, unnumbered.
See more: Lurie, Elliptic Cohomology II, Construction 5.3.9.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
noncomputable def PeriodicComplexCobordism.summandSpectrum (k : ℤ) : UnitarySpectrum.{0} :=
  PeriodicThomSpectrum.summandSpectrum !![(2⁻¹ : ℂ), 2⁻¹; 2⁻¹, 2⁻¹] ![1, 1]
    ⟨by rw [IsIdempotentElem, Matrix.mul_fin_two, show (2⁻¹ : ℂ) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ by ring],
      by
        rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
            Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_fin_one, star_inv₀, star_ofNat, Fin.mk_one, Matrix.cons_val_one]⟩
    (by ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, mul_one, Matrix.cons_val_one, Fin.mk_one] <;> ring) rfl
    PeriodicComplexCobordism.unit fun m => by
      funext v
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext rfl (funext fun i => ?_)))
        obtain ⟨i, a⟩ := i
        fin_cases a <;> simp only [PeriodicThomSpectrum.Aux.unitFin, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero, one_mul, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    (by rw [Matrix.trace_fin_two_of]; ring) k

/-- The inclusion `MUP^{(k)} → MUP` of the degree-`k` subspectrum.
See more: Schwede, Symmetric spectra, Example 7.8.
Catalogue: ht-con-periodic-complex-cobordism-spectrum-mup. -/
noncomputable def PeriodicComplexCobordism.summandInclusion (k : ℤ) :
    PeriodicComplexCobordism.summandSpectrum k ⟶
      PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum :=
  PeriodicThomSpectrum.summandInclusion _ _ _ _ _ _ _ _ k

/-- Periodic unoriented cobordism `MOP` as an orthogonal ring spectrum: levels `level ℝ n`, `O(n)`
acting by `act`, `μ = mul`, `ι` the finite point of level `0`, and
`σ(x, v) = mul x (PeriodicUnorientedCobordism.unit v)`.
See more: Schwede, Global homotopy theory, Example 6.1.7.
See more: Schwede, Symmetric spectra, p. 147, unnumbered (end of section 7.2).
Catalogue: ht-con-periodic-unoriented-cobordism-spectrum-mop. -/
noncomputable def PeriodicUnorientedCobordism.ringSpectrum : OrthogonalRingSpectrum.{0} :=
  PeriodicThomSpectrum.ringSpectrum !![(1 : ℝ), 0; 0, 0] ![1, 0]
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_zero, add_zero,
        Fin.mk_one],
      by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
          Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, star_trivial, Fin.mk_one, Matrix.cons_val_one]⟩
    (by ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_zero, add_zero, Fin.mk_one]) rfl
    PeriodicUnorientedCobordism.unit fun m => by
      funext v
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))
        · ext ⟨i, a⟩ ⟨j, b⟩
          fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, Fin.zero_eta,
              Matrix.diagonal_apply, Prod.mk.injEq, and_true, ↓reduceIte,
              PeriodicThomSpectrum.Aux.unitFin, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
              mul_one, Fin.mk_one, ne_eq, zero_ne_one, and_false, not_false_eq_true,
              Matrix.diagonal_apply_ne, Matrix.cons_val_one, mul_zero, one_ne_zero, ite_self]
        · obtain ⟨i, a⟩ := i
          fin_cases a <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
              PeriodicThomSpectrum.Aux.unitFin, Matrix.cons_val_zero, one_mul, Fin.mk_one,
              one_ne_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul]

/-- The degree-`k` summand `MOP[k]` of periodic unoriented cobordism as an orthogonal spectrum:
`MOP[k](ℝⁿ) = summand ℝ n k` (subspaces of `ℝⁿ ⊕ ℝⁿ` of dimension `n + k`), with the restricted
`O(n)`-action and structure maps; `MOP[0]` is `MO` (Schwede).
See more: Schwede, Global homotopy theory, Example 6.1.7.
Catalogue: ht-con-periodic-unoriented-cobordism-spectrum-mop. -/
noncomputable def PeriodicUnorientedCobordism.summandSpectrum (k : ℤ) : OrthogonalSpectrum.{0} :=
  PeriodicThomSpectrum.summandSpectrum !![(1 : ℝ), 0; 0, 0] ![1, 0]
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_zero, add_zero,
        Fin.mk_one],
      by ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
          Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, star_trivial, Fin.mk_one, Matrix.cons_val_one]⟩
    (by ext i; fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, mul_one, Matrix.cons_val_one, mul_zero, add_zero, Fin.mk_one]) rfl
    PeriodicUnorientedCobordism.unit fun m => by
      funext v
      induction v using OnePoint.rec with
      | infty => rfl
      | coe v =>
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ (funext fun i => ?_)))
        · ext ⟨i, a⟩ ⟨j, b⟩
          fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, Fin.zero_eta,
              Matrix.diagonal_apply, Prod.mk.injEq, and_true, ↓reduceIte,
              PeriodicThomSpectrum.Aux.unitFin, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
              mul_one, Fin.mk_one, ne_eq, zero_ne_one, and_false, not_false_eq_true,
              Matrix.diagonal_apply_ne, Matrix.cons_val_one, mul_zero, one_ne_zero, ite_self]
        · obtain ⟨i, a⟩ := i
          fin_cases a <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
              PeriodicThomSpectrum.Aux.unitFin, Matrix.cons_val_zero, one_mul, Fin.mk_one,
              one_ne_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul]
    (by rw [Matrix.trace_fin_two_of]; ring) k

/-- The inclusion `MOP[k] → MOP` of the degree-`k` subspectrum.
See more: Schwede, Global homotopy theory, Example 6.1.7.
Catalogue: ht-con-periodic-unoriented-cobordism-spectrum-mop. -/
noncomputable def PeriodicUnorientedCobordism.summandInclusion (k : ℤ) :
    PeriodicUnorientedCobordism.summandSpectrum k ⟶
      PeriodicUnorientedCobordism.ringSpectrum.toMatrixGroupSpectrum :=
  PeriodicThomSpectrum.summandInclusion _ _ _ _ _ _ _ _ k

/-- The Hazewinkel generators `v_n` at `p` of a formal group law with logarithm `log = Σ ℓ_k xᵏ`:
with `m_j = ℓ_{p^j}` (`m_0 = 1`), `p m_n = Σ_{0 ≤ i < n} m_i v_{n-i}^{p^i}`, i.e.
`v_n = p m_n - Σ_{0<i<n} m_i v_{n-i}^{p^i}`, and `v_0 = p`. For `log = Σ [ℂPᵏ] x^{k+1}/(k+1)` over
`π_*MU ⊗ ℚ` these are Hazewinkel's `v_n ∈ π_{2(p^n-1)} MU`, the chosen generators `x_{p^n-1}`.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Hazewinkel, Formal Groups and Applications, Introduction, unnumbered.
Catalogue: ht-def-hazewinkel-generators. -/
noncomputable def hazewinkelGenerator {R : Type*} [CommRing R] (p : ℕ) (log : PowerSeries R) :
    ℕ → R
  | n => p * PowerSeries.coeff (p ^ n) log - ∑ i : Fin (n - 1),
      PowerSeries.coeff (p ^ (i + 1 : ℕ)) log *
        hazewinkelGenerator p log (n - (i + 1)) ^ p ^ (i + 1 : ℕ)
decreasing_by have := i.isLt; omega

namespace UnitarySpectrum

/-- A semistable `MU`-module with prescribed graded coefficients: a unitary spectrum `E` with an
`MU`-action `MU(ℂⁿ) ∧ E(ℂᵐ) → E(ℂⁿ⁺ᵐ)` (bimorphism form, as `MatrixGroupRingSpectrum.μ`:
continuous, based, equivariant, associative with `MU.μ`, unital for `MU.ι`, and a map of spectra
in `E` and in `MU`, the latter as `σ(y, t) = χ · act(ι₁ t, y)`), a unit point `1 ∈ E(ℂ⁰)`
whose orbit map `x ↦ act x 1` is the unit `MU → E`, `E` semistable (`π̂_* E → π_* E` an
isomorphism), and `π_k E ≅ 𝒜 k` in each degree carrying `π_k(MU → E)` to `q` on the degree-`k`
part of `π_* MU`. Arguments: the true homotopy groups `S`
(`π_k = S.trueHomotopy k`) and Milnor's `eMU : π_k MU ≅ ℤ[x₁, x₂, …]_k` (`X i ↦ x_{i+1}`,
`|x_{i+1}| = 2(i + 1)`; `x_{p^n-1}` the Hazewinkel generators).
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Hazewinkel, Formal Groups and Applications, (34.3.8)-(34.3.9).
See more: Barthel–…, Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
See more: Hazewinkel, Formal Groups and Applications, (31.1.9) BP cohomology.
Catalogue: ht-con-brown-peterson-spectrum. -/
structure MUQuotient (S : SymmetricSpectrum.HomotopySetting.{u} UnitarySpectrum.{u})
    (MU : UnitaryRingSpectrum.{u})
    (eMU : ∀ k : ℤ, (S.trueHomotopy k).obj MU.toMatrixGroupSpectrum ≃+
      MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1)) k)
    {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) (q : MvPolynomial ℕ ℤ →+* A) where
  /-- The spectrum `E`. -/
  spectrum : UnitarySpectrum.{u}
  /-- The action `MU(ℂⁿ) ∧ E(ℂᵐ) → E(ℂᵏ)`, `n + m = k`. -/
  act : ∀ n m k, n + m = k → MU.X n → spectrum.X m → spectrum.X k
  continuous_act : ∀ n m k (h : n + m = k),
    Continuous fun p : MU.X n × spectrum.X m => act n m k h p.1 p.2
  act_base : ∀ n m k h x y, act n m k h (MU.base n) y = spectrum.base k ∧
    act n m k h x (spectrum.base m) = spectrum.base k
  act_equivariant : ∀ n m k (h : n + m = k) (A : Matrix.unitaryGroup (Fin n) ℂ)
    (B : Matrix.unitaryGroup (Fin m) ℂ) (C : Matrix.unitaryGroup (Fin k) ℂ),
    (C : Matrix (Fin k) (Fin k) ℂ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1) → ∀ x y,
    act n m k h (MU.act n A x) (spectrum.act m B y) = spectrum.act k C (act n m k h x y)
  act_assoc : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x y z,
    act k p l h₂ (MU.μ n m k h₁ x y) z = act n (m + p) l (by omega) x (act m p (m + p) rfl y z)
  act_unit : ∀ n (y : spectrum.X n), act 0 n n (Nat.zero_add n) MU.ι y = y
  act_σ : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x y (v : OnePoint (Fin p → ℂ)),
    spectrum.σ k p l h₂ (act n m k h₁ x y) v =
      act n (m + p) l (by omega) x (spectrum.σ m p (m + p) rfl y v)
  /-- The action is a map of spectra in the `MU` variable (as `MatrixGroupRingSpectrum.central`):
  `σ(y, t) = χ · act(ι₁ t, y)`, `χ` the permutation matrix of `finRotate (n + 1)`. -/
  act_central : ∀ n (C : Matrix.unitaryGroup (Fin (n + 1)) ℂ),
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (finRotate (n + 1)).permMatrix ℂ →
    ∀ (y : spectrum.X n) t, spectrum.σ n 1 (n + 1) rfl y t =
      spectrum.act (n + 1) C (act 1 n (n + 1) (Nat.add_comm 1 n) (MU.σ 0 1 1 rfl MU.ι t) y)
  /-- The unit point `1 ∈ E(ℂ⁰)`. -/
  one : spectrum.X 0
  /-- The unit `MU → E` of the module structure. -/
  unit : MU.toMatrixGroupSpectrum ⟶ spectrum
  /-- The unit is the orbit map of `1`: `x ↦ act x 1`. -/
  unit_eq : ∀ n x, unit.f n x = act n 0 n rfl x one
  /-- `E` is semistable. -/
  semistable : ∀ k, IsIso ((S.comparison k).app spectrum)
  /-- The identification `π_k E ≅ 𝒜 k`. -/
  coeff : ∀ k : ℤ, (S.trueHomotopy k).obj spectrum ≃+ 𝒜 k
  /-- Under it, `π_k(MU → E)` is `q`. -/
  coeff_unit : ∀ k a, (coeff k (((S.trueHomotopy k).map unit).hom ((eMU k).symm a)) : A) = q a

variable (S : SymmetricSpectrum.HomotopySetting.{u} UnitarySpectrum.{u})
  (MU : UnitaryRingSpectrum.{u})
  (eMU : ∀ k : ℤ, (S.trueHomotopy k).obj MU.toMatrixGroupSpectrum ≃+
    MvPolynomial.weightedHomogeneousSubmodule ℤ (fun i : ℕ => 2 * ((i : ℤ) + 1)) k)
  (p : ℕ) [Fact p.Prime]

/-- The Brown–Peterson spectrum `BP` at `p`: `MU` with the `x_i`, `i ≠ p^n - 1`, killed, localized
at `p`; `π_* BP = ℤ_(p)[v₁, v₂, …]` (`X (n - 1) = v_n`, `|v_n| = 2pⁿ - 2`), `x_{p^n-1} ↦ v_n`.
See more: Schwede, Symmetric spectra, Example 6.63.
See more: Hazewinkel, Formal Groups and Applications, (34.3.8)-(34.3.9).
See more: Barthel et al., Chromatic structures in stable homotopy theory, §2.2, unnumbered, prose.
See more: Hazewinkel, Formal Groups and Applications, (31.1.9) BP cohomology.
Catalogue: ht-con-brown-peterson-spectrum. -/
abbrev BrownPeterson :=
  MUQuotient S MU eMU (fun k => (MvPolynomial.weightedHomogeneousSubmodule
      (Localization.AtPrime (Ideal.span {(p : ℤ)})) (fun i : ℕ => 2 * ((p : ℤ) ^ (i + 1) - 1))
      k).toAddSubgroup)
    (MvPolynomial.eval₂Hom (Int.castRingHom
      (MvPolynomial ℕ (Localization.AtPrime (Ideal.span {(p : ℤ)})))) fun i =>
        if p ^ Nat.log p (i + 2) = i + 2 then MvPolynomial.X (Nat.log p (i + 2) - 1) else 0)

/-- The truncated Brown–Peterson spectrum `BP⟨n⟩`: `BP` with `v_i`, `i > n`, killed;
`π_* BP⟨n⟩ = ℤ_(p)[v₁, …, v_n]` (`X j = v_{j+1}`, `|v_{j+1}| = 2p^{j+1} - 2`); `BP⟨0⟩` has
`π_* = ℤ_(p)`.
See more: Schwede, Symmetric spectra, Example 6.63.
Catalogue: ht-con-truncated-brown-peterson-spectrum. -/
abbrev TruncatedBrownPeterson (n : ℕ) :=
  MUQuotient S MU eMU (fun k => (MvPolynomial.weightedHomogeneousSubmodule
      (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (fun i : Fin n => 2 * ((p : ℤ) ^ ((i : ℕ) + 1) - 1)) k).toAddSubgroup)
    (MvPolynomial.eval₂Hom (Int.castRingHom
      (MvPolynomial (Fin n) (Localization.AtPrime (Ideal.span {(p : ℤ)})))) fun i =>
        if h : p ^ Nat.log p (i + 2) = i + 2 ∧ 0 < Nat.log p (i + 2) ∧ Nat.log p (i + 2) ≤ n then
          MvPolynomial.X ⟨Nat.log p (i + 2) - 1, by omega⟩ else 0)

/-- Connective Morava K-theory `k(n)`, `n ≥ 1`: `BP` with `v_i`, `i ≠ n`, killed (`v₀ = p`
included); `π_* k(n) = 𝔽_p[v_n]`, `x_{p^n-1} ↦ v_n = X`, `|v_n| = 2pⁿ - 2` (degree `k` spanned by
the `X^j` with `j(2pⁿ - 2) = k`).
See more: Schwede, Symmetric spectra, Example 6.63.
Catalogue: ht-con-connective-morava-k-theory. -/
abbrev ConnectiveMoravaK (n : ℕ) [NeZero n] :=
  MUQuotient S MU eMU (fun k => (Submodule.span (ZMod p)
      ((fun j : ℕ => (Polynomial.X ^ j : Polynomial (ZMod p))) ''
        {j | 2 * ((p : ℤ) ^ n - 1) * j = k})).toAddSubgroup)
    (MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial (ZMod p))) fun i =>
      if i + 2 = p ^ n then Polynomial.X else 0)

end UnitarySpectrum
