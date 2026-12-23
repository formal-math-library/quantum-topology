import Canon.Cluster.QuantumSeedTriple
import Canon.Cluster.QuantumSeed.Sanity
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for triples that are quantum seeds

The condition `Cluster.IsQuantumSeed` on a triple of an exchange matrix, a compatibility matrix
and a toric frame is linked with the bundled structure `Cluster.QuantumSeed`, restated in the
form of its source (three requirements, linear independence, skew field of fractions), and
tested on the standard triple of a compatible pair in the skew field of fractions of a quantum
torus, with the triples of type `A₁` and of a square cut by a diagonal as examples. The signs
of the two matrices, the power of the parameter and the role of the toric frame are tested by
triples that are not quantum seeds and by the first properties of those that are.
-/

namespace Cluster

namespace IsQuantumSeedSanity

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} {M : (ι → ℤ) → F}

/-! ### The link with the bundled quantum seeds and the form of the source -/

/-- The three data of a bundled quantum seed form a triple that is a quantum seed. -/
theorem isQuantumSeed_of_seed (S : QuantumSeed v F ex) : IsQuantumSeed v ex S.B S.Λ S.M :=
  ⟨S, rfl, rfl, rfl⟩

/-- A triple that is a quantum seed consists of the three data of exactly one bundled quantum
seed: the bundled structure adds nothing but proofs. -/
theorem existsUnique_seed (h : IsQuantumSeed v ex B Λ M) :
    ∃! S : QuantumSeed v F ex, S.B = B ∧ S.Λ = Λ ∧ S.M = M := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hS, fun S' hS' => QuantumSeed.ext (hS'.1.trans hS.1.symm)
    (hS'.2.1.trans hS.2.1.symm) (hS'.2.2.trans hS.2.2.symm)⟩

/-- The definition in the form of its source, for any finite index type, in particular for the
numbers below `N`. (i) The square matrix of the rows of `B` in `ex` is skew-symmetric.
(ii) `Λ` is skew-symmetric and `Λ * B = D * (inclusion)` for a diagonal matrix `D` with positive
entries, where the inclusion of `ex` is the matrix of the columns in `ex` of the identity.
(iii) The values of `M` are not zero and `M α * M β = v ^ Λ(α, β) • M (α + β)`, with `Λ(α, β)`
the bilinear form whose matrix is `Λ`. Moreover the values of `M` are linearly independent, and
every element of the skew field is a fraction of two elements of their span. -/
theorem isQuantumSeed_iff (v : kˣ) (ex : Finset ι) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (M : (ι → ℤ) → F) :
    IsQuantumSeed v ex B Λ M ↔
      (principalPart B)ᵀ = -principalPart B ∧
      (Λᵀ = -Λ ∧ ∃ D : ι → ℤ, (∀ i, 0 < D i) ∧
        Λ * B = Matrix.diagonal D * (1 : Matrix ι ι ℤ).submatrix id (fun j : ex => (j : ι))) ∧
      ((∀ α, M α ≠ 0) ∧ ∀ α β, M α * M β = v ^ (Matrix.toBilin' Λ α β) • M (α + β)) ∧
      LinearIndependent k M ∧
      ∀ x : F, ∃ a ∈ Submodule.span k (Set.range M), ∃ b ∈ Submodule.span k (Set.range M),
        a ≠ 0 ∧ x = a⁻¹ * b := by
  have hincl : (1 : Matrix ι ι ℤ).submatrix id (fun j : ex => (j : ι)) =
      Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0 := by
    ext i j
    simp [Matrix.one_apply]
  constructor
  · rintro ⟨S, rfl, rfl, rfl⟩
    refine ⟨QuantumSeedSanity.principalPart_transpose S, ⟨?_, ?_⟩, ⟨S.M_ne_zero, fun α β => ?_⟩,
      S.M_linearIndependent, S.M_fractions⟩
    · ext i j
      simp [S.Λ_skew j i]
    · rw [hincl]
      exact S.compatible
    · rw [Matrix.toBilin'_apply']
      exact S.M_mul α β
  · rintro ⟨hB, ⟨hΛ, hc⟩, ⟨-, hM⟩, hli, hfr⟩
    refine ⟨{ B := B, Λ := Λ, M := M
              principal_skew := fun i j => congrFun (congrFun hB j) i
              Λ_skew := fun i j => congrFun (congrFun hΛ j) i
              compatible := hincl ▸ hc
              M_mul := fun α β => by rw [hM, Matrix.toBilin'_apply']
              M_linearIndependent := hli
              M_fractions := hfr }, rfl, rfl, rfl⟩

/-- The span of the values of the toric frame of a quantum seed is a subalgebra, the based
quantum torus, and the skew field is a skew field of fractions of it. -/
theorem exists_torus (h : IsQuantumSeed v ex B Λ M) :
    ∃ T : Subalgebra k F, (T : Set F) = Submodule.span k (Set.range M) ∧
      IsSkewFieldOfFractions (T.val : T →+* F) := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact ⟨S.torus, rfl, QuantumSeedSanity.isSkewFieldOfFractions_torus S⟩

/-! ### Examples -/

/-- The standard triple of a compatible pair is a quantum seed: over a commutative domain with
any unit `v`, an exchange matrix `B` with skew-symmetric principal part and a skew-symmetric
matrix `Λ` with `Λ * B = D * (inclusion)` for positive `D` form a quantum seed with the
monomials of the quantum torus of `Λ`, in the skew field of fractions of that quantum torus. -/
theorem isQuantumSeed_monomial {k : Type*} [CommRing k] [IsDomain k] (v : kˣ)
    (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (hB : ∀ i j : ex, B i j = -B j i)
    (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hc : ∃ D : ι → ℤ, (∀ i, 0 < D i) ∧
      Λ * B = Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0) :
    IsQuantumSeed v ex B Λ (TorusModel.monomial v Λ) :=
  ⟨{ B := B, Λ := Λ, M := TorusModel.monomial v Λ
     principal_skew := hB, Λ_skew := hΛ, compatible := hc
     M_mul := TorusModel.monomial_mul v Λ
     M_linearIndependent := TorusModel.linearIndependent_monomial v Λ
     M_fractions := TorusModel.exists_fraction v Λ }, rfl, rfl, rfl⟩

/-- The triple of type `A₁` with one frozen index, over every commutative domain and for every
unit `v`: the indices are `0` (exchangeable) and `1` (frozen), the exchange matrix is the
column `(0, 1)`, the compatibility matrix is the standard symplectic matrix, and `D = 1`. -/
theorem isQuantumSeed_A₁ {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) :
    IsQuantumSeed v ({0} : Finset (Fin 2)) (Matrix.of fun i _ => ![0, 1] i) !![0, 1; -1, 0]
      (TorusModel.monomial v !![0, 1; -1, 0]) :=
  isQuantumSeed_monomial v _ _ (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩

/-- The triple of type `A₁` over the ring `ℤ[q ^ (± 1 / 2)]` of Laurent polynomials, with the
variable in the part of `q ^ (1 / 2)`. -/
theorem isQuantumSeed_A₁_laurent :
    ((QuantumSeedSanity.qHalf : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 1 ∧
      IsQuantumSeed QuantumSeedSanity.qHalf ({0} : Finset (Fin 2))
        (Matrix.of fun i _ => ![0, 1] i) !![0, 1; -1, 0]
        (TorusModel.monomial QuantumSeedSanity.qHalf !![0, 1; -1, 0]) :=
  ⟨rfl, isQuantumSeed_A₁ _⟩

/-- The triple of a square cut by a diagonal, the first seed of a marked surface: the diagonal
is the index `0`, the only exchangeable one, and the four sides are frozen; the compatibility
matrix is the orientation matrix of the five arcs and `D = 4`. -/
theorem isQuantumSeed_square {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) :
    IsQuantumSeed v ({0} : Finset (Fin 5)) (Matrix.of fun i _ => ![0, -1, 1, -1, 1] i)
      !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0]
      (TorusModel.monomial v
        !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0]) :=
  isQuantumSeed_monomial v _ _ (by decide)
    (fun i j => congrFun (congrFun (show
      (!![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0] :
        Matrix (Fin 5) (Fin 5) ℤ)ᵀ =
      -!![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0]
      by decide) j) i)
    ⟨fun _ => 4, fun _ => by norm_num, by decide⟩

/-! ### Triples that are not quantum seeds -/

/-- The sign of the compatibility matrix: the exchange matrix of type `A₁` and the opposite of
the standard symplectic matrix form a quantum seed with no toric frame, in no skew field. -/
theorem not_isQuantumSeed_A₁_neg_Λ (M : (Fin 2 → ℤ) → F) :
    ¬ IsQuantumSeed v ({0} : Finset (Fin 2)) (Matrix.of fun i _ => ![0, 1] i)
      (-!![0, 1; -1, 0]) M := by
  rintro ⟨S, hB, hΛ, -⟩
  exact QuantumSeedSanity.not_exists_seed_bA₁_neg_Λ₂ S ⟨hB, hΛ⟩

/-- The sign of the exchange matrix: the opposite of the exchange matrix of type `A₁` and the
standard symplectic matrix form a quantum seed with no toric frame, in no skew field. -/
theorem not_isQuantumSeed_A₁_neg_B (M : (Fin 2 → ℤ) → F) :
    ¬ IsQuantumSeed v ({0} : Finset (Fin 2)) (-Matrix.of fun i _ => ![0, 1] i)
      !![0, 1; -1, 0] M := by
  rintro ⟨S, hB, hΛ, -⟩
  have h := QuantumSeedSanity.Λ_mul_B_apply_self_pos S QuantumSeedSanity.i₀
  rw [hB, hΛ] at h
  exact absurd h (by decide)

/-- With an exchangeable index, the signs of the two matrices are tied: changing the sign of
the compatibility matrix alone, or of the exchange matrix alone, leaves no quantum seed,
whatever the toric frame. -/
theorem not_isQuantumSeed_neg (h : IsQuantumSeed v ex B Λ M) (i : ex) (M' : (ι → ℤ) → F) :
    ¬ IsQuantumSeed v ex B (-Λ) M' ∧ ¬ IsQuantumSeed v ex (-B) Λ M' := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  have h1 := QuantumSeedSanity.Λ_mul_B_apply_self_pos S i
  constructor
  · rintro ⟨S', hB, hΛ, -⟩
    have h2 := QuantumSeedSanity.Λ_mul_B_apply_self_pos S' i
    rw [hB, hΛ, Matrix.neg_mul, Matrix.neg_apply] at h2
    omega
  · rintro ⟨S', hB, hΛ, -⟩
    have h2 := QuantumSeedSanity.Λ_mul_B_apply_self_pos S' i
    rw [hB, hΛ, Matrix.mul_neg, Matrix.neg_apply] at h2
    omega

/-- Changing both signs gives the quantum seeds for the inverse parameter. -/
theorem isQuantumSeed_inv_iff (v : kˣ) (ex : Finset ι) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (M : (ι → ℤ) → F) : IsQuantumSeed v⁻¹ ex (-B) (-Λ) M ↔ IsQuantumSeed v ex B Λ M := by
  have key : ∀ (w : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ),
      IsQuantumSeed w ex B Λ M → IsQuantumSeed w⁻¹ ex (-B) (-Λ) M := by
    rintro w B Λ ⟨S, rfl, rfl, rfl⟩
    refine ⟨{ B := -S.B, Λ := -S.Λ, M := S.M
              principal_skew := fun i j => by simp [S.principal_skew i j]
              Λ_skew := fun i j => by simp [S.Λ_skew i j]
              compatible := by
                rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
                exact S.compatible
              M_mul := fun α β => by
                rw [S.M_mul, Matrix.neg_mulVec, dotProduct_neg, zpow_neg, inv_zpow, inv_inv]
              M_linearIndependent := S.M_linearIndependent
              M_fractions := S.M_fractions }, rfl, rfl, rfl⟩
  refine ⟨fun h => ?_, key v B Λ⟩
  have h' := key v⁻¹ (-B) (-Λ) h
  rwa [inv_inv, neg_neg, neg_neg] at h'

/-- The zero map is the toric frame of no quantum seed. -/
theorem not_isQuantumSeed_zero : ¬ IsQuantumSeed v ex B Λ (fun _ => (0 : F)) := by
  rintro ⟨S, -, -, hM⟩
  exact S.M_ne_zero 0 (congrFun hM 0)

/-- A commutative field contains no quantum seed with an exchangeable index when the
parameter is not a root of unity: the compatibility condition forces the exchangeable variable
not to commute with some variable. -/
theorem not_isQuantumSeed_of_field {K : Type*} [Field K] [Algebra k K]
    (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (i : ex) (M : (ι → ℤ) → K) :
    ¬ IsQuantumSeed v ex B Λ M := by
  rintro ⟨S, -, -, -⟩
  obtain ⟨l, hl⟩ := QuantumSeedSanity.exists_not_commute hv S i
  exact hl (Commute.all _ _)

/-- The Markov quiver, the exchange matrix of a triangulation of the once-punctured torus, has
rank two on three indices: without frozen indices it is the exchange matrix of no quantum
seed. -/
theorem not_isQuantumSeed_markov (Λ : Matrix (Fin 3) (Fin 3) ℤ) (M : (Fin 3 → ℤ) → F) :
    ¬ IsQuantumSeed v (Finset.univ : Finset (Fin 3))
      (Matrix.of fun (i : Fin 3) (j : (Finset.univ : Finset (Fin 3))) =>
        (!![0, 2, -2; -2, 0, 2; 2, -2, 0] : Matrix (Fin 3) (Fin 3) ℤ) i j) Λ M := by
  rintro ⟨S, hB, -, -⟩
  have h1 : S.B *ᵥ (fun _ => 1) = S.B *ᵥ 0 := by
    rw [hB, mulVec_zero]
    decide
  have h2 := congrFun (QuantumSeedSanity.B_mulVec_injective S h1) ⟨0, Finset.mem_univ 0⟩
  simp at h2

/-! ### First properties -/

/-- The toric frame of a quantum seed sends the zero vector to `1`. -/
theorem frame_zero (h : IsQuantumSeed v ex B Λ M) : M 0 = 1 := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact S.M_zero

/-- The toric frame of a quantum seed takes its values in the non-zero elements. -/
theorem frame_ne_zero (h : IsQuantumSeed v ex B Λ M) (α : ι → ℤ) : M α ≠ 0 := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact S.M_ne_zero α

/-- The toric frame of a quantum seed sends the opposite vector to the inverse, with no power
of the parameter. -/
theorem frame_neg (h : IsQuantumSeed v ex B Λ M) (α : ι → ℤ) : M (-α) = (M α)⁻¹ := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact S.M_neg α

/-- The product of two variables of a quantum seed: the power of the parameter is the entry of
the compatibility matrix, so that `v` is the square root of the parameter `q` of the
quasi-commutation. -/
theorem frame_single_mul (h : IsQuantumSeed v ex B Λ M) (i j : ι) :
    M (Pi.single i 1) * M (Pi.single j 1) = v ^ Λ i j • M (Pi.single i 1 + Pi.single j 1) := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  rw [S.M_mul]
  simp

/-- The variables of a quantum seed quasi-commute: `X i * X j = v ^ (2 * Λ i j) • (X j * X i)`. -/
theorem frame_single_comm (h : IsQuantumSeed v ex B Λ M) (i j : ι) :
    M (Pi.single i 1) * M (Pi.single j 1) =
      v ^ (2 * Λ i j) • (M (Pi.single j 1) * M (Pi.single i 1)) := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact QuantumSeedSanity.M_single_mul_comm S i j

/-- In the triple of type `A₁` over the rational numbers with `v = 2`, the two variables do not
commute: `X₀ * X₁ = 4 • (X₁ * X₀)`. -/
theorem isQuantumSeed_A₁_comm (M : (Fin 2 → ℤ) → F) [Algebra ℚ F]
    (h : IsQuantumSeed (Units.mk0 (2 : ℚ) two_ne_zero) ({0} : Finset (Fin 2))
      (Matrix.of fun i _ => ![0, 1] i) !![0, 1; -1, 0] M) :
    M (Pi.single 0 1) * M (Pi.single 1 1) = (4 : ℚ) • (M (Pi.single 1 1) * M (Pi.single 0 1)) := by
  have h1 := frame_single_comm h 0 1
  rw [h1, Units.smul_def]
  congr 1

/-- The ground ring of a quantum seed embeds in its skew field. -/
theorem algebraMap_injective (h : IsQuantumSeed v ex B Λ M) :
    Function.Injective (algebraMap k F) := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact S.algebraMap_injective

/-- The toric frame of a quantum seed is injective. -/
theorem frame_injective (h : IsQuantumSeed v ex B Λ M) : Function.Injective M := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact QuantumSeedSanity.M_injective S

/-- Both matrices of a quantum seed vanish on the diagonal. -/
theorem diag_eq_zero (h : IsQuantumSeed v ex B Λ M) : (∀ i, Λ i i = 0) ∧ ∀ i : ex, B i i = 0 := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact ⟨QuantumSeedSanity.Λ_self S, QuantumSeedSanity.B_self S⟩

/-- The exchange matrix of a quantum seed has the largest possible rank, the number of
exchangeable indices. -/
theorem rank_exchange (h : IsQuantumSeed v ex B Λ M) :
    (B.map (Int.castRingHom ℚ)).rank = ex.card := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact QuantumSeedSanity.rank_B S

/-- When the parameter is not a root of unity the toric frame determines the compatibility
matrix. -/
theorem compatibility_unique (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {B' : Matrix ι ex ℤ}
    {Λ' : Matrix ι ι ℤ} (h : IsQuantumSeed v ex B Λ M) (h' : IsQuantumSeed v ex B' Λ' M) :
    Λ = Λ' := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  obtain ⟨S', -, rfl, hM⟩ := h'
  exact QuantumSeedSanity.Λ_eq_of_M_eq hv S S' hM.symm

/-- The skew field of a quantum seed is generated by the ground ring and the values of the
toric frame: a subring that contains them and is closed under inverses is everything. -/
theorem subring_eq_top (h : IsQuantumSeed v ex B Λ M) (K : Subring F)
    (hk : ∀ c : k, algebraMap k F c ∈ K) (hM : ∀ α, M α ∈ K) (hinv : ∀ x ∈ K, x⁻¹ ∈ K) :
    K = ⊤ := by
  obtain ⟨S, rfl, rfl, rfl⟩ := h
  exact QuantumSeedSanity.subring_eq_top S K hk hM hinv

end IsQuantumSeedSanity

end Cluster
