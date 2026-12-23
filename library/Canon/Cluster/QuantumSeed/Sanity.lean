import Canon.Cluster.QuantumSeed
import Canon.Cluster.ExchangeMatrix.Sanity
import Canon.Lemmas.Cluster.Criterion
import Canon.Lemmas.Cluster.Freezing
import Canon.Lemmas.Cluster.Laurent
import Canon.Lemmas.Cluster.SourceSink
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.QuantumTorus.OreDomain
import Canon.Lemmas.RingTheory.OreOfMonomialBasis
import Canon.Lemmas.Skein.QuantumTorus
import Canon.RingTheory.SkewFieldOfFractions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for quantum seeds and quantum cluster algebras

Consequences of the axioms of a quantum seed, the standard quantum seed of a compatible pair in
the skew field of fractions of a quantum torus with examples over `ℤ[q ^ (± 1 / 2)]`, and
first properties of mutations, mutation equivalence, quantum cluster algebras and quantum upper
cluster algebras.
-/

namespace Cluster

namespace QuantumSeedSanity

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-! ### Consequences of the axioms -/

/-- The entries of the right hand side of the compatibility condition. -/
theorem diagonal_mul_incl_apply (D : ι → ℤ) (i : ι) (j : ex) :
    (Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0) i j =
      if i = j then D i else 0 := by
  simp [diagonal_mul]

/-- The right hand side of the compatibility condition sends a vector indexed by the
exchangeable indices to its extension by zero, rescaled by `D`. -/
theorem diagonal_mul_incl_mulVec (D : ι → ℤ) (x : ex → ℤ) (i : ex) :
    ((Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0) *ᵥ x) i =
      D i * x i := by
  simp only [mulVec, dotProduct, diagonal_mul_incl_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg, zero_mul]
    exact fun h => hj (Subtype.ext h.symm)
  · simp

/-- The monomial of the zero vector is `1`. -/
theorem M_zero (S : QuantumSeed v F ex) : S.M 0 = 1 :=
  S.M_zero

/-- The monomials of a seed are invertible: they are not zero. -/
theorem M_ne_zero (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M α ≠ 0 :=
  S.M_ne_zero α

/-- The monomial of the opposite vector is the inverse monomial, with no power of `v`. -/
theorem M_mul_M_neg (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M α * S.M (-α) = 1 := by
  rw [S.M_neg, mul_inv_cancel₀ (S.M_ne_zero α)]

/-- The diagonal of the compatibility matrix vanishes. -/
theorem Λ_self (S : QuantumSeed v F ex) (i : ι) : S.Λ i i = 0 := by
  have h := S.Λ_skew i i
  omega

/-- The quasi-commutation relation: two monomials commute up to `v ^ (2 * Λ(α, β))`, that is
up to `q ^ Λ(α, β)`. -/
theorem M_mul_comm (S : QuantumSeed v F ex) (α β : ι → ℤ) :
    S.M α * S.M β = (v ^ (2 * (α ⬝ᵥ S.Λ *ᵥ β))) • (S.M β * S.M α) :=
  S.M_comm α β

/-- The quasi-commutation relation of the variables of a seed:
`X i * X j = v ^ (2 * Λ i j) • (X j * X i)`. -/
theorem M_single_mul_comm (S : QuantumSeed v F ex) (i j : ι) :
    S.M (Pi.single i 1) * S.M (Pi.single j 1) =
      (v ^ (2 * S.Λ i j)) • (S.M (Pi.single j 1) * S.M (Pi.single i 1)) := by
  rw [M_mul_comm]
  simp

/-- The ground ring of a quantum seed embeds in its skew field. -/
theorem algebraMap_injective (S : QuantumSeed v F ex) : Function.Injective (algebraMap k F) :=
  S.algebraMap_injective

/-- Distinct lattice vectors have distinct monomials. -/
theorem M_injective (S : QuantumSeed v F ex) : Function.Injective S.M :=
  haveI : Nontrivial k := (algebraMap k F).domain_nontrivial
  S.M_linearIndependent.injective

/-- Two distinct monomials of a seed satisfy no linear relation. -/
theorem pair_eq_zero (S : QuantumSeed v F ex) {γ₁ γ₂ : ι → ℤ} (hne : γ₁ ≠ γ₂) {c₁ c₂ : k}
    (h : c₁ • S.M γ₁ + c₂ • S.M γ₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have hli := S.M_linearIndependent
  rw [linearIndependent_iff'] at hli
  have h1 := hli {γ₁, γ₂} (fun γ => if γ = γ₁ then c₁ else c₂)
    (by rw [Finset.sum_pair hne]; simpa [hne.symm] using h)
  exact ⟨by simpa using h1 γ₁ (by simp), by simpa [hne.symm] using h1 γ₂ (by simp)⟩

/-- A power of `v` is determined by its action on a monomial when `v` is not a root of
unity. -/
theorem zpow_eq_of_smul_M_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (S : QuantumSeed v F ex)
    {a b : ℤ} {γ : ι → ℤ} (h : v ^ a • S.M γ = v ^ b • S.M γ) : a = b := by
  rw [Units.smul_def, Units.smul_def] at h
  have h1 := Units.ext (S.M_linearIndependent.smul_left_injective γ h)
  have h2 : v ^ (a - b) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
  have := hv _ h2
  omega

/-- The compatibility matrix can be recovered from the toric frame when `v` is not a root of
unity: two seeds in the same skew field with the same monomials have the same compatibility
matrix. -/
theorem Λ_eq_of_M_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (S S' : QuantumSeed v F ex)
    (h : S.M = S'.M) : S.Λ = S'.Λ := by
  ext i j
  have h1 := S.M_mul (Pi.single i 1) (Pi.single j 1)
  have h2 := S'.M_mul (Pi.single i 1) (Pi.single j 1)
  rw [← h, h1] at h2
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at h2
  exact zpow_eq_of_smul_M_eq hv S h2

/-- The exchange matrix of a seed has linearly independent columns, that is its rank is the
number of exchangeable indices. -/
theorem B_mulVec_injective (S : QuantumSeed v F ex) : Function.Injective S.B.mulVec := by
  obtain ⟨D, hD, hc⟩ := S.compatible
  intro x y hxy
  have h1 : (S.Λ * S.B) *ᵥ x = (S.Λ * S.B) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  rw [hc] at h1
  funext i
  have h2 := congrFun h1 (i : ι)
  rw [diagonal_mul_incl_mulVec, diagonal_mul_incl_mulVec] at h2
  exact mul_left_cancel₀ (hD i).ne' h2

/-- No column of the exchange matrix of a seed vanishes. -/
theorem B_col_ne_zero (S : QuantumSeed v F ex) (i : ex) : ∃ j, S.B j i ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : S.B *ᵥ Pi.single i 1 = S.B *ᵥ 0 := by
    rw [mulVec_single_one, mulVec_zero]
    funext j
    exact h j
  have h2 := congrFun (B_mulVec_injective S h1) i
  simp at h2

/-- The exchange matrix of a seed has rank the number of exchangeable indices, the largest
possible. -/
theorem rank_B (S : QuantumSeed v F ex) :
    (S.B.map (Int.castRingHom ℚ)).rank = ex.card := by
  obtain ⟨D, hD, hc⟩ := S.compatible
  apply le_antisymm
  · have h := Matrix.rank_le_card_width (S.B.map (Int.castRingHom ℚ))
    rwa [Fintype.card_coe] at h
  · have h1 : (Matrix.of fun (j : ex) (i : ι) => if i = j then ((D i : ℚ))⁻¹ else 0) *
        (S.Λ.map (Int.castRingHom ℚ)) * (S.B.map (Int.castRingHom ℚ)) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.map_mul, hc]
      ext j l
      rw [Matrix.mul_apply, Finset.sum_eq_single (j : ι)]
      · have hne : (D j : ℚ) ≠ 0 := by exact_mod_cast (hD j).ne'
        by_cases hjl : j = l
        · subst hjl
          simp [diagonal_mul, hne]
        · have : (j : ι) ≠ l := fun h => hjl (Subtype.ext h)
          simp [diagonal_mul, this, hjl]
      · intro i _ hi
        simp [hi]
      · simp
    calc ex.card = (1 : Matrix ex ex ℚ).rank := by rw [Matrix.rank_one, Fintype.card_coe]
      _ = ((Matrix.of fun (j : ex) (i : ι) => if i = j then ((D i : ℚ))⁻¹ else 0) *
        (S.Λ.map (Int.castRingHom ℚ)) * (S.B.map (Int.castRingHom ℚ))).rank := by rw [h1]
      _ ≤ (S.B.map (Int.castRingHom ℚ)).rank := Matrix.rank_mul_le_right _ _

/-- The diagonal of the principal part of the exchange matrix vanishes. -/
theorem B_self (S : QuantumSeed v F ex) (i : ex) : S.B i i = 0 := by
  have h := S.principal_skew i i
  omega

/-- The principal part of the exchange matrix of a seed is skew-symmetric. -/
theorem principalPart_transpose (S : QuantumSeed v F ex) :
    (principalPart S.B)ᵀ = -principalPart S.B := by
  ext i j
  exact S.principal_skew j i

/-- The exchange matrix of a seed is skew-symmetrizable by the diagonal matrix of the
compatibility condition. -/
theorem skewSymmetrizable (S : QuantumSeed v F ex) (D : ι → ℤ)
    (hD : S.Λ * S.B =
      Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0)
    (i j : ex) : D i * S.B i j = -(D j * S.B j i) := by
  have hΛ : S.Λᵀ = -S.Λ := by
    ext a b
    simp [S.Λ_skew b a]
  have h1 : ∀ a b : ex, (S.Bᵀ * (S.Λ * S.B)) a b = D b * S.B b a := by
    intro a b
    rw [hD, mul_apply]
    simp only [transpose_apply, diagonal_mul_incl_apply]
    rw [Finset.sum_eq_single (b : ι)]
    · simp [mul_comm]
    · intro l _ hl
      rw [if_neg hl, mul_zero]
    · simp
  have h2 : (S.Bᵀ * (S.Λ * S.B))ᵀ = -(S.Bᵀ * (S.Λ * S.B)) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hΛ]
    simp [Matrix.mul_assoc]
  have h3 := congrFun (congrFun h2 i) j
  rw [transpose_apply, neg_apply, h1, h1] at h3
  exact h3

/-- The diagonal matrix of the compatibility condition takes the same value at two exchangeable
indices joined by a non-zero entry of the exchange matrix. -/
theorem D_eq_of_B_ne_zero (S : QuantumSeed v F ex) (D : ι → ℤ)
    (hD : S.Λ * S.B =
      Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0)
    (i j : ex) (h : S.B i j ≠ 0) : D i = D j := by
  have h1 := skewSymmetrizable S D hD i j
  rw [S.principal_skew j i] at h1
  have h2 : (D i - D j) * S.B i j = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · omega
  · exact absurd h3 h

/-- The sign of the compatibility condition: the diagonal entry of `Λ * B` at an exchangeable
index is positive. -/
theorem Λ_mul_B_apply_self_pos (S : QuantumSeed v F ex) (j : ex) :
    0 < (S.Λ * S.B) (j : ι) j := by
  obtain ⟨D, hD, hc⟩ := S.compatible
  rw [hc, diagonal_mul_incl_apply, if_pos rfl]
  exact hD j

/-- The entries of `Λ * B` off the diagonal vanish. -/
theorem Λ_mul_B_apply_of_ne (S : QuantumSeed v F ex) (i : ι) (j : ex) (h : i ≠ j) :
    (S.Λ * S.B) i j = 0 := by
  obtain ⟨D, -, hc⟩ := S.compatible
  rw [hc, diagonal_mul_incl_apply, if_neg h]

/-- With an exchangeable index, the sign of the compatibility matrix is fixed by the exchange
matrix: no seed has the exchange matrix of a given seed and the opposite compatibility matrix. -/
theorem Λ_ne_neg_of_B_eq (S S' : QuantumSeed v F ex) (i : ex) (hB : S'.B = S.B) :
    S'.Λ ≠ -S.Λ := by
  intro hΛ
  have h1 := Λ_mul_B_apply_self_pos S i
  have h2 := Λ_mul_B_apply_self_pos S' i
  rw [hB, hΛ, Matrix.neg_mul, Matrix.neg_apply] at h2
  omega

/-- When `v` is not a root of unity, every exchangeable variable of a seed fails to commute
with some variable: a commutative field contains no quantum seed with an exchangeable index. -/
theorem exists_not_commute (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (S : QuantumSeed v F ex) (i : ex) :
    ∃ l : ι, ¬ Commute (S.M (Pi.single (i : ι) 1)) (S.M (Pi.single l 1)) := by
  obtain ⟨D, hD, hc⟩ := S.compatible
  have h1 : (S.Λ * S.B) i i = D i := by
    rw [hc, diagonal_mul_incl_apply, if_pos rfl]
  have h2 : ∃ l, S.Λ i l ≠ 0 := by
    by_contra h
    push Not at h
    rw [mul_apply, Finset.sum_eq_zero (fun l _ => by rw [h l, zero_mul])] at h1
    exact (hD i).ne h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨l, fun hcomm => hl ?_⟩
  have h3 := M_single_mul_comm S (i : ι) l
  rw [hcomm.eq, S.M_mul_M, smul_smul, ← zpow_add] at h3
  have h4 := zpow_eq_of_smul_M_eq hv S h3
  omega

/-- An element of the skew field that commutes with all monomials of a seed is central: the
monomials generate the skew field. -/
theorem central_of_commute_M (S : QuantumSeed v F ex) (x : F) (h : ∀ α, Commute x (S.M α))
    (y : F) : Commute x y := by
  have hspan : ∀ a ∈ Submodule.span k (Set.range S.M), Commute x a := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨α, rfl⟩ := ha
      exact h α
    | zero => exact Commute.zero_right x
    | add a b _ _ ha hb => exact ha.add_right hb
    | smul c a _ ha => exact ha.smul_right c
  obtain ⟨a, ha, b, hb, -, rfl⟩ := S.M_fractions y
  exact ((hspan a ha).inv_right₀).mul_right (hspan b hb)

/-- The skew field of a seed is generated by the monomials: a subring that contains the ground
ring and the monomials and is closed under inverses is everything. -/
theorem subring_eq_top (S : QuantumSeed v F ex) (K : Subring F) (hk : ∀ c : k, algebraMap k F c ∈ K)
    (hM : ∀ α, S.M α ∈ K) (hinv : ∀ x ∈ K, x⁻¹ ∈ K) : K = ⊤ := by
  have hspan : ∀ a ∈ Submodule.span k (Set.range S.M), a ∈ K := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨α, rfl⟩ := ha
      exact hM α
    | zero => exact K.zero_mem
    | add a b _ _ ha hb => exact K.add_mem ha hb
    | smul c a _ ha =>
      rw [Algebra.smul_def]
      exact K.mul_mem (hk c) ha
  rw [eq_top_iff]
  rintro y -
  obtain ⟨a, ha, b, hb, -, rfl⟩ := S.M_fractions y
  exact K.mul_mem (hinv a (hspan a ha)) (hspan b hb)

/-! ### The based quantum torus of a seed and its skew field of fractions -/

/-- The span of the monomials of a seed is a based quantum torus of `Λ`: the quantum torus of the
form of `Λ` with parameter `v` maps injectively to the skew field, its generators going to the
monomials of the seed, and the image is the based quantum torus of the seed. -/
theorem exists_quantumTorus_algHom (S : QuantumSeed v F ex) :
    ∃ φ : Skein.QuantumTorus k v (TorusModel.form S.Λ) →ₐ[k] F,
      (∀ α, φ (Skein.QuantumTorus.e v (TorusModel.form S.Λ) α) = S.M α) ∧
        Function.Injective φ ∧ φ.range = S.torus := by
  let φ : Skein.QuantumTorus k v (TorusModel.form S.Λ) →ₐ[k] F :=
    Skein.QuantumTorus.lift S.M (fun a b => S.M_mul a b) (M_zero S)
  have hφ : ∀ α, φ (Skein.QuantumTorus.e v (TorusModel.form S.Λ) α) = S.M α :=
    Skein.QuantumTorus.lift_e _ _ _
  have hφl : ∀ x, φ x = Finsupp.linearCombination k S.M
      ((Skein.QuantumTorus.basis v (TorusModel.form S.Λ)).repr x) := by
    intro x
    have h : φ.toLinearMap = Finsupp.linearCombination k S.M ∘ₗ
        (Skein.QuantumTorus.basis v (TorusModel.form S.Λ)).repr.toLinearMap := by
      apply Skein.QuantumTorus.linearMap_ext
      intro a
      simp [hφ, Skein.QuantumTorus.repr_e]
    exact LinearMap.congr_fun h x
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro x y hxy
    rw [hφl, hφl] at hxy
    exact (Skein.QuantumTorus.basis v (TorusModel.form S.Λ)).repr.injective
      (S.M_linearIndependent hxy)
  · ext x
    have h1 : x ∈ S.torus ↔ x ∈ Submodule.span k (Set.range S.M) := Iff.rfl
    rw [h1, AlgHom.mem_range, Finsupp.mem_span_range_iff_exists_finsupp]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hφl y).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨(Skein.QuantumTorus.basis v (TorusModel.form S.Λ)).repr.symm c, ?_⟩
      rw [hφl, LinearEquiv.apply_symm_apply]
      rfl

/-- The skew field of a seed is a skew field of fractions of the based quantum torus of the
seed. -/
theorem isSkewFieldOfFractions_torus (S : QuantumSeed v F ex) :
    IsSkewFieldOfFractions (S.torus.val : S.torus →+* F) := by
  refine ⟨Subtype.val_injective, fun x => ?_⟩
  obtain ⟨φ, -, hinj, hrange⟩ := exists_quantumTorus_algHom S
  obtain ⟨c, hc, d, hd, hc0, rfl⟩ := S.M_fractions x
  by_cases hd0 : d = 0
  · exact ⟨0, 1, one_ne_zero, by simp [hd0]⟩
  · have hc' : c ∈ φ.range := hrange ▸ hc
    have hd' : d ∈ φ.range := hrange ▸ hd
    obtain ⟨P, rfl⟩ := hc'
    obtain ⟨Q, rfl⟩ := hd'
    have : NoZeroDivisors (Skein.QuantumTorus k v (TorusModel.form S.Λ)) :=
      hinj.noZeroDivisors φ (map_zero φ) (map_mul φ)
    have : Nontrivial k := (algebraMap k F).domain_nontrivial
    have hP : P ≠ 0 := fun h => hc0 (by rw [h, map_zero])
    have hQ : Q ≠ 0 := fun h => hd0 (by rw [h, map_zero])
    obtain ⟨U, W, -, hW, h⟩ := MonomialBasis.exists_right_common_multiple
      (Skein.QuantumTorus.basis v (TorusModel.form S.Λ))
      (fun a b => ⟨_, Skein.QuantumTorus.basis_mul_basis a b⟩) hP hQ
    have hW' : φ W ≠ 0 := fun h0 => hW (hinj (by rw [h0, map_zero]))
    refine ⟨⟨φ U, hrange ▸ ⟨U, rfl⟩⟩, ⟨φ W, hrange ▸ ⟨W, rfl⟩⟩,
      fun h0 => hW' (congrArg Subtype.val h0), ?_⟩
    have hP' : φ P ≠ 0 := hc0
    change (φ P)⁻¹ * φ Q = φ U * (φ W)⁻¹
    rw [inv_mul_eq_iff_eq_mul₀ hP', ← mul_assoc, ← map_mul, h, map_mul, mul_assoc,
      mul_inv_cancel₀ hW', mul_one]

/-- Conversely, a compatible pair `(B, Λ)` and an algebra homomorphism from the quantum torus of
the form of `Λ` that makes `F` a skew field of fractions of that quantum torus give a quantum
seed, whose monomials are the images of the generators. -/
theorem exists_seed_of_isSkewFieldOfFractions (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (hB : ∀ i j : ex, B i j = -B j i) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hc : ∃ D : ι → ℤ, (∀ i, 0 < D i) ∧
      Λ * B = Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0)
    (φ : Skein.QuantumTorus k v (TorusModel.form Λ) →ₐ[k] F)
    (hφ : IsSkewFieldOfFractions (φ : Skein.QuantumTorus k v (TorusModel.form Λ) →+* F)) :
    ∃ S : QuantumSeed v F ex, S.B = B ∧ S.Λ = Λ ∧
      ∀ α, S.M α = φ (Skein.QuantumTorus.e v (TorusModel.form Λ) α) := by
  obtain ⟨hinj, hfrac⟩ := hφ
  have hinj' : Function.Injective φ := hinj
  have : NoZeroDivisors (Skein.QuantumTorus k v (TorusModel.form Λ)) :=
    hinj'.noZeroDivisors φ (map_zero φ) (map_mul φ)
  have : Nontrivial k := (algebraMap k F).domain_nontrivial
  have hspan : ∀ t : Skein.QuantumTorus k v (TorusModel.form Λ), φ t ∈ Submodule.span k
      (Set.range fun α => φ (Skein.QuantumTorus.e v (TorusModel.form Λ) α)) := by
    intro t
    have ht : t ∈ Submodule.span k (Set.range (Skein.QuantumTorus.e v (TorusModel.form Λ))) := by
      rw [Skein.QuantumTorus.span_e]
      exact Submodule.mem_top
    have h := Submodule.mem_map_of_mem (f := φ.toLinearMap) ht
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  refine ⟨{ B := B, Λ := Λ, M := fun α => φ (Skein.QuantumTorus.e v (TorusModel.form Λ) α)
            principal_skew := hB, Λ_skew := hΛ, compatible := hc
            M_mul := fun α β => by
              rw [← map_mul, Skein.QuantumTorus.e_mul_e, map_smul]
              rfl
            M_linearIndependent := Skein.QuantumTorus.linearIndependent_e.map' φ.toLinearMap
              (LinearMap.ker_eq_bot.2 hinj')
            M_fractions := fun x => ?_ }, rfl, rfl, fun α => rfl⟩
  obtain ⟨a, b, hb, rfl⟩ := hfrac x
  have hb' : φ b ≠ 0 := fun h0 => hb (hinj' (by rw [h0, map_zero]))
  by_cases ha : a = 0
  · refine ⟨φ 1, hspan 1, φ 0, hspan 0, by simp, ?_⟩
    change φ a * (φ b)⁻¹ = _
    simp [ha]
  · obtain ⟨u, w, hu, -, h⟩ := MonomialBasis.exists_left_common_multiple
      (Skein.QuantumTorus.basis v (TorusModel.form Λ))
      (fun a b => ⟨_, Skein.QuantumTorus.basis_mul_basis a b⟩) ha hb
    have hu' : φ u ≠ 0 := fun h0 => hu (hinj' (by rw [h0, map_zero]))
    refine ⟨φ u, hspan u, φ w, hspan w, hu', ?_⟩
    change φ a * (φ b)⁻¹ = (φ u)⁻¹ * φ w
    rw [eq_inv_mul_iff_mul_eq₀ hu', ← mul_assoc, ← map_mul, h, map_mul, mul_assoc,
      mul_inv_cancel₀ hb', mul_one]

/-! ### The standard seed and examples -/

/-- The standard quantum seed of a compatible pair `(B, Λ)` over a commutative domain: its skew
field is the skew field of fractions of the quantum torus of `Λ` and its toric frame is formed by
the generators of that quantum torus. -/
noncomputable def standardSeed {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) (B : Matrix ι ex ℤ)
    (Λ : Matrix ι ι ℤ) (hB : ∀ i j : ex, B i j = -B j i) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (hc : ∃ D : ι → ℤ, (∀ i, 0 < D i) ∧
      Λ * B = Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0) :
    QuantumSeed v (Skein.QuantumTorus.FractionField k v (TorusModel.form Λ)) ex where
  B := B
  Λ := Λ
  M := TorusModel.monomial v Λ
  principal_skew := hB
  Λ_skew := hΛ
  compatible := hc
  M_mul := TorusModel.monomial_mul v Λ
  M_linearIndependent := TorusModel.linearIndependent_monomial v Λ
  M_fractions := TorusModel.exists_fraction v Λ

open LaurentPolynomial in
/-- The unit `q ^ (1 / 2)` of the ring `ℤ[q ^ (± 1 / 2)]` of Laurent polynomials in one
variable, which stands for `q ^ (1 / 2)`. -/
noncomputable def qHalf : (LaurentPolynomial ℤ)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; exact T_zero
  inv_val := by rw [← T_add]; exact T_zero

open LaurentPolynomial in
/-- The powers of `q ^ (1 / 2)` are the powers of the variable. -/
theorem qHalf_zpow (n : ℤ) :
    ((qHalf ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T n := by
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, T_sub]; rfl

/-- The unit `q ^ (1 / 2)` is not a root of unity. -/
theorem qHalf_zpow_eq_one (n : ℤ) (h : qHalf ^ n = 1) : n = 0 := by
  have h1 := congrArg (fun u : (LaurentPolynomial ℤ)ˣ => (u : LaurentPolynomial ℤ)) h
  simp only [qHalf_zpow, Units.val_one, ← LaurentPolynomial.T_zero] at h1
  exact LaurentPolynomial.T_injective h1

/-- The compatibility matrix of the examples: the standard symplectic form of rank two. -/
def Λ₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The compatibility matrix of the examples is skew-symmetric. -/
theorem Λ₂_skew (i j : Fin 2) : Λ₂ i j = -Λ₂ j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The exchange matrix of the seed of type `A₁` with one frozen index: one column, with rows
the exchangeable index `0` and the frozen index `1`. -/
def bA₁ : Matrix (Fin 2) (({0} : Finset (Fin 2))) ℤ := Matrix.of fun i _ => ![0, 1] i

/-- The quantum seed of type `A₁` with one frozen index over `ℤ[q ^ (± 1 / 2)]`: the exchange
matrix is the column `(0, 1)`, the variables `X₀` (exchangeable) and `X₁` (frozen) satisfy
`X₀ * X₁ = q • (X₁ * X₀)`. -/
noncomputable def seedA₁ : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2)) :=
  standardSeed qHalf bA₁ Λ₂ (by decide) Λ₂_skew
    ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩

/-- The exchange matrix and the compatibility matrix of type `A₁` with one frozen index are
those of a quantum seed over `ℤ[q ^ (± 1 / 2)]`. -/
theorem exists_seed_A₁ : ∃ S : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2)), S.B = bA₁ ∧ S.Λ = Λ₂ :=
  ⟨seedA₁, rfl, rfl⟩

/-- The exchange matrix of the seed of type `A₂`, both indices exchangeable. -/
def bA₂ : Matrix (Fin 2) ((Finset.univ : Finset (Fin 2))) ℤ :=
  Matrix.of fun i j => !![0, -1; 1, 0] i j

/-- The quantum seed of type `A₂` without frozen indices over `ℤ[q ^ (± 1 / 2)]`. -/
noncomputable def seedA₂ : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    (Finset.univ : Finset (Fin 2)) :=
  standardSeed qHalf bA₂ Λ₂ (by decide) Λ₂_skew
    ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩

/-- The exchangeable index of the seed of type `A₁`. -/
def i₀ : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩

/-- The exchange matrix of the seed of type `A₁`. -/
theorem seedA₁_B : seedA₁.B = bA₁ := rfl

/-- The compatibility matrix of the seed of type `A₁`. -/
theorem seedA₁_Λ : seedA₁.Λ = Λ₂ := rfl

/-- In the seed of type `A₁` the two variables multiply to `q ^ (1 / 2)` times the monomial of
the sum of the two basis vectors. -/
theorem seedA₁_M_mul :
    seedA₁.M (Pi.single 0 1) * seedA₁.M (Pi.single 1 1) =
      qHalf • seedA₁.M (Pi.single 0 1 + Pi.single 1 1) := by
  have h : (Pi.single 0 1 : Fin 2 → ℤ) ⬝ᵥ seedA₁.Λ *ᵥ Pi.single 1 1 = 1 := by decide
  rw [seedA₁.M_mul, h, zpow_one]

/-- In the seed of type `A₁` the two variables `q`-commute: `X₀ * X₁ = q • (X₁ * X₀)`, where
`q` is the square of `q ^ (1 / 2)`. -/
theorem seedA₁_M_comm :
    seedA₁.M (Pi.single 0 1) * seedA₁.M (Pi.single 1 1) =
      qHalf ^ (2 : ℤ) • (seedA₁.M (Pi.single 1 1) * seedA₁.M (Pi.single 0 1)) := by
  rw [M_single_mul_comm]
  congr 1

/-- The two variables of the seed of type `A₁` do not commute. -/
theorem seedA₁_not_commute :
    ¬ Commute (seedA₁.M (Pi.single 0 1)) (seedA₁.M (Pi.single 1 1)) := by
  intro h
  have h1 := seedA₁_M_comm
  rw [h.eq, seedA₁.M_mul_M, smul_smul, ← zpow_add] at h1
  have h2 := zpow_eq_of_smul_M_eq qHalf_zpow_eq_one seedA₁ h1
  omega

/-- The principal part of the exchange matrix of the seed of type `A₁` is zero. -/
theorem seedA₁_principalPart : principalPart seedA₁.B = 0 := by
  decide

/-- The principal part of the exchange matrix of the seed of type `A₂` has the entry `-1` in
the row `0` and the column `1`. -/
theorem seedA₂_principalPart :
    principalPart seedA₂.B ⟨0, Finset.mem_univ 0⟩ ⟨1, Finset.mem_univ 1⟩ = -1 := by
  decide

/-- A non-example for the sign: the exchange matrix of type `A₁` with one frozen index and the
opposite of the standard symplectic form are the matrices of no quantum seed, in any skew field
over any ring; the product of the two matrices has the entry `-1` on the diagonal. -/
theorem not_exists_seed_bA₁_neg_Λ₂ (S : QuantumSeed v F ({0} : Finset (Fin 2))) :
    ¬ (S.B = bA₁ ∧ S.Λ = -Λ₂) := by
  rintro ⟨hB, hΛ⟩
  have h := Λ_mul_B_apply_self_pos S i₀
  rw [hB, hΛ] at h
  have h' : (-Λ₂ * bA₁) (i₀ : Fin 2) i₀ = -1 := by decide
  omega

/-- A non-example: the Markov quiver, which is the exchange matrix of a triangulation of the
once-punctured torus, has rank two on three indices, so it is the exchange matrix of no quantum
seed without frozen indices. -/
theorem not_exists_seed_markov (S : QuantumSeed v F (Finset.univ : Finset (Fin 3))) :
    S.B ≠ Matrix.of fun (i : Fin 3) (j : (Finset.univ : Finset (Fin 3))) =>
      ExchangeMatrixSanity.markov i j := by
  intro h
  have h1 : S.B *ᵥ (fun _ => 1) = S.B *ᵥ 0 := by
    rw [h, mulVec_zero]
    decide
  have h2 := congrFun (B_mulVec_injective S h1) ⟨0, Finset.mem_univ 0⟩
  simp at h2

/-- The orientation matrix of the square cut by a diagonal: the diagonal is the index `0`, the
sides `1, 2` lie on one triangle and the sides `3, 4` on the other. -/
def ΛSquare : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -1, 1, -1, 1; 1, 0, -1, 0, 1; -1, 1, 0, -1, 0; 1, 0, 1, 0, -1; -1, -1, 0, 1, 0]

/-- The exchange matrix of the square cut by a diagonal: one column, for the diagonal, whose
entries at the four sides alternate in sign around the square. -/
def bSquare : Matrix (Fin 5) (({0} : Finset (Fin 5))) ℤ :=
  Matrix.of fun i _ => ![0, -1, 1, -1, 1] i

/-- The orientation matrix of the square is skew-symmetric. -/
theorem ΛSquare_skew (i j : Fin 5) : ΛSquare i j = -ΛSquare j i :=
  congrFun (congrFun (show ΛSquareᵀ = -ΛSquare by decide) j) i

/-- The compatibility condition of the square, with the diagonal matrix `4`. -/
theorem ΛSquare_mul_bSquare :
    ΛSquare * bSquare = Matrix.diagonal (fun _ : Fin 5 => (4 : ℤ)) *
      Matrix.of fun (i : Fin 5) (j : ({0} : Finset (Fin 5))) => if i = j then (1 : ℤ) else 0 := by
  decide

/-- The quantum seed of the square cut by a diagonal over `ℤ[q ^ (± 1 / 2)]`, in the standard
model: the diagonal is exchangeable and the four sides are frozen. -/
noncomputable def seedSquare : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form ΛSquare))
    ({0} : Finset (Fin 5)) :=
  standardSeed qHalf bSquare ΛSquare (by decide) ΛSquare_skew
    ⟨fun _ => 4, fun _ => by norm_num, ΛSquare_mul_bSquare⟩

/-- The exchangeable index of the seed of the square: its diagonal. -/
def d₀ : ({0} : Finset (Fin 5)) := ⟨0, Finset.mem_singleton_self 0⟩

/-! ### Reorderings -/

/-- The only reordering of a seed by the identity permutation is the seed itself. -/
theorem isReordering_one_iff {S S' : QuantumSeed v F ex} : S.IsReordering 1 S' ↔ S' = S :=
  QuantumSeed.isReordering_one_iff

/-- Every seed has a reordering by each permutation of the indices that maps the exchangeable
indices to themselves. -/
theorem exists_isReordering (S : QuantumSeed v F ex) (σ : Equiv.Perm ι)
    (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex) : ∃ S' : QuantumSeed v F ex, QuantumSeed.IsReordering σ S S' :=
  ⟨S.reorder σ hσ, S.isReordering_reorder σ hσ⟩

/-- The reordering of a seed by a permutation is unique. -/
theorem isReordering_unique {σ : Equiv.Perm ι} {S S₁ S₂ : QuantumSeed v F ex}
    (h₁ : S.IsReordering σ S₁) (h₂ : S.IsReordering σ S₂) : S₁ = S₂ :=
  h₁.eq_reorder.trans h₂.eq_reorder.symm

/-- When `v` is not a root of unity, a seed is a reordering of another one as soon as its exchange
matrix and its toric frame are the reordered ones: the toric frame determines the compatibility
matrix. -/
theorem isReordering_of_M_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {σ : Equiv.Perm ι}
    {S S' : QuantumSeed v F ex} (hσ : ∀ j, σ j ∈ ex ↔ j ∈ ex)
    (hB : ∀ (j : ι) (l l' : ex), (l' : ι) = σ l → S'.B (σ j) l' = S.B j l)
    (hM : ∀ α : ι → ℤ, S'.M α = S.M (α ∘ σ)) : S.IsReordering σ S' :=
  QuantumSeed.isReordering_of_M_eq hv hσ hB hM

/-- A reordering of a seed has the same monomials. -/
theorem range_M_eq_of_isReordering {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : QuantumSeed.IsReordering σ S S') : Set.range S'.M = Set.range S.M := by
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α ∘ σ, (h.2.2.2 α).symm⟩
  · rintro ⟨α, rfl⟩
    refine ⟨α ∘ σ.symm, ?_⟩
    rw [h.2.2.2]
    congr 1
    funext j
    simp

/-- Seeds with the same monomials have the same based quantum torus. -/
theorem torus_eq_of_range_M {S S' : QuantumSeed v F ex} (h : Set.range S'.M = Set.range S.M) :
    S'.torus = S.torus := by
  apply Subalgebra.toSubmodule_injective
  change Submodule.span k (Set.range S'.M) = Submodule.span k (Set.range S.M)
  rw [h]

/-! ### Mutations -/

/-- The principal part of the exchange matrix of a mutated seed is the mutation of the
principal part. -/
theorem isMutation_principalPart {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') :
    principalPart S'.B = matrixMutation id (principalPart S.B) i := by
  rw [h.1]
  exact ExchangeMatrixSanity.principalPart_matrixMutation S.B i

/-- A mutation reverses the sign of the column of the mutated index. -/
theorem isMutation_B_col {i : ex} {S S' : QuantumSeed v F ex} (h : S.IsMutation i S') (j : ι) :
    S'.B j i = -S.B j i := by
  rw [h.1]
  simp [matrixMutation]

/-- A mutation does not change the variables at the other indices. -/
theorem isMutation_M_single_of_ne {i : ex} {S S' : QuantumSeed v F ex} (h : S.IsMutation i S')
    (j : ι) (hj : j ≠ i) : S'.M (Pi.single j 1) = S.M (Pi.single j 1) :=
  h.2.2.1 _ (Pi.single_eq_of_ne (fun h' => hj h'.symm) 1)

/-- The quantum exchange relation in product form: the product of the old and the new variable
at the mutated index is a sum of two monomials in the other variables, each with a power of
`v`. -/
theorem isMutation_exchange_relation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') :
    S.M (Pi.single (i : ι) 1) * S'.M (Pi.single (i : ι) 1) =
      v ^ (∑ j, S.Λ i j * max (S.B j i) 0) • S.M (fun j => max (S.B j i) 0) +
        v ^ (∑ j, S.Λ i j * max (-S.B j i) 0) • S.M (fun j => max (-S.B j i) 0) := by
  have key : ∀ β : ι → ℤ, S.M (Pi.single (i : ι) 1) *
      S.M (fun j => β j - (Pi.single (i : ι) 1 : ι → ℤ) j) =
        v ^ (∑ j, S.Λ i j * β j) • S.M β := by
    intro β
    have h1 : (fun j => β j - (Pi.single (i : ι) 1 : ι → ℤ) j) = β - Pi.single (i : ι) 1 := rfl
    rw [h1, S.M_mul_M, S.form_sub_right, S.form_self, sub_zero, add_sub_cancel]
    congr 2
    rw [QuantumSeed.form, single_one_dotProduct]
    rfl
  rw [h.2.2.2, mul_add, key, key]

/-- No seed is a mutation of itself. -/
theorem not_isMutation_self (i : ex) (S : QuantumSeed v F ex) : ¬ S.IsMutation i S := by
  intro h
  obtain ⟨j, hj⟩ := B_col_ne_zero S i
  have h1 := isMutation_B_col h j
  omega

/-- A sum of two monomials of a seed is not a monomial of the seed. -/
theorem M_add_M_not_mem_range (S : QuantumSeed v F ex) (p m : ι → ℤ) :
    S.M p + S.M m ∉ Set.range S.M := by
  have : Nontrivial k := (algebraMap k F).domain_nontrivial
  rintro ⟨γ, hγ⟩
  by_cases hp : γ = p
  · rw [hp] at hγ
    exact S.M_ne_zero m (by simpa using hγ.symm)
  by_cases hm : γ = m
  · rw [hm] at hγ
    exact S.M_ne_zero p (by simpa using hγ.symm)
  have hx : γ ∉ ({p, m} : Set (ι → ℤ)) := by
    rintro (h | h)
    · exact hp h
    · exact hm h
  refine S.M_linearIndependent.notMem_span_image hx ?_
  rw [hγ]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨p, Set.mem_insert _ _, rfl⟩)
    (Submodule.subset_span ⟨m, Set.mem_insert_of_mem _ rfl, rfl⟩)

/-- A mutation is not a reordering: the new variable at the mutated index is a sum of two
monomials of the old seed, hence not one of its monomials, whereas a reordering has the same
monomials. -/
theorem not_isReordering_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') (σ : Equiv.Perm ι) : ¬ QuantumSeed.IsReordering σ S S' := by
  intro hσ
  have h1 : S'.M (Pi.single (i : ι) 1) ∈ Set.range S.M := by
    rw [← range_M_eq_of_isReordering hσ]
    exact ⟨_, rfl⟩
  rw [h.2.2.2] at h1
  exact M_add_M_not_mem_range S _ _ h1

/-- The matrix `E` of a mutation fixes the basis vectors other than the one of the mutated
index. -/
theorem mutationE_mulVec_single_of_ne (B : Matrix ι ex ℤ) (i : ex) (j : ι) (hj : j ≠ i) :
    QuantumSeed.mutationE B i *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [mulVec_single_one]
  funext l
  simp [QuantumSeed.mutationE, hj, Pi.single_apply]

/-- The matrix `E` of a mutation sends the basis vector of the mutated index to the first
exponent vector of the exchange relation. -/
theorem mutationE_mulVec_single_self (B : Matrix ι ex ℤ) (i : ex) (hB : B i i = 0) :
    QuantumSeed.mutationE B i *ᵥ Pi.single (i : ι) 1 =
      fun j => max (B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j := by
  rw [mulVec_single_one]
  funext l
  by_cases hl : l = i
  · simp [QuantumSeed.mutationE, hl, hB]
  · simp [QuantumSeed.mutationE, hl]

/-- The entries of `Eᵀ * Λ * E` are the values of the form of `Λ` on the columns of `E`. -/
theorem transpose_mul_mul_apply (E Λ : Matrix ι ι ℤ) (j l : ι) :
    (Eᵀ * Λ * E) j l = (E *ᵥ Pi.single j 1) ⬝ᵥ Λ *ᵥ (E *ᵥ Pi.single l 1) := by
  rw [mulVec_single_one, mulVec_single_one, Matrix.mul_assoc, mul_apply]
  simp [dotProduct, mulVec, mul_apply]

/-- When `v` is not a root of unity, the compatibility matrix of a mutated seed is forced by its
toric frame: if the monomials of `S'` agree with those of `S` on the vectors vanishing at `i` and
the new variable is given by the quantum exchange relation, then the compatibility matrix of `S'`
is `Eᵀ * Λ * E`. -/
theorem mutation_Λ_eq (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {i : ex} {S S' : QuantumSeed v F ex}
    (h3 : ∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α)
    (h4 : S'.M (Pi.single (i : ι) 1) =
      S.M (fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) +
        S.M (fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j)) :
    S'.Λ = (QuantumSeed.mutationE S.B i)ᵀ * S.Λ * QuantumSeed.mutationE S.B i := by
  set ap : ι → ℤ := fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j with hap
  set am : ι → ℤ := fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j with ham
  have hne : ap ≠ am := by
    intro h
    obtain ⟨j, hj⟩ := B_col_ne_zero S i
    have h1 := congrFun h j
    simp only [hap, ham] at h1
    have h' : max (S.B j i) 0 = max (-S.B j i) 0 := by linarith
    rcases le_total (S.B j i) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)] at h'
      exact hj (by linarith)
    · rw [max_eq_left h0, max_eq_right (by linarith)] at h'
      exact hj h'
  have hsingle : ∀ j : ι, j ≠ i → (Pi.single j 1 : ι → ℤ) i = 0 := fun j hj =>
    Pi.single_eq_of_ne (fun h => hj h.symm) 1
  have key1 : ∀ j l : ι, j ≠ i → l ≠ i → S'.Λ j l = S.Λ j l := by
    intro j l hj hl
    have e1 := S'.M_mul (Pi.single j 1) (Pi.single l 1)
    have e2 := S.M_mul (Pi.single j 1) (Pi.single l 1)
    rw [h3 _ (hsingle j hj), h3 _ (hsingle l hl),
      h3 _ (by rw [Pi.add_apply, hsingle j hj, hsingle l hl, add_zero]), e2] at e1
    simp only [mulVec_single_one, single_one_dotProduct, col_apply] at e1
    exact (zpow_eq_of_smul_M_eq hv S e1).symm
  have key2 : ∀ j : ι, j ≠ i → S'.Λ j i = (Pi.single j 1) ⬝ᵥ S.Λ *ᵥ ap := by
    intro j hj
    have e1 := S'.M_comm (Pi.single j 1) (Pi.single (i : ι) 1)
    rw [h3 _ (hsingle j hj), h4, mul_add, add_mul, smul_add, S.M_comm (Pi.single j 1) ap,
      S.M_comm (Pi.single j 1) am, S.M_mul_M ap, S.M_mul_M am] at e1
    simp only [smul_smul, ← zpow_add] at e1
    simp only [Units.smul_def] at e1
    have e2 : (((v ^ (2 * S.form (Pi.single j 1) ap + S.form ap (Pi.single j 1)) : kˣ) : k) -
          ((v ^ (2 * S'.form (Pi.single j 1) (Pi.single (i : ι) 1) +
            S.form ap (Pi.single j 1)) : kˣ) : k)) • S.M (ap + Pi.single j 1) +
        (((v ^ (2 * S.form (Pi.single j 1) am + S.form am (Pi.single j 1)) : kˣ) : k) -
          ((v ^ (2 * S'.form (Pi.single j 1) (Pi.single (i : ι) 1) +
            S.form am (Pi.single j 1)) : kˣ) : k)) • S.M (am + Pi.single j 1) = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, e1, sub_self]
    have e3 := (pair_eq_zero S (fun h => hne (add_right_cancel h)) e2).1
    have e4 := Units.ext (sub_eq_zero.mp e3)
    have e5 : v ^ (2 * S.form (Pi.single j 1) ap - 2 * S'.form (Pi.single j 1)
        (Pi.single (i : ι) 1)) = 1 := by
      have : 2 * S.form (Pi.single j 1) ap - 2 * S'.form (Pi.single j 1) (Pi.single (i : ι) 1) =
          (2 * S.form (Pi.single j 1) ap + S.form ap (Pi.single j 1)) -
            (2 * S'.form (Pi.single j 1) (Pi.single (i : ι) 1) + S.form ap (Pi.single j 1)) := by
        ring
      rw [this, zpow_sub, e4, mul_inv_cancel]
    have e6 := hv _ e5
    have e7 : S'.form (Pi.single j 1) (Pi.single (i : ι) 1) = S'.Λ j i := by
      simp [QuantumSeed.form]
    rw [← e7]
    change _ = S.form (Pi.single j 1) ap
    omega
  ext j l
  rw [transpose_mul_mul_apply]
  by_cases hj : j = i <;> by_cases hl : l = i
  · subst hj hl
    rw [mutationE_mulVec_single_self _ _ (B_self S i)]
    have h1 := S'.Λ_skew (i : ι) (i : ι)
    have h2 := S.form_self ap
    simp only [QuantumSeed.form] at h2
    rw [h2]
    omega
  · subst hj
    rw [mutationE_mulVec_single_self _ _ (B_self S i), mutationE_mulVec_single_of_ne _ _ _ hl,
      S'.Λ_skew, key2 l hl]
    exact (S.form_skew ap (Pi.single l 1)).symm
  · subst hl
    rw [mutationE_mulVec_single_self _ _ (B_self S i), mutationE_mulVec_single_of_ne _ _ _ hj]
    exact key2 j hj
  · rw [mutationE_mulVec_single_of_ne _ _ _ hj, mutationE_mulVec_single_of_ne _ _ _ hl,
      key1 j l hj hl]
    simp

/-- When `v` is not a root of unity, a seed is the mutation of another one exactly when the
three conditions of Muller and of Berenstein and Zelevinsky hold: the exchange matrix is
mutated, the monomials of the vectors vanishing at the mutated index are unchanged, and the new
variable is given by the quantum exchange relation. The rule for the compatibility matrix is
then a consequence. -/
theorem isMutation_iff (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) (i : ex) (S S' : QuantumSeed v F ex) :
    S.IsMutation i S' ↔
      S'.B = matrixMutation (fun j : ex => (j : ι)) S.B i ∧
      (∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α) ∧
      S'.M (Pi.single (i : ι) 1) =
        S.M (fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) +
          S.M (fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) :=
  ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.1, mutation_Λ_eq hv h.2.1 h.2.2, h.2.1, h.2.2⟩⟩

/-- The mutation of the seed of type `A₁` has the opposite exchange matrix. -/
theorem seedA₁_mutation_B {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))} (h : seedA₁.IsMutation i₀ S') : S'.B = -bA₁ := by
  rw [h.1, seedA₁_B]
  decide

/-- The mutation of the seed of type `A₁` has the opposite compatibility matrix. -/
theorem seedA₁_mutation_Λ {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))} (h : seedA₁.IsMutation i₀ S') : S'.Λ = -Λ₂ := by
  rw [h.2.1, seedA₁_B, seedA₁_Λ]
  decide

/-- The exchange relation of type `A₁` with one frozen variable `X₁`: the product of the
variable `X₀` and its mutation is `q ^ (1 / 2) • X₁ + 1`. -/
theorem seedA₁_exchange_relation {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))} (h : seedA₁.IsMutation i₀ S') :
    seedA₁.M (Pi.single 0 1) * S'.M (Pi.single 0 1) = qHalf • seedA₁.M (Pi.single 1 1) + 1 := by
  have h1 := isMutation_exchange_relation h
  have h2 : (fun j => max (seedA₁.B j i₀) 0) = (Pi.single 1 1 : Fin 2 → ℤ) := by decide
  have h3 : (fun j => max (-seedA₁.B j i₀) 0) = (0 : Fin 2 → ℤ) := by decide
  have h4 : (∑ j, seedA₁.Λ (i₀ : Fin 2) j * max (seedA₁.B j i₀) 0) = 1 := by decide
  have h5 : (∑ j, seedA₁.Λ (i₀ : Fin 2) j * max (-seedA₁.B j i₀) 0) = 0 := by decide
  rw [h2, h3, h4, h5, zpow_one, zpow_zero, one_smul, seedA₁.M_zero] at h1
  exact h1

/-- The mutation of the seed of the square at its diagonal reverses the sign of the exchange
matrix. -/
theorem seedSquare_mutation_B {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form ΛSquare))
    ({0} : Finset (Fin 5))} (h : seedSquare.IsMutation d₀ S') : S'.B = -bSquare := by
  rw [h.1]
  decide

/-- The mutation of the seed of the square at its diagonal reverses the sign of the row and of
the column of the diagonal in the compatibility matrix, as for the orientation matrix of the
square cut by the other diagonal. -/
theorem seedSquare_mutation_Λ {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form ΛSquare))
    ({0} : Finset (Fin 5))} (h : seedSquare.IsMutation d₀ S') :
    S'.Λ =
      !![0, 1, -1, 1, -1; -1, 0, -1, 0, 1; 1, 1, 0, -1, 0; -1, 0, 1, 0, -1; 1, -1, 0, 1, 0] := by
  rw [h.2.1]
  decide

/-- The quantum Ptolemy relation in the seed of the square: the product of the diagonal and its
mutation, the other diagonal, is `q` times the product of two opposite sides plus `q⁻¹` times
the product of the two other sides, where `q` is the square of `q ^ (1 / 2)`. -/
theorem seedSquare_exchange_relation {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form ΛSquare))
    ({0} : Finset (Fin 5))} (h : seedSquare.IsMutation d₀ S') :
    seedSquare.M (Pi.single 0 1) * S'.M (Pi.single 0 1) =
      qHalf ^ (2 : ℤ) • (seedSquare.M (Pi.single 2 1) * seedSquare.M (Pi.single 4 1)) +
        qHalf ^ (-2 : ℤ) • (seedSquare.M (Pi.single 1 1) * seedSquare.M (Pi.single 3 1)) := by
  have h1 := isMutation_exchange_relation h
  have h2 : (fun j => max (seedSquare.B j d₀) 0) =
      (Pi.single 2 1 + Pi.single 4 1 : Fin 5 → ℤ) := by decide
  have h3 : (fun j => max (-seedSquare.B j d₀) 0) =
      (Pi.single 1 1 + Pi.single 3 1 : Fin 5 → ℤ) := by decide
  have h4 : (∑ j, seedSquare.Λ (d₀ : Fin 5) j * max (seedSquare.B j d₀) 0) = 2 := by decide
  have h5 : (∑ j, seedSquare.Λ (d₀ : Fin 5) j * max (-seedSquare.B j d₀) 0) = -2 := by decide
  have h6 : (Pi.single 2 1 : Fin 5 → ℤ) ⬝ᵥ seedSquare.Λ *ᵥ Pi.single 4 1 = 0 := by decide
  have h7 : (Pi.single 1 1 : Fin 5 → ℤ) ⬝ᵥ seedSquare.Λ *ᵥ Pi.single 3 1 = 0 := by decide
  rw [h2, h3, h4, h5] at h1
  rw [seedSquare.M_mul, seedSquare.M_mul, h6, h7, zpow_zero, one_smul, one_smul]
  exact h1

/-- Every seed can be mutated at every exchangeable index. -/
theorem exists_isMutation (S : QuantumSeed v F ex) (i : ex) : ∃ S', S.IsMutation i S' :=
  S.exists_isMutation i

/-- The seed of type `A₁` has a mutation at its exchangeable index; the mutation has the
opposite exchange matrix and the opposite compatibility matrix, and the product of the variable
`X₀` with its mutation is `q ^ (1 / 2) • X₁ + 1`. -/
theorem seedA₁_exists_isMutation :
    ∃ S' : QuantumSeed qHalf
      (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
      ({0} : Finset (Fin 2)), seedA₁.IsMutation i₀ S' ∧ S'.B = -bA₁ ∧ S'.Λ = -Λ₂ ∧
        seedA₁.M (Pi.single 0 1) * S'.M (Pi.single 0 1) =
          qHalf • seedA₁.M (Pi.single 1 1) + 1 := by
  obtain ⟨S', h⟩ := seedA₁.exists_isMutation i₀
  exact ⟨S', h, seedA₁_mutation_B h, seedA₁_mutation_Λ h, seedA₁_exchange_relation h⟩

/-- The seed of the square has a mutation at its diagonal, the flip of the diagonal: it reverses
the sign of the exchange matrix and of the row and the column of the diagonal in the
compatibility matrix, and satisfies the quantum Ptolemy relation. -/
theorem seedSquare_exists_isMutation :
    ∃ S' : QuantumSeed qHalf
      (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form ΛSquare))
      ({0} : Finset (Fin 5)), seedSquare.IsMutation d₀ S' ∧ S'.B = -bSquare ∧
        S'.Λ =
          !![0, 1, -1, 1, -1; -1, 0, -1, 0, 1; 1, 1, 0, -1, 0; -1, 0, 1, 0, -1; 1, -1, 0, 1, 0] ∧
        seedSquare.M (Pi.single 0 1) * S'.M (Pi.single 0 1) =
          qHalf ^ (2 : ℤ) • (seedSquare.M (Pi.single 2 1) * seedSquare.M (Pi.single 4 1)) +
            qHalf ^ (-2 : ℤ) • (seedSquare.M (Pi.single 1 1) * seedSquare.M (Pi.single 3 1)) := by
  obtain ⟨S', h⟩ := seedSquare.exists_isMutation d₀
  exact ⟨S', h, seedSquare_mutation_B h, seedSquare_mutation_Λ h, seedSquare_exchange_relation h⟩

/-- The mutation of a seed at an exchangeable index is unique. -/
theorem isMutation_unique {i : ex} {S S' S'' : QuantumSeed v F ex} (h : S.IsMutation i S')
    (h' : S.IsMutation i S'') : S' = S'' :=
  h.unique h'

/-- Mutation at an exchangeable index is an involution: if `S'` is the mutation of `S` at `i`,
then `S` is the mutation of `S'` at `i`. -/
theorem isMutation_symm {i : ex} {S S' : QuantumSeed v F ex} (h : S.IsMutation i S') :
    S'.IsMutation i S :=
  h.symm

/-- Mutations at two exchangeable indices commute when the entry of the exchange matrix at these
indices vanishes: mutating at `i` and then at `j`, or at `j` and then at `i`, gives the same
seed. -/
theorem isMutation_comm {i j : ex} {S S₁ S₂ S₁₂ S₂₁ : QuantumSeed v F ex} (hij : S.B i j = 0)
    (h₁ : S.IsMutation i S₁) (h₁₂ : S₁.IsMutation j S₁₂) (h₂ : S.IsMutation j S₂)
    (h₂₁ : S₂.IsMutation i S₂₁) : S₁₂ = S₂₁ :=
  QuantumSeed.IsMutation.comm hij h₁ h₁₂ h₂ h₂₁

/-- The compatibility matrix of the mutated seed does not depend on the sign in the matrix `E`
of Berenstein and Zelevinsky: the matrix with `max (-B j i) 0` in place of `max (B j i) 0` in
the column of `i`, which is the matrix `E` of the opposite exchange matrix, gives the same
compatibility matrix. -/
theorem isMutation_Λ_neg {i : ex} {S S' : QuantumSeed v F ex} (h : S.IsMutation i S') :
    S'.Λ = (QuantumSeed.mutationE (-S.B) i)ᵀ * S.Λ * QuantumSeed.mutationE (-S.B) i := by
  rw [S.mutationE_neg_transpose_mul_mul i]
  exact h.2.1

/-- If `c * (M p + M m) = 1` in the based quantum torus and the additive degree `d` is smaller at
`p` than at `m`, then all exponents of `c` have degree at least `-d p`. -/
theorem mem_Mspan_of_mul_add_eq_one (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) {p m : ι → ℤ} (hpm : d p < d m) {c : F}
    (hc : c ∈ S.Mspan Set.univ) (h : c * (S.M p + S.M m) = 1) :
    c ∈ S.Mspan {α | -d p ≤ d α} := by
  have hd0 : d 0 = 0 := by
    have := hd 0 0
    rw [add_zero] at this
    omega
  have hdneg : d (-p) = -d p := by
    have := hd p (-p)
    rw [add_neg_cancel, hd0] at this
    omega
  have hpp : S.M p * S.M (-p) = 1 := by
    rw [S.M_neg, mul_inv_cancel₀ (S.M_ne_zero p)]
  have hV : S.M (-p) * (S.M p + S.M m) = 1 + v ^ S.form (-p) m • S.M (-p + m) := by
    rw [mul_add, S.M_mul_M (-p) m, S.M_neg p, inv_mul_cancel₀ (S.M_ne_zero p)]
  have h1 : c * S.M p * (1 + v ^ S.form (-p) m • S.M (-p + m)) = 1 := by
    rw [← hV, mul_assoc, ← mul_assoc (S.M p), hpp, one_mul, h]
  have hone : (1 : F) ∈ S.Mspan {α | d α = 0} := by
    rw [← S.M_zero]
    exact S.M_mem_Mspan hd0
  have hM : v ^ S.form (-p) m • S.M (-p + m) ∈ S.Mspan {α | 1 ≤ d α} := by
    refine Submodule.smul_mem _ _ (S.M_mem_Mspan ?_)
    change 1 ≤ d (-p + m)
    rw [hd, hdneg]
    omega
  have hsub0 : {α : ι → ℤ | d α = 0} ⊆ {α | 0 ≤ d α} := by
    intro α hα
    change 0 ≤ d α
    have : d α = 0 := hα
    omega
  have hsub1 : {α : ι → ℤ | 1 ≤ d α} ⊆ {α | 0 ≤ d α} := by
    intro α hα
    change 0 ≤ d α
    have : 1 ≤ d α := hα
    omega
  have hV0 : 1 + v ^ S.form (-p) m • S.M (-p + m) ∈ S.Mspan {α | 0 ≤ d α} :=
    Submodule.add_mem _ (S.Mspan_mono hsub0 hone) (S.Mspan_mono hsub1 hM)
  have hV1 : 1 + v ^ S.form (-p) m • S.M (-p + m) ∉ S.Mspan {α | 1 ≤ d α} := by
    intro hmem
    have h2 : (1 : F) ∈ S.Mspan {α | 1 ≤ d α} := by
      have := Submodule.sub_mem _ hmem hM
      rwa [add_sub_cancel_right] at this
    have hdisj : Disjoint {α : ι → ℤ | d α = 0} {α | 1 ≤ d α} := by
      rw [Set.disjoint_left]
      intro α h0 h1
      simp only [Set.mem_ofPred_eq] at h0 h1
      omega
    exact one_ne_zero (S.Mspan_disjoint hdisj hone h2)
  have hcp : c * S.M p ∈ S.Mspan Set.univ :=
    S.mul_mem_Mspan_of hc (S.M_mem_Mspan (Set.mem_univ p)) fun _ _ _ _ => Set.mem_univ _
  have h3 : c * S.M p ∈ S.Mspan {α | 0 ≤ d α} := by
    refine S.mem_Mspan_le_of_mul_mem d hd hcp hV0 hV1 ?_
    rw [h1]
    exact S.Mspan_mono hsub0 hone
  have h4 : c = c * S.M p * S.M (-p) := by
    rw [mul_assoc, hpp, mul_one]
  rw [h4]
  refine S.mul_mem_Mspan_of h3 (S.M_mem_Mspan (Set.mem_singleton (-p))) ?_
  intro α hα β hβ
  rw [Set.mem_singleton_iff] at hβ
  subst hβ
  change -d p ≤ d (α + -p)
  rw [hd, hdneg]
  have : 0 ≤ d α := hα
  omega

/-- A sum of two distinct monomials of a seed has no inverse in the based quantum torus: the
units of a quantum torus are its monomials. -/
theorem inv_add_not_mem_torus (S : QuantumSeed v F ex) {p m : ι → ℤ} (hne : p ≠ m) :
    (S.M p + S.M m)⁻¹ ∉ S.torus := by
  intro hmem
  rw [S.mem_torus_iff] at hmem
  have hV : S.M p + S.M m ≠ 0 := by
    intro h0
    have h1 : (1 : k) • S.M p + (1 : k) • S.M m = 0 := by rwa [one_smul, one_smul]
    have h2 := (pair_eq_zero S hne h1).1
    have : Nontrivial k := (algebraMap k F).domain_nontrivial
    exact one_ne_zero h2
  have hc : (S.M p + S.M m)⁻¹ * (S.M p + S.M m) = 1 := inv_mul_cancel₀ hV
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have key : ∀ p m : ι → ℤ, p j < m j → ∀ c : F, c ∈ S.Mspan Set.univ →
      c * (S.M p + S.M m) = 1 → False := by
    intro p m hlt c hc hcV
    have h1 := mem_Mspan_of_mul_add_eq_one S (fun α => α j) (fun _ _ => rfl) hlt hc hcV
    have h2 := mem_Mspan_of_mul_add_eq_one S (fun α => -α j) (fun α β => by simp; ring)
      (p := m) (m := p) (by simpa using hlt) hc (by rwa [add_comm])
    have hdisj : Disjoint {α : ι → ℤ | -p j ≤ α j} {α | - -m j ≤ -α j} := by
      rw [Set.disjoint_left]
      intro α h0 h1
      simp only [Set.mem_ofPred_eq] at h0 h1
      omega
    have h0 : c = 0 := S.Mspan_disjoint hdisj h1 h2
    rw [h0, zero_mul] at hcV
    exact zero_ne_one hcV
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact key p m hlt _ hmem hc
  · exact key m p hgt _ hmem (by rwa [add_comm (S.M m) (S.M p)])

/-- The inverse of an exchangeable variable of a seed is not a Laurent polynomial in the
variables of the seed mutated at that index. -/
theorem inv_M_single_not_mem_torus_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : (S.M (Pi.single (i : ι) 1))⁻¹ ∉ S'.torus := by
  have h1 : S.M (Pi.single (i : ι) 1) = S'.exch i := h.symm.2.2.2
  rw [h1]
  exact inv_add_not_mem_torus S' (S'.ePlus_ne_eMinus i)

/-! ### Mutation equivalence -/

/-- Mutation equivalence is reflexive. -/
theorem mutationEquiv_refl (S : QuantumSeed v F ex) : S.MutationEquiv S :=
  Relation.EqvGen.refl S

/-- Mutation equivalence is symmetric. -/
theorem mutationEquiv_symm {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S') :
    S'.MutationEquiv S :=
  Relation.EqvGen.symm _ _ h

/-- Mutation equivalence is transitive. -/
theorem mutationEquiv_trans {S S' S'' : QuantumSeed v F ex} (h : S.MutationEquiv S')
    (h' : S'.MutationEquiv S'') : S.MutationEquiv S'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A mutation of a seed is mutation equivalent to it. -/
theorem mutationEquiv_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : S.MutationEquiv S' :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨i, h⟩)

/-- A reordering of a seed is mutation equivalent to it. -/
theorem mutationEquiv_of_isReordering {σ : Equiv.Perm ι} {S S' : QuantumSeed v F ex}
    (h : QuantumSeed.IsReordering σ S S') : S.MutationEquiv S' :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨σ, h⟩)

/-- A chain through an actual mutation: every seed with an exchangeable index is mutation
equivalent to a seed that is not a reordering of it, namely its mutation at that index. -/
theorem exists_mutationEquiv_not_isReordering (S : QuantumSeed v F ex) (i : ex) :
    ∃ S' : QuantumSeed v F ex, S.MutationEquiv S' ∧
      ∀ σ : Equiv.Perm ι, ¬ QuantumSeed.IsReordering σ S S' := by
  obtain ⟨S', h⟩ := S.exists_isMutation i
  exact ⟨S', mutationEquiv_of_isMutation h, not_isReordering_of_isMutation h⟩

/-- A property of pairs of seeds that is an equivalence relation and holds for every mutation and
for every reordering holds for all mutation equivalent seeds. -/
theorem mutationEquiv_induction {P : QuantumSeed v F ex → QuantumSeed v F ex → Prop}
    (hrefl : ∀ S, P S S) (hsymm : ∀ S S', P S S' → P S' S)
    (htrans : ∀ S S' S'', P S S' → P S' S'' → P S S'')
    (hmut : ∀ (i : ex) S S', QuantumSeed.IsMutation i S S' → P S S')
    (hreord : ∀ (σ : Equiv.Perm ι) S S', QuantumSeed.IsReordering σ S S' → P S S')
    {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S') : P S S' := by
  induction h with
  | rel S S' h =>
    rcases h with ⟨i, h⟩ | ⟨σ, h⟩
    · exact hmut i S S' h
    · exact hreord σ S S' h
  | refl S => exact hrefl S
  | symm S S' _ ih => exact hsymm S S' ih
  | trans S S' S'' _ _ ih ih' => exact htrans S S' S'' ih ih'

/-- The frozen variables of a seed: the monomials of the basis vectors at the indices that are
not exchangeable. -/
def frozenVariables (S : QuantumSeed v F ex) : Set F :=
  {x | ∃ j, j ∉ ex ∧ x = S.M (Pi.single j 1)}

/-- Mutation equivalent seeds have the same frozen variables: they are never mutated, and a
reordering permutes them. -/
theorem frozenVariables_eq_of_mutationEquiv {S S' : QuantumSeed v F ex}
    (h : S.MutationEquiv S') : frozenVariables S' = frozenVariables S := by
  refine mutationEquiv_induction (P := fun S S' => frozenVariables S' = frozenVariables S)
    (fun _ => rfl) (fun _ _ h => h.symm) (fun _ _ _ h h' => h'.trans h) ?_ ?_ h
  · intro i S S' h
    have key : ∀ j, j ∉ ex → S'.M (Pi.single j 1) = S.M (Pi.single j 1) := by
      intro j hj
      apply h.2.2.1
      have hne : (i : ι) ≠ j := fun hij => hj (hij ▸ i.2)
      exact Pi.single_eq_of_ne hne 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, key j hj⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, (key j hj).symm⟩
  · intro σ S S' h
    have key : ∀ j, S'.M (Pi.single j 1) = S.M (Pi.single (σ.symm j) 1) := by
      intro j
      rw [h.2.2.2]
      congr 1
      funext l
      by_cases hl : l = σ.symm j
      · subst hl; simp
      · have : σ l ≠ j := fun h' => hl (by rw [← h', Equiv.symm_apply_apply])
        simp [hl, this]
    have hmem : ∀ j, σ.symm j ∈ ex ↔ j ∈ ex := by
      intro j
      have := h.1 (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ.symm j, fun h' => hj ((hmem j).mp h'), key j⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨σ j, fun h' => hj ((h.1 j).mp h'), ?_⟩
      rw [key, Equiv.symm_apply_apply]

/-- The seed with the same matrices and the inverse monomials `α ↦ M (-α)`. -/
def invSeed (S : QuantumSeed v F ex) : QuantumSeed v F ex where
  B := S.B
  Λ := S.Λ
  M := fun α => S.M (-α)
  principal_skew := S.principal_skew
  Λ_skew := S.Λ_skew
  compatible := S.compatible
  M_mul := fun α β => by
    rw [S.M_mul, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, neg_add]
  M_linearIndependent := S.M_linearIndependent.comp _ neg_injective
  M_fractions := by
    have h : Set.range (fun α => S.M (-α)) = Set.range S.M := by
      ext x
      constructor
      · rintro ⟨α, rfl⟩
        exact ⟨-α, rfl⟩
      · rintro ⟨α, rfl⟩
        exact ⟨-α, by simp⟩
    rw [h]
    exact S.M_fractions

/-- A seed with exactly one frozen index is not mutation equivalent to the seed of its inverse
monomials, whose frozen variable is the inverse one. -/
theorem not_mutationEquiv_invSeed (S : QuantumSeed v F ex) (hex : ∃! j, j ∉ ex) :
    ¬ S.MutationEquiv (invSeed S) := by
  intro h
  obtain ⟨j, hj, huniq⟩ := hex
  have h1 := frozenVariables_eq_of_mutationEquiv h
  have h2 : S.M (-Pi.single j 1) ∈ frozenVariables (invSeed S) := ⟨j, hj, rfl⟩
  rw [h1] at h2
  obtain ⟨j', hj', h3⟩ := h2
  rw [huniq j' hj'] at h3
  have h4 := congrFun (M_injective S h3) j
  simp at h4

/-- The seed of type `A₁` is not mutation equivalent to the seed of its inverse monomials. -/
theorem not_mutationEquiv_invSeed_seedA₁ : ¬ seedA₁.MutationEquiv (invSeed seedA₁) :=
  not_mutationEquiv_invSeed seedA₁ ⟨1, by decide, by decide⟩

/-- Mutation equivalence in normal form: a seed is mutation equivalent to `S` exactly when it is a
reordering of a seed obtained from `S` by a finite chain of mutations. -/
theorem mutationEquiv_iff_exists_isReordering (S S'' : QuantumSeed v F ex) :
    S.MutationEquiv S'' ↔ ∃ (S' : QuantumSeed v F ex) (σ : Equiv.Perm ι),
      Relation.ReflTransGen
        (fun S₁ S₂ : QuantumSeed v F ex => ∃ i : ex, S₁.IsMutation i S₂) S S' ∧
        QuantumSeed.IsReordering σ S' S'' :=
  QuantumSeed.mutationEquiv_iff

/-- Being isolated is a property of the mutation class: if the principal part of the exchange
matrix of a seed is zero, so is that of every mutation equivalent seed. -/
theorem principalPart_eq_zero_of_mutationEquiv {S S' : QuantumSeed v F ex}
    (h : S.MutationEquiv S') (h0 : principalPart S.B = 0) : principalPart S'.B = 0 := by
  have h1 := ExchangeMatrixSanity.sameExchangeType_principalPart_of_mutationEquiv h
  rw [h0] at h1
  exact ExchangeMatrixSanity.sameExchangeType_zero_left h1

/-! ### Cluster algebras and upper cluster algebras -/

/-- The monomials of a seed with non-negative exponents at the exchangeable indices lie in its
quantum cluster algebra. -/
theorem M_mem_clusterAlgebra (S : QuantumSeed v F ex) (α : ι → ℤ) (hα : ∀ i ∈ ex, 0 ≤ α i) :
    S.M α ∈ S.clusterAlgebra :=
  Algebra.subset_adjoin ⟨S, mutationEquiv_refl S, α, hα, rfl⟩

/-- The cluster variables of a seed lie in its quantum cluster algebra. -/
theorem M_single_mem_clusterAlgebra (S : QuantumSeed v F ex) (j : ι) :
    S.M (Pi.single j 1) ∈ S.clusterAlgebra := by
  apply M_mem_clusterAlgebra
  intro i _
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The inverses of the frozen variables of a seed lie in its quantum cluster algebra. -/
theorem inv_M_single_mem_clusterAlgebra (S : QuantumSeed v F ex) (j : ι) (hj : j ∉ ex) :
    (S.M (Pi.single j 1))⁻¹ ∈ S.clusterAlgebra := by
  rw [← S.M_neg]
  apply M_mem_clusterAlgebra
  intro i hi
  have h : i ≠ j := fun h => hj (h ▸ hi)
  simp [Pi.single_eq_of_ne h]

/-- The monomials of every mutation equivalent seed, with non-negative exponents at the
exchangeable indices, lie in the quantum cluster algebra. -/
theorem M_mem_clusterAlgebra_of_mutationEquiv {S S' : QuantumSeed v F ex}
    (h : S.MutationEquiv S') (α : ι → ℤ) (hα : ∀ i ∈ ex, 0 ≤ α i) :
    S'.M α ∈ S.clusterAlgebra :=
  Algebra.subset_adjoin ⟨S', h, α, hα, rfl⟩

/-- Mutation equivalent seeds have the same quantum cluster algebra. -/
theorem clusterAlgebra_eq_of_mutationEquiv {S S' : QuantumSeed v F ex}
    (h : S.MutationEquiv S') : S.clusterAlgebra = S'.clusterAlgebra := by
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro x ⟨S'', h'', α, hα, rfl⟩
    exact ⟨S'', mutationEquiv_trans (mutationEquiv_symm h) h'', α, hα, rfl⟩
  · apply Algebra.adjoin_mono
    rintro x ⟨S'', h'', α, hα, rfl⟩
    exact ⟨S'', mutationEquiv_trans h h'', α, hα, rfl⟩

/-- The quantum upper cluster algebra of a seed lies in the based quantum torus of every
mutation equivalent seed. -/
theorem upperClusterAlgebra_le_torus {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S') :
    S.upperClusterAlgebra ≤ S'.torus :=
  iInf_le (fun S'' : {S'' : QuantumSeed v F ex // S.MutationEquiv S''} => S''.1.torus) ⟨S', h⟩

/-- An element lies in the quantum upper cluster algebra exactly when it is a Laurent
polynomial in the variables of every mutation equivalent seed. -/
theorem mem_upperClusterAlgebra_iff (S : QuantumSeed v F ex) (x : F) :
    x ∈ S.upperClusterAlgebra ↔
      ∀ S' : QuantumSeed v F ex, S.MutationEquiv S' →
        x ∈ Submodule.span k (Set.range S'.M) := by
  rw [QuantumSeed.upperClusterAlgebra, Algebra.mem_iInf]
  constructor
  · intro h S' hS'
    exact h ⟨S', hS'⟩
  · rintro h ⟨S', hS'⟩
    exact h S' hS'

/-- Mutation equivalent seeds have the same quantum upper cluster algebra. -/
theorem upperClusterAlgebra_eq_of_mutationEquiv {S S' : QuantumSeed v F ex}
    (h : S.MutationEquiv S') : S.upperClusterAlgebra = S'.upperClusterAlgebra := by
  ext x
  rw [mem_upperClusterAlgebra_iff, mem_upperClusterAlgebra_iff]
  constructor
  · intro hx S'' h''
    exact hx S'' (mutationEquiv_trans h h'')
  · intro hx S'' h''
    exact hx S'' (mutationEquiv_trans (mutationEquiv_symm h) h'')

/-- The quantum cluster algebra is generated by the monomials, with non-negative exponents at
the exchangeable indices, of the seeds obtained by finite chains of mutations alone: reorderings
add no generators. -/
theorem clusterAlgebra_eq_adjoin_mutations (S : QuantumSeed v F ex) :
    S.clusterAlgebra = Algebra.adjoin k {x | ∃ S' : QuantumSeed v F ex,
      Relation.ReflTransGen
        (fun S₁ S₂ : QuantumSeed v F ex => ∃ i : ex, S₁.IsMutation i S₂) S S' ∧
        ∃ α : ι → ℤ, (∀ i ∈ ex, 0 ≤ α i) ∧ x = S'.M α} :=
  S.clusterAlgebra_eq_adjoin_reachable

/-- The quantum cluster algebra is generated by the cluster variables of the mutation equivalent
seeds, the frozen variables among them, together with the inverses of the frozen variables. -/
theorem clusterAlgebra_eq_adjoin_clusterVariables (S : QuantumSeed v F ex) :
    S.clusterAlgebra = Algebra.adjoin k
      ({x | ∃ S' : QuantumSeed v F ex, S.MutationEquiv S' ∧
          ∃ j : ι, x = S'.M (Pi.single j 1)} ∪
        {x | ∃ j : ι, j ∉ ex ∧ x = (S.M (Pi.single j 1))⁻¹}) :=
  S.clusterAlgebra_eq_adjoin_clusterVariables

/-- Every element of the quantum cluster algebra is `a⁻¹ * b`, where `a` is a monomial in the
frozen variables with non-negative exponents and `b` is a polynomial in the cluster variables of
the mutation equivalent seeds. -/
theorem exists_eq_inv_mul_of_mem_clusterAlgebra (S : QuantumSeed v F ex) {x : F}
    (hx : x ∈ S.clusterAlgebra) :
    ∃ α : ι → ℤ, (∀ i ∈ ex, α i = 0) ∧ (∀ i, 0 ≤ α i) ∧
      ∃ b ∈ Algebra.adjoin k {y | ∃ S' : QuantumSeed v F ex, S.MutationEquiv S' ∧
        ∃ j : ι, y = S'.M (Pi.single j 1)}, x = (S.M α)⁻¹ * b :=
  S.exists_eq_inv_mul_of_mem_clusterAlgebra hx

/-- At a sink or a source `i` of the principal part of the exchange matrix with an exchangeable
neighbour `j`, the cluster variables of `i` and `j` generate the unit left ideal of the quantum
cluster algebra. -/
theorem exists_mul_add_mul_eq_one_of_sink_or_source (S : QuantumSeed v F ex) (i j : ex)
    (hij : S.B j i ≠ 0) (hsink : (∀ l : ex, 0 ≤ S.B l i) ∨ (∀ l : ex, S.B l i ≤ 0)) :
    ∃ u ∈ S.clusterAlgebra, ∃ w ∈ S.clusterAlgebra,
      u * S.M (Pi.single (i : ι) 1) + w * S.M (Pi.single (j : ι) 1) = 1 :=
  S.exists_mul_add_mul_eq_one_of_sink i j hij hsink

/-- Freezing exchangeable indices, that is, keeping the seed and shrinking the set of
exchangeable indices, enlarges the quantum upper cluster algebra. -/
theorem upperClusterAlgebra_le_freeze (S : QuantumSeed v F ex) (ex' : Finset ι) (h : ex' ⊆ ex) :
    S.upperClusterAlgebra ≤ (S.freeze ex' h).upperClusterAlgebra :=
  S.upperClusterAlgebra_le_freeze ex' h

/-- The quantum cluster algebra of the seed with the index `j₀` frozen lies in the localisation
of the quantum cluster algebra at the variable of `j₀`: every element becomes an element of the
quantum cluster algebra after multiplication by a power of that variable. -/
theorem exists_pow_mul_mem_clusterAlgebra_of_mem_freeze (S : QuantumSeed v F ex) (j₀ : ι) {x : F}
    (hx : x ∈ (S.freeze (ex.erase j₀) (Finset.erase_subset j₀ ex)).clusterAlgebra) :
    ∃ c : ℕ, S.M (Pi.single j₀ 1) ^ c * x ∈ S.clusterAlgebra :=
  S.exists_pow_mul_mem_clusterAlgebra_of_mem_freeze j₀ hx

/-- The quantum upper cluster algebra is the intersection of the based quantum tori of the
seeds obtained by finite chains of mutations alone. -/
theorem mem_upperClusterAlgebra_iff_mutations (S : QuantumSeed v F ex) (x : F) :
    x ∈ S.upperClusterAlgebra ↔ ∀ S' : QuantumSeed v F ex,
      Relation.ReflTransGen
        (fun S₁ S₂ : QuantumSeed v F ex => ∃ i : ex, S₁.IsMutation i S₂) S S' →
        x ∈ Submodule.span k (Set.range S'.M) :=
  QuantumSeed.mem_upperClusterAlgebra_iff

/-- The inverse of an exchangeable variable of a seed is not in its quantum upper cluster
algebra: it is not a Laurent polynomial in the variables of the seed mutated at that index. -/
theorem inv_M_single_not_mem_upperClusterAlgebra (S : QuantumSeed v F ex) (i : ex) :
    (S.M (Pi.single (i : ι) 1))⁻¹ ∉ S.upperClusterAlgebra := by
  obtain ⟨S', h⟩ := S.exists_isMutation i
  intro hmem
  exact inv_M_single_not_mem_torus_of_isMutation h
    (upperClusterAlgebra_le_torus (mutationEquiv_of_isMutation h) hmem)

/-- The inverse of an exchangeable variable of a seed is not in its quantum cluster algebra,
whereas the inverses of the frozen variables are. -/
theorem inv_M_single_not_mem_clusterAlgebra (S : QuantumSeed v F ex) (i : ex) :
    (S.M (Pi.single (i : ι) 1))⁻¹ ∉ S.clusterAlgebra :=
  fun h => inv_M_single_not_mem_upperClusterAlgebra S i (S.clusterAlgebra_le_upperClusterAlgebra h)

/-- Without exchangeable indices, all mutation equivalent seeds have the same monomials: they
are reorderings of each other. -/
theorem range_M_eq_of_mutationEquiv_of_empty {S S' : QuantumSeed v F (∅ : Finset ι)}
    (h : S.MutationEquiv S') : Set.range S'.M = Set.range S.M := by
  refine mutationEquiv_induction (P := fun S S' => Set.range S'.M = Set.range S.M)
    (fun _ => rfl) (fun _ _ h => h.symm) (fun _ _ _ h h' => h'.trans h) ?_
    (fun σ S S' h => range_M_eq_of_isReordering h) h
  intro i
  exact absurd i.2 (Finset.notMem_empty _)

/-- Without exchangeable indices the quantum cluster algebra is the based quantum torus. -/
theorem clusterAlgebra_eq_torus_of_empty (S : QuantumSeed v F (∅ : Finset ι)) :
    S.clusterAlgebra = S.torus := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ⟨S', h, α, -, rfl⟩
    have h1 : S'.M α ∈ Set.range S.M := by
      rw [← range_M_eq_of_mutationEquiv_of_empty h]
      exact ⟨α, rfl⟩
    exact Submodule.subset_span h1
  · intro x hx
    have hx' : x ∈ Submodule.span k (Set.range S.M) := hx
    have hle : Submodule.span k (Set.range S.M) ≤ Subalgebra.toSubmodule S.clusterAlgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact M_mem_clusterAlgebra S α (fun i hi => absurd hi (Finset.notMem_empty _))
    exact hle hx'

/-- Without exchangeable indices the quantum upper cluster algebra is the based quantum
torus. -/
theorem upperClusterAlgebra_eq_torus_of_empty (S : QuantumSeed v F (∅ : Finset ι)) :
    S.upperClusterAlgebra = S.torus := by
  apply le_antisymm (upperClusterAlgebra_le_torus (mutationEquiv_refl S))
  refine le_iInf fun S' => ?_
  rw [torus_eq_of_range_M (range_M_eq_of_mutationEquiv_of_empty S'.2)]

/-- Without exchangeable indices the quantum cluster algebra equals the quantum upper cluster
algebra. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_empty (S : QuantumSeed v F (∅ : Finset ι)) :
    S.clusterAlgebra = S.upperClusterAlgebra := by
  rw [clusterAlgebra_eq_torus_of_empty, upperClusterAlgebra_eq_torus_of_empty]

/-! ### The Laurent phenomenon, the upper bound, and the seed of type `A₁` computed -/

/-- The quantum Laurent phenomenon: the quantum cluster algebra of a seed lies in its quantum
upper cluster algebra. -/
theorem clusterAlgebra_le_upperClusterAlgebra (S : QuantumSeed v F ex) :
    S.clusterAlgebra ≤ S.upperClusterAlgebra :=
  S.clusterAlgebra_le_upperClusterAlgebra

/-- Every cluster monomial of a seed is a Laurent polynomial in the variables of every mutation
equivalent seed. -/
theorem M_mem_span_of_mutationEquiv {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S')
    (α : ι → ℤ) (hα : ∀ i ∈ ex, 0 ≤ α i) : S.M α ∈ Submodule.span k (Set.range S'.M) :=
  QuantumSeed.M_mem_torus_of_mutationEquiv h hα

/-- The upper bound of Berenstein and Zelevinsky: an element lies in the quantum upper cluster
algebra as soon as it is a Laurent polynomial in the variables of the seed and of each seed
obtained from it by one mutation; longer chains of mutations give no further condition. -/
theorem mem_upperClusterAlgebra_iff_isMutation (S : QuantumSeed v F ex) (x : F) :
    x ∈ S.upperClusterAlgebra ↔ x ∈ Submodule.span k (Set.range S.M) ∧
      ∀ (i : ex) (S' : QuantumSeed v F ex), S.IsMutation i S' →
        x ∈ Submodule.span k (Set.range S'.M) :=
  S.mem_upperClusterAlgebra_iff_isMutation

/-- With an exchangeable index, the quantum upper cluster algebra is strictly smaller than the
based quantum torus of the seed: it misses the inverse of the exchangeable variable. -/
theorem upperClusterAlgebra_lt_torus (S : QuantumSeed v F ex) (i : ex) :
    S.upperClusterAlgebra < S.torus := by
  refine lt_of_le_of_ne (upperClusterAlgebra_le_torus (mutationEquiv_refl S)) fun h => ?_
  refine inv_M_single_not_mem_upperClusterAlgebra S i ?_
  rw [h, ← S.M_neg]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- With an exchangeable index, the quantum cluster algebra is strictly smaller than the based
quantum torus of the seed. -/
theorem clusterAlgebra_lt_torus (S : QuantumSeed v F ex) (i : ex) :
    S.clusterAlgebra < S.torus :=
  lt_of_le_of_lt (clusterAlgebra_le_upperClusterAlgebra S) (upperClusterAlgebra_lt_torus S i)

/-- When the principal part of the exchange matrix vanishes, the quantum cluster algebra equals
the quantum upper cluster algebra. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_principalPart_eq_zero (S : QuantumSeed v F ex)
    (h : principalPart S.B = 0) : S.clusterAlgebra = S.upperClusterAlgebra :=
  S.clusterAlgebra_eq_upperClusterAlgebra_of_isolated fun l j => congrFun (congrFun h l) j

/-- The quantum cluster algebra of the seed of type `A₁` equals its quantum upper cluster
algebra. -/
theorem seedA₁_clusterAlgebra_eq_upperClusterAlgebra :
    seedA₁.clusterAlgebra = seedA₁.upperClusterAlgebra :=
  clusterAlgebra_eq_upperClusterAlgebra_of_principalPart_eq_zero seedA₁ seedA₁_principalPart

/-- The only exchangeable index of the seed of type `A₁`. -/
theorem eq_i₀ (j : ({0} : Finset (Fin 2))) : j = i₀ :=
  Subtype.ext (Finset.mem_singleton.mp j.2)

/-- The mutation class of the seed of type `A₁` consists of two seeds, the seed and its
mutation: it has two clusters. -/
theorem seedA₁_mutationEquiv_iff (T : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))) :
    seedA₁.MutationEquiv T ↔ T = seedA₁ ∨ seedA₁.IsMutation i₀ T := by
  constructor
  · intro h
    obtain ⟨S', σ, hr, hσ⟩ := (mutationEquiv_iff_exists_isReordering _ _).mp h
    have h0 : σ 0 = 0 := Finset.mem_singleton.mp ((hσ.1 0).mpr (Finset.mem_singleton_self 0))
    have hσ1 : σ = 1 := by
      ext j
      fin_cases j
      · simp [h0]
      · have h1 : σ 1 ≠ 0 := fun h1 => by
          have := σ.injective (h1.trans h0.symm)
          simp at this
        have h2 : σ 1 = 1 := by omega
        simp [h2]
    rw [hσ1] at hσ
    obtain rfl : T = S' := isReordering_one_iff.1 hσ
    rcases (seedA₁.reachable_iff_of_forall_eq i₀ eq_i₀).mp hr with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (seedA₁.isMutation_mutate i₀)
  · rintro (rfl | h)
    · exact mutationEquiv_refl _
    · exact mutationEquiv_of_isMutation h

/-- The new variable of the mutation of the seed of type `A₁` as a Laurent polynomial in the
variables of the seed: `X₀' = M (e₁ - e₀) + M (-e₀)`. -/
theorem seedA₁_mutation_M_single {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))} (h : seedA₁.IsMutation i₀ S') :
    S'.M (Pi.single 0 1) =
      seedA₁.M (Pi.single 1 1 - Pi.single 0 1) + seedA₁.M (-Pi.single 0 1) := by
  have h1 := h.2.2.2
  have h2 : (fun j => max (seedA₁.B j i₀) 0 - (Pi.single (i₀ : Fin 2) 1 : Fin 2 → ℤ) j) =
      Pi.single 1 1 - Pi.single 0 1 := by decide
  have h3 : (fun j => max (-seedA₁.B j i₀) 0 - (Pi.single (i₀ : Fin 2) 1 : Fin 2 → ℤ) j) =
      -Pi.single 0 1 := by decide
  rw [h2, h3] at h1
  exact h1

/-- The quantum upper cluster algebra of the seed of type `A₁` is the intersection of the based
quantum tori of its two clusters. -/
theorem seedA₁_upperClusterAlgebra_eq_inf {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))} (h : seedA₁.IsMutation i₀ S') :
    seedA₁.upperClusterAlgebra = seedA₁.torus ⊓ S'.torus := by
  rw [h.eq_mutate]
  exact seedA₁.upperClusterAlgebra_eq_inf_of_forall_eq i₀ eq_i₀

/-- The quantum cluster algebra of the seed of type `A₁` is generated by its two cluster
variables `X₀` and `X₀'`, the frozen variable `X₁` and the inverse of the frozen variable. -/
theorem seedA₁_clusterAlgebra_eq_adjoin {S' : QuantumSeed qHalf
    (Skein.QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf (TorusModel.form Λ₂))
    ({0} : Finset (Fin 2))} (h : seedA₁.IsMutation i₀ S') :
    seedA₁.clusterAlgebra = Algebra.adjoin (LaurentPolynomial ℤ)
      {seedA₁.M (Pi.single 0 1), S'.M (Pi.single 0 1), seedA₁.M (Pi.single 1 1),
        (seedA₁.M (Pi.single 1 1))⁻¹} := by
  rw [seedA₁.clusterAlgebra_eq_adjoin_of_forall_eq i₀ eq_i₀, ← h.eq_mutate]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro x ((rfl | rfl) | ⟨α, hα, rfl⟩)
    · exact Algebra.subset_adjoin (by simp [i₀])
    · exact Algebra.subset_adjoin (by simp [i₀])
    · have h0 : α 0 = 0 := hα
      have hα' : α = (α 1) • (Pi.single 1 1 : Fin 2 → ℤ) := by
        funext j
        fin_cases j
        · simpa using h0
        · simp
      rw [hα', ← seedA₁.M_zpow]
      obtain ⟨n, hn | hn⟩ := (α 1).eq_nat_or_neg
      · rw [hn, zpow_natCast]
        exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n
      · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
        exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) n
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr rfl))
    · exact Algebra.subset_adjoin (Or.inr ⟨_, by decide, rfl⟩)
    · rw [← seedA₁.M_neg]
      exact Algebra.subset_adjoin (Or.inr ⟨_, by decide, rfl⟩)

/-! ### The matrices of a mutation -/

/-- The matrix `E` of a mutation is an involution. -/
theorem mutationE_mul_self (B : Matrix ι ex ℤ) (i : ex) :
    QuantumSeed.mutationE B i * QuantumSeed.mutationE B i = 1 :=
  QuantumSeed.mutationE_mul_self B i

/-- The formula `B' = E * B * F` of Berenstein and Zelevinsky: the matrix `E` that mutates the
compatibility matrix also mutates the exchange matrix, together with the matrix `F` that is the
identity except in the row of `i`, which holds `-1` on the diagonal and `max (-B i l) 0` in
every other column `l`. -/
theorem matrixMutation_eq_mutationE_mul_mul (S : QuantumSeed v F ex) (i : ex) :
    matrixMutation (fun j : ex => (j : ι)) S.B i = QuantumSeed.mutationE S.B i * S.B *
      (1 + vecMulVec (Pi.single i 1) fun b => if b = i then -2 else max (-S.B i b) 0) :=
  S.matrixMutation_eq_mutationE_mul_mul i

/-- The mutated compatibility matrix does not depend on the sign in the matrix `E`: the matrix
`E` of the opposite exchange matrix, with `max (-B j i) 0` in place of `max (B j i) 0`, gives
the same matrix `Eᵀ * Λ * E`. -/
theorem mutationE_neg_transpose_mul_mul (S : QuantumSeed v F ex) (i : ex) :
    (QuantumSeed.mutationE (-S.B) i)ᵀ * S.Λ * QuantumSeed.mutationE (-S.B) i =
      (QuantumSeed.mutationE S.B i)ᵀ * S.Λ * QuantumSeed.mutationE S.B i :=
  S.mutationE_neg_transpose_mul_mul i

/-! ### The rule for the compatibility matrix, and mutation equivalence at a root of unity -/

/-- The exchange matrix and the toric frame of `S'` are those of the mutation of `S` at `i`, in the
words of Muller and of Karuo and Korinman: the exchange matrix is mutated, the monomials of the
vectors vanishing at `i` are unchanged, and the new variable is given by the quantum exchange
relation. Nothing is asked of the compatibility matrix of `S'`. -/
def IsFrameMutation (i : ex) (S S' : QuantumSeed v F ex) : Prop :=
  S'.B = matrixMutation (fun j : ex => (j : ι)) S.B i ∧
  (∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α) ∧
  S'.M (Pi.single (i : ι) 1) =
    S.M (fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) +
      S.M (fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j)

/-- The seeds `S` and `S'` are related by a finite chain of reorderings and of steps that mutate
the exchange matrix and the toric frame, with no condition on the compatibility matrices. -/
def FrameEquiv (S S' : QuantumSeed v F ex) : Prop :=
  Relation.EqvGen (fun S₁ S₂ : QuantumSeed v F ex =>
    (∃ i : ex, IsFrameMutation i S₁ S₂) ∨ ∃ σ : Equiv.Perm ι, S₁.IsReordering σ S₂) S S'

/-- A mutation mutates the exchange matrix and the toric frame. -/
theorem isFrameMutation_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : IsFrameMutation i S S' :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Mutation equivalent seeds are related by a chain that asks nothing of the compatibility
matrices. -/
theorem frameEquiv_of_mutationEquiv {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S') :
    FrameEquiv S S' :=
  Relation.EqvGen.mono
    (fun _ _ => Or.imp_left fun ⟨i, h⟩ => ⟨i, isFrameMutation_of_isMutation h⟩) S S' h

/-- When `v` is not a root of unity, mutation equivalence is the relation of the source: a finite
chain of reorderings and of mutations, which have to meet the source's conditions only. -/
theorem mutationEquiv_iff_frameEquiv (hv : ∀ n : ℤ, v ^ n = 1 → n = 0)
    (S S' : QuantumSeed v F ex) : S.MutationEquiv S' ↔ FrameEquiv S S' :=
  ⟨frameEquiv_of_mutationEquiv, Relation.EqvGen.mono
    (fun S₁ S₂ => Or.imp_left fun ⟨i, h⟩ => ⟨i, (isMutation_iff hv i S₁ S₂).2 h⟩) S S'⟩

/-- When `v` has infinite or odd order, a power of `v` whose square is `1` is `1`. -/
theorem zpow_eq_one_of_two_mul (hv : orderOf v = 0 ∨ Odd (orderOf v)) {n : ℤ}
    (h : v ^ (2 * n) = 1) : v ^ n = 1 := by
  rw [← orderOf_dvd_iff_zpow_eq_one] at h ⊢
  rcases hv with h0 | hv
  · rw [h0, Nat.cast_zero, zero_dvd_iff] at h ⊢
    omega
  · exact (Nat.isCoprime_iff_coprime.mpr hv.coprime_two_right).dvd_of_dvd_mul_left h

/-- When `v` has infinite or odd order, a toric frame is determined by the monomials of the vectors
vanishing at an index `i` and by the variable at `i`. -/
theorem M_eq_of_forall_eq (hv : orderOf v = 0 ∨ Odd (orderOf v)) {S S' : QuantumSeed v F ex} (i : ι)
    (h : ∀ α : ι → ℤ, α i = 0 → S.M α = S'.M α)
    (hi : S.M (Pi.single i 1) = S'.M (Pi.single i 1)) : S.M = S'.M := by
  funext α
  have hα : α = Function.update α i 0 + α i • (Pi.single i 1 : ι → ℤ) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have h0 := h (Function.update α i 0) (Function.update_self _ _ _)
  have hne : S'.M (Pi.single i 1) * S'.M (Function.update α i 0) ≠ 0 :=
    mul_ne_zero (S'.M_ne_zero _) (S'.M_ne_zero _)
  have h1 := S.M_comm (Function.update α i 0) (Pi.single i 1)
  rw [h0, hi, S'.M_comm, Units.smul_def, Units.smul_def, ← sub_eq_zero, ← sub_smul,
    S'.smul_eq_zero_iff _ hne, sub_eq_zero] at h1
  have h3 : v ^ S'.form (Function.update α i 0) (Pi.single i 1) =
      v ^ S.form (Function.update α i 0) (Pi.single i 1) := by
    rw [← mul_inv_eq_one, ← zpow_sub]
    apply zpow_eq_one_of_two_mul hv
    rw [mul_sub, zpow_sub, Units.ext h1, mul_inv_cancel]
  rw [hα, S.M_add, S'.M_add, ← S.M_zpow, ← S'.M_zpow, h0, hi, S.form_smul_right,
    S'.form_smul_right, zpow_neg, zpow_neg, mul_comm (α i), mul_comm (α i), zpow_mul, zpow_mul, h3]

/-- When `v` has infinite or odd order, a seed that meets the source's conditions on a mutation of a
seed with the exchange matrix and the toric frame of `T` has those of the mutation of `T`. -/
theorem eq_mutate_of_isFrameMutation (hv : orderOf v = 0 ∨ Odd (orderOf v)) {i : ex}
    {S S' T : QuantumSeed v F ex} (h : IsFrameMutation i S S') (hB : S.B = T.B) (hM : S.M = T.M) :
    S'.B = (T.mutate i).B ∧ S'.M = (T.mutate i).M := by
  have hT := T.isMutation_mutate i
  refine ⟨by rw [h.1, hT.1, hB], M_eq_of_forall_eq hv (i : ι) (fun α hα => ?_) ?_⟩
  · rw [h.2.1 α hα, hT.2.2.1 α hα, hM]
  · rw [h.2.2, hT.2.2.2, hB, hM]

/-- When `v` has infinite or odd order, the conditions of the source on a mutation are symmetric. -/
theorem isFrameMutation_symm (hv : orderOf v = 0 ∨ Odd (orderOf v)) {i : ex}
    {S S' : QuantumSeed v F ex} (h : IsFrameMutation i S S') : IsFrameMutation i S' S := by
  obtain ⟨hB, hM⟩ := eq_mutate_of_isFrameMutation hv h rfl rfl
  have h1 := isFrameMutation_of_isMutation (S.isMutation_mutate i).symm
  rwa [IsFrameMutation, ← hB, ← hM] at h1

/-- When `v` has infinite or odd order, a seed related to `S` by a chain that asks nothing of the
compatibility matrices has the exchange matrix and the toric frame of a seed that is mutation
equivalent to `S`. -/
theorem exists_mutationEquiv_of_frameEquiv (hv : orderOf v = 0 ∨ Odd (orderOf v))
    {S S' : QuantumSeed v F ex} (h : FrameEquiv S S') :
    ∃ T : QuantumSeed v F ex, S.MutationEquiv T ∧ S'.B = T.B ∧ S'.M = T.M := by
  have key : (∀ T : QuantumSeed v F ex, S.B = T.B → S.M = T.M → ∃ T' : QuantumSeed v F ex,
      T.MutationEquiv T' ∧ S'.B = T'.B ∧ S'.M = T'.M) ∧
      ∀ T : QuantumSeed v F ex, S'.B = T.B → S'.M = T.M → ∃ T' : QuantumSeed v F ex,
        T.MutationEquiv T' ∧ S.B = T'.B ∧ S.M = T'.M := by
    induction h with
    | rel S S' h =>
      rcases h with ⟨i, h⟩ | ⟨σ, h⟩
      · exact ⟨fun T hB hM => ⟨T.mutate i, mutationEquiv_of_isMutation (T.isMutation_mutate i),
          eq_mutate_of_isFrameMutation hv h hB hM⟩, fun T hB hM => ⟨T.mutate i,
          mutationEquiv_of_isMutation (T.isMutation_mutate i),
          eq_mutate_of_isFrameMutation hv (isFrameMutation_symm hv h) hB hM⟩⟩
      · have reorder : ∀ (σ : Equiv.Perm ι) (S S' T : QuantumSeed v F ex), S.IsReordering σ S' →
            S.B = T.B → S.M = T.M → ∃ T' : QuantumSeed v F ex,
              T.MutationEquiv T' ∧ S'.B = T'.B ∧ S'.M = T'.M := by
          intro σ S S' T h hB hM
          refine ⟨T.reorder σ h.1, mutationEquiv_of_isReordering (T.isReordering_reorder σ h.1),
            T.eq_reorder_B h.1 (hB ▸ h.2.1), funext fun α => ?_⟩
          exact (h.2.2.2 α).trans (congrFun hM _)
        exact ⟨fun T => reorder σ S S' T h, fun T => reorder σ⁻¹ S' S T h.symm⟩
    | refl S => exact ⟨fun T hB hM => ⟨T, mutationEquiv_refl T, hB, hM⟩,
        fun T hB hM => ⟨T, mutationEquiv_refl T, hB, hM⟩⟩
    | symm S S' _ ih => exact ⟨ih.2, ih.1⟩
    | trans S S' S'' _ _ ih ih' =>
      refine ⟨fun T hB hM => ?_, fun T hB hM => ?_⟩
      · obtain ⟨T', hT, hB, hM⟩ := ih.1 T hB hM
        obtain ⟨T'', hT', h⟩ := ih'.1 T' hB hM
        exact ⟨T'', mutationEquiv_trans hT hT', h⟩
      · obtain ⟨T', hT, hB, hM⟩ := ih'.2 T hB hM
        obtain ⟨T'', hT', h⟩ := ih.2 T' hB hM
        exact ⟨T'', mutationEquiv_trans hT hT', h⟩
  exact key.1 S rfl rfl

/-- When `v` has infinite or odd order, the quantum cluster algebra is the one of the source's
conditions on a mutation, which ask nothing of the compatibility matrices. -/
theorem clusterAlgebra_eq_adjoin_frameEquiv (hv : orderOf v = 0 ∨ Odd (orderOf v))
    (S : QuantumSeed v F ex) : S.clusterAlgebra = Algebra.adjoin k {x | ∃ S', FrameEquiv S S' ∧
      ∃ α : ι → ℤ, (∀ i ∈ ex, 0 ≤ α i) ∧ x = S'.M α} := by
  refine congrArg (Algebra.adjoin k) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨S', h, hx⟩
    exact ⟨S', frameEquiv_of_mutationEquiv h, hx⟩
  · rintro ⟨S', h, α, hα, rfl⟩
    obtain ⟨T, hT, -, hM⟩ := exists_mutationEquiv_of_frameEquiv hv h
    exact ⟨T, hT, α, hα, congrFun hM α⟩

/-- A mutation keeps the diagonal entries of `Λ * B` at the exchangeable indices, that is, the
diagonal matrix of the compatibility condition. -/
theorem Λ_mul_B_apply_self_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') (j : ex) : (S'.Λ * S'.B) (j : ι) j = (S.Λ * S.B) (j : ι) j := by
  obtain ⟨D, hD, hform⟩ := S.exists_form_col
  have h1 := S.form_mutE_matrixMutation i D hform (Pi.single (j : ι) 1) j
  have key : ∀ T : QuantumSeed v F ex,
      (T.Λ * T.B) (j : ι) j = T.form (Pi.single (j : ι) 1) (T.col j) := by
    intro T
    rw [QuantumSeed.form, single_one_dotProduct]
    rfl
  rw [key, key, hform, ← h1, ← h.1, ← h.form_eq]
  rfl

/-- Mutation equivalent seeds have the same sum of the diagonal entries of `Λ * B` at the
exchangeable indices. -/
theorem sum_Λ_mul_B_eq_of_mutationEquiv {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S') :
    ∑ j : ex, (S'.Λ * S'.B) (j : ι) j = ∑ j : ex, (S.Λ * S.B) (j : ι) j := by
  refine mutationEquiv_induction (P := fun S S' : QuantumSeed v F ex =>
    ∑ j : ex, (S'.Λ * S'.B) (j : ι) j = ∑ j : ex, (S.Λ * S.B) (j : ι) j)
    (fun _ => rfl) (fun _ _ h => h.symm) (fun _ _ _ h h' => h'.trans h)
    (fun i S S' h => Finset.sum_congr rfl fun j _ => Λ_mul_B_apply_self_of_isMutation h j)
    (fun σ S S' h => ?_) h
  refine (Fintype.sum_equiv (σ.subtypeEquiv fun j => (h.1 j).symm) _ _ fun j => ?_).symm
  rw [mul_apply, mul_apply, ← Equiv.sum_comp σ fun l => S'.Λ _ l * _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← h.2.2.1, ← h.2.1 l j ⟨σ j, (h.1 j).2 j.2⟩ rfl]
  rfl

/-- Mutation equivalence tells apart seeds with the same exchange matrix whose compatibility
matrices differ by a factor. When `v` is a root of unity, such seeds can have the same toric
frame. -/
theorem eq_one_of_mutationEquiv_of_Λ_eq_smul {S S' : QuantumSeed v F ex} (h : S.MutationEquiv S')
    (i : ex) (hB : S'.B = S.B) {c : ℤ} (hΛ : S'.Λ = c • S.Λ) : c = 1 := by
  have h1 := sum_Λ_mul_B_eq_of_mutationEquiv h
  simp only [hB, hΛ, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
  exact (mul_eq_right₀ (Finset.sum_pos (fun j _ => Λ_mul_B_apply_self_pos S j)
    ⟨i, Finset.mem_univ i⟩).ne').1 h1

/-- When `v ^ n = 1`, the seed with the exchange matrix and the toric frame of `S` and with
`1 + n` times its compatibility matrix. -/
def rescale (S : QuantumSeed v F ex) (n : ℕ) (hn : v ^ n = 1) : QuantumSeed v F ex where
  B := S.B
  Λ := (1 + n : ℤ) • S.Λ
  M := S.M
  principal_skew := S.principal_skew
  Λ_skew := fun i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, S.Λ_skew i j, smul_neg]
  compatible := by
    obtain ⟨D, hD, hc⟩ := S.compatible
    refine ⟨fun i => (1 + n : ℤ) * D i, fun i => mul_pos (by positivity) (hD i), ?_⟩
    rw [Matrix.smul_mul, hc]
    ext i j
    simp [Matrix.diagonal_mul]
  M_mul := fun α β => by
    rw [S.M_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_mul, one_mul, zpow_add,
      zpow_mul, zpow_natCast, hn, one_zpow, mul_one]
  M_linearIndependent := S.M_linearIndependent
  M_fractions := S.M_fractions

/-- The seed of type `A₁` with one frozen index over the rational numbers, at `v = 1`. -/
noncomputable def seedOne : QuantumSeed (1 : ℚˣ)
    (Skein.QuantumTorus.FractionField ℚ 1 (TorusModel.form Λ₂)) ({0} : Finset (Fin 2)) :=
  standardSeed 1 bA₁ Λ₂ (by decide) Λ₂_skew ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩

/-- At `v = 1` the source's conditions on a mutation leave the compatibility matrix open. A seed
that meets them for the seed of type `A₁` and has twice the compatibility matrix of `IsMutation` is
not mutation equivalent to it. -/
theorem exists_isFrameMutation_not_mutationEquiv :
    ∃ S : QuantumSeed (1 : ℚˣ) (Skein.QuantumTorus.FractionField ℚ 1 (TorusModel.form Λ₂))
      ({0} : Finset (Fin 2)), IsFrameMutation i₀ seedOne S ∧ S.Λ = !![0, -2; 2, 0] ∧
        ¬ seedOne.MutationEquiv S := by
  obtain ⟨T, hT⟩ := seedOne.exists_isMutation i₀
  refine ⟨rescale T 1 (one_pow 1), ⟨hT.1, hT.2.2.1, hT.2.2.2⟩, ?_, fun h => ?_⟩
  · change (1 + (1 : ℕ) : ℤ) • T.Λ = _
    rw [hT.2.1]
    change (1 + (1 : ℕ) : ℤ) •
      ((QuantumSeed.mutationE bA₁ i₀)ᵀ * Λ₂ * QuantumSeed.mutationE bA₁ i₀) = _
    decide
  · have h1 := eq_one_of_mutationEquiv_of_Λ_eq_smul (S := T) (c := 1 + (1 : ℕ))
      (mutationEquiv_trans (mutationEquiv_symm (mutationEquiv_of_isMutation hT)) h) i₀ rfl rfl
    norm_num at h1

/-- The seed of type `A₁` with one frozen index over the rational numbers, at `v = -1`. -/
noncomputable def seedNegOne : QuantumSeed (-1 : ℚˣ)
    (Skein.QuantumTorus.FractionField ℚ (-1) (TorusModel.form Λ₂)) ({0} : Finset (Fin 2)) :=
  standardSeed (-1) bA₁ Λ₂ (by decide) Λ₂_skew ⟨fun _ => 1, fun _ => Int.one_pos, by decide⟩

/-- The mutation of `seedNegOne` has the opposite compatibility matrix. -/
theorem seedNegOne_mutate_Λ : (seedNegOne.mutate i₀).Λ = -Λ₂ := by
  change (QuantumSeed.mutationE bA₁ i₀)ᵀ * Λ₂ * QuantumSeed.mutationE bA₁ i₀ = -Λ₂
  decide

/-- The seed with the exchange matrix of the mutation of `seedNegOne`, with twice its compatibility
matrix, and with its monomials up to the sign `(-1) ^ (α 0 * α 1)`. -/
noncomputable def twistedSeed : QuantumSeed (-1 : ℚˣ)
    (Skein.QuantumTorus.FractionField ℚ (-1) (TorusModel.form Λ₂)) ({0} : Finset (Fin 2)) where
  B := (seedNegOne.mutate i₀).B
  Λ := (2 : ℤ) • (seedNegOne.mutate i₀).Λ
  M := fun α => (-1 : ℚˣ) ^ (α 0 * α 1) • (seedNegOne.mutate i₀).M α
  principal_skew := (seedNegOne.mutate i₀).principal_skew
  Λ_skew := fun i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, (seedNegOne.mutate i₀).Λ_skew i j, smul_neg]
  compatible := by
    obtain ⟨D, hD, hc⟩ := (seedNegOne.mutate i₀).compatible
    refine ⟨fun i => 2 * D i, fun i => mul_pos two_pos (hD i), ?_⟩
    rw [Matrix.smul_mul, hc]
    ext i j
    simp [Matrix.diagonal_mul]
  M_mul := fun α β => by
    have h : α ⬝ᵥ (-Λ₂) *ᵥ β = α 1 * β 0 - α 0 * β 1 := by
      simp [Λ₂, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [smul_mul_smul_comm, (seedNegOne.mutate i₀).M_mul, smul_smul, smul_smul, ← zpow_add,
      ← zpow_add, ← zpow_add, Matrix.smul_mulVec, dotProduct_smul, seedNegOne_mutate_Λ, h]
    congr 1
    rw [← mul_inv_eq_one, ← zpow_sub]
    have h2 : α 0 * α 1 + β 0 * β 1 + (α 1 * β 0 - α 0 * β 1) -
        ((2 : ℤ) • (α 1 * β 0 - α 0 * β 1) + (α + β) 0 * (α + β) 1) = 2 * (-(α 1 * β 0)) := by
      simp only [Pi.add_apply, smul_eq_mul]
      ring
    rw [h2, zpow_mul]
    norm_num
  M_linearIndependent := (seedNegOne.mutate i₀).M_linearIndependent.units_smul _
  M_fractions := fun x => by
    obtain ⟨a, ha, b, hb, ha0, rfl⟩ := (seedNegOne.mutate i₀).M_fractions x
    have h : Submodule.span ℚ (Set.range (seedNegOne.mutate i₀).M) ≤ Submodule.span ℚ
        (Set.range fun α => (-1 : ℚˣ) ^ (α 0 * α 1) • (seedNegOne.mutate i₀).M α) := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      refine (Submodule.smul_mem_iff_of_isUnit _ ((-1 : ℚˣ) ^ (α 0 * α 1)).isUnit).mp ?_
      exact Submodule.subset_span ⟨α, rfl⟩
    exact ⟨a, h ha, b, h hb, ha0, rfl⟩

/-- The exchange matrix and the toric frame of `twistedSeed` are those of a mutation of
`seedNegOne`. -/
theorem isFrameMutation_twistedSeed : IsFrameMutation i₀ seedNegOne twistedSeed := by
  have h := seedNegOne.isMutation_mutate i₀
  refine ⟨h.1, fun α hα => ?_, ?_⟩
  · have h0 : α 0 = 0 := hα
    rw [← h.2.2.1 α hα]
    change (-1 : ℚˣ) ^ (α 0 * α 1) • (seedNegOne.mutate i₀).M α = _
    rw [h0, zero_mul, zpow_zero, one_smul]
  · rw [← h.2.2.2]
    change (-1 : ℚˣ) ^ ((Pi.single 0 1 : Fin 2 → ℤ) 0 * (Pi.single 0 1 : Fin 2 → ℤ) 1) •
      (seedNegOne.mutate i₀).M (Pi.single 0 1) = _
    rw [show (Pi.single 0 1 : Fin 2 → ℤ) 1 = 0 by decide, mul_zero, zpow_zero, one_smul]
    rfl

/-- **The Laurent phenomenon needs the rule for the compatibility matrix.** At `v = -1`, a chain of
two steps that ask nothing of the compatibility matrices leads from the seed of type `A₁` to a seed
whose variable is not a Laurent polynomial in the variables of the first seed. -/
theorem exists_frameEquiv_not_mem_torus :
    ∃ S : QuantumSeed (-1 : ℚˣ) (Skein.QuantumTorus.FractionField ℚ (-1) (TorusModel.form Λ₂))
      ({0} : Finset (Fin 2)), FrameEquiv seedNegOne S ∧
        S.M (Pi.single 0 1) ∉ seedNegOne.torus := by
  refine ⟨twistedSeed.mutate i₀, .trans _ twistedSeed _
    (.rel _ _ (.inl ⟨i₀, isFrameMutation_twistedSeed⟩))
    (.rel _ _ (.inl ⟨i₀, isFrameMutation_of_isMutation (twistedSeed.isMutation_mutate i₀)⟩)),
    fun hmem => ?_⟩
  have h := seedNegOne.isMutation_mutate i₀
  have hp : (seedNegOne.mutate i₀).ePlus i₀ = -Pi.single 0 1 := by
    rw [seedNegOne.ePlus_mutate]
    decide
  have hm : (seedNegOne.mutate i₀).eMinus i₀ = Pi.single 1 1 - Pi.single 0 1 := by
    rw [seedNegOne.eMinus_mutate]
    decide
  have h1 : seedNegOne.M (Pi.single 0 1) = (seedNegOne.mutate i₀).M (-Pi.single 0 1) +
      (seedNegOne.mutate i₀).M (Pi.single 1 1 - Pi.single 0 1) := by
    rw [← hp, ← hm]
    exact h.symm.2.2.2
  have h2 : (twistedSeed.mutate i₀).M (Pi.single 0 1) =
      (seedNegOne.mutate i₀).M (-Pi.single 0 1) -
        (seedNegOne.mutate i₀).M (Pi.single 1 1 - Pi.single 0 1) := by
    have h3 := (twistedSeed.isMutation_mutate i₀).2.2.2
    change _ = twistedSeed.M ((seedNegOne.mutate i₀).ePlus i₀) +
      twistedSeed.M ((seedNegOne.mutate i₀).eMinus i₀) at h3
    rw [hp, hm] at h3
    change _ = (-1 : ℚˣ) ^ ((-Pi.single 0 1 : Fin 2 → ℤ) 0 * (-Pi.single 0 1 : Fin 2 → ℤ) 1) • _ +
      (-1 : ℚˣ) ^ ((Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℤ) 0 *
        (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℤ) 1) • _ at h3
    rw [show (-Pi.single 0 1 : Fin 2 → ℤ) 1 = 0 by decide,
      show (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℤ) 0 = -1 by decide,
      show (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℤ) 1 = 1 by decide, mul_zero, zpow_zero,
      one_smul, mul_one, zpow_neg_one, inv_neg_one, Units.neg_smul, one_smul,
      ← sub_eq_add_neg] at h3
    exact h3
  have h3 : (2 : ℚ)⁻¹ • ((twistedSeed.mutate i₀).M (Pi.single 0 1) + seedNegOne.M (Pi.single 0 1)) =
      (seedNegOne.M (seedNegOne.ePlus i₀) + seedNegOne.M (seedNegOne.eMinus i₀))⁻¹ := by
    have h4 : (seedNegOne.mutate i₀).M (Pi.single 0 1) =
      seedNegOne.M (seedNegOne.ePlus i₀) + seedNegOne.M (seedNegOne.eMinus i₀) := h.2.2.2
    rw [← h4, ← QuantumSeed.M_neg, h2, h1, sub_add_add_cancel, ← two_smul ℚ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  refine inv_add_not_mem_torus seedNegOne (seedNegOne.ePlus_ne_eMinus i₀) ?_
  rw [← h3]
  exact Subalgebra.smul_mem _ (add_mem hmem (Submodule.subset_span ⟨_, rfl⟩)) _

/-- At `v = -1`, where the source's conditions on a mutation leave signs of the toric frame open, a
chain of seeds that meet them can lead out of the mutation class. -/
theorem exists_frameEquiv_not_mutationEquiv :
    ∃ S : QuantumSeed (-1 : ℚˣ) (Skein.QuantumTorus.FractionField ℚ (-1) (TorusModel.form Λ₂))
      ({0} : Finset (Fin 2)), FrameEquiv seedNegOne S ∧ ¬ seedNegOne.MutationEquiv S := by
  obtain ⟨S, h, hS⟩ := exists_frameEquiv_not_mem_torus
  exact ⟨S, h, fun h' => hS (M_mem_span_of_mutationEquiv (mutationEquiv_symm h') _ (by decide))⟩

end QuantumSeedSanity

end Cluster
