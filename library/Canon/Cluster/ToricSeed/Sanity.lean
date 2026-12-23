import Canon.Cluster.ToricSeed
import Canon.Lemmas.Cluster.ToricSeed

/-!
# Tests for quantum seeds given by a toric frame and an exchange matrix

The quantum seeds of Berenstein and Zelevinsky: the matrix of the form of a toric frame is
unique, it is the Gram matrix of the form of the lattice transported by the frame, and the
compatibility condition forces the exchange matrix to have independent columns and a
skew-symmetrizable principal part. Relabellings by permutations form an equivalence relation,
so two pairs give the same seed exactly when one is a relabelling of the other. The examples
are the seed of type `A₁` with one frozen index and the seed of type `A₂` with principal
coefficients; pairs with the opposite exchange matrix, with a column that is not orthogonal to
the other basis vectors, with a map that is not a toric frame, or over a form that is not
skew-symmetric are not seeds. Seeds with a skew-symmetric principal part correspond to the
quantum seeds of skew-symmetric type `Cluster.QuantumSeed`, with the opposite exchange matrix.
-/

namespace Cluster

namespace ToricSeedSanity

open Skein Matrix ToricSeed

/-! ### The formal variable -/

/-- The unit `q ^ (1 / 2)` is the variable of the ring of Laurent polynomials, its inverse the
inverse variable, and its integer powers are pairwise different. -/
theorem qHalf_variable :
    (qHalf : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 ∧
      ((qHalf⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) ∧
      Function.Injective (fun n : ℤ => qHalf ^ n) := by
  refine ⟨rfl, rfl, fun a b h => ?_⟩
  have h' : qHalf ^ (a - b) = 1 := by
    simp only at h
    rw [zpow_sub, h, mul_inv_cancel]
  exact sub_eq_zero.1 (qHalf_zpow_eq_one _ h')

/-- The powers of `q ^ (1 / 2)` span the ring of Laurent polynomials: it is no proper power of
another unit up to sign, in particular it is not `q`. -/
theorem qHalf_powers_span :
    Submodule.span ℤ
      (Set.range fun n : ℤ => ((qHalf ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
        ⊤ := by
  have h : ∀ n : ℤ,
      ((qHalf ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T n := by
    intro n
    induction n with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]
      rfl
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add]
      rfl
  rw [eq_top_iff]
  rintro f -
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => exact add_mem hf hg
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, h n⟩)

section General

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-! ### The form of a toric frame -/

/-- The matrix of the form of a toric frame is unique. -/
theorem isFrameMatrix_unique
    {M : (ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω}
    (hM : IsToricFrame qHalf ω M) {Λ₁ Λ₂ : Matrix ι ι ℤ} (h₁ : IsFrameMatrix M Λ₁)
    (h₂ : IsFrameMatrix M Λ₂) : Λ₁ = Λ₂ :=
  h₁.unique hM h₂

/-- The entry of the matrix of the form of the toric frame of a pair at `(i, j)` is the
exponent of `q` in the commutation rule of the values at the basis vectors `i` and `j`. -/
theorem M_single_mul_M_single (S : Labelling ω ι) (i j : ι) :
    S.M (Pi.single i 1) * S.M (Pi.single j 1) =
      qHalf ^ (2 * S.frameMatrix i j) • (S.M (Pi.single j 1) * S.M (Pi.single i 1)) := by
  have h := S.isFrameMatrix_frameMatrix.2 (Pi.single i 1) (Pi.single j 1)
  simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using h

/-- The matrix of the form of the toric frame of a pair is the Gram matrix of the form of the
lattice, transported by the lattice isomorphism of any presentation of the frame. -/
theorem form_eq_frameMatrix (S : Labelling ω ι)
    (φ : QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω ≃ₐ[LaurentPolynomial ℤ]
      QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) (η : (ι → ℤ) ≃+ L)
    (h : ∀ c, S.M c = φ (QuantumTorus.toFractionField qHalf ω (QuantumTorus.e qHalf ω (η c))))
    (c d : ι → ℤ) : ω (η c) (η d) = c ⬝ᵥ S.frameMatrix *ᵥ d :=
  S.isToricFrame.form_eq_of_mul qHalf_zpow_eq_one S.skew S.isFrameMatrix_frameMatrix.2
    (IsToricFrame.mul h) c d

/-- The toric frame of a pair multiplies by the rule of the quantum torus of the matrix of its
form: `M c * M d = q ^ (Λ_M(c, d) / 2) • M (c + d)`. -/
theorem M_mul_M (S : Labelling ω ι) (c d : ι → ℤ) :
    S.M c * S.M d = qHalf ^ (c ⬝ᵥ S.frameMatrix *ᵥ d) • S.M (c + d) :=
  S.M_mul c d

omit [DecidableEq ι] in
/-- The matrix of the form of the standard frame of a skew-symmetric matrix is that matrix. -/
theorem isFrameMatrix_monomial (Λ : Matrix ι ι ℤ) (hΛ : ∀ i j, Λ i j = -Λ j i) :
    IsFrameMatrix (TorusModel.monomial qHalf Λ) Λ :=
  ⟨hΛ, TorusModel.monomial_commutation qHalf Λ hΛ⟩

/-- A pair whose toric frame is the standard frame of a skew-symmetric matrix has that matrix
as the matrix of the form of its frame. -/
theorem frameMatrix_eq_of_monomial (Λ : Matrix ι ι ℤ) (hΛ : ∀ i j, Λ i j = -Λ j i)
    (S : Labelling (TorusModel.form Λ) ι) (hS : S.M = TorusModel.monomial qHalf Λ) :
    S.frameMatrix = Λ :=
  S.frameMatrix_of_monomial hΛ hS

/-! ### Consequences of compatibility -/

/-- The integers of the compatibility condition of a pair are positive. -/
theorem d_pos (S : Labelling ω ι) (j : S.ex) : 0 < S.d j :=
  S.d_pos j

/-- The form of the toric frame of a pair pairs the column of the exchange matrix at an
exchangeable index `j` with a vector `α` to `d j * α j`: the column is orthogonal to all basis
vectors but that of `j`. -/
theorem col_dotProduct_frameMatrix (S : Labelling ω ι) (j : S.ex) (α : ι → ℤ) :
    (fun i => S.B i j) ⬝ᵥ S.frameMatrix *ᵥ α = S.d j * α j :=
  S.col_dotProduct j α

/-- The diagonal entries of the exchange matrix of a pair vanish. -/
theorem B_apply_self (S : Labelling ω ι) (j : S.ex) : S.B j j = 0 :=
  S.B_self j

/-- The principal part of the exchange matrix of a pair is skew-symmetrizable, with the
integers of the compatibility condition as symmetrizer. -/
theorem d_mul_B (S : Labelling ω ι) (j l : S.ex) : S.d j * S.B j l = -(S.d l * S.B l j) :=
  S.d_mul_B j l

/-- The exchange matrix of a pair has independent columns: it is of full rank. -/
theorem mulVec_injective (S : Labelling ω ι) : Function.Injective S.B.mulVec := by
  intro x y h
  have h1 : S.B *ᵥ (x - y) = 0 := by rw [mulVec_sub, h, sub_self]
  exact sub_eq_zero.1 (S.eq_zero_of_mulVec_eq_zero h1)

/-- A lattice with a pair of a toric frame and an exchange matrix with the indices `ι` is
isomorphic to the lattice of integer vectors with these indices. -/
theorem nonempty_addEquiv (S : Labelling ω ι) : Nonempty ((ι → ℤ) ≃+ L) := by
  obtain ⟨-, η, -⟩ := S.isToricFrame
  exact ⟨η⟩

/-! ### Relabellings -/

/-- Every pair is its own relabelling by the identity. -/
theorem isRelabelling_one (S : Labelling ω ι) : S.IsRelabelling 1 S :=
  Labelling.IsRelabelling.refl S

/-- A relabelling is undone by the relabelling by the inverse permutation. -/
theorem isRelabelling_inv {σ : Equiv.Perm ι} {S S' : Labelling ω ι} (h : S.IsRelabelling σ S') :
    S'.IsRelabelling σ⁻¹ S :=
  h.symm

/-- Relabellings compose to the relabelling by the product of the permutations. -/
theorem isRelabelling_mul {σ τ : Equiv.Perm ι} {S S' S'' : Labelling ω ι}
    (h : S.IsRelabelling σ S') (h' : S'.IsRelabelling τ S'') : S.IsRelabelling (τ * σ) S'' :=
  h.trans h'

/-- Every pair has a relabelling by every permutation of the indices. -/
theorem exists_isRelabelling (S : Labelling ω ι) (σ : Equiv.Perm ι) :
    ∃ S' : Labelling ω ι, S.IsRelabelling σ S' :=
  S.exists_isRelabelling σ

/-- The relabelling of a pair by a permutation is unique. -/
theorem isRelabelling_unique {σ : Equiv.Perm ι} {S S₁ S₂ : Labelling ω ι}
    (h₁ : S.IsRelabelling σ S₁) (h₂ : S.IsRelabelling σ S₂) : S₁ = S₂ := by
  have hex : ∀ {S' : Labelling ω ι}, S.IsRelabelling σ S' → ∀ j, j ∈ S'.ex ↔ σ⁻¹ j ∈ S.ex := by
    intro S' h j
    rw [← h.2.1 (σ⁻¹ j)]
    simp
  refine Labelling.ext' (funext fun c => (h₁.1 c).trans (h₂.1 c).symm)
    (Finset.ext fun j => (hex h₁ j).trans (hex h₂ j).symm) fun i j₁ j₂ hj => ?_
  have hmem : σ⁻¹ (j₁ : ι) ∈ S.ex := (hex h₁ j₁).1 j₁.2
  have e₁ := h₁.2.2 (σ⁻¹ i) ⟨σ⁻¹ (j₁ : ι), hmem⟩ j₁ (by simp)
  have e₂ := h₂.2.2 (σ⁻¹ i) ⟨σ⁻¹ (j₁ : ι), hmem⟩ j₂ (by simp [← hj])
  have h3 : σ (σ⁻¹ i) = i := by simp
  rw [h3] at e₁ e₂
  rw [e₁, e₂]

/-- Two pairs give the same quantum seed exactly when one is a relabelling of the other. -/
theorem toSeed_eq_iff {S S' : Labelling ω ι} :
    S.toSeed = S'.toSeed ↔ ∃ σ, S.IsRelabelling σ S' :=
  Labelling.toSeed_eq_iff

/-- Every quantum seed is given by a pair. -/
theorem exists_toSeed_eq (s : ToricSeed ω ι) : ∃ S : Labelling ω ι, S.toSeed = s :=
  Quot.exists_rep s

/-- The number of exchangeable indices is the same for all pairs giving a quantum seed. -/
theorem card_ex_eq_of_toSeed_eq {S S' : Labelling ω ι} (h : S.toSeed = S'.toSeed) :
    S.ex.card = S'.ex.card := by
  obtain ⟨σ, hσ⟩ := Labelling.toSeed_eq_iff.1 h
  have h1 : S'.ex = S.ex.map σ.toEmbedding := by
    ext j
    rw [Finset.mem_map]
    constructor
    · intro hj
      refine ⟨σ⁻¹ j, ?_, by simp⟩
      rw [← hσ.2.1 (σ⁻¹ j)]
      simpa using hj
    · rintro ⟨a, ha, rfl⟩
      exact (hσ.2.1 a).2 ha
  rw [h1, Finset.card_map]

/-- The set of the values of the toric frame at the basis vectors, the cluster with the
frozen variables, is the same for all pairs giving a quantum seed. -/
theorem range_M_single_eq_of_toSeed_eq {S S' : Labelling ω ι} (h : S.toSeed = S'.toSeed) :
    Set.range (fun i => S.M (Pi.single i 1)) = Set.range fun i => S'.M (Pi.single i 1) := by
  obtain ⟨σ, hσ⟩ := Labelling.toSeed_eq_iff.1 h
  have key : ∀ i, S'.M (Pi.single (σ i) 1) = S.M (Pi.single i 1) := by
    intro i
    rw [hσ.1]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun h' => hk (σ.injective h'))]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, key i⟩
  · rintro ⟨i, rfl⟩
    refine ⟨σ⁻¹ i, ?_⟩
    have := key (σ⁻¹ i)
    simpa using this.symm

/-- The matrix of the form of the toric frame of a relabelled pair is the relabelled matrix,
and the integers of its compatibility condition are the relabelled integers. -/
theorem frameMatrix_and_d_of_isRelabelling {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : S.IsRelabelling σ S') :
    (∀ i j, S'.frameMatrix (σ i) (σ j) = S.frameMatrix i j) ∧
      ∀ (j : S.ex) (j' : S'.ex), (j' : ι) = σ j → S'.d j' = S.d j :=
  ⟨h.frameMatrix, h.d⟩

/-! ### Quantum seeds of skew-symmetric type -/

/-- A pair whose exchange matrix has a skew-symmetric principal part gives a quantum seed of
skew-symmetric type with the same toric frame, the opposite exchange matrix, and the matrix of
the form of the frame as compatibility matrix. -/
theorem exists_quantumSeed (S : Labelling ω ι) (h : ∀ i j : S.ex, S.B i j = -S.B j i) :
    ∃ T : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) S.ex,
      T.M = S.M ∧ T.B = -S.B ∧ T.Λ = S.frameMatrix := by
  refine ⟨⟨-S.B, S.frameMatrix, S.M, fun i j => ?_, S.frameMatrix_skew,
    ⟨fun i => if hi : i ∈ S.ex then S.d ⟨i, hi⟩ else 1, fun i => ?_,
      (QuantumSeed.compatible_iff_form _ _ _).2 fun α l => ?_⟩, S.M_mul,
    S.isToricFrame.linearIndependent, S.isToricFrame.exists_fraction⟩, rfl, rfl, rfl⟩
  · simp only [Matrix.neg_apply, h i j]
  · by_cases hi : i ∈ S.ex
    · simp only [dif_pos hi]
      exact S.d_pos _
    · simp only [dif_neg hi]
      exact one_pos
  · have h1 : (fun m => (-S.B) m l) = -fun i => S.B i l := rfl
    rw [h1, mulVec_neg, dotProduct_neg, S.dotProduct_col, dif_pos l.2]
    ring

/-- Every quantum seed is given by a pair which, when its exchange matrix has a skew-symmetric
principal part, gives a quantum seed of skew-symmetric type with the same toric frame and the
opposite exchange matrix. -/
theorem exists_quantumSeed_of_toricSeed (s : ToricSeed ω ι) :
    ∃ S : Labelling ω ι, S.toSeed = s ∧ ((∀ i j : S.ex, S.B i j = -S.B j i) →
      ∃ T : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) S.ex,
        T.M = S.M ∧ T.B = -S.B ∧ T.Λ = S.frameMatrix) := by
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  exact ⟨S, rfl, exists_quantumSeed S⟩

/-- A quantum seed of skew-symmetric type in the skew field of fractions of a quantum torus
over `ℤ[q ^ (± 1 / 2)]`, whose compatibility matrix is the Gram matrix of the form of the
lattice transported by a lattice isomorphism, gives a pair with the same toric frame, the
opposite exchange matrix, and the compatibility matrix as the matrix of the form of the
frame. -/
theorem exists_labelling_of_quantumSeed {ex : Finset ι}
    (T : QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex)
    (η : (ι → ℤ) ≃+ L) (hη : ∀ c d, ω (η c) (η d) = c ⬝ᵥ T.Λ *ᵥ d) :
    ∃ S : Labelling ω ι, S.M = T.M ∧ S.ex = ex ∧
      (∀ (i : ι) (j : S.ex) (j' : ex), (j : ι) = j' → S.B i j = -T.B i j') ∧
      S.frameMatrix = T.Λ := by
  obtain ⟨D, hD, hc⟩ := T.compatible
  have hframe : IsFrameMatrix T.M T.Λ := ⟨T.Λ_skew, commutation_of_mul T.Λ_skew T.M_mul⟩
  have hskew : ∀ a b, ω a b = -ω b a := by
    intro a b
    have h1 := hη (η.symm a) (η.symm b)
    have h2 := hη (η.symm b) (η.symm a)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h1 h2
    rw [h1, h2]
    exact dotProduct_mulVec_skew T.Λ_skew _ _
  let S : Labelling ω ι := Labelling.mk T.M ex (-T.B) hskew (T.isToricFrame η hη)
    ⟨T.Λ, hframe, fun j => D j, fun j => hD j, fun j i => by
      have h1 := congrFun (congrFun hc i) j
      rw [Matrix.diagonal_mul] at h1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
        at h1 ⊢
      rw [Finset.sum_congr rfl fun k _ => show -T.B k j * T.Λ k i = T.Λ i k * T.B k j by
        rw [T.Λ_skew k i]; ring]
      rw [h1]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]⟩
  refine ⟨S, rfl, rfl, fun i j j' hj => ?_, (S.frameMatrix_eq hframe).symm⟩
  have : j = j' := Subtype.ext hj
  rw [this]
  rfl

end General

/-! ### The seed of type `A₁` with one frozen index -/

section Examples

/-- The skew-symmetric matrix of the quantum torus with two generators `X₀` and `X₁` and the
relation `X₀ * X₁ = q⁻¹ • (X₁ * X₀)`. -/
def Λ₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- The matrix `Λ₂` is skew-symmetric. -/
theorem Λ₂_skew : ∀ i j, Λ₂ i j = -Λ₂ j i := fun i j => by
  fin_cases i <;> fin_cases j <;> rfl

/-- The standard frame of the matrix `Λ₂` and the exchange matrix with the single column
`(0, 1)` at the index `0` form a pair: the quantum seed of type `A₁` with one frozen index. -/
theorem exists_labelling_Λ₂ :
    ∃ S : Labelling (TorusModel.form Λ₂) (Fin 2), S.M = TorusModel.monomial qHalf Λ₂ ∧
      S.ex = {0} ∧ ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0 :=
  ⟨Labelling.standard Λ₂ Λ₂_skew {0} (Matrix.of fun i _ => if i = 1 then 1 else 0) (fun _ => 1)
    (fun _ => one_pos) (by decide), rfl, rfl, fun _ _ => rfl⟩

/-- In a pair of the standard frame of `Λ₂` with the column `(0, 1)`, the integers of the
compatibility condition are `1`. -/
theorem d_eq_one_of_Λ₂ (S : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hM : S.M = TorusModel.monomial qHalf Λ₂)
    (hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0) (j : S.ex) :
    S.d j = 1 := by
  have hΛ := S.frameMatrix_of_monomial Λ₂_skew hM
  have hd : S.d j = Λ₂ 1 j := by
    simp only [Labelling.d, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hB, hΛ]
    simp
  have hpos := S.d_pos j
  rw [hd] at hpos ⊢
  have h2 : ∀ a : Fin 2, 0 < Λ₂ 1 a → Λ₂ 1 a = 1 := by
    intro a
    fin_cases a <;> simp [Λ₂]
  exact h2 _ hpos

/-- The same frame with the doubled column `(0, 2)` also forms a pair, with the integer `2` in
its compatibility condition. -/
theorem exists_labelling_Λ₂_two :
    ∃ S : Labelling (TorusModel.form Λ₂) (Fin 2), S.M = TorusModel.monomial qHalf Λ₂ ∧
      S.ex = {0} ∧ (∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 2 else 0) ∧
      ∀ j : S.ex, S.d j = 2 := by
  let S : Labelling (TorusModel.form Λ₂) (Fin 2) :=
    Labelling.standard Λ₂ Λ₂_skew {0} (Matrix.of fun i _ => if i = 1 then 2 else 0) (fun _ => 2)
      (fun _ => two_pos) (by decide)
  refine ⟨S, rfl, rfl, fun _ _ => rfl, fun j => ?_⟩
  have hΛ := S.frameMatrix_of_monomial Λ₂_skew rfl
  obtain ⟨j, hj⟩ := j
  have hj0 : j = 0 := Finset.mem_singleton.1 hj
  subst hj0
  simp only [Labelling.d, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hΛ]
  rfl

/-- The standard frame of `Λ₂` and the opposite column `(0, -1)` do not form a pair: the sign
of the exchange matrix is fixed by the positivity in the compatibility condition. -/
theorem not_exists_labelling_Λ₂_neg :
    ¬ ∃ S : Labelling (TorusModel.form Λ₂) (Fin 2), S.M = TorusModel.monomial qHalf Λ₂ ∧
      S.ex = {0} ∧ ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then -1 else 0 := by
  rintro ⟨S, hM, hex, hB⟩
  have hΛ := S.frameMatrix_of_monomial Λ₂_skew hM
  have h0 : (0 : Fin 2) ∈ S.ex := by rw [hex]; exact Finset.mem_singleton_self 0
  have hpos := S.d_pos ⟨0, h0⟩
  simp only [Labelling.d, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hB, hΛ]
    at hpos
  revert hpos
  decide

/-- The standard frame of `Λ₂` and the column `(1, 1)` do not form a pair: the column of an
exchangeable index must be orthogonal to the other basis vectors. -/
theorem not_exists_labelling_Λ₂_one :
    ¬ ∃ S : Labelling (TorusModel.form Λ₂) (Fin 2), S.M = TorusModel.monomial qHalf Λ₂ ∧
      S.ex = {0} ∧ ∀ (i : Fin 2) (j : S.ex), S.B i j = 1 := by
  rintro ⟨S, hM, hex, hB⟩
  have hΛ := S.frameMatrix_of_monomial Λ₂_skew hM
  have h0 : (0 : Fin 2) ∈ S.ex := by rw [hex]; exact Finset.mem_singleton_self 0
  have h1 := S.transpose_mul_frameMatrix ⟨0, h0⟩ 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hB] at h1
  rw [hΛ] at h1
  simp [Λ₂] at h1

/-- A constant map is not the toric frame of a pair. -/
theorem not_exists_labelling_const :
    ¬ ∃ S : Labelling (0 : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) →+ ℤ) (Fin 1), S.M = fun _ => 1 := by
  rintro ⟨S, hM⟩
  have h1 := S.isToricFrame.linearIndependent.injective
  rw [hM] at h1
  have h2 : (0 : Fin 1 → ℤ) = Pi.single 0 1 := h1 rfl
  have h3 := congrFun h2 0
  simp at h3

/-- There is no pair over a lattice whose form is not skew-symmetric. -/
theorem isEmpty_labelling_one :
    IsEmpty (Labelling (TorusModel.form (1 : Matrix (Fin 1) (Fin 1) ℤ)) (Fin 1)) := by
  refine ⟨fun S => ?_⟩
  have h := S.skew (Pi.single 0 1) (Pi.single 0 1)
  rw [TorusModel.form_single] at h
  revert h
  decide

/-- Two pairs with the standard frame of `Λ₂` and the columns `(0, 1)` and `(0, 2)` give
different quantum seeds: the exchange matrix is part of a seed. -/
theorem toSeed_ne_of_two_smul (S S' : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hex : S.ex = {0})
    (hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0)
    (hB' : ∀ (i : Fin 2) (j : S'.ex), S'.B i j = if i = 1 then 2 else 0) :
    S.toSeed ≠ S'.toSeed := by
  intro h
  obtain ⟨σ, hσ⟩ := Labelling.toSeed_eq_iff.1 h
  have h0 : (0 : Fin 2) ∈ S.ex := by rw [hex]; exact Finset.mem_singleton_self 0
  have h0' : σ 0 ∈ S'.ex := (hσ.2.1 0).2 h0
  have h1 := hσ.2.2 (σ⁻¹ 1) ⟨0, h0⟩ ⟨σ 0, h0'⟩ rfl
  have h2 := hσ.2.2 (σ⁻¹ 0) ⟨0, h0⟩ ⟨σ 0, h0'⟩ rfl
  rw [hB, hB'] at h1 h2
  have h3 : σ (σ⁻¹ 1) = 1 := by simp
  have h4 : σ (σ⁻¹ 0) = 0 := by simp
  rw [h3, if_pos rfl] at h1
  rw [h4, if_neg (by decide)] at h2
  split_ifs at h1 h2 <;> omega

/-- The pair of the standard frame of `Λ₂` with the column `(0, 1)` at the index `0` and the
pair with the two indices interchanged give the same quantum seed. -/
theorem toSeed_eq_of_swap (S S' : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hM : S.M = TorusModel.monomial qHalf Λ₂) (hex : S.ex = {0})
    (hB : ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0)
    (hM' : S'.M = fun c => TorusModel.monomial qHalf Λ₂ fun i => c (Equiv.swap 0 1 i))
    (hex' : S'.ex = {1})
    (hB' : ∀ (i : Fin 2) (j : S'.ex), S'.B i j = if i = 0 then 1 else 0) :
    S.toSeed = S'.toSeed := by
  refine Labelling.toSeed_eq_iff.2 ⟨Equiv.swap 0 1, fun c => ?_, fun j => ?_, fun i j j' _ => ?_⟩
  · rw [hM', hM]
  · rw [hex, hex', Finset.mem_singleton, Finset.mem_singleton]
    fin_cases j <;> decide
  · rw [hB, hB']
    fin_cases i <;> decide

/-- Two different pairs can give the same quantum seed. -/
theorem exists_ne_and_toSeed_eq :
    ∃ S S' : Labelling (TorusModel.form Λ₂) (Fin 2), S ≠ S' ∧ S.toSeed = S'.toSeed := by
  obtain ⟨S, hM, hex, hB⟩ := exists_labelling_Λ₂
  obtain ⟨S', hS'⟩ := S.exists_isRelabelling (Equiv.swap 0 1)
  refine ⟨S, S', fun h => ?_, Labelling.toSeed_eq_iff.2 ⟨_, hS'⟩⟩
  have h1 := (hS'.2.1 0).2 (by rw [hex]; exact Finset.mem_singleton_self 0)
  rw [← h, hex] at h1
  revert h1
  decide

/-- The pair of the standard frame of `Λ₂` and a pair with the inverse frame `c ↦ X ^ (-c)`
give different quantum seeds: the toric frame is part of a seed. -/
theorem toSeed_ne_of_neg (S S' : Labelling (TorusModel.form Λ₂) (Fin 2))
    (hM : S.M = TorusModel.monomial qHalf Λ₂)
    (hM' : S'.M = fun c => TorusModel.monomial qHalf Λ₂ (-c)) : S.toSeed ≠ S'.toSeed := by
  intro h
  obtain ⟨σ, hσ⟩ := Labelling.toSeed_eq_iff.1 h
  have h1 := hσ.1 (Pi.single (σ 0) 1)
  rw [hM, hM'] at h1
  have h2 := (TorusModel.linearIndependent_monomial qHalf Λ₂).injective h1
  have h3 := congrFun h2 0
  have h4 : (Pi.single (σ 0) 1 : Fin 2 → ℤ) 0 = 0 ∨ (Pi.single (σ 0) 1 : Fin 2 → ℤ) 0 = 1 := by
    by_cases h0 : (0 : Fin 2) = σ 0
    · right
      rw [← h0]
      simp
    · left
      exact Pi.single_eq_of_ne h0 _
  simp only [Pi.neg_apply, Pi.single_eq_same] at h3
  omega

/-- The inverse frame `c ↦ X ^ (-c)` of `Λ₂` with the column `(0, 1)` is a pair. -/
theorem exists_labelling_Λ₂_neg_frame :
    ∃ S : Labelling (TorusModel.form Λ₂) (Fin 2),
      (S.M = fun c => TorusModel.monomial qHalf Λ₂ (-c)) ∧ S.ex = {0} ∧
        ∀ (i : Fin 2) (j : S.ex), S.B i j = if i = 1 then 1 else 0 := by
  have hframe : IsFrameMatrix (fun c => TorusModel.monomial qHalf Λ₂ (-c)) Λ₂ := by
    refine ⟨Λ₂_skew, fun c d => ?_⟩
    have h := TorusModel.monomial_commutation qHalf Λ₂ Λ₂_skew (-c) (-d)
    rw [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at h
    exact h
  exact ⟨Labelling.mk (fun c => TorusModel.monomial qHalf Λ₂ (-c)) {0}
    (Matrix.of fun i _ => if i = 1 then 1 else 0) (TorusModel.form_skew Λ₂ Λ₂_skew)
    ⟨AlgEquiv.refl, AddEquiv.neg _, fun _ => rfl⟩
    ⟨Λ₂, hframe, fun _ => 1, fun _ => one_pos, by decide⟩, rfl, rfl, fun _ _ => rfl⟩

/-! ### The seed of type `A₂` with principal coefficients -/

/-- The skew-symmetric matrix of the quantum torus of the seed of type `A₂` with principal
coefficients: the indices `0` and `1` are exchangeable, the indices `2` and `3` are frozen. -/
def ΛA₂ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 1, 0]

/-- The exchange matrix of type `A₂` with principal coefficients in its columns `0` and `1`:
the principal part `!![0, 1; -1, 0]` above the identity matrix. -/
def BA₂ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; -1, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The matrix `ΛA₂` is skew-symmetric. -/
theorem ΛA₂_skew : ∀ i j, ΛA₂ i j = -ΛA₂ j i := fun i j => by
  fin_cases i <;> fin_cases j <;> rfl

/-- The standard frame of the matrix `ΛA₂` and the exchange matrix of type `A₂` with principal
coefficients form a pair, with the integers `1` in its compatibility condition: the initial
quantum seed of type `A₂` with principal coefficients. -/
theorem exists_labelling_A₂ :
    ∃ S : Labelling (TorusModel.form ΛA₂) (Fin 4), S.M = TorusModel.monomial qHalf ΛA₂ ∧
      S.ex = {0, 1} ∧ (∀ (i : Fin 4) (j : S.ex), S.B i j = BA₂ i j) ∧ ∀ j : S.ex, S.d j = 1 := by
  let S : Labelling (TorusModel.form ΛA₂) (Fin 4) :=
    Labelling.standard ΛA₂ ΛA₂_skew {0, 1} (Matrix.of fun i j => BA₂ i j) (fun _ => 1)
      (fun _ => one_pos) (by decide)
  refine ⟨S, rfl, rfl, fun _ _ => rfl, fun j => ?_⟩
  have hΛ := S.frameMatrix_of_monomial ΛA₂_skew rfl
  simp only [Labelling.d, hΛ]
  revert j
  decide

/-- In the quantum torus of the seed of type `A₂` with principal coefficients, the cluster
variables `X₀` and `X₁` commute, and `X₀ * X₂ = q⁻¹ • (X₂ * X₀)`. -/
theorem monomial_ΛA₂_commutation :
    TorusModel.monomial qHalf ΛA₂ (Pi.single 0 1) * TorusModel.monomial qHalf ΛA₂ (Pi.single 1 1) =
        TorusModel.monomial qHalf ΛA₂ (Pi.single 1 1) *
          TorusModel.monomial qHalf ΛA₂ (Pi.single 0 1) ∧
      TorusModel.monomial qHalf ΛA₂ (Pi.single 0 1) *
          TorusModel.monomial qHalf ΛA₂ (Pi.single 2 1) =
        qHalf ^ (-2 : ℤ) • (TorusModel.monomial qHalf ΛA₂ (Pi.single 2 1) *
          TorusModel.monomial qHalf ΛA₂ (Pi.single 0 1)) := by
  constructor
  · have h := TorusModel.monomial_commutation qHalf ΛA₂ ΛA₂_skew (Pi.single 0 1) (Pi.single 1 1)
    rw [mulVec_single_one, single_one_dotProduct] at h
    have e : ΛA₂.col 1 0 = 0 := rfl
    rw [e, mul_zero, zpow_zero, one_smul] at h
    exact h
  · have h := TorusModel.monomial_commutation qHalf ΛA₂ ΛA₂_skew (Pi.single 0 1) (Pi.single 2 1)
    rw [mulVec_single_one, single_one_dotProduct] at h
    have e : ΛA₂.col 2 0 = -1 := rfl
    rw [e] at h
    exact h

end Examples

end ToricSeedSanity

end Cluster
