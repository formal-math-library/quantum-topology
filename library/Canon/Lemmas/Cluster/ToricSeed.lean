import Canon.Cluster.ToricSeed
import Canon.Lemmas.Cluster.ToricFrameSeed
import Canon.Lemmas.Cluster.ToricFrameForm

/-!
# Pairs of a toric frame and an exchange matrix

Everything here is a helper for proofs; no notion of the library is defined in this file.

First properties of the pairs `Cluster.ToricSeed.Labelling` that give the quantum seeds of
Berenstein and Zelevinsky: the matrix of the form of the toric frame is unique, the frame
multiplies by the rule of the quantum torus of that matrix, the compatibility condition reads
`Λ_M(bʲ, α) = d j * α j` on the columns `bʲ` of the exchange matrix, and freezing all
exchangeable indices but one gives a quantum seed of skew-symmetric type in the sense of
`Cluster.QuantumSeed`.

## Main definitions and results

* `Cluster.ToricSeed.IsFrameMatrix.unique`: the matrix of the form of a toric frame is unique.
* `Cluster.ToricSeed.Labelling.M_mul`: the multiplication rule of the toric frame of a pair.
* `Cluster.ToricSeed.Labelling.col_dotProduct`: the compatibility condition on the form.
* `Cluster.ToricSeed.Labelling.seedAt`: the quantum seed with one exchangeable index made from a
  pair.
-/

namespace Cluster

namespace ToricSeed

open Skein Matrix

/-- The unit `q ^ (1 / 2)` is not a root of unity. -/
theorem qHalf_zpow_eq_one (n : ℤ) (h : qHalf ^ n = 1) : n = 0 :=
  LaurentPolynomial.zpow_eq_one_of_val_eq_T rfl h

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  {M : (ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω}

/-- A skew-symmetric matrix giving the multiplication rule of a map gives its commutation
rule. -/
theorem isFrameMatrix_of_mul {Λ' : Matrix ι ι ℤ} (hΛ : ∀ i j, Λ' i j = -Λ' j i)
    (hmul : ∀ c d, M c * M d = qHalf ^ (c ⬝ᵥ Λ' *ᵥ d) • M (c + d)) : IsFrameMatrix M Λ' :=
  ⟨hΛ, commutation_of_mul hΛ hmul⟩

/-- The toric frame of a lattice with a skew-symmetric form multiplies by the rule of the
quantum torus of the matrix of its form. -/
theorem IsFrameMatrix.mul (hω : ∀ a b, ω a b = -ω b a) (hM : IsToricFrame qHalf ω M)
    {Λ' : Matrix ι ι ℤ} (h : IsFrameMatrix M Λ') (c d : ι → ℤ) :
    M c * M d = qHalf ^ (c ⬝ᵥ Λ' *ᵥ d) • M (c + d) :=
  hM.mul_of_commutation qHalf_zpow_eq_one hω h.2 c d

/-- The matrix of the form of a toric frame is unique. -/
theorem IsFrameMatrix.unique (hM : IsToricFrame qHalf ω M) [DecidableEq ι]
    {Λ₁ Λ₂ : Matrix ι ι ℤ} (h₁ : IsFrameMatrix M Λ₁) (h₂ : IsFrameMatrix M Λ₂) : Λ₁ = Λ₂ :=
  hM.commutation_unique qHalf_zpow_eq_one h₁.2 h₂.2

namespace Labelling

variable [DecidableEq ι] (S : Labelling ω ι)

/-- The form of the lattice of a pair is skew-symmetric. -/
theorem skew (S : Labelling ω ι) : ∀ a b, ω a b = -ω b a :=
  S.2.1

/-- The map of a pair is a toric frame. -/
theorem isToricFrame : IsToricFrame qHalf ω S.M :=
  S.2.2.1

/-- The matrix of the form of the toric frame of a pair and its exchange matrix are
compatible. -/
theorem compatible : ∃ Λ' : Matrix ι ι ℤ, IsFrameMatrix S.M Λ' ∧
    ∃ d : S.ex → ℤ, (∀ j, 0 < d j) ∧
      ∀ (j : S.ex) (i : ι), (S.Bᵀ * Λ') j i = if i = j then d j else 0 :=
  S.2.2.2

/-- The pair made of a toric frame of a lattice with a skew-symmetric form and of an exchange
matrix that is compatible with the matrix of the form of the frame. -/
def mk (M : (ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) (ex : Finset ι)
    (B : Matrix ι ex ℤ) (hω : ∀ a b, ω a b = -ω b a) (hM : IsToricFrame qHalf ω M)
    (hc : ∃ Λ' : Matrix ι ι ℤ, IsFrameMatrix M Λ' ∧ ∃ d : ex → ℤ, (∀ j, 0 < d j) ∧
      ∀ (j : ex) (i : ι), (Bᵀ * Λ') j i = if i = j then d j else 0) : Labelling ω ι :=
  ⟨(M, ⟨ex, B⟩), hω, hM, hc⟩

/-- The chosen matrix of a pair is the matrix of the form of its toric frame. -/
theorem isFrameMatrix_frameMatrix : IsFrameMatrix S.M S.frameMatrix :=
  S.compatible.choose_spec.1

/-- The matrix of the form of the toric frame of a pair is skew-symmetric. -/
theorem frameMatrix_skew (i j : ι) : S.frameMatrix i j = -S.frameMatrix j i :=
  S.isFrameMatrix_frameMatrix.1 i j

/-- Any matrix of the form of the toric frame of a pair is the chosen one. -/
theorem frameMatrix_eq {Λ' : Matrix ι ι ℤ} (h : IsFrameMatrix S.M Λ') : Λ' = S.frameMatrix :=
  h.unique S.isToricFrame S.isFrameMatrix_frameMatrix

/-- The toric frame of a pair multiplies by the rule of the quantum torus of its matrix. -/
theorem M_mul (c d : ι → ℤ) :
    S.M c * S.M d = qHalf ^ (c ⬝ᵥ S.frameMatrix *ᵥ d) • S.M (c + d) :=
  S.isFrameMatrix_frameMatrix.mul S.skew S.isToricFrame c d

/-- The compatibility condition of a pair: the product `Bᵀ * Λ_M` has the entry `d j` in
column `j` of row `j` and zero entries elsewhere. -/
theorem transpose_mul_frameMatrix (j : S.ex) (i : ι) :
    (S.Bᵀ * S.frameMatrix) j i = if i = j then S.d j else 0 := by
  obtain ⟨d, -, hd⟩ := S.compatible.choose_spec.2
  have h1 : S.d j = d j := by
    have := hd j j
    rw [if_pos rfl] at this
    exact this
  rw [h1]
  exact hd j i

/-- The integers of the compatibility condition of a pair are positive. -/
theorem d_pos (j : S.ex) : 0 < S.d j := by
  obtain ⟨d, hpos, hd⟩ := S.compatible.choose_spec.2
  have h1 : S.d j = d j := by
    have := hd j j
    rw [if_pos rfl] at this
    exact this
  rw [h1]
  exact hpos j

/-- The compatibility condition of a pair on the form: the column of the exchange matrix at the
exchangeable index `j` pairs with a vector `α` to `d j * α j`. -/
theorem col_dotProduct (j : S.ex) (α : ι → ℤ) :
    (fun i => S.B i j) ⬝ᵥ S.frameMatrix *ᵥ α = S.d j * α j := by
  have h1 : ∀ i, ((fun i => S.B i j) ᵥ* S.frameMatrix) i = if i = j then S.d j else 0 := by
    intro i
    rw [← S.transpose_mul_frameMatrix j i]
    simp [vecMul, dotProduct, Matrix.mul_apply]
  rw [dotProduct_mulVec]
  simp only [dotProduct, h1]
  simp

/-- The compatibility condition of a pair on the form, with the column in the second place. -/
theorem dotProduct_col (j : S.ex) (α : ι → ℤ) :
    α ⬝ᵥ S.frameMatrix *ᵥ (fun i => S.B i j) = -(S.d j * α j) := by
  rw [dotProduct_mulVec_skew S.frameMatrix_skew, S.col_dotProduct]

/-- The diagonal entries of the exchange matrix of a pair vanish. -/
theorem B_self (j : S.ex) : S.B j j = 0 := by
  have h1 := S.col_dotProduct j (fun i => S.B i j)
  have h2 := dotProduct_mulVec_skew S.frameMatrix_skew (fun i => S.B i j) (fun i => S.B i j)
  have h3 : S.d j * S.B j j = 0 := by omega
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (S.d_pos j).ne'
  · exact h

/-- The rows of the exchange matrix of a pair at the exchangeable indices form a
skew-symmetrizable matrix, with the integers of the compatibility condition as symmetrizer. -/
theorem d_mul_B (j l : S.ex) : S.d j * S.B j l = -(S.d l * S.B l j) := by
  have h1 := S.col_dotProduct j (fun i => S.B i l)
  have h2 := S.col_dotProduct l (fun i => S.B i j)
  have h3 := dotProduct_mulVec_skew S.frameMatrix_skew (fun i => S.B i j) (fun i => S.B i l)
  omega

/-- The columns of the exchange matrix of a pair are linearly independent: a combination of
them that vanishes has zero coefficients. -/
theorem eq_zero_of_mulVec_eq_zero {x : S.ex → ℤ} (h : S.B *ᵥ x = 0) : x = 0 := by
  funext l
  have h1 : (S.frameMatrix *ᵥ (S.B *ᵥ x)) l = 0 := by rw [h, mulVec_zero]; rfl
  rw [mulVec_mulVec] at h1
  have h2 : ∀ j : S.ex, (S.frameMatrix * S.B) l j = -(if (l : ι) = j then S.d j else 0) := by
    intro j
    rw [← S.transpose_mul_frameMatrix j l]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [S.frameMatrix_skew l k]
    ring
  simp only [mulVec, dotProduct, h2] at h1
  rw [Finset.sum_eq_single l] at h1
  · rw [if_pos rfl] at h1
    have h3 : S.d l * x l = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (S.d_pos l).ne'
    · exact h4
  · intro j _ hj
    rw [if_neg fun h' => hj (Subtype.ext h'.symm)]
    simp
  · intro h'
    exact absurd (Finset.mem_univ l) h'

/-- Two pairs with the same toric frame, the same exchangeable indices and the same exchange
matrix are equal. -/
theorem ext' {S S' : Labelling ω ι} (hM : S.M = S'.M) (hex : S.ex = S'.ex)
    (hB : ∀ (i : ι) (j : S.ex) (j' : S'.ex), (j : ι) = j' → S.B i j = S'.B i j') : S = S' := by
  obtain ⟨⟨M, ex, B⟩, h⟩ := S
  obtain ⟨⟨M', ex', B'⟩, h'⟩ := S'
  change M = M' at hM
  change ex = ex' at hex
  subst hM
  subst hex
  have hBB : B = B' := by
    ext i j
    exact hB i j j rfl
  subst hBB
  rfl

/-- Every pair is its own relabelling by the identity permutation. -/
theorem IsRelabelling.refl (S : Labelling ω ι) : IsRelabelling 1 S S :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun i j j' h => by
    have : j' = j := Subtype.ext h
    rw [this]
    rfl⟩

/-- A relabelling by a permutation is undone by the relabelling by the inverse permutation. -/
theorem IsRelabelling.symm {σ : Equiv.Perm ι} {S S' : Labelling ω ι} (h : IsRelabelling σ S S') :
    IsRelabelling σ⁻¹ S' S := by
  refine ⟨fun c => ?_, fun j => ?_, fun i j j' hj => ?_⟩
  · rw [h.1]
    simp
  · rw [← h.2.1 (σ⁻¹ j)]
    simp
  · have h1 := h.2.2 (σ⁻¹ i) j' j (by rw [hj]; simp)
    rw [← h1]
    simp

/-- Relabellings by two permutations compose to the relabelling by their product. -/
theorem IsRelabelling.trans {σ τ : Equiv.Perm ι} {S S' S'' : Labelling ω ι}
    (h : IsRelabelling σ S S') (h' : IsRelabelling τ S' S'') : IsRelabelling (τ * σ) S S'' := by
  refine ⟨fun c => ?_, fun j => ?_, fun i j j'' hj => ?_⟩
  · rw [h'.1, h.1]
    rfl
  · rw [Equiv.Perm.mul_apply, h'.2.1, h.2.1]
  · have hmem : σ j ∈ S'.ex := (h.2.1 j).2 j.2
    have h1 := h.2.2 i j ⟨σ j, hmem⟩ rfl
    have h2 := h'.2.2 (σ i) ⟨σ j, hmem⟩ j'' (by rw [hj]; rfl)
    rw [← h1, ← h2]
    rfl

/-- Two pairs give the same quantum seed exactly when one is a relabelling of the other. -/
theorem toSeed_eq_iff {S S' : Labelling ω ι} :
    S.toSeed = S'.toSeed ↔ ∃ σ, IsRelabelling σ S S' := by
  have heq : Equivalence fun S S' : Labelling ω ι => ∃ σ, IsRelabelling σ S S' :=
    ⟨fun S => ⟨1, IsRelabelling.refl S⟩, fun ⟨σ, h⟩ => ⟨σ⁻¹, h.symm⟩,
      fun ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨τ * σ, h.trans h'⟩⟩
  exact (Quot.eq.trans heq.eqvGen_iff)

/-- The matrix of the form of the toric frame of a relabelled pair is the relabelled matrix. -/
theorem IsRelabelling.frameMatrix {σ : Equiv.Perm ι} {S S' : Labelling ω ι}
    (h : IsRelabelling σ S S') (i j : ι) : S'.frameMatrix (σ i) (σ j) = S.frameMatrix i j := by
  have key : IsFrameMatrix S.M (Matrix.of fun i j => S'.frameMatrix (σ i) (σ j)) := by
    refine ⟨fun i j => S'.frameMatrix_skew _ _, fun c d => ?_⟩
    have h1 := h.symm.1
    rw [h1 c, h1 d, S'.isFrameMatrix_frameMatrix.2]
    congr 3
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  have h2 := S.frameMatrix_eq key
  rw [← h2]
  rfl

/-- The integers of the compatibility condition of a relabelled pair are the relabelled
integers. -/
theorem IsRelabelling.d {σ : Equiv.Perm ι} {S S' : Labelling ω ι} (h : IsRelabelling σ S S')
    (j : S.ex) (j' : S'.ex) (hj : (j' : ι) = σ j) : S'.d j' = S.d j := by
  simp only [Labelling.d, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.2.2 i j j' hj, hj, h.frameMatrix]

/-- A pair whose toric frame is the standard frame of a skew-symmetric matrix has that matrix
as the matrix of the form of its frame. -/
theorem frameMatrix_of_monomial {Λ : Matrix ι ι ℤ} (hΛ : ∀ i j, Λ i j = -Λ j i)
    (S : Labelling (TorusModel.form Λ) ι) (hS : S.M = TorusModel.monomial qHalf Λ) :
    S.frameMatrix = Λ :=
  (S.frameMatrix_eq ⟨hΛ, hS ▸ TorusModel.monomial_commutation qHalf Λ hΛ⟩).symm

/-- The pair of the standard frame of a skew-symmetric integer matrix and an exchange matrix
that is compatible with it. -/
noncomputable def standard (Λ : Matrix ι ι ℤ) (hΛ : ∀ i j, Λ i j = -Λ j i) (ex : Finset ι)
    (B : Matrix ι ex ℤ) (d : ex → ℤ) (hd : ∀ j, 0 < d j)
    (hc : ∀ (j : ex) (i : ι), (Bᵀ * Λ) j i = if i = j then d j else 0) :
    Labelling (TorusModel.form Λ) ι :=
  mk (TorusModel.monomial qHalf Λ) ex B (TorusModel.form_skew Λ hΛ)
    (TorusModel.isToricFrame_monomial qHalf Λ)
    ⟨Λ, ⟨hΛ, TorusModel.monomial_commutation qHalf Λ hΛ⟩, d, hd, hc⟩

/-- The matrix `!![0, -1; 1, 0]` is skew-symmetric. -/
theorem rankTwo_skew (i j : Fin 2) : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j =
    -(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The pair of rank two with one exchangeable index: the standard frame of the matrix
`!![0, -1; 1, 0]`, the exchangeable index `0` and the exchange matrix with the single column
`(0, n)` for a positive integer `n`, which is the integer of its compatibility condition. -/
noncomputable def rankTwo (n : ℤ) (hn : 0 < n) :
    Labelling (TorusModel.form (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)) (Fin 2) :=
  standard _ rankTwo_skew {0} (Matrix.of fun i _ => if i = 1 then n else 0) (fun _ => n)
    (fun _ => hn) (by
      rintro ⟨j, hj⟩ i
      have hj0 : j = 0 := Finset.mem_singleton.1 hj
      subst hj0
      fin_cases i <;> simp [Matrix.mul_apply])

/-- The integers of the compatibility condition of a pair whose toric frame is the standard
frame of a skew-symmetric matrix, in terms of that matrix. -/
theorem d_of_monomial {Λ : Matrix ι ι ℤ} (hΛ : ∀ i j, Λ i j = -Λ j i)
    (S : Labelling (TorusModel.form Λ) ι) (hS : S.M = TorusModel.monomial qHalf Λ) (j : S.ex) :
    S.d j = ∑ i, S.B i j * Λ i j := by
  have h : S.d j = (S.Bᵀ * S.frameMatrix) j j := rfl
  rw [h, S.frameMatrix_of_monomial hΛ hS, Matrix.mul_apply]
  rfl

/-- Every pair has a relabelling by every permutation of the indices. -/
theorem exists_isRelabelling (S : Labelling ω ι) (σ : Equiv.Perm ι) :
    ∃ S' : Labelling ω ι, IsRelabelling σ S S' := by
  have hmem : ∀ j : (S.ex.map σ.toEmbedding : Finset ι), σ⁻¹ (j : ι) ∈ S.ex := by
    rintro ⟨j, hj⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
    simpa using ha
  obtain ⟨φ, η, hη⟩ := S.isToricFrame
  have hframe : IsFrameMatrix (fun c : ι → ℤ => S.M fun i => c (σ i))
      (Matrix.of fun i j => S.frameMatrix (σ⁻¹ i) (σ⁻¹ j)) := by
    refine ⟨fun i j => S.frameMatrix_skew _ _, fun c d => ?_⟩
    rw [S.isFrameMatrix_frameMatrix.2]
    congr 3
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply]
    rw [← Equiv.sum_comp σ⁻¹]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ⁻¹]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  refine ⟨mk (fun c => S.M fun i => c (σ i)) (S.ex.map σ.toEmbedding)
    (Matrix.of fun i j => S.B (σ⁻¹ i) ⟨σ⁻¹ (j : ι), hmem j⟩) S.skew
    ⟨φ, (LinearEquiv.funCongrLeft ℤ ℤ σ).toAddEquiv.trans η, fun c => hη _⟩
    ⟨_, hframe, fun j => S.d ⟨σ⁻¹ (j : ι), hmem j⟩, fun j => S.d_pos _, fun j i => ?_⟩,
    fun c => rfl, fun j => ?_, fun i j j' hj => ?_⟩
  · have h1 := S.transpose_mul_frameMatrix ⟨σ⁻¹ (j : ι), hmem j⟩ (σ⁻¹ i)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at h1 ⊢
    rw [← Equiv.sum_comp σ]
    have h3 : ∀ x, σ⁻¹ (σ x) = x := fun x => by simp
    simp only [h3]
    rw [h1]
    have h2 : (σ⁻¹ i = σ⁻¹ (j : ι)) ↔ i = j := by simp
    simp only [h2]
  · change σ j ∈ S.ex.map σ.toEmbedding ↔ j ∈ S.ex
    simp
  · change S.B (σ⁻¹ (σ i)) ⟨σ⁻¹ (j' : ι), hmem j'⟩ = S.B i j
    have h3 : σ⁻¹ (σ i) = i := by simp
    have h4 : (⟨σ⁻¹ (j' : ι), hmem j'⟩ : S.ex) = j := by
      apply Subtype.ext
      simp [hj]
    rw [h3, h4]

/-- The quantum seed with the single exchangeable index `k` made from a pair of a toric frame
and an exchange matrix: all the other indices are frozen, the exchange matrix is the opposite of
the column of `k`, and the compatibility matrix is the matrix of the form of the toric frame. -/
noncomputable def seedAt (k : S.ex) :
    QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω)
      ({(k : ι)} : Finset ι) where
  B := Matrix.of fun i _ => -S.B i k
  Λ := S.frameMatrix
  M := S.M
  principal_skew := fun i j => by
    have hi : (i : ι) = k := Finset.mem_singleton.1 i.2
    have hj : (j : ι) = k := Finset.mem_singleton.1 j.2
    simp only [Matrix.of_apply, hi, hj, S.B_self k, neg_zero]
  Λ_skew := S.frameMatrix_skew
  compatible := ⟨fun _ => S.d k, fun _ => S.d_pos k,
    (QuantumSeed.compatible_iff_form _ _ _).2 fun α l => by
      have hl : (l : ι) = k := Finset.mem_singleton.1 l.2
      have h1 : (fun m => (Matrix.of fun (i : ι) (_ : ({(k : ι)} : Finset ι)) => -S.B i k) m l) =
          -fun i => S.B i k := rfl
      rw [h1, mulVec_neg, dotProduct_neg, S.dotProduct_col, hl]
      ring⟩
  M_mul := S.M_mul
  M_linearIndependent := S.isToricFrame.linearIndependent
  M_fractions := S.isToricFrame.exists_fraction

end Labelling

end ToricSeed

end Cluster
