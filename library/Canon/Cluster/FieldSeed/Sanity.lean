import Canon.Cluster.FieldSeed
import Canon.Lemmas.Cluster.RationalFunctionField
import Canon.RingTheory.ClusterAlgebra.Basic
import Canon.RingTheory.ClusterAlgebra.PrincipalPart
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for seeds in a field of rational functions
-/

namespace Cluster.SkewSymmetrizableSeed

section Relabelling

variable {F : Type*} {m : ℕ}

/-- Every triple is its own relabelling by the identity permutation. -/
theorem IsRelabelling.refl (x : Fin m → F) (ex : Finset (Fin m)) (B : Matrix (Fin m) ex ℤ) :
    IsRelabelling 1 x ex B x ex B :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun i j j' h => by
    obtain rfl : j' = j := Subtype.ext h
    rfl⟩

/-- A relabelling is undone by the inverse permutation. -/
theorem IsRelabelling.symm {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (h : IsRelabelling σ x ex B x' ex' B') : IsRelabelling σ⁻¹ x' ex' B' x ex B := by
  obtain ⟨hx, hex, hB⟩ := h
  refine ⟨fun i => ?_, fun j => ?_, fun i j j' hj => ?_⟩
  · rw [← hx (σ⁻¹ i)]; simp
  · rw [← hex (σ⁻¹ j)]; simp
  · have := hB (σ⁻¹ i) j' j (by rw [hj]; simp)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    exact this.symm

/-- Relabellings compose, by the product of the permutations. -/
theorem IsRelabelling.trans {σ τ : Equiv.Perm (Fin m)} {x x' x'' : Fin m → F}
    {ex ex' ex'' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    {B'' : Matrix (Fin m) ex'' ℤ} (h : IsRelabelling σ x ex B x' ex' B')
    (h' : IsRelabelling τ x' ex' B' x'' ex'' B'') :
    IsRelabelling (τ * σ) x ex B x'' ex'' B'' := by
  obtain ⟨hx, hex, hB⟩ := h
  obtain ⟨hx', hex', hB'⟩ := h'
  refine ⟨fun i => ?_, fun j => ?_, fun i j j'' hj => ?_⟩
  · rw [Equiv.Perm.mul_apply, hx', hx]
  · rw [Equiv.Perm.mul_apply, hex', hex]
  · rw [Equiv.Perm.mul_apply, hB' (σ i) ⟨σ j, (hex j).2 j.2⟩ j'' (by rw [hj]; rfl)]
    exact hB i j ⟨σ j, (hex j).2 j.2⟩ rfl

/-- A relabelling determines the relabelled family and exchangeable labels: the family is the old
one read through the inverse permutation, and the exchangeable labels are the images of the old
ones. -/
theorem IsRelabelling.eq_comp_symm {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (h : IsRelabelling σ x ex B x' ex' B') :
    x' = x ∘ σ.symm ∧ ex' = ex.map σ.toEmbedding := by
  refine ⟨funext fun i => ?_, Finset.ext fun j => ?_⟩
  · rw [Function.comp_apply, ← h.1 (σ.symm i), Equiv.apply_symm_apply]
  · rw [Finset.mem_map]
    constructor
    · intro hj
      exact ⟨σ.symm j, (h.2.1 _).1 (by simpa using hj), by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact (h.2.1 i).2 hi

end Relabelling

variable {F : Type*} [Field F] [Algebra ℚ F] {m n : ℕ}

/-- Two triples give the same seed exactly when one is a relabelling of the other. -/
theorem mk_eq_mk_iff {x x' : Fin m → F} {ex ex' : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ} (h : IsLabelling n x ex B)
    (h' : IsLabelling n x' ex' B') :
    (mk x ex B h : SkewSymmetrizableSeed F m n) = mk x' ex' B' h' ↔
      ∃ σ, IsRelabelling σ x ex B x' ex' B' := by
  refine ⟨fun e => ?_, fun e => Quot.sound e⟩
  have key : ∀ p q : {p : (Fin m → F) × (Σ ex : Finset (Fin m), Matrix (Fin m) ex ℤ) //
      IsLabelling n p.1 p.2.1 p.2.2},
      Relation.EqvGen (fun p q => ∃ σ, IsRelabelling σ p.1.1 p.1.2.1 p.1.2.2 q.1.1 q.1.2.1
        q.1.2.2) p q → ∃ σ, IsRelabelling σ p.1.1 p.1.2.1 p.1.2.2 q.1.1 q.1.2.1 q.1.2.2 := by
    intro p q hpq
    induction hpq with
    | rel _ _ r => exact r
    | refl p => exact ⟨1, IsRelabelling.refl _ _ _⟩
    | symm _ _ _ ih => obtain ⟨σ, hσ⟩ := ih; exact ⟨σ⁻¹, hσ.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨σ, hσ⟩ := ih₁
      obtain ⟨τ, hτ⟩ := ih₂
      exact ⟨τ * σ, hσ.trans hτ⟩
  exact key _ _ (Quot.eq.1 e)

/-- Every seed is given by a family, a set of labels and a matrix that make a seed. -/
theorem exists_mk (S : SkewSymmetrizableSeed F m n) :
    ∃ (x : Fin m → F) (ex : Finset (Fin m)) (B : Matrix (Fin m) ex ℤ)
      (h : IsLabelling n x ex B), S = mk x ex B h := by
  induction S using Quot.ind with
  | _ p => exact ⟨p.1.1, p.1.2.1, p.1.2.2, p.2, rfl⟩

/-- The skew-symmetry of the product of the diagonal matrix of `d` with the principal rows of
`B`, entry by entry. -/
theorem transpose_diagonal_mul_eq_neg_iff {ex : Finset (Fin m)} (d : ex → ℤ)
    (B : Matrix (Fin m) ex ℤ) :
    (Matrix.diagonal d * B.submatrix (fun i : ex => (i : Fin m)) id).transpose =
        -(Matrix.diagonal d * B.submatrix (fun i : ex => (i : Fin m)) id) ↔
      ∀ i j : ex, d i * B i j = -(d j * B j i) := by
  constructor
  · intro h i j
    have := congrFun (congrFun h j) i
    simpa [Matrix.diagonal_mul] using this
  · intro h
    ext i j
    simpa [Matrix.diagonal_mul] using h j i

/-- The matrix clause of a seed is the skew-symmetrizability, in the library's entrywise form,
of the library's principal part of the exchange matrix. -/
theorem isLabelling_iff_isSkewSymmetrizable_principalPart (x : Fin m → F)
    (ex : Finset (Fin m)) (B : Matrix (Fin m) ex ℤ) :
    IsLabelling n x ex B ↔ IsTranscendenceBasis ℚ x ∧
      IntermediateField.adjoin ℚ (Set.range x) = ⊤ ∧ ex.card = n ∧
        B.principalPart.IsSkewSymmetrizable := by
  unfold IsLabelling Matrix.IsSkewSymmetrizable
  simp only [transpose_diagonal_mul_eq_neg_iff]
  rfl

/-- The symmetrizer of a seed may as well have positive rational entries: clearing denominators
gives one with positive integer entries. -/
theorem isLabelling_iff_exists_rat (x : Fin m → F) (ex : Finset (Fin m))
    (B : Matrix (Fin m) ex ℤ) :
    IsLabelling n x ex B ↔ IsTranscendenceBasis ℚ x ∧
      IntermediateField.adjoin ℚ (Set.range x) = ⊤ ∧ ex.card = n ∧
        ∃ d : ex → ℚ, (∀ i, 0 < d i) ∧ ∀ i j : ex, d i * B i j = -(d j * B j i) := by
  unfold IsLabelling
  simp only [transpose_diagonal_mul_eq_neg_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨fun i => (d i : ℚ), fun i => Int.cast_pos.2 (hd i), fun i j => ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (h i j)
    push_cast at this
    exact this
  · rintro ⟨d, hd, h⟩
    have key : ∀ i, (((d i).num * ∏ k ∈ Finset.univ.erase i, ((d k).den : ℤ) : ℤ) : ℚ) =
        d i * ∏ k, ((d k).den : ℚ) := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ((d k).den : ℚ)) (Finset.mem_univ i),
        ← mul_assoc, Rat.mul_den_eq_num]
      push_cast
      rfl
    refine ⟨fun i => (d i).num * ∏ k ∈ Finset.univ.erase i, ((d k).den : ℤ), fun i => ?_,
      fun i j => ?_⟩
    · exact mul_pos (Rat.num_pos.2 (hd i))
        (Finset.prod_pos fun k _ => by exact_mod_cast (d k).den_pos)
    · apply Int.cast_injective (α := ℚ)
      have hi := key i
      have hj := key j
      have := h i j
      push_cast at hi hj ⊢
      rw [hi, hj]
      linear_combination (∏ k, ((d k).den : ℚ)) * this

/-- The diagonal entries of the principal part of the matrix of a seed vanish. -/
theorem IsLabelling.apply_self_eq_zero {x : Fin m → F} {ex : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B) (i : ex) : B i i = 0 := by
  obtain ⟨d, hd, hB⟩ := h.2.2.2
  have h1 := (transpose_diagonal_mul_eq_neg_iff d B).1 hB i i
  have h2 := hd i
  have h3 : d i * B i i = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · omega
  · exact h4

/-- The principal part of the matrix of a seed is sign-skew-symmetric: the entries at `(i, j)`
and at `(j, i)` have opposite signs. -/
theorem IsLabelling.pos_iff_neg {x : Fin m → F} {ex : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B) (i j : ex) :
    0 < B i j ↔ B j i < 0 := by
  obtain ⟨d, hd, hB⟩ := h.2.2.2
  have h1 := (transpose_diagonal_mul_eq_neg_iff d B).1 hB i j
  have hi := hd i
  have hj := hd j
  constructor
  · intro hp
    by_contra hn
    have : 0 < d i * B i j := mul_pos hi hp
    have : 0 ≤ d j * B j i := mul_nonneg hj.le (not_lt.1 hn)
    linarith
  · intro hp
    by_contra hn
    have : d j * B j i < 0 := mul_neg_of_pos_of_neg hj hp
    have : d i * B i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hi.le (not_lt.1 hn)
    linarith

/-- The elements of the family of a seed are pairwise distinct. -/
theorem IsLabelling.injective {x : Fin m → F} {ex : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B) : Function.Injective x :=
  h.1.1.injective

/-- A seed has at most as many exchangeable labels as labels. -/
theorem IsLabelling.le {x : Fin m → F} {ex : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B) : n ≤ m := by
  have := Finset.card_le_univ ex
  rw [h.2.2.1, Fintype.card_fin] at this
  exact this

/-- A field with a seed with `m` labels is the field of rational functions over `ℚ` in `m`
indeterminates, by the isomorphism sending the indeterminates to the family of the seed. -/
theorem IsLabelling.exists_algEquiv {x : Fin m → F} {ex : Finset (Fin m)}
    {B : Matrix (Fin m) ex ℤ} (h : IsLabelling n x ex B) :
    ∃ e : FractionRing (MvPolynomial (Fin m) ℚ) ≃ₐ[ℚ] F,
      ∀ i, e (algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X i)) = x i := by
  refine ⟨h.1.1.aevalEquivField.trans
    ((IntermediateField.equivOfEq h.2.1).trans IntermediateField.topEquiv), fun i => ?_⟩
  simp

/-- A relabelling of a triple that makes a seed makes a seed. -/
theorem IsLabelling.of_isRelabelling {σ : Equiv.Perm (Fin m)} {x x' : Fin m → F}
    {ex ex' : Finset (Fin m)} {B : Matrix (Fin m) ex ℤ} {B' : Matrix (Fin m) ex' ℤ}
    (h : IsLabelling n x ex B) (r : IsRelabelling σ x ex B x' ex' B') :
    IsLabelling n x' ex' B' := by
  obtain ⟨hx, hex⟩ := r.eq_comp_symm
  obtain ⟨d, hd, hB⟩ := h.2.2.2
  rw [transpose_diagonal_mul_eq_neg_iff] at hB
  have mem : ∀ j : ex', σ.symm j ∈ ex := fun j => (r.2.1 _).1 (by simp)
  refine ⟨?_, ?_, ?_, fun j => d ⟨σ.symm j, mem j⟩, fun j => hd _, ?_⟩
  · rw [hx]; exact (isTranscendenceBasis_equiv σ.symm).2 h.1
  · rw [hx, EquivLike.range_comp]; exact h.2.1
  · rw [hex, Finset.card_map]; exact h.2.2.1
  · rw [transpose_diagonal_mul_eq_neg_iff]
    intro i j
    have e1 := r.2.2 (σ.symm i) ⟨σ.symm j, mem j⟩ j (by simp)
    have e2 := r.2.2 (σ.symm j) ⟨σ.symm i, mem i⟩ i (by simp)
    simp only [Equiv.apply_symm_apply] at e1 e2
    rw [e1, e2]
    exact hB ⟨σ.symm i, mem i⟩ ⟨σ.symm j, mem j⟩

/-- The family of the indeterminates of the field of rational functions over `ℚ` in `m`
indeterminates. -/
noncomputable def indeterminates (m : ℕ) : Fin m → FractionRing (MvPolynomial (Fin m) ℚ) :=
  fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ))
    (MvPolynomial.X i)

/-- The columns labelled by `ex` of a square integer matrix. -/
def columns (ex : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) ex ℤ :=
  M.submatrix id fun j : ex => (j : Fin m)

/-- A field has a seed with `m` labels, `n` of them exchangeable, exactly when it is isomorphic to
the field of rational functions over `ℚ` in `m` indeterminates and `n ≤ m`: the definition gives
back the seeds of the source. -/
theorem nonempty_iff :
    Nonempty (SkewSymmetrizableSeed F m n) ↔
      Nonempty (FractionRing (MvPolynomial (Fin m) ℚ) ≃ₐ[ℚ] F) ∧ n ≤ m := by
  constructor
  · rintro ⟨S⟩
    obtain ⟨x, ex, B, h, -⟩ := S.exists_mk
    obtain ⟨e, -⟩ := h.exists_algEquiv
    exact ⟨⟨e⟩, h.le⟩
  · rintro ⟨⟨e⟩, hn⟩
    obtain ⟨ex, -, hex⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin m))) (n := n) (by simpa using hn)
    refine ⟨mk (e ∘ indeterminates m) ex 0 ⟨?_, ?_, hex, 1, fun _ => one_pos, by simp⟩⟩
    · exact e.isTranscendenceBasis (MvPolynomial.isTranscendenceBasis_algebraMap_X (Fin m) ℚ)
    · have h1 : IntermediateField.adjoin ℚ (Set.range (indeterminates m)) = ⊤ :=
        MvPolynomial.adjoin_range_algebraMap_X (Fin m) ℚ
      have h2 := IntermediateField.adjoin_map ℚ (Set.range (indeterminates m)) e.toAlgHom
      rw [h1] at h2
      rw [Set.range_comp, show (e : FractionRing (MvPolynomial (Fin m) ℚ) → F) = e.toAlgHom
        from rfl, ← h2, ← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top]
      exact e.surjective

/-- In the field of rational functions, with the indeterminates for the family, only the
conditions on the labels and on the matrix are left. -/
theorem isLabelling_indeterminates_iff (ex : Finset (Fin m)) (B : Matrix (Fin m) ex ℤ) :
    IsLabelling n (indeterminates m) ex B ↔
      ex.card = n ∧ ∃ d : ex → ℤ, (∀ i, 0 < d i) ∧ ∀ i j : ex, d i * B i j = -(d j * B j i) := by
  unfold IsLabelling
  simp only [transpose_diagonal_mul_eq_neg_iff]
  have h1 : IsTranscendenceBasis ℚ (indeterminates m) :=
    MvPolynomial.isTranscendenceBasis_algebraMap_X (Fin m) ℚ
  have h2 : IntermediateField.adjoin ℚ (Set.range (indeterminates m)) = ⊤ :=
    MvPolynomial.adjoin_range_algebraMap_X (Fin m) ℚ
  simp [h1, h2]

/-- The matrix of the seed of type `A₂` with principal coefficients, in the first two columns:
the rows of the exchange matrix of type `A₂` above those of the identity matrix. -/
def a2Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The matrix `a2Matrix` with the labels `0` and `1` exchanged, in the rows and the columns. -/
def a2MatrixSwap : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 0, 0]

/-- The matrix `a2Matrix` with every label moved to the next one, the last to the first, in the
rows and the columns. -/
def a2MatrixRotate : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 1, 0, 0]

/-- Example: the seed of type `A₂` with principal coefficients, in the field of rational functions
in four indeterminates, with the first two labels exchangeable. -/
theorem isLabelling_a2 : IsLabelling 2 (indeterminates 4) {0, 1} (columns {0, 1} a2Matrix) := by
  rw [isLabelling_indeterminates_iff]
  exact ⟨rfl, 1, fun _ => one_pos, by decide⟩

/-- The seed of type `A₂` with principal coefficients. -/
noncomputable def a2Seed : SkewSymmetrizableSeed (FractionRing (MvPolynomial (Fin 4) ℚ)) 4 2 :=
  mk _ _ _ isLabelling_a2

/-- The example has two exchangeable labels, not three. -/
theorem not_isLabelling_a2_three :
    ¬IsLabelling 3 (indeterminates 4) {0, 1} (columns {0, 1} a2Matrix) := fun h =>
  absurd h.2.2.1 (by decide)

/-- Exchanging the labels `0` and `1` of the example, in the family and in the rows and the
columns of the matrix, is a relabelling. -/
theorem isRelabelling_a2_swap :
    IsRelabelling (Equiv.swap 0 1) (indeterminates 4) {0, 1} (columns {0, 1} a2Matrix)
      (indeterminates 4 ∘ Equiv.swap 0 1) {0, 1} (columns {0, 1} a2MatrixSwap) :=
  ⟨fun i => by simp, by decide, by decide⟩

/-- Moving every label of the example to the next one is a relabelling: it moves the exchangeable
labels `0` and `1` to `1` and `2`. -/
theorem isRelabelling_a2_rotate :
    IsRelabelling (finRotate 4) (indeterminates 4) {0, 1} (columns {0, 1} a2Matrix)
      (indeterminates 4 ∘ (finRotate 4).symm) {1, 2} (columns {1, 2} a2MatrixRotate) :=
  ⟨fun i => by simp, by decide, by decide⟩

/-- The example with the labels `0` and `1` exchanged is the same seed. -/
theorem a2Seed_eq_mk_swap :
    a2Seed = mk (indeterminates 4 ∘ Equiv.swap 0 1) {0, 1} (columns {0, 1} a2MatrixSwap)
      (isLabelling_a2.of_isRelabelling isRelabelling_a2_swap) :=
  (mk_eq_mk_iff _ _).2 ⟨_, isRelabelling_a2_swap⟩

/-- Changing the matrix of the example without moving the family gives another seed. -/
theorem a2Seed_ne_mk :
    a2Seed ≠ mk (indeterminates 4) {0, 1} (columns {0, 1} a2MatrixSwap)
      ((isLabelling_indeterminates_iff _ _).2 ⟨rfl, 1, fun _ => one_pos, by decide⟩) := by
  intro h
  obtain ⟨σ, hx, -, hB⟩ := (mk_eq_mk_iff _ _).1 h
  have hσ : ∀ i, σ i = i := fun i => isLabelling_a2.injective (hx i)
  have := hB 0 ⟨1, by decide⟩ ⟨1, by decide⟩ (by rw [hσ])
  rw [hσ] at this
  revert this
  decide

/-- Example of a seed whose matrix is skew-symmetrizable and not skew-symmetric: type `B₂`, with
the symmetrizer of diagonal entries `2` and `1`. -/
theorem isLabelling_b2 :
    IsLabelling 2 (indeterminates 2) Finset.univ (columns Finset.univ !![0, 1; -2, 0]) := by
  rw [isLabelling_indeterminates_iff]
  exact ⟨rfl, fun i => if (i : Fin 2) = 0 then 2 else 1, by decide, by decide⟩

/-- Non-example: a matrix with a symmetric, non-zero principal part gives no seed. -/
theorem not_isLabelling_symmetric :
    ¬IsLabelling 2 (indeterminates 2) Finset.univ (columns Finset.univ !![0, 1; 1, 0]) := by
  intro h
  have := (h.pos_iff_neg ⟨0, by decide⟩ ⟨1, by decide⟩).1 (by decide)
  revert this
  decide

/-- Non-example: a matrix whose principal part is sign-skew-symmetric and not skew-symmetrizable
gives no seed. -/
theorem not_isLabelling_cyclic :
    ¬IsLabelling 3 (indeterminates 3) Finset.univ
      (columns Finset.univ !![0, 1, -2; -1, 0, 1; 1, -1, 0]) := by
  rw [isLabelling_indeterminates_iff]
  rintro ⟨-, d, hd, hB⟩
  have h01 := hB ⟨0, by decide⟩ ⟨1, by decide⟩
  have h12 := hB ⟨1, by decide⟩ ⟨2, by decide⟩
  have h02 := hB ⟨0, by decide⟩ ⟨2, by decide⟩
  have h0 := hd ⟨0, by decide⟩
  simp [columns] at h01 h12 h02
  omega

/-- Non-example: a family with a repeated element gives no seed. -/
theorem not_isLabelling_repeated (B : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ) :
    ¬IsLabelling 2 (fun _ => indeterminates 2 0) Finset.univ B := fun h =>
  absurd (h.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- The field `ℚ` has no seed with at least one label: no rational number is transcendental. -/
theorem isEmpty_rat : IsEmpty (SkewSymmetrizableSeed ℚ (m + 1) n) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨x, ex, B, h, -⟩ := S.exists_mk
  exact h.1.1.transcendental 0 (isAlgebraic_algebraMap (x 0))

/-- An algebraic closure of `ℚ` has no seed without labels: the empty family is a transcendence
basis of it and does not generate it. -/
theorem isEmpty_algebraicClosure : IsEmpty (SkewSymmetrizableSeed (AlgebraicClosure ℚ) 0 n) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨x, ex, B, h, -⟩ := S.exists_mk
  have h1 := h.2.1
  rw [Set.range_eq_empty, IntermediateField.adjoin_empty] at h1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (n := 2) (by norm_num)
  have hz' : z ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := h1 ▸ IntermediateField.mem_top
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz'
  have h2 : q ^ 2 = -1 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [map_pow, hz, map_neg, map_one]
  nlinarith [sq_nonneg q]

/-- An algebraically independent family that generates a field extension as a field is a
transcendence basis of it. -/
theorem isTranscendenceBasis_of_adjoin_eq_top {ι : Type*} {x : ι → F}
    (hx : AlgebraicIndependent ℚ x) (h : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    IsTranscendenceBasis ℚ x := by
  rw [hx.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun z => ?_⟩
  have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := h ▸ IntermediateField.mem_top
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  have hr' : IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) r :=
    isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ (Set.range x))
  have ht' : IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) t :=
    isAlgebraic_algebraMap (⟨t, ht⟩ : Algebra.adjoin ℚ (Set.range x))
  rw [div_eq_mul_inv]
  exact hr'.mul (IsAlgebraic.inv_iff.2 ht')

end Cluster.SkewSymmetrizableSeed
