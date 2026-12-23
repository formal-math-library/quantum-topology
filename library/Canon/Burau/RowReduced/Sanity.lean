import Canon.Burau.RowReduced
import Canon.Burau.Basic.Sanity
import Canon.Lemmas.Burau.Rep
import Mathlib.Tactic

/-!
# Tests for the row form of the reduced Burau representation

The matrices of the generators on two and five strands, the determinant and the quadratic
equation of the matrix of a generator, the comparison with the column form `Burau.reducedBurau`
(transposition along reversed words, conjugated by alternating signs), which shows that one
form is faithful exactly when the other is, the faithfulness on two strands, and the invariant
submodule of the Burau representation on which it is the restriction of that representation.
-/

namespace Burau

open LaurentPolynomial Braid.BraidGroup Matrix MulOpposite

/-- The image of a generator is its matrix. -/
theorem rowReducedBurau_σ_val {m : ℕ} (i : Fin (m - 1)) :
    (rowReducedBurau m (σ i) : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) =
      rowReducedGeneratorMatrix m i := by
  rw [rowReducedBurau, lift_σ]
  rfl

/-- On two strands the generator is sent to the matrix `(-t)`. -/
theorem rowReducedBurau_two_σ :
    (rowReducedBurau 2 (σ 0) : Matrix (Fin (2 - 1)) (Fin (2 - 1)) (LaurentPolynomial ℤ)) =
      !![-T 1] := by
  rw [rowReducedBurau_σ_val]
  ext k l
  fin_cases k
  fin_cases l
  simp [rowReducedGeneratorMatrix]

/-- On five strands the images of the four generators, matrix rows listed in order. -/
theorem rowReducedBurau_five_σ :
    ((rowReducedBurau 5 (σ 0) : Matrix (Fin (5 - 1)) (Fin (5 - 1)) (LaurentPolynomial ℤ)) =
        !![-T 1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) ∧
      ((rowReducedBurau 5 (σ 1) : Matrix (Fin (5 - 1)) (Fin (5 - 1)) (LaurentPolynomial ℤ)) =
        !![1, 0, 0, 0; T 1, -T 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]) ∧
      ((rowReducedBurau 5 (σ 2) : Matrix (Fin (5 - 1)) (Fin (5 - 1)) (LaurentPolynomial ℤ)) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, T 1, -T 1, 1; 0, 0, 0, 1]) ∧
      ((rowReducedBurau 5 (σ 3) : Matrix (Fin (5 - 1)) (Fin (5 - 1)) (LaurentPolynomial ℤ)) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, T 1, -T 1]) := by
  simp only [rowReducedBurau_σ_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext k l
    fin_cases k <;> fin_cases l <;> simp [rowReducedGeneratorMatrix]

/-- The matrix of a generator satisfies `x² = (1 - t) x + t`. -/
theorem rowReducedBurau_σ_sq {m : ℕ} (i : Fin (m - 1)) :
    (rowReducedBurau m (σ i) : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) ^ 2 =
      (1 - T 1 : LaurentPolynomial ℤ) •
        (rowReducedBurau m (σ i) : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) +
        (T 1 : LaurentPolynomial ℤ) • 1 := by
  rw [rowReducedBurau_σ_val, pow_two]
  refine Matrix.ext fun k l => ?_
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hk : k = i
  · subst hk
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ k)]
    have h : ∀ j ∈ Finset.univ \ {k},
        rowReducedGeneratorMatrix m k k j * rowReducedGeneratorMatrix m k j l =
          if j = l then rowReducedGeneratorMatrix m k k l else 0 := by
      intro j hj
      have hjk : j ≠ k := by simpa using hj
      by_cases hjl : j = l
      · subst hjl
        simp [rowReducedGeneratorMatrix, hjk]
      · simp [rowReducedGeneratorMatrix, hjk, hjl]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
    by_cases hlk : l = k
    · subst hlk
      simp [rowReducedGeneratorMatrix]
      ring
    · simp [rowReducedGeneratorMatrix, hlk, Ne.symm hlk, smul_eq_mul]
      split_ifs <;> ring
  · rw [Finset.sum_eq_single k (fun j _ hj => by simp [rowReducedGeneratorMatrix, hk, Ne.symm hj])
      (by simp)]
    by_cases hkl : k = l
    · subst hkl
      simp [rowReducedGeneratorMatrix, hk]
    · simp [rowReducedGeneratorMatrix, hk, hkl]

/-- The matrix of a generator has determinant `-t`. -/
theorem det_rowReducedBurau_σ {m : ℕ} (i : Fin (m - 1)) :
    (rowReducedBurau m (σ i) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)).det = -T 1 := by
  rw [rowReducedBurau_σ_val, rowReducedGeneratorMatrix_eq_transpose, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    alternatingSigns_mul_self, Matrix.det_one, one_mul, ← reducedBurau_σ_val,
    det_reducedBurau]
  exact det_burau_σ m i

/-- The reversal of words is an anti-automorphism of the braid group. -/
theorem exists_reversal (m : ℕ) :
    ∃ r : Braid.BraidGroup m →* (Braid.BraidGroup m)ᵐᵒᵖ,
      (∀ i, r (σ i) = op (σ i)) ∧ ∀ β, unop (r (unop (r β))) = β := by
  let r : Braid.BraidGroup m →* (Braid.BraidGroup m)ᵐᵒᵖ :=
    lift (fun i => op (σ i))
      (fun i j h => by rw [← op_mul, ← op_mul, σ_comm h])
      (fun i j h => by rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc,
        σ_braid h])
  refine ⟨r, fun i => by simp [r], fun β => ?_⟩
  let s : Braid.BraidGroup m →* Braid.BraidGroup m :=
    { toFun := fun β => unop (r (unop (r β)))
      map_one' := by simp
      map_mul' := fun a b => by simp }
  have h : s = MonoidHom.id _ := hom_ext fun i => by
    show unop (r (unop (r (σ i)))) = σ i
    simp [r]
  exact DFunLike.congr_fun h β

/-- The row form is the column form `Burau.reducedBurau` read along the reversed word,
transposed and conjugated by the diagonal matrix of alternating signs. -/
theorem rowReducedBurau_unop_reversal {m : ℕ}
    (r : Braid.BraidGroup m →* (Braid.BraidGroup m)ᵐᵒᵖ) (hr : ∀ i, r (σ i) = op (σ i))
    (β : Braid.BraidGroup m) :
    (rowReducedBurau m (unop (r β)) :
        Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) =
      Matrix.diagonal (fun a : Fin (m - 1) => (-1) ^ a.val) *
        (reducedBurau m β : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ))ᵀ *
        Matrix.diagonal (fun a : Fin (m - 1) => (-1) ^ a.val) := by
  let S := alternatingSigns (m - 1)
  let f : Braid.BraidGroup m →* (Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ))ᵐᵒᵖ :=
    { toFun := fun β => op (S * (reducedBurau m β).valᵀ * S)
      map_one' := by simp [S, alternatingSigns_mul_self]
      map_mul' := fun a b => by
        rw [map_mul, Units.val_mul, ← op_mul]
        exact congrArg op (alternatingSigns_transpose_mul _ _) }
  let g : Braid.BraidGroup m →* (Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ))ᵐᵒᵖ :=
    { toFun := fun β => op (rowReducedBurau m (unop (r β))).val
      map_one' := by simp
      map_mul' := fun a b => by simp }
  suffices h : g.toHomUnits = f.toHomUnits by
    exact op_injective (congrArg Units.val (DFunLike.congr_fun h β))
  refine hom_ext fun i => Units.ext ?_
  show op (rowReducedBurau m (unop (r (σ i)))).val = op (S * (reducedBurau m (σ i)).valᵀ * S)
  rw [hr, unop_op, rowReducedBurau_σ_val, reducedBurau_σ_val,
    rowReducedGeneratorMatrix_eq_transpose]

/-- The row form is faithful exactly when the column form is. -/
theorem rowReducedBurau_injective_iff (m : ℕ) :
    Function.Injective (rowReducedBurau m) ↔ Function.Injective (reducedBurau m) := by
  obtain ⟨r, hr, hinv⟩ := exists_reversal m
  have key : ∀ β, rowReducedBurau m (unop (r β)) = 1 ↔ reducedBurau m β = 1 := by
    intro β
    have h2 := rowReducedBurau_unop_reversal r hr β
    change _ = alternatingSigns (m - 1) * _ * alternatingSigns (m - 1) at h2
    rw [← Units.val_eq_one, h2, ← Units.val_eq_one]
    constructor
    · intro h
      have h3 := congrArg (fun M => alternatingSigns (m - 1) * M * alternatingSigns (m - 1)) h
      simp only [mul_assoc, alternatingSigns_mul_self, mul_one] at h3
      rw [← mul_assoc, alternatingSigns_mul_self, one_mul] at h3
      exact (Matrix.transpose_eq_one (M := (reducedBurau m β : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)))).mp h3
    · intro h
      rw [h, Matrix.transpose_one, mul_one, alternatingSigns_mul_self]
  simp only [injective_iff_map_eq_one]
  constructor
  · intro h β hβ
    have h1 := h _ ((key β).mpr hβ)
    rw [← hinv β, h1]
    simp
  · intro h β hβ
    have h1 := h (unop (r β)) ((key _).mp (by rw [hinv]; exact hβ))
    rw [← hinv β, h1]
    simp

/-- The row form is faithful on two strands. -/
theorem rowReducedBurau_two_injective : Function.Injective (rowReducedBurau 2) :=
  (rowReducedBurau_injective_iff 2).mpr reducedBurau_two_injective

/-- Non-example: on five strands the first generator is not sent to the identity matrix. -/
theorem rowReducedBurau_five_σ_ne_one : rowReducedBurau 5 (σ 0) ≠ 1 := by
  intro h
  have h1 : (rowReducedBurau 5 (σ 0)).val 0 1 = 0 := by
    rw [h, Units.val_one]
    simp
  rw [rowReducedBurau_five_σ.1] at h1
  simp at h1

/-- The row form is the Burau representation restricted to the invariant submodule with the
basis `g l = t ^ (-l) * (t e_l - e_{l+1})`: with these vectors as the columns of a matrix `G`,
the Burau matrix of every braid times `G` is `G` times its matrix in row form. -/
theorem burau_mul_eq_mul_rowReducedBurau {m : ℕ} (β : Braid.BraidGroup m)
    (G : Matrix (Fin m) (Fin (m - 1)) (LaurentPolynomial ℤ))
    (hG : ∀ k l, G k l = if k.val = l.val then T (1 - l.val : ℤ)
      else if k.val = l.val + 1 then -T (-l.val : ℤ) else 0) :
    (burau m β : Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) * G =
      G * (rowReducedBurau m β : Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) := by
  let S : Subgroup (Braid.BraidGroup m) :=
    { carrier := {γ | (burau m γ).val * G = G * (rowReducedBurau m γ).val}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
        rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc (burau m a⁻¹).val * G
            = (burau m a⁻¹).val * (G * (rowReducedBurau m a).val) *
                (rowReducedBurau m a⁻¹).val := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc G, ← Units.val_mul, ← map_mul,
                mul_inv_cancel, map_one, Units.val_one, Matrix.mul_one]
          _ = G * (rowReducedBurau m a⁻¹).val := by
              rw [← ha, ← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
                Units.val_one, Matrix.one_mul] }
  suffices h : ∀ i, σ i ∈ S from
    (PresentedGroup.closure_range_of (Braid.artinRelators m) ▸ (Subgroup.closure_le S).mpr
      (Set.range_subset_iff.mpr h)) (Subgroup.mem_top β)
  intro i
  show (burau m (σ i)).val * G = G * (rowReducedBurau m (σ i)).val
  rw [burau_σ_val, rowReducedBurau_σ_val, generatorMatrix_eq_blockMat]
  refine Matrix.ext fun k l => ?_
  have hsub : ∀ a : ℤ, (T (1 - a) : LaurentPolynomial ℤ) = T 1 * T (-a) := fun a => by
    rw [← T_add, sub_eq_add_neg]
  have hsucc : ∀ a : ℕ, (T (-(a : ℤ)) : LaurentPolynomial ℤ) = T 1 * T (-((a + 1 : ℕ) : ℤ)) :=
    fun a => by rw [← T_add]; push_cast; congr 1; ring
  have hl : ((blockMat (block (T 1 : LaurentPolynomial ℤ) 1) i : Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) * G) k l =
      blockFun (block (T 1) 1) i (fun j => G j l) k := by
    rw [← blockMat_mulVec]; rfl
  have hr : (G * rowReducedGeneratorMatrix m i) k l =
      G k l + G k i * (rowReducedGeneratorMatrix m i i l - if i = l then 1 else 0) := by
    rw [Matrix.mul_apply, mul_sub, mul_ite, mul_one, mul_zero]
    by_cases hil : i = l
    · subst hil
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [rowReducedGeneratorMatrix, hj])
        (by simp), if_pos rfl]
      ring
    · rw [if_neg hil, sub_zero, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i),
        add_comm (G k l)]
      congr 1
      rw [Finset.sum_eq_single l]
      · simp [rowReducedGeneratorMatrix, Ne.symm hil]
      · intro j hj hjl
        have hji : j ≠ i := by simpa using hj
        simp [rowReducedGeneratorMatrix, hji, hjl]
      · intro h
        exact absurd (by simpa using Ne.symm hil) h
  rw [hl, hr]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → LaurentPolynomial ℤ, ∀ a b, f a b =
      if a = b then T 1 * T (-b : ℤ) else if a = b + 1 then -T (-b : ℤ) else 0 :=
    ⟨fun a b => _, fun a b => rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r : ℕ → ℕ → LaurentPolynomial ℤ, ∀ a b, r a b =
      if b + 1 = a then T 1 else if b = a then -T 1 - 1 else if b = a + 1 then 1 else 0 :=
    ⟨fun a b => _, fun a b => rfl⟩
  have hGf : ∀ k l, G k l = f k.val l.val := fun k l => by rw [hG, hf, hsub]
  have hdiff : rowReducedGeneratorMatrix m i i l - (if i = l then 1 else 0) = r i.val l.val := by
    rw [hr', rowReducedGeneratorMatrix, Matrix.of_apply, if_pos rfl]
    by_cases hil : i = l
    · subst hil
      simp
    · have hv : l.val ≠ i.val := fun h => hil (Fin.ext h.symm)
      simp only [hil, Ne.symm hil, hv, if_false, sub_zero]
  have key : ∀ a b : ℕ, (1 - T 1) * f a b + T 1 * f (a + 1) b = f a b + f a a * r a b ∧
      f a b = f (a + 1) b + f (a + 1) a * r a b := by
    intro a b
    have hcases : b = a ∨ b + 1 = a ∨ b = a + 1 ∨ (b ≠ a ∧ b + 1 ≠ a ∧ b ≠ a + 1) := by omega
    simp only [hf, hr']
    rcases hcases with rfl | rfl | rfl | ⟨h, h', h''⟩
    · simp (disch := omega) only [↓reduceIte, if_neg]
      constructor <;> ring
    · simp (disch := omega) only [↓reduceIte, if_neg]
      rw [hsucc b]
      constructor <;> ring
    · simp (disch := omega) only [↓reduceIte, if_neg]
      rw [hsucc a]
      constructor <;> ring
    · simp (disch := omega) only [if_neg]
      constructor <;> split_ifs <;> first | omega | ring
  rw [hdiff]
  by_cases h1 : k = lo i
  · subst h1
    rw [blockFun_lo]
    simpa [hGf, block, lo_val, hi_val] using (key i.val l.val).1
  · by_cases h2 : k = hi i
    · subst h2
      rw [blockFun_hi]
      simpa [hGf, block, lo_val, hi_val] using (key i.val l.val).2
    · rw [blockFun_of_ne _ _ _ h1 h2]
      simp only [Fin.ext_iff, lo_val, hi_val] at h1 h2
      simp only [hG, if_neg h1, if_neg h2, zero_mul, add_zero]

end Burau
