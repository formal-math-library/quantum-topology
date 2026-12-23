/-
Equivalences from blocks of matrices.
-/
import Canon.Lemmas.BorderedKnot.Duality.WordMatrices

/-!
# Isomorphic bimodules after tensoring with the canonical bimodule

A map between the matrices of two bimodules and the four blocks of a null homotopy of its cone
make the bimodules equivalent.  In particular an isomorphism does, with the inverse as null
homotopy.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.isEquivalentAlong_of_blocks`: a map and four blocks.
* `BorderedKnot.Duality.isEquivalentAlong_of_iso`: an isomorphism.
-/

open scoped TensorProduct

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations DD

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The matrices over the tensor product from the generators of one carrier to those of
another. -/
abbrev TensorBlock (P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Type _ :=
  Matrix P.Gen Q.Gen (Tensor m₂ k₂ S₂ m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁))

/-- A block from the first part of a cone to the second. -/
noncomputable def crossBlock (f : TensorBlock P Q) : TensorMatrix (coneOf P Q 0) :=
  fun x y => match x, y with
    | .inl x, .inr y => f x y
    | _, _ => 0

/-- A matrix on a cone from its four blocks. -/
noncomputable def fourBlocks (a : TensorBlock P P) (b : TensorBlock P Q) (c : TensorBlock Q P)
    (e : TensorBlock Q Q) : TensorMatrix (coneOf P Q 0) :=
  fun x y => match x, y with
    | .inl x, .inl y => a x y
    | .inl x, .inr y => b x y
    | .inr x, .inl y => c x y
    | .inr x, .inr y => e x y

/-- All coordinates of a block are at the dual basis, between the right states. -/
def IsSupportedBlock (R : Retraction m₁ k₁ S₁ (DualBasis m₁ k₁ S₁)) (f : TensorBlock P Q) :
    Prop :=
  ∀ x y p, sliceTensor p (f x y) ≠ 0 →
    ∃ ξ, DualBasis.elem ξ = p ∧ R.start ξ = P.right x ∧ R.stop ξ = Q.right y

/-- A product of matrices on a cone, summed over the two parts. -/
theorem mul_apply_cone (A B : TensorMatrix (coneOf P Q 0)) (x y : (coneOf P Q 0).Gen) :
    (A * B) x y = (∑ z : P.Gen, A x (.inl z) * B (.inl z) y) +
      ∑ z : Q.Gen, A x (.inr z) * B (.inr z) y :=
  (Matrix.mul_apply).trans (Fintype.sum_sum_type fun z => A x z * B z y)

/-- The matrix of a cone of zero has no entries between the parts. -/
theorem wordMatrix_cone (n : ℕ) :
    (∀ (x y : P.Gen),
      wordMatrix (coneOf P Q 0) n (.inl x) (.inl y) = wordMatrix P n x y) ∧
    (∀ (x y : Q.Gen),
      wordMatrix (coneOf P Q 0) n (.inr x) (.inr y) = wordMatrix Q n x y) ∧
    (∀ (x : P.Gen) (y : Q.Gen), wordMatrix (coneOf P Q 0) n (.inl x) (.inr y) = 0) ∧
    ∀ (x : Q.Gen) (y : P.Gen), wordMatrix (coneOf P Q 0) n (.inr x) (.inl y) = 0 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => Finset.sum_eq_zero fun _ _ => TensorProduct.zero_tmul _ _,
    fun _ _ => Finset.sum_eq_zero fun _ _ => TensorProduct.zero_tmul _ _⟩

/-- The identity of a cone on its parts. -/
theorem idTensor_cone :
    (∀ (x y : P.Gen), idTensor (coneOf P Q 0) (.inl x) (.inl y) = idTensor P x y) ∧
    (∀ (x y : Q.Gen), idTensor (coneOf P Q 0) (.inr x) (.inr y) = idTensor Q x y) ∧
    (∀ (x : P.Gen) (y : Q.Gen), idTensor (coneOf P Q 0) (.inl x) (.inr y) = 0) ∧
    ∀ (x : Q.Gen) (y : P.Gen), idTensor (coneOf P Q 0) (.inr x) (.inl y) = 0 := by
  classical
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · by_cases h : x = y
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg fun e => h (Sum.inl_injective e)).trans (if_neg h).symm
  · by_cases h : x = y
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg fun e => h (Sum.inr_injective e)).trans (if_neg h).symm
  · exact if_neg Sum.inl_ne_inr
  · exact if_neg Sum.inr_ne_inl

variable {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {gr : (coneOf P Q 0).Gen → ℕ ⊕ ℕ → ℚ}
  {R : Retraction m₁ k₁ S₁ (DualBasis m₁ k₁ S₁)}

/-- A map and the four blocks of a null homotopy of its cone give an equivalence. -/
theorem isEquivalentAlong_of_blocks (hR : Represents R DualBasis.cut DualBasis.elem)
    (hstart : R.start = DualBasis.start) (hstop : R.stop = DualBasis.stop)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hn : ∀ x w y, (coneOf P Q 0).op x w y ≠ 0 → wordMap w ≠ 0 → w.length ≤ n)
    {f b : TensorBlock P Q} {a : TensorBlock P P} {c : TensorBlock Q P} {e : TensorBlock Q Q}
    (hf : IsSupportedBlock R f) (ha : IsSupportedBlock R a) (hb : IsSupportedBlock R b)
    (hc : IsSupportedBlock R c) (he : IsSupportedBlock R e)
    (hfdeg : ∀ x y p q, coeff (sliceTensor p (f x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) (.inl x) p.totalWeight (-p.maslov) (.inr y) q)
    (hadeg : ∀ x y p q, coeff (sliceTensor p (a x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 (.inl x) p.totalWeight (-p.maslov) (.inl y) q)
    (hbdeg : ∀ x y p q, coeff (sliceTensor p (b x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 (.inl x) p.totalWeight (-p.maslov) (.inr y) q)
    (hcdeg : ∀ x y p q, coeff (sliceTensor p (c x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 (.inr x) p.totalWeight (-p.maslov) (.inl y) q)
    (hedeg : ∀ x y p q, coeff (sliceTensor p (e x y)) q ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 (.inr x) p.totalWeight (-p.maslov) (.inr y) q)
    (hfd : ∀ x y, dTensor (f x y) + ((wordMatrix P n * f) x y + (f * wordMatrix Q n) x y) = 0)
    (had : ∀ x y, dTensor (a x y) + (idTensor P x y + (((wordMatrix P n * a) x y + (f * c) x y) +
      (a * wordMatrix P n) x y)) = 0)
    (hbd : ∀ x y, dTensor (b x y) + (((wordMatrix P n * b) x y + (f * e) x y) +
      ((a * f) x y + (b * wordMatrix Q n) x y)) = 0)
    (hcd : ∀ x y, dTensor (c x y) + ((wordMatrix Q n * c) x y + (c * wordMatrix P n) x y) = 0)
    (hed : ∀ x y, dTensor (e x y) + (idTensor Q x y + ((wordMatrix Q n * e) x y +
      ((c * f) x y + (e * wordMatrix Q n) x y))) = 0) :
    IsEquivalentAlong W P Q := by
  obtain ⟨hll, hrr, hlr, hrl⟩ := wordMatrix_cone (P := P) (Q := Q) n
  obtain ⟨ill, irr, ilr, irl⟩ := idTensor_cone (P := P) (Q := Q)
  have hzero : ∀ (p : DualElement m₁ k₁ S₁),
      sliceTensor p (0 : Tensor m₂ k₂ S₂ m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁)) = 0 :=
    fun p => map_zero _
  have hzero' : ∀ (p : DualElement m₁ k₁ S₁) (q : PureElement m₂ k₂ S₂),
      ¬ coeff (sliceTensor p (0 : Tensor m₂ k₂ S₂ m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁)))
        q ≠ 0 := fun p q h => h (by simp [coeff_eq])
  refine isEquivalentAlong_of_wordMatrix hR hstart hstop hP hQ hW harc hA hdeg hn
    (G := crossBlock f) (H := fourBlocks a b c e) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) (y | y) p h
    exacts [absurd (hzero p) h, hf x y p h, absurd (hzero p) h, absurd (hzero p) h]
  · rintro (x | x) (y | y) p h
    exacts [ha x y p h, hb x y p h, hc x y p h, he x y p h]
  · rintro (x | x) (y | y) h <;> simp [crossBlock] at h ⊢
  · rintro (x | x) (y | y) p q h
    exacts [absurd h (hzero' p q), hfdeg x y p q h, absurd h (hzero' p q), absurd h (hzero' p q)]
  · rintro (x | x) (y | y) p q h
    exacts [hadeg x y p q h, hbdeg x y p q h, hcdeg x y p q h, hedeg x y p q h]
  · intro x y
    refine (congrArg _ (congr_arg₂ (· + ·) (mul_apply_cone _ _ x y)
      (mul_apply_cone _ _ x y))).trans ?_
    rcases x with x | x <;> rcases y with y | y <;> simp only [hll, hrr, hlr, hrl, crossBlock,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, map_zero]
    exact hfd x y
  · have sll : ∀ (x y : P.Gen), (wordMatrix (coneOf P Q 0) n + crossBlock f) (.inl x) (.inl y) =
        wordMatrix P n x y := fun x y =>
      (congr_arg₂ (· + ·) (hll x y) rfl).trans (add_zero _)
    have srr : ∀ (x y : Q.Gen), (wordMatrix (coneOf P Q 0) n + crossBlock f) (.inr x) (.inr y) =
        wordMatrix Q n x y := fun x y =>
      (congr_arg₂ (· + ·) (hrr x y) rfl).trans (add_zero _)
    have slr : ∀ (x : P.Gen) (y : Q.Gen),
        (wordMatrix (coneOf P Q 0) n + crossBlock f) (.inl x) (.inr y) = f x y := fun x y =>
      (congr_arg₂ (· + ·) (hlr x y) rfl).trans (zero_add _)
    have srl : ∀ (x : Q.Gen) (y : P.Gen),
        (wordMatrix (coneOf P Q 0) n + crossBlock f) (.inr x) (.inl y) = 0 := fun x y =>
      (congr_arg₂ (· + ·) (hrl x y) rfl).trans (zero_add _)
    intro x y
    refine (congrArg _ (congrArg _ (congr_arg₂ (· + ·) (mul_apply_cone _ _ x y)
      (mul_apply_cone _ _ x y)))).trans ?_
    rcases x with x | x <;> rcases y with y | y <;> simp only [sll, srr, slr, srl,
      ill, irr, ilr, irl, fourBlocks, add_zero, zero_add, zero_mul, mul_zero,
      Finset.sum_const_zero]
    exacts [had x y, hbd x y, hcd x y, hed x y]

/-- Isomorphic matrices give equivalent bimodules. -/
theorem isEquivalentAlong_of_iso (hR : Represents R DualBasis.cut DualBasis.elem)
    (hstart : R.start = DualBasis.start) (hstop : R.stop = DualBasis.stop)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hn : ∀ x w y, (coneOf P Q 0).op x w y ≠ 0 → wordMap w ≠ 0 → w.length ≤ n)
    {f : TensorBlock P Q} {g : TensorBlock Q P}
    (hf : IsSupportedBlock R f) (hg : IsSupportedBlock R g)
    (hfdeg : ∀ x y p b, coeff (sliceTensor p (f x y)) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) (.inl x) p.totalWeight (-p.maslov) (.inr y) b)
    (hgdeg : ∀ x y p b, coeff (sliceTensor p (g x y)) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 (.inr x) p.totalWeight (-p.maslov) (.inl y) b)
    (hfd : ∀ x y, dTensor (f x y) + ((wordMatrix P n * f) x y + (f * wordMatrix Q n) x y) = 0)
    (hgd : ∀ x y, dTensor (g x y) + ((wordMatrix Q n * g) x y + (g * wordMatrix P n) x y) = 0)
    (hfg : f * g = idTensor P) (hgf : g * f = idTensor Q) :
    IsEquivalentAlong W P Q :=
  isEquivalentAlong_of_blocks hR hstart hstop hP hQ hW harc hA hdeg hn (f := f) (a := 0)
    (b := 0) (c := g) (e := 0) hf (fun _ _ _ h => absurd (map_zero _) h)
    (fun _ _ _ h => absurd (map_zero _) h) hg (fun _ _ _ h => absurd (map_zero _) h) hfdeg
    (fun _ _ _ _ h => absurd (by simp [coeff_eq]) h)
    (fun _ _ _ _ h => absurd (by simp [coeff_eq]) h) hgdeg
    (fun _ _ _ _ h => absurd (by simp [coeff_eq]) h) hfd
    (fun x y => by simp [hfg, ZModModule.add_self]) (fun x y => by simp) hgd
    (fun x y => by simp [hgf, ZModModule.add_self])

end BorderedKnot.Duality
