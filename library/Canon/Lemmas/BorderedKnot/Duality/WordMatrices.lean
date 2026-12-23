/-
Bimodules tensored with the canonical bimodule, as matrices.
-/
import Canon.Lemmas.BorderedKnot.Duality.DualBasis
import Canon.Lemmas.BorderedKnot.Duality.Matrices

/-!
# Bimodules tensored with the canonical bimodule

A bimodule whose operations take boundedly many letters gives a matrix over the tensor product:
the sum over the lists of letters of the output tensor the product of the partners.  On the
realisable dual basis its coordinates are the restrictions of the operations, so a cycle and a
null homotopy for such matrices give an equivalence.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.isEquivalentAlong_of_wordMatrix`: the equivalence.
-/

open scoped TensorProduct

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations DD

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- The product of the partners of a list that starts at `e`, with the idempotent of the
complement of `e`, which matters for the empty list only. -/
noncomputable def partnersAt (e : IdemState m₁ k₁) (w : List (PureElement m₁ k₁ S₁)) :
    DualAlgebra m₁ k₁ S₁ :=
  basisElem (PureElement.idem e.compl) * wordMap w

/-- The coefficients of the products of partners from a state. -/
theorem coeff_partnersAt (e : IdemState m₁ k₁) (w : List (PureElement m₁ k₁ S₁))
    (p : DualElement m₁ k₁ S₁) :
    coeff (partnersAt e w) p = if p.left = e.compl then coeff (wordMap w) p else 0 := by
  classical
  rw [partnersAt]
  generalize wordMap w = a
  simp only [coeff_eq]
  induction a using SliceAlgebra.induction_linear with
  | zero => simp
  | add a a' h h' =>
    simp only [mul_add, map_add, Finsupp.add_apply, h, h']
    split_ifs <;> simp
  | single q r =>
    simp only [mul_smul_comm, mul_def, mulHom_basisElem, SliceAlgebra.idem_mul, map_smul,
      Finsupp.smul_apply, toFinsupp_basisElem, Finsupp.single_apply]
    by_cases hq : q = p
    · subst hq
      by_cases he : q.left = e.compl
      · simp [he, ofOption]
      · simp [he, Ne.symm he, ofOption]
    · split_ifs <;> simp [hq, ofOption]

/-- The matrix of a carrier over the lists of at most `n` letters. -/
noncomputable def wordMatrix (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (n : ℕ) : TensorMatrix X :=
  fun x y => ∑ w ∈ DualBasis.letterLists n,
    X.op x w y ⊗ₜ[ZMod 2] partnersAt (X.right x) w

/-- The terms of a product of partners lie between the complements of the states of the list. -/
theorem ends_of_coeff_wordMap {e e' : IdemState m₁ k₁} {w : List (PureElement m₁ k₁ S₁)}
    {p : DualElement m₁ k₁ S₁} (hc : Composable e w e') (hne : w ≠ [])
    (hp : coeff (wordMap w) p ≠ 0) : p.left = e.compl ∧ p.right = e'.compl := by
  induction w generalizing e p with
  | nil => exact absurd rfl hne
  | cons a w ih =>
    rw [wordMap_cons] at hp
    obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_of_coeff_ne_zero hp
    obtain ⟨-, hl, hr, -⟩ := PureElement.data_of_partner (coeff_ofOption_eq_one hu).2
    obtain ⟨huv', -, hpl, hpr, -⟩ := PureElement.of_mul_eq_some huv
    refine ⟨hpl.trans (hl.trans (by rw [hc.1])), hpr.trans ?_⟩
    rcases eq_or_ne w [] with rfl | hw
    · obtain rfl : a.right = e' := hc.2
      rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
        Finsupp.finsetSum_apply] at hv
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      rw [toFinsupp_basisElem] at hs
      obtain rfl : PureElement.idem s = v :=
        by_contra fun hn => hs (Finsupp.single_eq_of_ne (Ne.symm hn))
      exact huv'.symm.trans hr
    · exact (ih hc.2 hw hv).2

/-- A list of letters has no entry of size zero. -/
theorem isWord_of_letters {e e' : IdemState m₁ k₁} {w : List (PureElement m₁ k₁ S₁)}
    (hc : Composable e w e') (hl : ∀ a ∈ w, a.IsLetter) : IsWord e w e' :=
  ⟨hc, fun a ha h0 => by
    obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero (hl a ha)
    rw [PureElement.size_eq_zero_iff.1 h0] at ht
    exact ht ((PureElement.idem_gradings a.left).2.2 t)⟩

variable {R : Retraction m₁ k₁ S₁ (DualBasis m₁ k₁ S₁)}

/-- The coordinates of the matrix of a bimodule are the restrictions of its operations. -/
theorem sliceTensor_wordMatrix (hR : Represents R DualBasis.cut DualBasis.elem)
    (hin : ∀ x w y, X.op x w y ≠ 0 → Composable (X.right x) w (X.right y)) {n : ℕ}
    (hn : ∀ x w y, X.op x w y ≠ 0 → wordMap w ≠ 0 → w.length ≤ n) {x y : X.Gen}
    {ξ : DualBasis m₁ k₁ S₁} (hx : R.start ξ = X.right x) (hy : R.stop ξ = X.right y) :
    sliceTensor ξ.elem (wordMatrix X n x y) = kappa R X.op x ξ y := by
  classical
  have hl : ξ.elem.left = (X.right x).compl := (hR.ends ξ).1.trans (by rw [hx])
  simp only [wordMatrix, map_sum, sliceTensor_tmul, coeff_partnersAt, if_pos hl, kappa, evalAt,
    Finsupp.linearCombination_apply, Finsupp.sum]
  have hincl : ∀ w, IsWord (X.right x) w (X.right y) → R.incl ξ w = coeff (wordMap w) ξ.elem :=
    fun w hw => hR.incl_apply ξ w (by rwa [hx, hy])
  refine Finset.sum_bij_ne_zero (fun w _ _ => w) (fun w hw h => ?_) (fun _ _ _ _ _ _ h => h)
    (fun w hw h => ⟨w, ?_, ?_, rfl⟩) fun w hw h => ?_
  · rw [Finsupp.mem_support_iff, hincl w (isWord_of_letters
      (hin x w y (right_ne_zero_of_smul h)) (DualBasis.mem_letterLists.1 hw).2)]
    exact left_ne_zero_of_smul h
  · have hw' : IsWord (X.right x) w (X.right y) := hx ▸ hy ▸ R.isWord_incl ξ w hw
    have hc : coeff (wordMap w) ξ.elem ≠ 0 := by
      rw [← hincl w hw']
      exact Finsupp.mem_support_iff.1 hw
    have hne : wordMap w ≠ 0 := fun e => hc (by simp [e, coeff_eq])
    exact DualBasis.mem_letterLists.2 ⟨hn x w y (right_ne_zero_of_smul h) hne,
      forall_isLetter_of_wordMap_ne_zero hne⟩
  · rwa [hincl w (hx ▸ hy ▸ R.isWord_incl ξ w hw)] at h
  · rw [hincl w (isWord_of_letters (hin x w y (right_ne_zero_of_smul h))
      (DualBasis.mem_letterLists.1 hw).2)]

/-- The matrix of a bimodule is supported on the dual basis. -/
theorem isSupported_wordMatrix (hstart : R.start = DualBasis.start)
    (hstop : R.stop = DualBasis.stop)
    (hin : ∀ x w y, X.op x w y ≠ 0 → Composable (X.right x) w (X.right y)) (n : ℕ) :
    IsSupported R DualBasis.elem (wordMatrix X n) := by
  classical
  intro x y p h
  simp only [wordMatrix, map_sum, sliceTensor_tmul, coeff_partnersAt] at h
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp := left_ne_zero_of_smul hne
  split_ifs at hp with hl
  · have hword := isWord_of_letters (hin x w y (right_ne_zero_of_smul hne))
      (DualBasis.mem_letterLists.1 hw).2
    have hr : p.right = (X.right y).compl := by
      rcases eq_or_ne w [] with rfl | h0
      · rw [← show X.right x = X.right y from hword.1, ← hl]
        rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
          Finsupp.finsetSum_apply] at hp
        obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
        rw [toFinsupp_basisElem] at hs
        obtain rfl : PureElement.idem s = p :=
          by_contra fun hn => hs (Finsupp.single_eq_of_ne (Ne.symm hn))
        rfl
      · exact (ends_of_coeff_wordMap hword.1 h0 hp).2
    exact ⟨⟨X.right x, X.right y, p, hl, hr, w, hword, hp⟩, rfl, by rw [hstart], by rw [hstop]⟩
  · exact absurd rfl hp

section Equivalence

variable {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
  {gr : (coneOf P Q 0).Gen → ℕ ⊕ ℕ → ℚ}

/-- A cycle between the matrices of two bimodules and a null homotopy of its cone give an
equivalence. -/
theorem isEquivalentAlong_of_wordMatrix (hR : Represents R DualBasis.cut DualBasis.elem)
    (hstart : R.start = DualBasis.start) (hstop : R.stop = DualBasis.stop)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {n : ℕ} (hn : ∀ x w y, (coneOf P Q 0).op x w y ≠ 0 → wordMap w ≠ 0 → w.length ≤ n)
    {G H : TensorMatrix (coneOf P Q 0)}
    (hG : IsSupported R DualBasis.elem G) (hH : IsSupported R DualBasis.elem H)
    (hside : ∀ x y, G x y ≠ 0 → x.isLeft ∧ y.isRight)
    (hGdeg : ∀ x y p b, coeff (sliceTensor p (G x y)) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x p.totalWeight (-p.maslov) y b)
    (hHdeg : ∀ x y p b, coeff (sliceTensor p (H x y)) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 x p.totalWeight (-p.maslov) y b)
    (hGeq : ∀ x y, dTensor (G x y) + ((wordMatrix (coneOf P Q 0) n * G) x y +
      (G * wordMatrix (coneOf P Q 0) n) x y) = 0)
    (hHeq : ∀ x y, dTensor (H x y) + (idTensor (coneOf P Q 0) x y +
      (((wordMatrix (coneOf P Q 0) n + G) * H) x y +
        (H * (wordMatrix (coneOf P Q 0) n + G)) x y)) = 0) :
    IsEquivalentAlong W P Q :=
  have hin := (units_coneOf_zero hP hQ).1
  isEquivalentAlong_of_tensor hR hP hQ hW harc hA hdeg
    (fun _ _ _ hx hy => sliceTensor_wordMatrix hR hin hn hx hy)
    (isSupported_wordMatrix hstart hstop hin n) hG hH hside hGdeg hHdeg hGeq hHeq

end Equivalence

end BorderedKnot.Duality
