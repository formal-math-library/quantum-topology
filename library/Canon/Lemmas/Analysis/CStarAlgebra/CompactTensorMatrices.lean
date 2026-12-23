import Canon.Analysis.CStarAlgebra.CompactTensor
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `K(ℂ^m) ⊗ A` is the algebra of `m × m` matrices over `A`

On a finite-dimensional space every element of `B(H) ⊗ A` lies in `K(H) ⊗ A`, every multiplier is
multiplication by an element, and a matrix `v` over `A` is the element `∑ E_ij ⊗ v_ij`.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor

namespace CompactTensorWitnesses

variable {m : ℕ} {A B : Type} [CStarAlgebra A] [CStarAlgebra B]

/-- The space `ℂ^m`. -/
abbrev Vec (m : ℕ) : Type := EuclideanSpace ℂ (Fin m)

/-- The matrix units on `ℂ^m`. -/
def unit (i j : Fin m) : Vec m →L[ℂ] Vec m :=
  rankOne ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ))

/-- The matrix units multiply by the matrix rule. -/
theorem unit_mul (i j k l : Fin m) :
    unit i j * unit k l = if j = k then unit i l else 0 := by
  rw [unit, unit, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
    EuclideanSpace.inner_single_left]
  split_ifs with h
  · subst h
    simp [unit]
  · simp [Ne.symm h]

/-- The adjoint of a matrix unit is the transposed one. -/
theorem star_unit (i j : Fin m) : star (unit i j) = unit j i :=
  star_rankOne _ _ _

/-- A matrix unit has norm one. -/
theorem norm_unit (i j : Fin m) : ‖unit i j‖ = 1 := by simp [unit]

/-- A matrix unit moves one coordinate to another. -/
theorem unit_apply (i j : Fin m) (z : Vec m) :
    unit i j z = z j • EuclideanSpace.single i (1 : ℂ) := by
  simp [unit, EuclideanSpace.inner_single_left]

/-- The diagonal units add up to one. -/
theorem sum_unit : ∑ i : Fin m, unit i i = 1 := by
  ext z k
  simp [unit_apply, Finset.sum_apply, Pi.single_apply]

/-- The entries of an operator. -/
def entry (S : Vec m →L[ℂ] Vec m) (i j : Fin m) : ℂ := S (EuclideanSpace.single j 1) i

/-- An operator is the sum of its entries times the units. -/
theorem eq_sum_unit (S : Vec m →L[ℂ] Vec m) : S = ∑ i, ∑ j, entry S i j • unit i j := by
  ext z k
  have hz : z = ∑ j, z j • EuclideanSpace.single j (1 : ℂ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  simp [entry, unit_apply, Finset.sum_apply, Pi.single_apply, mul_comm]

/-- The elementary tensor commutes with sums in the first factor. -/
theorem sum_tmul {ι : Type*} (s : Finset ι) (f : ι → B) (a : A) :
    tmul (∑ i ∈ s, f i) a = ∑ i ∈ s, tmul (f i) a := by
  simp [tmul, TensorProduct.sum_tmul]

/-- The elementary tensor commutes with sums in the second factor. -/
theorem tmul_sum {ι : Type*} (s : Finset ι) (b : B) (f : ι → A) :
    tmul b (∑ i ∈ s, f i) = ∑ i ∈ s, tmul b (f i) := by
  simp [tmul, TensorProduct.tmul_sum]

/-- On `ℂ^m` the algebra `K(H) ⊗ A` is all of `B(H) ⊗ A`. -/
theorem mem_compactSubmodule (z : CStarMinTensor (Vec m →L[ℂ] Vec m) A) :
    z ∈ compactSubmodule (Vec m) A := by
  have h : ∀ y, ofAlgTensor _ A y ∈ compactSubmodule (Vec m) A := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    | tmul S a =>
      change tmul S a ∈ _
      rw [eq_sum_unit S, sum_tmul]
      refine sum_mem fun i _ => ?_
      rw [sum_tmul]
      refine sum_mem fun j _ => ?_
      rw [smul_tmul]
      exact Submodule.smul_mem _ _ (tmul_rankOne_mem_compactSubmodule _ A _ _ a)
  exact (isClosed_compactSubmodule (Vec m) A).closure_subset_iff.2 (Set.range_subset_iff.2 h)
    (denseRange_ofAlgTensor z)

/-- An element of `B(ℂ^m) ⊗ A`, seen in `K(ℂ^m) ⊗ A`. -/
def mk (z : CStarMinTensor (Vec m →L[ℂ] Vec m) A) : compactTensor (Vec m) A :=
  ⟨z, mem_compactSubmodule z⟩

/-- The multiplier that multiplies by `w`. -/
def ofElem (w : CStarMinTensor (Vec m →L[ℂ] Vec m) A) : 𝓜(ℂ, compactTensor (Vec m) A) where
  fst := ((ContinuousLinearMap.mul ℂ (CStarMinTensor (Vec m →L[ℂ] Vec m) A) w).comp
    (compactSubmodule (Vec m) A).subtypeL).codRestrict (compactSubmodule (Vec m) A)
      (fun _ => mem_compactSubmodule _)
  snd := (((ContinuousLinearMap.mul ℂ (CStarMinTensor (Vec m →L[ℂ] Vec m) A)).flip w).comp
    (compactSubmodule (Vec m) A).subtypeL).codRestrict (compactSubmodule (Vec m) A)
      (fun _ => mem_compactSubmodule _)
  central x y := Subtype.ext (mul_assoc (x : CStarMinTensor (Vec m →L[ℂ] Vec m) A) w y)

/-- An element is determined by its multiplier. -/
theorem ofElem_injective : Function.Injective (ofElem (m := m) (A := A)) := by
  intro w w' h
  have h' := congrArg (fun M => (M.fst (mk 1) : CStarMinTensor (Vec m →L[ℂ] Vec m) A)) h
  exact (mul_one w).symm.trans (h'.trans (mul_one w'))

/-- The multiplier of a product is the product of the multipliers. -/
theorem ofElem_mul (w w' : CStarMinTensor (Vec m →L[ℂ] Vec m) A) :
    ofElem (w * w') = ofElem w * ofElem w' :=
  DoubleCentralizer.ext ℂ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext fun _ => Subtype.ext (mul_assoc w w' _))
    (ContinuousLinearMap.ext fun _ => Subtype.ext (mul_assoc _ w w').symm))

/-- The multiplier of one is one. -/
theorem ofElem_one : ofElem (1 : CStarMinTensor (Vec m →L[ℂ] Vec m) A) = 1 :=
  DoubleCentralizer.ext ℂ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext fun _ => Subtype.ext (one_mul _))
    (ContinuousLinearMap.ext fun _ => Subtype.ext (mul_one _)))

/-- The multiplier of the adjoint is the adjoint. -/
theorem star_ofElem (w : CStarMinTensor (Vec m →L[ℂ] Vec m) A) :
    star (ofElem w) = ofElem (star w) := by
  refine DoubleCentralizer.ext ℂ _ _ _ (Prod.ext (ContinuousLinearMap.ext fun x => Subtype.ext ?_)
    (ContinuousLinearMap.ext fun x => Subtype.ext ?_))
  · rw [DoubleCentralizer.star_fst]
    exact (star_mul _ _).trans (congrArg (star w * ·) (star_star _))
  · rw [DoubleCentralizer.star_snd]
    exact (star_mul _ _).trans (congrArg (· * star w) (star_star _))

/-- Every multiplier of `K(ℂ^m) ⊗ A` multiplies by an element. -/
theorem ofElem_surjective : Function.Surjective (ofElem (m := m) (A := A)) := by
  intro M
  refine ⟨(M.fst (mk 1) : CStarMinTensor (Vec m →L[ℂ] Vec m) A), ?_⟩
  have key : ∀ x y : compactTensor (Vec m) A,
      (M.snd x : CStarMinTensor (Vec m →L[ℂ] Vec m) A) * (y : CStarMinTensor _ A) =
        (x : CStarMinTensor (Vec m →L[ℂ] Vec m) A) * (M.fst y : CStarMinTensor _ A) :=
    fun x y => congrArg Subtype.val (M.central x y)
  have h1 : (M.snd (mk 1) : CStarMinTensor (Vec m →L[ℂ] Vec m) A) = M.fst (mk 1) := by
    simpa [mk] using key (mk 1) (mk 1)
  refine DoubleCentralizer.ext ℂ _ _ _ (Prod.ext (ContinuousLinearMap.ext fun x => Subtype.ext ?_)
    (ContinuousLinearMap.ext fun x => Subtype.ext ?_))
  · refine Eq.trans ?_ ((key (mk 1) x).trans (one_mul _))
    rw [h1]
    rfl
  · exact ((key x (mk 1)).symm.trans (mul_one _))

/-- Between multipliers of elements an extension is the induced map. -/
theorem isMultiplierExtension_ofElem_iff (φ : A →⋆ₐ[ℂ] B)
    (w : CStarMinTensor (Vec m →L[ℂ] Vec m) A) (w' : CStarMinTensor (Vec m →L[ℂ] Vec m) B) :
    IsMultiplierExtension φ (ofElem w) (ofElem w') ↔ w' = mapRight _ φ w := by
  constructor
  · intro h
    have h' : w' * mapRight _ φ 1 = mapRight _ φ (w * 1) := congrArg Subtype.val (h (mk 1)).1
    rwa [map_one, mul_one, mul_one] at h'
  · rintro rfl x
    exact ⟨Subtype.ext (map_mul (mapRight (Vec m →L[ℂ] Vec m) φ) w _).symm,
      Subtype.ext (map_mul (mapRight (Vec m →L[ℂ] Vec m) φ) _ w).symm⟩

/-- The element `∑ E_ij ⊗ v_ij` of a matrix. -/
def elem (v : Matrix (Fin m) (Fin m) A) : CStarMinTensor (Vec m →L[ℂ] Vec m) A :=
  ∑ i, ∑ j, tmul (unit i j) (v i j)

/-- The element of a product of matrices is the product. -/
theorem elem_mul (v w : Matrix (Fin m) (Fin m) A) : elem v * elem w = elem (v * w) := by
  rw [elem, elem, elem, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, tmul_sum]
  rw [Finset.sum_mul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [tmul_mul_tmul, unit_mul]
  · intro k _ hk
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [tmul_mul_tmul, unit_mul, if_neg (Ne.symm hk)]
    simp [tmul]
  · simp

/-- The element of the identity matrix is one. -/
theorem elem_one : elem (1 : Matrix (Fin m) (Fin m) A) = 1 := by
  have h : ∀ i, ∑ j, tmul (unit i j) ((1 : Matrix (Fin m) (Fin m) A) i j) =
      tmul (unit i i) (1 : A) := fun i => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj), tmul]
    · simp
  simp only [elem, h, ← sum_tmul, sum_unit, tmul_one_one]

/-- The element of the adjoint matrix is the adjoint. -/
theorem star_elem (v : Matrix (Fin m) (Fin m) A) : star (elem v) = elem (star v) := by
  simp only [elem, star_sum, star_tmul, star_unit, Matrix.star_apply]
  exact Finset.sum_comm

/-- Compressing an element by units gives an entry. -/
theorem unit_mul_elem_mul_unit (v : Matrix (Fin m) (Fin m) A) (a i j b : Fin m) :
    tmul (unit a i) (1 : A) * elem v * tmul (unit j b) 1 = tmul (unit a b) (v i j) := by
  simp only [elem, Finset.mul_sum, Finset.sum_mul, tmul_mul_tmul, one_mul, mul_one]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [unit_mul]
  · intro k _ hk
    simp [unit_mul, hk, tmul]
  · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [unit_mul, Ne.symm hk, tmul]
  · simp

/-- A matrix is determined by its element. -/
theorem elem_injective : Function.Injective (elem (m := m) (A := A)) := by
  intro v w h
  refine Matrix.ext fun i j => ?_
  have h' : tmul (unit i j) (v i j - w i j) = 0 := by
    have := congrArg (fun z => tmul (unit i i) (1 : A) * z * tmul (unit j j) 1) h
    simp only [unit_mul_elem_mul_unit] at this
    simpa [tmul, TensorProduct.tmul_sub, sub_eq_zero] using this
  have h'' := congrArg norm h'
  rw [norm_tmul, norm_unit, one_mul, norm_zero, norm_eq_zero, sub_eq_zero] at h''
  exact h''

/-- A map on the coefficients acts on each entry. -/
theorem mapRight_elem (φ : A →⋆ₐ[ℂ] B) (v : Matrix (Fin m) (Fin m) A) :
    mapRight _ φ (elem v) = elem (v.map φ) := by
  simp [elem, map_sum, mapRight_tmul]

/-- The operator of a scalar matrix. -/
def op (T : Matrix (Fin m) (Fin m) ℂ) : Vec m →L[ℂ] Vec m := ∑ i, ∑ j, T i j • unit i j

/-- The operator of the entries of an operator is the operator. -/
theorem op_entry (S : Vec m →L[ℂ] Vec m) : op (Matrix.of (entry S)) = S :=
  (eq_sum_unit S).symm

/-- A scalar matrix gives an operator tensored with one. -/
theorem elem_scalar (T : Matrix (Fin m) (Fin m) ℂ) :
    tmul (op T) (1 : A) = elem (T.map (algebraMap ℂ A)) := by
  simp [op, elem, sum_tmul, smul_tmul, Algebra.algebraMap_eq_smul_one, tmul_smul]

/-- The multiplier of `K(ℂ^m) ⊗ A` of a matrix. -/
def matrixMultiplier (v : Matrix (Fin m) (Fin m) A) : 𝓜(ℂ, compactTensor (Vec m) A) :=
  ofElem (elem v)

/-- The multiplier is unitary exactly when the matrix is. -/
theorem matrixMultiplier_mem_unitary_iff (v : Matrix (Fin m) (Fin m) A) :
    matrixMultiplier v ∈ unitary (𝓜(ℂ, compactTensor (Vec m) A)) ↔
      v ∈ unitary (Matrix (Fin m) (Fin m) A) := by
  simp only [Unitary.mem_iff, matrixMultiplier, star_ofElem, star_elem, ← ofElem_mul, elem_mul,
    ← ofElem_one, ofElem_injective.eq_iff, ← elem_one, elem_injective.eq_iff]

/-- The multiplier of an operator is that of the operator tensored with one. -/
theorem opMultiplier_eq (S : Vec m →L[ℂ] Vec m) : opMultiplier A S = ofElem (tmul S 1) :=
  DoubleCentralizer.ext ℂ _ _ _ rfl

end CompactTensorWitnesses

end
