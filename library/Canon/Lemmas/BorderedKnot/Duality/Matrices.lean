/-
Equivalences from matrices over the tensor product.
-/
import Canon.Lemmas.BorderedKnot.Duality.Lifting
import Canon.Lemmas.BorderedKnot.Duality.Slice

/-!
# Lifting from matrices over the tensor product

When the dual basis consists of pure elements of the algebra of the complementary states, with
the factorisations and the differential of that algebra, a matrix over the tensor product is a
matrix over the dual basis, and products, differentials and the identity agree.  So a cycle
between two bimodules tensored with the canonical bimodule, with a null homotopy of its cone,
gives an equivalence of the bimodules.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.isEquivalentAlong_of_tensor`: the equivalence.
-/

open scoped TensorProduct

namespace BorderedKnot.Duality

open SliceAlgebra DAOperations DD

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {Ξ : Type*}

/-- A linear combination over the field with two elements is the sum over the support. -/
theorem linearCombination_eq_sum {A V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (f : A → V)
    (v : A →₀ ZMod 2) : Finsupp.linearCombination (ZMod 2) f v = ∑ a ∈ v.support, f a := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ (Finsupp.mem_support_iff.1 ha), one_smul]

/-- The dual basis consists of pure elements of the algebra of the complementary states. -/
structure Represents (R : Retraction m₁ k₁ S₁ Ξ) (cut : Ξ → Ξ × Ξ →₀ ZMod 2)
    (pt : Ξ → PureElement m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁)) : Prop where
  graded : R.IsGraded (fun ξ => (pt ξ).totalWeight) fun ξ => -(pt ξ).maslov
  splits : Splits R cut
  injective : Function.Injective pt
  ends : ∀ ξ, (pt ξ).left = (R.start ξ).compl ∧ (pt ξ).right = (R.stop ξ).compl
  cut_apply : ∀ ξ p, cut ξ p ≠ 0 ↔ PureElement.mul (pt p.1) (pt p.2) = some (pt ξ)
  dual_apply : ∀ ξ η, R.dual ξ η = coeff (differential (basisElem (pt η))) (pt ξ)
  incl_apply : ∀ ξ w, IsWord (R.start ξ) w (R.stop ξ) →
    R.incl ξ w = coeff ((w.map letterMap).prod) (pt ξ)
  exists_pt : ∀ e e' w p, IsWord e w e' → coeff ((w.map letterMap).prod) p ≠ 0 →
    p.left = e.compl → p.right = e'.compl → ∃ ξ, pt ξ = p

variable {R : Retraction m₁ k₁ S₁ Ξ} {cut : Ξ → Ξ × Ξ →₀ ZMod 2}
  {pt : Ξ → PureElement m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁)}

/-- The matrices over the tensor product between the generators of a carrier. -/
abbrev TensorMatrix (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Type _ :=
  Matrix X.Gen X.Gen (Tensor m₂ k₂ S₂ m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁))

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

open Classical in
/-- A matrix over the tensor product, read on the dual basis. -/
noncomputable def ofTensor (R : Retraction m₁ k₁ S₁ Ξ)
    (pt : Ξ → PureElement m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁)) (M : TensorMatrix X) (x : X.Gen)
    (ξ : Ξ) (y : X.Gen) : SliceAlgebra m₂ k₂ S₂ :=
  if R.start ξ = X.right x ∧ R.stop ξ = X.right y then sliceTensor (pt ξ) (M x y) else 0

/-- All coordinates of a matrix are at the dual basis, between the right states. -/
def IsSupported (R : Retraction m₁ k₁ S₁ Ξ)
    (pt : Ξ → PureElement m₁ (m₁ + 1 - k₁) (Finset.Icc 1 m₁ \ S₁)) (M : TensorMatrix X) : Prop :=
  ∀ x y p, sliceTensor p (M x y) ≠ 0 →
    ∃ ξ, pt ξ = p ∧ R.start ξ = X.right x ∧ R.stop ξ = X.right y

/-- The identity over the tensor product. -/
noncomputable def idTensor (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : TensorMatrix X :=
  haveI := Classical.decEq X.Gen
  fun x y => if x = y then basisElem (PureElement.idem (X.left x)) ⊗ₜ[ZMod 2]
    basisElem (PureElement.idem (X.right x).compl) else 0

variable {M N : TensorMatrix X}

/-- The values at matching states. -/
theorem ofTensor_eq {x y : X.Gen} {ξ : Ξ} (hx : R.start ξ = X.right x)
    (hy : R.stop ξ = X.right y) : ofTensor R pt M x ξ y = sliceTensor (pt ξ) (M x y) :=
  if_pos ⟨hx, hy⟩

/-- The states of a value that is not zero. -/
theorem ends_of_ofTensor {x y : X.Gen} {ξ : Ξ} (h : ofTensor R pt M x ξ y ≠ 0) :
    R.start ξ = X.right x ∧ R.stop ξ = X.right y := by
  by_contra e
  exact h (if_neg e)

/-- A sum of supported matrices is supported. -/
theorem IsSupported.add (hM : IsSupported R pt M) (hN : IsSupported R pt N) :
    IsSupported R pt (M + N) := fun x y p h => by
  rw [Matrix.add_apply, map_add] at h
  by_cases h0 : sliceTensor p (M x y) = 0
  · exact hN x y p fun e => h (by rw [h0, e, add_zero])
  · exact hM x y p h0

/-- Reading a matrix on the dual basis is additive. -/
theorem ofTensor_add : ofTensor R pt (M + N) = ofTensor R pt M + ofTensor R pt N := by
  funext x ξ y
  simp only [ofTensor, Pi.add_apply, Matrix.add_apply, map_add]
  split_ifs <;> simp

/-- Products agree. -/
theorem Represents.ofTensor_mul (hR : Represents R cut pt) (hM : IsSupported R pt M)
    (hN : IsSupported R pt N) {x y : X.Gen} {ξ : Ξ} :
    sliceTensor (pt ξ) ((M * N) x y) =
      matMul cut (ofTensor R pt M) (ofTensor R pt N) x ξ y := by
  classical
  rw [Matrix.mul_apply, map_sum, matMul, linearCombination_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sliceTensor_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (pt p.1, pt p.2)) (fun p hp _ => ?_)
    (fun p _ _ q _ _ h =>
      Prod.ext (hR.injective (Prod.mk.inj h).1) (hR.injective (Prod.mk.inj h).2))
    (fun qr hqr h => ?_) fun p hp h => ?_
  · rw [Finsupp.mem_support_iff, hR.cut_apply] at hp
    exact mem_factors.2 hp
  · obtain ⟨η, hη, h1, h2⟩ := hM x z qr.1 (left_ne_zero_of_mul h)
    obtain ⟨ζ, hζ, h3, h4⟩ := hN z y qr.2 (right_ne_zero_of_mul h)
    refine ⟨(η, ζ), ?_, ?_, by simp [hη, hζ]⟩
    · rw [Finsupp.mem_support_iff, hR.cut_apply, hη, hζ]
      exact mem_factors.1 hqr
    · rw [ofTensor_eq h1 h2, ofTensor_eq h3 h4, hη, hζ]
      exact h
  · obtain ⟨h1, h2⟩ := ends_of_ofTensor (left_ne_zero_of_mul h)
    obtain ⟨h3, h4⟩ := ends_of_ofTensor (right_ne_zero_of_mul h)
    rw [ofTensor_eq h1 h2, ofTensor_eq h3 h4]

/-- Differentials agree. -/
theorem Represents.ofTensor_dTensor (hR : Represents R cut pt) (hM : IsSupported R pt M)
    {x y : X.Gen} {ξ : Ξ} (hx : R.start ξ = X.right x) (hy : R.stop ξ = X.right y) :
    sliceTensor (pt ξ) (dTensor (M x y)) = differential (ofTensor R pt M x ξ y) +
      Finsupp.linearCombination (ZMod 2) (fun η => ofTensor R pt M x η y) (R.dual ξ) := by
  classical
  rw [sliceTensor_dTensor, ofTensor_eq hx hy, linearCombination_eq_sum]
  refine congrArg _ (Eq.symm ?_)
  have hraise : ∀ q, coeff (differential (basisElem q)) (pt ξ) ≠ 0 → q ∈ raisers (pt ξ) :=
    fun q hq => by_contra fun e => hq (by
      rw [coeff_differential]
      refine Finset.sum_eq_zero fun q' hq' => ?_
      rw [show coeff (basisElem q) q' = 0 from Finsupp.single_eq_of_ne fun e' => e (e' ▸ hq'),
        zero_mul])
  have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine Finset.sum_bij_ne_zero (fun η _ _ => pt η) (fun η hη _ => ?_)
    (fun _ _ _ _ _ _ h => hR.injective h) (fun q _ h => ?_) fun η hη h => ?_
  · rw [Finsupp.mem_support_iff, hR.dual_apply] at hη
    exact hraise _ hη
  · obtain ⟨η, hη, h1, h2⟩ := hM x y q (right_ne_zero_of_smul h)
    refine ⟨η, ?_, ?_, hη⟩
    · rw [Finsupp.mem_support_iff, hR.dual_apply, hη]
      exact left_ne_zero_of_smul h
    · rw [ofTensor_eq h1 h2, hη]
      exact right_ne_zero_of_smul h
  · obtain ⟨h1, h2⟩ := ends_of_ofTensor h
    rw [Finsupp.mem_support_iff, hR.dual_apply] at hη
    rw [ofTensor_eq h1 h2, hone _ hη, one_smul]

/-- The identities agree. -/
theorem Represents.sliceTensor_idTensor (hR : Represents R cut pt) {x y : X.Gen} {ξ : Ξ}
    (hx : R.start ξ = X.right x) (hy : R.stop ξ = X.right y) :
    sliceTensor (pt ξ) (idTensor X x y) = kappa R (unitFamily X) x ξ y := by
  classical
  have hval : kappa R (unitFamily X) x ξ y =
      if x = y then R.incl ξ [] • basisElem (PureElement.idem (X.left x)) else 0 := by
    rw [kappa, evalAt, Finsupp.linearCombination_apply,
      Finsupp.sum_eq_single [] (fun w _ hw => by simp [unitFamily, hw]) (by simp)]
    simp only [unitFamily, true_and]
    split_ifs <;> simp
  rw [hval]
  simp only [idTensor]
  split_ifs with h
  · subst h
    rw [sliceTensor_tmul, hR.incl_apply ξ [] ⟨hx.trans hy.symm, fun a ha => by simp at ha⟩]
    congr 1
    have hl : (pt ξ).left = (X.right x).compl := (hR.ends ξ).1.trans (by rw [hx])
    rw [List.map_nil, List.prod_nil, one_def, coeff_eq, coeff_eq, map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single (pt ξ).left (fun z _ hz => ?_) (by simp), hl]
    exact Finsupp.single_eq_of_ne fun e => hz (congrArg PureElement.left e).symm
  · simp

/-- A matrix product does not change when the first matrix changes where the second vanishes. -/
theorem matMul_congr_left {a a' b : X.Gen → Ξ → X.Gen → SliceAlgebra m₂ k₂ S₂}
    {x y : X.Gen} {ξ : Ξ} (h : ∀ p ∈ (cut ξ).support, ∀ z, b z p.2 y ≠ 0 → a x p.1 z = a' x p.1 z) :
    matMul cut a b x ξ y = matMul cut a' b x ξ y :=
  linearCombination_congr fun p hp => Finset.sum_congr rfl fun z _ => by
    by_cases h0 : b z p.2 y = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [h p hp z h0]

/-- A matrix product does not change when the second matrix changes where the first vanishes. -/
theorem matMul_congr_right {a b b' : X.Gen → Ξ → X.Gen → SliceAlgebra m₂ k₂ S₂}
    {x y : X.Gen} {ξ : Ξ} (h : ∀ p ∈ (cut ξ).support, ∀ z, a x p.1 z ≠ 0 → b z p.2 y = b' z p.2 y) :
    matMul cut a b x ξ y = matMul cut a b' x ξ y :=
  linearCombination_congr fun p hp => Finset.sum_congr rfl fun z _ => by
    by_cases h0 : a x p.1 z = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h p hp z h0]

variable {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
  {gr : (coneOf P Q 0).Gen → ℕ ⊕ ℕ → ℚ}

/-- A cycle between the tensor products with the canonical bimodule and a null homotopy of its
cone give an equivalence. -/
theorem isEquivalentAlong_of_tensor (hR : Represents R cut pt)
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule)
    (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W)
    (harc : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p)
    (hA : ∀ x, (coneOf P Q 0).alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2)
    (hdeg : ∀ x as y b, coeff ((coneOf P Q 0).op x as y) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x (inputWeight as) (wordDegree as) y b)
    {D G H : TensorMatrix (coneOf P Q 0)}
    (hDval : ∀ x ξ y, R.start ξ = (coneOf P Q 0).right x → R.stop ξ = (coneOf P Q 0).right y →
      sliceTensor (pt ξ) (D x y) = kappa R (coneOf P Q 0).op x ξ y)
    (hD : IsSupported R pt D) (hG : IsSupported R pt G) (hH : IsSupported R pt H)
    (hside : ∀ x y, G x y ≠ 0 → x.isLeft ∧ y.isRight)
    (hGdeg : ∀ x y p b, coeff (sliceTensor p (G x y)) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr (-1) x p.totalWeight (-p.maslov) y b)
    (hHdeg : ∀ x y p b, coeff (sliceTensor p (H x y)) b ≠ 0 →
      HasDegree (coneOf P Q 0) W gr 1 x p.totalWeight (-p.maslov) y b)
    (hGeq : ∀ x y, dTensor (G x y) + ((D * G) x y + (G * D) x y) = 0)
    (hHeq : ∀ x y, dTensor (H x y) + (idTensor (coneOf P Q 0) x y +
      (((D + G) * H) x y + (H * (D + G)) x y)) = 0) :
    IsEquivalentAlong W P Q := by
  have hstep : ∀ {x y : (coneOf P Q 0).Gen} {ξ : Ξ}, R.start ξ = (coneOf P Q 0).right x →
      R.stop ξ = (coneOf P Q 0).right y → ∀ p ∈ (cut ξ).support, ∀ z,
      (R.start p.2 = (coneOf P Q 0).right z →
        R.start p.1 = (coneOf P Q 0).right x ∧ R.stop p.1 = (coneOf P Q 0).right z) ∧
      (R.stop p.1 = (coneOf P Q 0).right z →
        R.start p.2 = (coneOf P Q 0).right z ∧ R.stop p.2 = (coneOf P Q 0).right y) := by
    intro x y ξ hx hy p hp z
    obtain ⟨h1, h2, h3⟩ := hR.splits.ends ξ p hp
    exact ⟨fun h => ⟨h1.trans hx, h2.trans h⟩, fun h => ⟨h2.symm.trans h, h3.trans hy⟩⟩
  refine isEquivalentAlong_of_matrix hR.splits hR.graded hP hQ hW harc hA hdeg
    (g := ofTensor R pt G) ?_ (fun x ξ y h => ends_of_ofTensor h) ?_ ?_
    (h := ofTensor R pt H) (fun x ξ y h => ends_of_ofTensor h) ?_ ?_
  · intro x ξ y h
    refine hside x y fun e => h ?_
    simp [ofTensor, e]
  · intro x ξ y b hb
    obtain ⟨h1, h2⟩ := ends_of_ofTensor (ne_zero_of_coeff hb)
    rw [ofTensor_eq h1 h2] at hb
    exact hGdeg x y _ b hb
  · intro x ξ y hx hy
    have h := congrArg (sliceTensor (pt ξ)) (hGeq x y)
    rw [map_zero, map_add, map_add, hR.ofTensor_mul hD hG, hR.ofTensor_mul hG hD,
      hR.ofTensor_dTensor hG hx hy] at h
    refine Eq.trans ?_ h
    refine congrArg _ (congr_arg₂ (· + ·) (matMul_congr_left fun p hp z hz => ?_)
      (matMul_congr_right fun p hp z hz => ?_))
    · obtain ⟨h1, h2⟩ := (hstep hx hy p hp z).1 (ends_of_ofTensor hz).1
      rw [ofTensor_eq h1 h2, hDval _ _ _ h1 h2]
    · obtain ⟨h1, h2⟩ := (hstep hx hy p hp z).2 (ends_of_ofTensor hz).2
      rw [ofTensor_eq h1 h2, hDval _ _ _ h1 h2]
  · intro x ξ y b hb
    obtain ⟨h1, h2⟩ := ends_of_ofTensor (ne_zero_of_coeff hb)
    rw [ofTensor_eq h1 h2] at hb
    exact hHdeg x y _ b hb
  · intro x ξ y hx hy
    have h := congrArg (sliceTensor (pt ξ)) (hHeq x y)
    rw [map_zero, map_add, map_add, map_add, hR.ofTensor_mul (hD.add hG) hH,
      hR.ofTensor_mul hH (hD.add hG), hR.ofTensor_dTensor hH hx hy,
      hR.sliceTensor_idTensor hx hy] at h
    refine Eq.trans ?_ h
    refine congrArg _ (congrArg _ (congr_arg₂ (· + ·) (matMul_congr_left fun p hp z hz => ?_)
      (matMul_congr_right fun p hp z hz => ?_)))
    · obtain ⟨h1, h2⟩ := (hstep hx hy p hp z).1 (ends_of_ofTensor hz).1
      rw [ofTensor_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        Pi.add_apply, ofTensor_eq (M := D) h1 h2, hDval _ _ _ h1 h2]
    · obtain ⟨h1, h2⟩ := (hstep hx hy p hp z).2 (ends_of_ofTensor hz).2
      rw [ofTensor_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        Pi.add_apply, ofTensor_eq (M := D) h1 h2, hDval _ _ _ h1 h2]

end BorderedKnot.Duality
