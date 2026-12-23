/-
Unbiased semistrict operations with cells that are not identities.
-/
import Canon.Lemmas.ComplementaryLemmas.CrossingCharge.Gray
import Canon.Lemmas.ComplementaryLemmas.CrossingCharge.PairSum

/-!
# Unbiased semistrict operations from charges

Let `c` be a biadditive pairing on a commutative monoid `G` and `F` a function from its values to an
abelian group `A` with `F 0 = 0`. On the Gray monoid `DiscDeloop G A`, with the elements of `G` as
objects and those of `A` as 2-cells, they give unbiased semistrict operations: `β^σ` is the only
1-cell there is, `X^e` is an identity, and `X^{σ,σ'}` is the failure of `F` to be additive on the
charges of `σ` and `σ'`.
-/

universe u v w

open CategoryTheory Bicategory CategoryTheory.Bicategory.DiscDeloop
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.CrossingCharge

variable {G : Type u} {A : Type w} {B : Type v} [AddCommMonoid G] [AddCommGroup A]
  [AddCommGroup B]

/-- The tensor product of a word is the sum of its letters. -/
theorem tensorPow_pt : ∀ {n : ℕ} (x : Fin n → DiscDeloop G A),
    (tensorPow (tensorAssociator G A) (tensorUnit G A) x).pt = ∑ i, (x i).pt
  | 0, _ => rfl
  | n + 1, x => by
    rw [Fin.sum_univ_succ]
    exact congrArg ((x 0).pt + ·) (tensorPow_pt (Fin.tail x))

/-- The value of `⊗ⁿ` of 2-cells is the sum of the values. -/
theorem val_tensorPowMap₂ : ∀ {n : ℕ} {x y : Fin n → DiscDeloop G A} {f g : ∀ i, x i ⟶ y i}
    (η : ∀ i, f i ⟶ g i),
    val A (tensorPowMap₂ (tensorAssociator G A) (tensorUnit G A) η) = ∑ i, val A (η i)
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, η => by
    rw [Fin.sum_univ_succ]
    exact congrArg (val A (η 0) + ·) (val_tensorPowMap₂ fun i => η i.succ)

/-- The value of the composition cell of `⊗ⁿ` is `0`. -/
theorem val_tensorPowComp : ∀ {n : ℕ} {x y z : Fin n → DiscDeloop G A} (f : ∀ i, x i ⟶ y i)
    (g : ∀ i, y i ⟶ z i),
    val A (tensorPowComp (tensorAssociator G A) (tensorUnit G A) f g).hom = 0
  | 0, _, _, _, _, _ => (val_inv _).trans neg_zero
  | n + 1, _, _, _, f, g => by
    have h := val_tensorPowComp (fun i => f i.succ) fun i => g i.succ
    change 0 + val A (tensorPowComp (tensorAssociator G A) (tensorUnit G A) (fun i => f i.succ)
      fun i => g i.succ).hom + val A (tensorator (tensorAssociator G A).tensor (f 0) (g 0)
        (tensorPowHom (tensorAssociator G A) (tensorUnit G A) fun i => f i.succ)
        (tensorPowHom (tensorAssociator G A) (tensorUnit G A) fun i => g i.succ)).inv = 0
    rw [h, val_inv, val_tensorator_hom, neg_zero, add_zero, add_zero]

/-- A permutation does not change the sum of the letters of a word. -/
theorem tensorPow_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → DiscDeloop G A) :
    tensorPow (tensorAssociator G A) (tensorUnit G A) (x ∘ σ) =
      tensorPow (tensorAssociator G A) (tensorUnit G A) x :=
  DiscDeloop.ext (by
    rw [tensorPow_pt, tensorPow_pt]; exact Equiv.sum_comp σ fun i => (x i).pt)

/-- The tensor product of a concatenation of two words. -/
theorem tensorPow_add {k n : ℕ} (x : Fin (k + n) → DiscDeloop G A) :
    tensorPow (tensorAssociator G A) (tensorUnit G A) x = (tensorAssociator G A).tensorObj
      (tensorPow (tensorAssociator G A) (tensorUnit G A) fun i => x (Fin.castAdd n i))
      (tensorPow (tensorAssociator G A) (tensorUnit G A) fun i => x (Fin.natAdd k i)) :=
  DiscDeloop.ext (by
    rw [tensorObj_pt, tensorPow_pt, tensorPow_pt, tensorPow_pt, Fin.sum_univ_add])

/-- The tensor product of a concatenation of words. -/
theorem tensorPow_blocks {n : ℕ} (m : Fin n → ℕ) (x : Fin (∑ i, m i) → DiscDeloop G A) :
    tensorPow (tensorAssociator G A) (tensorUnit G A) x =
      tensorPow (tensorAssociator G A) (tensorUnit G A) fun j =>
        tensorPow (tensorAssociator G A) (tensorUnit G A) fun t => x (finSigmaFinEquiv ⟨j, t⟩) :=
  DiscDeloop.ext (by
    simp only [tensorPow_pt]
    rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma])

section Defect

variable (F : ZeroHom B A)

/-- The failure of `F` to be additive. -/
def defect (a b : B) : A := F a + F b - F (a + b)

@[simp] theorem defect_zero_left (a : B) : defect F 0 a = 0 := by
  simp [defect]

@[simp] theorem defect_zero_right (a : B) : defect F a 0 = 0 := by
  simp [defect]

theorem defect_comm (a b : B) : defect F a b = defect F b a := by
  rw [defect, defect, add_comm (F a), add_comm a]

theorem defect_assoc (a b c : B) :
    defect F a b + defect F (a + b) c = defect F b c + defect F a (b + c) := by
  simp only [defect, add_assoc]
  abel

end Defect

variable (c : G →+ G →+ B) (F : ZeroHom B A)

/-- The value of `X^{σ,σ'}`: the failure of `F` to be additive on the charges of `σ` and `σ'`. -/
def xVal {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin n → DiscDeloop G A) : A :=
  defect F (charge c σ fun i => (x i).pt) (charge c σ' fun i => (x (σ i)).pt)

@[simp] theorem xVal_one_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → DiscDeloop G A) :
    xVal c F 1 σ x = 0 := by
  simp [xVal]

@[simp] theorem xVal_one_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → DiscDeloop G A) :
    xVal c F σ 1 x = 0 := by
  simp [xVal]

theorem xVal_assoc {n : ℕ} (σ σ' σ'' : Equiv.Perm (Fin n)) (x : Fin n → DiscDeloop G A) :
    xVal c F σ σ' x + xVal c F (σ * σ') σ'' x =
      xVal c F σ' σ'' (x ∘ σ) + xVal c F σ (σ' * σ'') x := by
  simp only [xVal, charge_mul]
  exact defect_assoc F _ _ _

theorem xVal_sumLeft {k n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin (k + n) → DiscDeloop G A) :
    xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ))
        (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x =
      xVal c F σ σ' fun i => x (Fin.natAdd k i) := by
  simp only [xVal, charge_sum_left, sumLeft_natAdd]

theorem xVal_sumRight {n k : ℕ} (σ σ' : Equiv.Perm (Fin n)) (x : Fin (n + k) → DiscDeloop G A) :
    xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
        (finSumFinEquiv.permCongr (Equiv.sumCongr σ' 1)) x =
      xVal c F σ σ' fun i => x (Fin.castAdd k i) := by
  simp only [xVal, charge_sum_right, sumRight_castAdd]

theorem xVal_interchange {n k : ℕ} (σ : Equiv.Perm (Fin n)) (σ' : Equiv.Perm (Fin k))
    (x : Fin (n + k) → DiscDeloop G A) :
    xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1))
        (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ')) x =
      xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ'))
        (finSumFinEquiv.permCongr (Equiv.sumCongr σ 1)) x := by
  simp only [xVal, charge_sum_right, charge_sum_left, sumRight_natAdd, sumLeft_castAdd]
  exact defect_comm F _ _

theorem xVal_blocks {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n))
    (x : Fin (∑ i, m i) → DiscDeloop G A) :
    xVal c F (Equiv.Perm.blockSlotMap m σ fun _ => 1) ((finCongr (Equiv.sum_comp σ m)).permCongr
        (Equiv.Perm.blockSlotMap (fun j => m (σ j)) σ' fun _ => 1)) x =
      xVal c F σ σ' fun j => tensorPow (tensorAssociator G A) (tensorUnit G A) fun t =>
        x (finSigmaFinEquiv ⟨j, t⟩) := by
  simp only [xVal, charge_finCongr, charge_blockSlotMap, tensorPow_pt, charge_one,
    Finset.sum_const_zero, add_zero, Function.comp_apply, blockSlotMap_apply, Equiv.Perm.one_apply]

/-- The value of the canonical isomorphism from the tensor product of the `β^τ` of some words to
that of their concatenation. -/
def blockVal {n : ℕ} {m : Fin n → ℕ} (τ : ∀ i, Equiv.Perm (Fin (m i)))
    (xs : ∀ i, Fin (m i) → DiscDeloop G A) : A :=
  ∑ i, F (charge c (τ i) fun t => (xs i t).pt) - F (∑ i, charge c (τ i) fun t => (xs i t).pt)

theorem concatWord_apply {M : Type*} {n : ℕ} {m : Fin n → ℕ} (xs : ∀ i, Fin (m i) → M) (i : Fin n)
    (t : Fin (m i)) : concatWord xs (finSigmaFinEquiv ⟨i, t⟩) = xs i t :=
  congrArg (fun q : (i : Fin n) × Fin (m i) => xs q.1 q.2)
    (finSigmaFinEquiv.symm_apply_apply (⟨i, t⟩ : (i : Fin n) × Fin (m i)))

omit [AddCommGroup A] in
theorem charge_concat {n : ℕ} {m : Fin n → ℕ} (τ : ∀ i, Equiv.Perm (Fin (m i)))
    (xs : ∀ i, Fin (m i) → DiscDeloop G A) :
    charge c (Equiv.Perm.blockSlotMap m 1 τ) (fun i => (concatWord xs i).pt) =
      ∑ i, charge c (τ i) fun t => (xs i t).pt := by
  simp only [charge_blockSlotMap, charge_one, concatWord_apply, zero_add]

theorem blockVal_comp {n : ℕ} {m : Fin n → ℕ} (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → DiscDeloop G A) :
    blockVal c F (fun i => τ (σ i)) (fun i => xs (σ i)) = blockVal c F τ xs := by
  rw [blockVal, blockVal, Equiv.sum_comp σ fun i => F (charge c (τ i) fun t => (xs i t).pt),
    Equiv.sum_comp σ fun i => charge c (τ i) fun t => (xs i t).pt]

/-- The permutations within blocks and the permutation of the blocks have the same charges in both
orders. -/
theorem xVal_block_comm {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (xs : ∀ i, Fin (m i) → DiscDeloop G A) :
    xVal c F (Equiv.Perm.blockSlotMap m 1 τ) (Equiv.Perm.blockSlotMap m σ fun _ => 1)
        (concatWord xs) =
      xVal c F (Equiv.Perm.blockSlotMap m σ fun _ => 1) ((finCongr (Equiv.sum_comp σ m)).permCongr
        (Equiv.Perm.blockSlotMap (fun i => m (σ i)) 1 fun i => τ (σ i))) (concatWord xs) := by
  have h (j : Fin n) (t : Fin (m j)) : Equiv.Perm.blockSlotMap m 1 τ (finSigmaFinEquiv ⟨j, t⟩) =
      finSigmaFinEquiv ⟨j, τ j t⟩ := blockSlotMap_apply 1 τ j t
  have h' (i : Fin n) : ∑ t, (xs i (τ i t)).pt = ∑ t, (xs i t).pt :=
    Equiv.sum_comp (τ i) fun t => (xs i t).pt
  rw [xVal, xVal, charge_concat, defect_comm]
  simp only [charge_finCongr, charge_blockSlotMap, h, h', concatWord_apply, charge_one,
    Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply, blockSlotMap_apply,
    Equiv.Perm.one_apply]
  rw [Equiv.sum_comp σ fun i => charge c (τ i) fun t => (xs i t).pt]

theorem blockVal_succ {n : ℕ} {m : Fin (n + 1) → ℕ} (τ : ∀ i, Equiv.Perm (Fin (m i)))
    (xs : ∀ i, Fin (m i) → DiscDeloop G A) :
    blockVal c F τ xs = blockVal c F (fun i => τ i.succ) (fun i => xs i.succ) +
      xVal c F (finSumFinEquiv.permCongr (Equiv.sumCongr (τ 0) 1)) (finSumFinEquiv.permCongr
        (Equiv.sumCongr 1 (Equiv.Perm.blockSlotMap (fun i => m i.succ) 1 fun i => τ i.succ)))
        (Fin.append (xs 0) (concatWord fun i => xs i.succ)) := by
  simp only [blockVal, xVal, defect, Fin.sum_univ_succ, charge_sum_right, charge_sum_left,
    sumRight_natAdd, Fin.append_left, Fin.append_right, charge_concat]
  abel

/-- The unbiased semistrict operations of the pairing `c` and the function `F`. -/
def unbiased : UnbiasedSemistrictSymmetricMonoidal (tensorAssociator G A)
    (pentagonator A fun _ _ _ _ => 0)
    (twoUnitors A (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0) where
  isGrayMonoid := isGrayMonoid G A
  braid σ x := ⟨(tensorPow_comp σ x).symm⟩
  braidNat _ _ _ _ := isoOf 0
  braidNat_id _ _ := exists_eqToIso _ rfl
  braidNat_comp _ _ _ _ f g := val_injective (by simp [val_tensorPowComp])
  braidNat_naturality σ _ _ _ _ η := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_isoOf_hom, val_tensorPowMap₂]
    rw [add_zero, zero_add]
    exact (Equiv.sum_comp σ fun i => val A (η i)).symm)
  X σ σ' x := isoOf (xVal c F σ σ' x)
  X_naturality σ σ' x y f := by
    obtain rfl : x = y := funext fun i => (f i).eq
    exact val_injective (by simp)
  Xe _ := isoOf 0
  Xe_naturality _ := val_injective (by simp)
  X_assoc σ σ' σ'' x := heq_of_val ((xVal_assoc c F σ σ' σ'' x).trans (zero_add _).symm)
  X_right_unit _ _ := val_injective (by simp)
  X_left_unit _ _ := val_injective (by simp)
  braid_sum_left σ x := heq_hom (tensorPow_add x) (by
    rw [tensorPow_comp, tensorPow_add x]
    exact congrArg _ (tensorPow_comp σ _).symm) _ _
  braid_sum_right σ x := heq_hom (tensorPow_add x) (by
    rw [tensorPow_comp, tensorPow_add x]
    exact congrArg (fun y => (tensorAssociator G A).tensorObj y _) (tensorPow_comp σ _).symm) _ _
  braidNat_sum_left _ _ _ _ := heq_of_val (by simp)
  braidNat_sum_right _ _ _ _ := heq_of_val (by simp)
  X_sum_left σ σ' x := heq_of_val ((xVal_sumLeft c F σ σ' x).trans (zero_add _).symm)
  X_sum_right σ σ' x := heq_of_val ((xVal_sumRight c F σ σ' x).trans (add_zero _).symm)
  braid_zero x := ⟨(tensorPow_comp 1 x).symm, Subsingleton.elim _ _⟩
  X_interchange σ σ' x c' _ φ hφ d _ ψ hψ := heq_of_val (by
    have h₁ : val A φ = 0 := (val_eq_of_heq hφ).trans (by simp)
    have h₂ : val A ψ = xVal c F _ _ x := val_eq_of_heq hψ
    rw [val_comp, h₁, h₂, zero_add]
    exact xVal_interchange c F σ σ' x)
  braid_blockComp m σ x := heq_hom (tensorPow_blocks m x) (by
    rw [tensorPow_comp, tensorPow_blocks m x]
    exact (tensorPow_comp σ _).symm) _ _
  braidNat_blockComp _ _ _ _ _ := heq_of_val (by simp)
  Xe_blockComp _ _ := heq_of_val (by simp)
  X_blockComp m σ σ' x := heq_of_val (xVal_blocks c F m σ σ' x)
  blockIso _ τ xs _ _ := isoOf (blockVal c F τ xs)
  blockIso_zero _ τ xs _ _ := heq_of_val (by simp [blockVal])
  blockIso_succ _ τ xs _ _ _ _ ψ hψ := val_injective (by
    have h : val A ψ = xVal c F _ _ _ := val_eq_of_heq hψ
    change blockVal c F τ xs = 0 + blockVal c F (fun i => τ i.succ) (fun i => xs i.succ) + val A ψ
    rw [h, zero_add]
    exact blockVal_succ c F τ xs)
  braidNat_braid m σ τ xs _ _ _ _ _ ψ hψ ψ' hψ' := val_injective (by
    have h₁ : val A ψ = xVal c F _ _ _ := val_eq_of_heq hψ
    have h₂ : val A ψ' = -xVal c F _ _ _ := val_eq_of_heq hψ'
    change 0 = blockVal c F τ xs + (val A ψ + (val A ψ' +
      -blockVal c F (fun i => τ (σ i)) fun i => xs (σ i)))
    rw [h₁, h₂, blockVal_comp, xVal_block_comm, add_neg_cancel_left, add_neg_cancel])

end ComplementaryLemmas.CrossingCharge
