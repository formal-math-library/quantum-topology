/-
Block permutations in an unbiased semistrict symmetric monoidal 2-category.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Basic
import Canon.Lemmas.ComplementaryLemmas.UnbiasedSemistrict.Units
import Canon.Lemmas.RefinedNotions.StringDiagram.Blocks

/-!
# Block permutations in an unbiased semistrict symmetric monoidal 2-category

By (USS.4) the cells `X^{σ,σ'}` at a word of tensor products are those of the block permutations
at the letters. A unit object is the tensor product of an empty block, so a permutation that only
moves units past letters becomes an identity.

* `ComplementaryLemmas.UnbiasedStrings.blockSlotMap_apply`: block permutations on slots.
* `ComplementaryLemmas.UnbiasedStrings.braid_blocks`, `isId_X_blocks`: reading `β^σ` and `X^{σ,σ'}` at the
  letters.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open RefinedNotions.StringDiagram (comp_heq)

namespace ComplementaryLemmas.UnbiasedStrings

/-- The slot `t` of the `j`-th block goes to the letter `τ t` of the block `σ j`. -/
theorem blockSlotMap_apply {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (τ : ∀ i, Equiv.Perm (Fin (m i))) (j : Fin n) (t : Fin (m (σ j))) :
    Equiv.Perm.blockSlotMap m σ τ (Fin.cast (Equiv.sum_comp σ m) (finSigmaFinEquiv ⟨j, t⟩)) =
      finSigmaFinEquiv ⟨σ j, τ (σ j) t⟩ := by
  simp [Equiv.Perm.blockSlotMap]

/-- The second block permutation of a composite, on the same letters as the first. -/
abbrev blockSecond {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (∑ i, m i)) :=
  (finCongr (Equiv.sum_comp σ m)).permCongr
    (Equiv.Perm.blockSlotMap (fun j => m (σ j)) σ' fun _ => 1)

/-- A composite of block permutations is the block permutation of the composite. -/
theorem blockSlotMap_mul {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n)) :
    Equiv.Perm.blockSlotMap m (σ * σ') (fun _ => 1) =
      Equiv.Perm.blockSlotMap m σ (fun _ => 1) * blockSecond m σ σ' := by
  refine Equiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ := (finCongr (Equiv.sum_comp (σ * σ') m)).surjective p
  obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective q
  refine (blockSlotMap_apply m (σ * σ') _ j t).trans ?_
  have h := blockSlotMap_apply (fun j => m (σ j)) σ' (fun _ => 1) j t
  have h' := blockSlotMap_apply m σ (fun _ => 1) (σ' j) t
  exact h'.symm.trans (congrArg (Equiv.Perm.blockSlotMap m σ fun _ => 1)
    (congrArg (finCongr (Equiv.sum_comp σ m)) h).symm)

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S} {ν : TwoUnitors U} [Bicategory.Strict M]
  (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

omit [Bicategory.Strict M] in
/-- `⊗ⁿ x` does not depend on how the number of letters is written. -/
theorem tensorPow_cast {m n : ℕ} (h : m = n) (x : Fin n → M) :
    tensorPow S U (x ∘ Fin.cast h) = tensorPow S U x := by
  subst h; rfl

/-- `⊗ᵏ⁺ⁿ x` is the tensor product of the first `k` and the last `n` letters. -/
theorem tensorPow_append (hM : IsGrayMonoid S π ν) (k : ℕ) : ∀ (n : ℕ) (x : Fin (k + n) → M),
    tensorPow S U x = S.tensorObj (tensorPow S U fun i => x (Fin.castAdd n i))
      (tensorPow S U fun i => x (Fin.natAdd k i))
  | 0, _ => (hM.tensorObj_unit_right _).symm
  | n + 1, x => by
    rw [hM.tensorPow_snoc (n := k + n) (X := x) _ (fun _ => rfl) rfl,
      tensorPow_append hM k n fun i => x i.castSucc, hM.tensorObj_assoc]
    exact congrArg (S.tensorObj _)
      (hM.tensorPow_snoc _ (X := fun i => x (Fin.natAdd k i)) (fun _ => rfl) rfl).symm

variable (S U) in
/-- The word of the tensor products of the blocks of a word. -/
abbrev blockWord {n : ℕ} (m : Fin n → ℕ) (x : Fin (∑ i, m i) → M) : Fin n → M :=
  fun j => tensorPow S U fun t => x (finSigmaFinEquiv ⟨j, t⟩)

omit [Bicategory.Strict M] in
/-- The blocks of a word in another order are the blocks of the permuted word. -/
theorem blockWord_comp {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin (∑ i, m i) → M) : blockWord S U m x ∘ σ = blockWord S U (fun j => m (σ j))
      ((x ∘ Equiv.Perm.blockSlotMap m σ fun _ => 1) ∘ Fin.cast (Equiv.sum_comp σ m)) :=
  funext fun j => congrArg (tensorPow S U) (funext fun t =>
    congrArg x (blockSlotMap_apply m σ (fun _ => 1) j t).symm)

/-- The tensor product of the blocks of a word is the tensor product of its letters. -/
theorem tensorPow_blockWord (hM : IsGrayMonoid S π ν) : ∀ {n : ℕ} (m : Fin n → ℕ)
    (x : Fin (∑ i, m i) → M), tensorPow S U (blockWord S U m x) = tensorPow S U x
  | 0, _, _ => rfl
  | n + 1, m, x => by
    have h := Fin.sum_univ_castSucc m
    rw [hM.tensorPow_snoc _ (X := blockWord S U m x) (fun _ => rfl) rfl,
      ← tensorPow_cast h.symm x, tensorPow_append hM _ (m (Fin.last n))]
    refine congrArg₂ S.tensorObj (Eq.trans ?_ (tensorPow_blockWord hM (fun i => m i.castSucc)
      fun i => x (Fin.cast h.symm (Fin.castAdd _ i)))) ?_
    · refine congrArg (tensorPow S U) (funext fun j => congrArg (tensorPow S U) (funext fun t =>
        congrArg x (Fin.ext ?_)))
      rw [finSigmaFinEquiv_apply, Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply]
      rfl
    · refine congrArg (tensorPow S U) (funext fun t => congrArg x (Fin.ext ?_))
      rw [finSigmaFinEquiv_apply, Fin.val_cast, Fin.val_natAdd]
      rfl

/-- (USS.4): `β^σ` at tensor products is the block permutation at the letters. -/
theorem braid_blocks {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin (∑ i, m i) → M) :
    E.braid σ (blockWord S U m x) ≍ E.braid (Equiv.Perm.blockSlotMap m σ fun _ => 1) x :=
  (E.braid_blockComp m σ x).symm

/-- (USS.4) for the second permutation of a composite. -/
theorem braid_blocks_comp {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n))
    (x : Fin (∑ i, m i) → M) : E.braid σ' (blockWord S U m x ∘ σ) ≍
      E.braid (blockSecond m σ σ') (x ∘ Equiv.Perm.blockSlotMap m σ fun _ => 1) := by
  have h {k k' : ℕ} (e : k = k') (τ : Equiv.Perm (Fin k)) (y : Fin k' → M) :
      E.braid τ (y ∘ Fin.cast e) ≍ E.braid ((finCongr e).permCongr τ) y := by
    subst e
    rfl
  rw [blockWord_comp]
  exact (E.braid_blockComp (fun j => m (σ j)) σ' _).symm.trans (h (Equiv.sum_comp σ m) _ _)

/-- (USS.4): if `X^{σ,σ'}` is an identity for the block permutations at the letters, then it is one
at the tensor products of the blocks. -/
theorem isId_X_blocks {n : ℕ} (m : Fin n → ℕ) (σ σ' : Equiv.Perm (Fin n)) (x : Fin (∑ i, m i) → M)
    (h : ∃ e, (E.X (Equiv.Perm.blockSlotMap m σ fun _ => 1) (blockSecond m σ σ') x).hom =
      eqToHom e) : ∃ e, (E.X σ σ' (blockWord S U m x)).hom = eqToHom e := by
  have hs (σ : Equiv.Perm (Fin n)) : tensorPow S U (blockWord S U m x ∘ σ) =
      tensorPow S U (x ∘ Equiv.Perm.blockSlotMap m σ fun _ => 1) := by
    rw [blockWord_comp, tensorPow_blockWord E.isGrayMonoid, tensorPow_cast]
  refine isId_of_heq (tensorPow_blockWord E.isGrayMonoid m x) ?_ ?_ ?_
    (E.X_blockComp m σ σ' x).symm h
  · exact (hs (σ * σ')).trans (by rw [blockSlotMap_mul]; rfl)
  · exact comp_heq (tensorPow_blockWord E.isGrayMonoid m x) (hs σ)
      ((hs (σ * σ')).trans (by rw [blockSlotMap_mul]; rfl)) (braid_blocks E m σ x)
      (braid_blocks_comp E m σ σ' x)
  · exact (braid_blocks E m (σ * σ') x).trans (by rw [blockSlotMap_mul]; exact HEq.rfl)

end ComplementaryLemmas.UnbiasedStrings
