/-
The weighted exponent sum of a braid word whose strands carry labels.
-/
import Canon.Braid.Perm
import Canon.Lemmas.Braid.Geometric

/-!
# The weighted exponent sum of a braid word with labelled strands

Let the strands of a braid word on `n` strands carry labels, the strand that starts in the slot
`k` the label `lab k`, and let `φ x y` be a weight for every ordered pair of labels.  The
weighted exponent sum of the word counts a letter `σ_i` with the weight `φ x y` and a letter
`σ_i⁻¹` with the weight `-φ y x`, where `x` and `y` are the labels of the strands that arrive at
the crossing in the positions `i` and `i + 1`.  For the weight `1` this is the exponent sum of
the word; for the weight that is `1` on the pair `(c, c)` and `0` elsewhere it is the signed
number of the crossings of the strands with the label `c` among themselves, which for a
labelling by the components of the closure is the writhe of the component `c` of the closed
braid.

## Main definitions

* `Braid.weightedExponent φ w lab`: the weighted exponent sum of the word `w` whose slots carry
  the labels `lab`.

## Main statements

* `Braid.weightedExponent_congr`: two words of the same braid have the same weighted exponent
  sum.
* `Braid.weightedExponent_append`: the weighted exponent sum of a product of two words.
* `Braid.weightedExponent_append_comm`: conjugation, with the labels carried along.
* `Braid.weightedExponent_stab`: a stabilisation adds the weight of the new crossing.
-/

namespace Braid

variable {ι : Type*} {n : ℕ}

/-- The weighted exponent sum of a braid word `w` on `n` strands whose slots carry the labels
`lab`, the word being read from its first letter: the letter `(i, true)`, a generator, counts
`φ x y` and the letter `(i, false)`, the inverse of a generator, counts `-φ y x`, where `x` and
`y` are the labels of the strands that the letters before it have brought to the positions `i`
and `i + 1`. -/
def weightedExponent (φ : ι → ι → ℤ) : List (Fin (n - 1) × Bool) → (Fin n → ι) → ℤ
  | [], _ => 0
  | g :: w, lab =>
    (if g.2 then φ (lab ⟨g.1.val, by omega⟩) (lab ⟨g.1.val + 1, by omega⟩)
      else -φ (lab ⟨g.1.val + 1, by omega⟩) (lab ⟨g.1.val, by omega⟩)) +
      weightedExponent φ w (lab ∘ BraidGroup.adjSwap n g.1)

/-- The empty word has the weighted exponent sum `0`. -/
theorem weightedExponent_nil (φ : ι → ι → ℤ) (lab : Fin n → ι) :
    weightedExponent φ ([] : List (Fin (n - 1) × Bool)) lab = 0 :=
  rfl

/-- The weighted exponent sum of a word with one more letter in front. -/
theorem weightedExponent_cons (φ : ι → ι → ℤ) (g : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) :
    weightedExponent φ (g :: w) lab =
      (if g.2 then φ (lab ⟨g.1.val, by omega⟩) (lab ⟨g.1.val + 1, by omega⟩)
        else -φ (lab ⟨g.1.val + 1, by omega⟩) (lab ⟨g.1.val, by omega⟩)) +
        weightedExponent φ w (lab ∘ BraidGroup.adjSwap n g.1) :=
  rfl

/-- The transposition of a letter sends its left position to its right position. -/
private theorem adjSwap_apply_left (i : Fin (n - 1)) :
    BraidGroup.adjSwap n i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

/-- The transposition of a letter sends its right position to its left position. -/
private theorem adjSwap_apply_right (i : Fin (n - 1)) :
    BraidGroup.adjSwap n i ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- The transposition of a letter is its own inverse. -/
private theorem adjSwap_inv (i : Fin (n - 1)) : (BraidGroup.adjSwap n i)⁻¹ = BraidGroup.adjSwap n i :=
  Equiv.swap_inv _ _

/-- The weighted exponent sum of a product of two words: the second word is read with the
labels that the first word has carried to its end. -/
theorem weightedExponent_append (φ : ι → ι → ℤ) (u v : List (Fin (n - 1) × Bool))
    (lab : Fin n → ι) :
    weightedExponent φ (u ++ v) lab =
      weightedExponent φ u lab + weightedExponent φ v (lab ∘ ⇑(strandPerm u)⁻¹) := by
  induction u generalizing lab with
  | nil =>
    rw [List.nil_append, weightedExponent_nil, zero_add, strandPerm_nil, inv_one]
    rfl
  | cons g u ih =>
    have h : (lab ∘ ⇑(BraidGroup.adjSwap n g.1)) ∘ ⇑(strandPerm u)⁻¹ =
        lab ∘ ⇑(strandPerm (g :: u))⁻¹ := by
      funext k
      rw [strandPerm_cons, mul_inv_rev, adjSwap_inv]
      rfl
    rw [List.cons_append, weightedExponent_cons, weightedExponent_cons, ih, h, add_assoc]

/-- **Conjugation.**  Let the labelling `lab` be constant on the cycles of the permutation of
`w₁ w₂`, and let `lab'` be the labelling that `w₁` carries it to.  Then `w₁ w₂` with `lab` and
`w₂ w₁` with `lab'` have the same weighted exponent sum. -/
theorem weightedExponent_append_comm (φ : ι → ι → ℤ) (w₁ w₂ : List (Fin (n - 1) × Bool))
    (lab lab' : Fin n → ι) (hlab : ∀ k, lab (strandPerm (w₁ ++ w₂) k) = lab k)
    (hlab' : ∀ k, lab' (strandPerm w₁ k) = lab k) :
    weightedExponent φ (w₁ ++ w₂) lab = weightedExponent φ (w₂ ++ w₁) lab' := by
  have hinv : ∀ (p : Equiv.Perm (Fin n)) (k : Fin n), p (p⁻¹ k) = k := fun p k => by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have h1 : lab ∘ ⇑(strandPerm w₁)⁻¹ = lab' := by
    funext k
    have h := hlab' ((strandPerm w₁)⁻¹ k)
    rw [hinv] at h
    exact h.symm
  have h2 : lab' ∘ ⇑(strandPerm w₂)⁻¹ = lab := by
    funext k
    have h := hlab ((strandPerm w₁)⁻¹ ((strandPerm w₂)⁻¹ k))
    rw [strandPerm_append, Equiv.Perm.mul_apply, hinv, hinv] at h
    rw [h, ← h1]
    rfl
  rw [weightedExponent_append, weightedExponent_append, h1, h2, add_comm]

/-! ### The braid of the word -/

/-- The step of a generator on labellings with a counter: the labels of the two positions of
the letter `i` are exchanged and the counter grows by the weight of the crossing. -/
def weightStep (φ : ι → ι → ℤ) (i : Fin (n - 1)) : Equiv.Perm ((Fin n → ι) × ℤ) where
  toFun x := (x.1 ∘ BraidGroup.adjSwap n i,
    x.2 + φ (x.1 ⟨i.val, by omega⟩) (x.1 ⟨i.val + 1, by omega⟩))
  invFun x := (x.1 ∘ BraidGroup.adjSwap n i,
    x.2 - φ (x.1 ⟨i.val + 1, by omega⟩) (x.1 ⟨i.val, by omega⟩))
  left_inv x := by
    refine Prod.ext ?_ ?_
    · funext k
      simp [BraidGroup.adjSwap]
    · simp only [Function.comp_apply, adjSwap_apply_left, adjSwap_apply_right]
      ring
  right_inv x := by
    refine Prod.ext ?_ ?_
    · funext k
      simp [BraidGroup.adjSwap]
    · simp only [Function.comp_apply, adjSwap_apply_left, adjSwap_apply_right]
      ring

/-- The step of a generator, applied. -/
theorem weightStep_apply (φ : ι → ι → ℤ) (i : Fin (n - 1)) (lab : Fin n → ι) (z : ℤ) :
    weightStep φ i (lab, z) = (lab ∘ BraidGroup.adjSwap n i,
      z + φ (lab ⟨i.val, by omega⟩) (lab ⟨i.val + 1, by omega⟩)) :=
  rfl

/-- The step of the inverse of a generator, applied. -/
theorem weightStep_inv_apply (φ : ι → ι → ℤ) (i : Fin (n - 1)) (lab : Fin n → ι) (z : ℤ) :
    (weightStep φ i)⁻¹ (lab, z) = (lab ∘ BraidGroup.adjSwap n i,
      z - φ (lab ⟨i.val + 1, by omega⟩) (lab ⟨i.val, by omega⟩)) :=
  rfl

/-- The steps of two letters that are not neighbours commute. -/
theorem weightStep_comm (φ : ι → ι → ℤ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    weightStep φ j * weightStep φ i = weightStep φ i * weightStep φ j := by
  ext ⟨lab, z⟩ : 1
  have hi0 : BraidGroup.adjSwap n j ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ :=
    Fin.ext (adjSwap_val_other j (by simp only; omega) (by simp only; omega))
  have hi1 : BraidGroup.adjSwap n j ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
    Fin.ext (adjSwap_val_other j (by simp only; omega) (by simp only; omega))
  have hj0 : BraidGroup.adjSwap n i ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ :=
    Fin.ext (adjSwap_val_other i (by simp only; omega) (by simp only; omega))
  have hj1 : BraidGroup.adjSwap n i ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ :=
    Fin.ext (adjSwap_val_other i (by simp only; omega) (by simp only; omega))
  have hperm : ∀ k, BraidGroup.adjSwap n i (BraidGroup.adjSwap n j k) =
      BraidGroup.adjSwap n j (BraidGroup.adjSwap n i k) := fun k =>
    congrArg (fun p : Equiv.Perm (Fin n) => p k) (BraidGroup.adjSwap_comm n i j h)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, weightStep_apply, weightStep_apply,
    weightStep_apply, weightStep_apply]
  refine Prod.ext ?_ ?_
  · funext k
    exact congrArg lab (hperm k)
  · simp only [Function.comp_apply, hi0, hi1, hj0, hj1]
    ring

/-- The steps of two neighbouring letters satisfy the braid relation. -/
theorem weightStep_braid (φ : ι → ι → ℤ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    weightStep φ i * weightStep φ j * weightStep φ i =
      weightStep φ j * weightStep φ i * weightStep φ j := by
  ext ⟨lab, z⟩ : 1
  have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
  have hj' : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val + 2, by omega⟩ :=
    Fin.ext (by simp only; omega)
  have ji0 : BraidGroup.adjSwap n j ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ :=
    Fin.ext (adjSwap_val_other j (by simp only; omega) (by simp only; omega))
  have ji1 : BraidGroup.adjSwap n j ⟨i.val + 1, by omega⟩ = ⟨i.val + 2, by omega⟩ :=
    Fin.ext (by rw [adjSwap_val_left j (by simp only; omega)]; simp only; omega)
  have ji2 : BraidGroup.adjSwap n j ⟨i.val + 2, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
    Fin.ext (by rw [adjSwap_val_right j (by simp only; omega)]; simp only; omega)
  have ii2 : BraidGroup.adjSwap n i ⟨i.val + 2, by omega⟩ = ⟨i.val + 2, by omega⟩ :=
    Fin.ext (adjSwap_val_other i (by simp only; omega) (by simp only; omega))
  have hperm : ∀ k, BraidGroup.adjSwap n i (BraidGroup.adjSwap n j (BraidGroup.adjSwap n i k)) =
      BraidGroup.adjSwap n j (BraidGroup.adjSwap n i (BraidGroup.adjSwap n j k)) := fun k =>
    congrArg (fun p : Equiv.Perm (Fin n) => p k) (BraidGroup.adjSwap_braid n i j h)
  simp only [Equiv.Perm.mul_apply, weightStep_apply]
  refine Prod.ext ?_ ?_
  · funext k
    exact congrArg lab (hperm k)
  · simp only [Function.comp_apply, hj, hj', adjSwap_apply_left, adjSwap_apply_right, ji0, ji1,
      ji2, ii2]
    ring

/-- The homomorphism from the braid group to the opposite of the group of permutations of the
labellings with a counter that sends a generator to its step: the braid of a word acts by the
steps of its letters, the first letter first. -/
def weightHom (φ : ι → ι → ℤ) (n : ℕ) : BraidGroup n →* (Equiv.Perm ((Fin n → ι) × ℤ))ᵐᵒᵖ :=
  BraidGroup.lift (fun i => MulOpposite.op (weightStep φ i))
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, weightStep_comm φ i j h])
    (fun i j h => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, ← mul_assoc, ← mul_assoc, weightStep_braid φ i j h])

/-- The braid of a word moves the labels along the word and adds the weighted exponent sum of
the word to the counter. -/
theorem unop_weightHom_mk (φ : ι → ι → ℤ) (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι)
    (z : ℤ) :
    MulOpposite.unop (weightHom φ n (BraidGroup.mk n (FreeGroup.mk w))) (lab, z) =
      (lab ∘ ⇑(strandPerm w)⁻¹, z + weightedExponent φ w lab) := by
  induction w generalizing lab z with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, MulOpposite.unop_one, strandPerm_nil, inv_one,
      weightedExponent_nil, add_zero]
    rfl
  | cons g w ih =>
    have hx : FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hg : MulOpposite.unop (weightHom φ n (BraidGroup.mk n (FreeGroup.mk [g]))) (lab, z) =
        (lab ∘ BraidGroup.adjSwap n g.1,
          z + (if g.2 then φ (lab ⟨g.1.val, by omega⟩) (lab ⟨g.1.val + 1, by omega⟩)
            else -φ (lab ⟨g.1.val + 1, by omega⟩) (lab ⟨g.1.val, by omega⟩))) := by
      obtain ⟨i, b⟩ := g
      cases b
      · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h1, map_inv, map_inv, BraidGroup.mk_of, weightHom, BraidGroup.lift_σ,
          ← MulOpposite.op_inv, MulOpposite.unop_op, weightStep_inv_apply]
        simp only [Bool.false_eq_true, if_false]
        rfl
      · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h1, BraidGroup.mk_of, weightHom, BraidGroup.lift_σ, MulOpposite.unop_op,
          weightStep_apply]
        simp only [if_true]
    have h : (lab ∘ ⇑(BraidGroup.adjSwap n g.1)) ∘ ⇑(strandPerm w)⁻¹ =
        lab ∘ ⇑(strandPerm (g :: w))⁻¹ := by
      funext k
      rw [strandPerm_cons, mul_inv_rev, adjSwap_inv]
      rfl
    rw [hx, map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hg, ih, h,
      weightedExponent_cons, add_assoc]

/-- **The weighted exponent sum depends only on the braid**: two words that represent the same
element of the braid group have the same weighted exponent sum, for every labelling of the
slots. -/
theorem weightedExponent_congr (φ : ι → ι → ℤ) {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w'))
    (lab : Fin n → ι) : weightedExponent φ w lab = weightedExponent φ w' lab := by
  have h1 := unop_weightHom_mk φ w lab 0
  have h2 := unop_weightHom_mk φ w' lab 0
  rw [h] at h1
  have h3 := congrArg Prod.snd (h1.symm.trans h2)
  simpa using h3

/-! ### Stabilisation -/

/-- A word read on one more strand has the same weighted exponent sum, the old slots keeping
their labels. -/
theorem weightedExponent_map_castSucc (φ : ι → ι → ℤ) (w : List (Fin (n - 1) × Bool))
    (lab : Fin n → ι) (lab' : Fin (n + 1) → ι) (h : ∀ k : Fin n, lab' k.castSucc = lab k) :
    weightedExponent φ
        (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)) lab' =
      weightedExponent φ w lab := by
  induction w generalizing lab lab' with
  | nil => rfl
  | cons g w ih =>
    have hstep : ∀ k : Fin n,
        (lab' ∘ BraidGroup.adjSwap (n + 1) (⟨g.1.val, by omega⟩ : Fin (n + 1 - 1))) k.castSucc =
          (lab ∘ BraidGroup.adjSwap n g.1) k := by
      intro k
      have e : BraidGroup.adjSwap (n + 1) (⟨g.1.val, by omega⟩ : Fin (n + 1 - 1)) k.castSucc =
          (BraidGroup.adjSwap n g.1 k).castSucc := by
        apply Fin.ext
        by_cases h1 : k.val = g.1.val
        · rw [adjSwap_val_left _ (by simpa using h1), Fin.val_castSucc, adjSwap_val_left _ h1]
        · by_cases h2 : k.val = g.1.val + 1
          · rw [adjSwap_val_right _ (by simpa using h2), Fin.val_castSucc,
              adjSwap_val_right _ h2]
          · rw [adjSwap_val_other _ (by simpa using h1) (by simpa using h2), Fin.val_castSucc,
              Fin.val_castSucc, adjSwap_val_other _ h1 h2]
      rw [Function.comp_apply, e, h]
      rfl
    rw [List.map_cons, weightedExponent_cons, weightedExponent_cons, ih _ _ hstep]
    have e0 : lab' ⟨g.1.val, by omega⟩ = lab ⟨g.1.val, by omega⟩ := h ⟨g.1.val, by omega⟩
    have e1 : lab' ⟨g.1.val + 1, by omega⟩ = lab ⟨g.1.val + 1, by omega⟩ :=
      h ⟨g.1.val + 1, by omega⟩
    simp only [e0, e1]

/-- **Stabilisation.**  Let a word `w` on `n ≥ 1` strands be read on one more strand, with the
last generator or its inverse in front of it, the new slot carrying the label `x` of the last
old slot.  The weighted exponent sum grows by the weight `φ x x` of the new crossing, with the
sign of the new letter. -/
theorem weightedExponent_stab (φ : ι → ι → ℤ) (hn : 0 < n) (w : List (Fin (n - 1) × Bool))
    (e : Bool) (lab : Fin n → ι) (lab' : Fin (n + 1) → ι)
    (h1 : ∀ k : Fin n, lab' k.castSucc = lab k)
    (h2 : lab' (Fin.last n) = lab ⟨n - 1, by omega⟩) :
    weightedExponent φ (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)) lab' =
      (if e then 1 else -1) * φ (lab ⟨n - 1, by omega⟩) (lab ⟨n - 1, by omega⟩) +
        weightedExponent φ w lab := by
  have e0 : lab' ⟨n - 1, by omega⟩ = lab ⟨n - 1, by omega⟩ := h1 ⟨n - 1, by omega⟩
  have e1 : lab' ⟨n - 1 + 1, by omega⟩ = lab ⟨n - 1, by omega⟩ := by
    rw [← h2]
    exact congrArg lab' (Fin.ext (by simp only [Fin.val_last]; omega))
  have hswap : lab' ∘ BraidGroup.adjSwap (n + 1) (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)) = lab' := by
    funext k
    rw [Function.comp_apply, BraidGroup.adjSwap, Equiv.swap_apply_def]
    split_ifs with ha hb
    · rw [ha]
      exact e1.trans e0.symm
    · rw [hb]
      exact e0.trans e1.symm
    · rfl
  rw [weightedExponent_cons, hswap, weightedExponent_map_castSucc φ w lab lab' h1]
  simp only [e0, e1]
  cases e <;> simp

end Braid
