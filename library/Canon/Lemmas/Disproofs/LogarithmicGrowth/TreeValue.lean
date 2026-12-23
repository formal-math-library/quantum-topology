/-
The state sum of a tree of rings for quantum `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues
import Canon.Lemmas.Disproofs.LogarithmicGrowth.RingScalar
import Canon.Lemmas.Disproofs.LogarithmicGrowth.SlotSum

/-!
# The state sum of a tree of rings

The braid word `treeWord` on 14 strands closes up to a link with six unknotted components, a tree
of rings: two joined nodes with the framing `0`, each with two leaves, of framings `2` and `-2`.
Its state sum for quantum `sl₂` is computed here, ring by ring.
-/

namespace Disproofs

open QuantumGroup QuantumInvariant IsLinkValue CartanDatum

section Weights

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*}
  (c : Matrix (ι × ι) (ι × ι) K) (γ : ι → K) (col : ι → W)

/-- The weighted trace of a braid word in which the slot `j` has the weight `γ` times the entry `j`
of a list of functions of the colour. -/
noncomputable def colourSum {n : ℕ} (l : List (W → K)) (w : List (Fin (n - 1) × Bool)) : K :=
  slotSum c (fun (j : Fin n) a => l.getD j 1 (col a) * γ a) w

/-- The trace of the word without letters on one strand. -/
theorem colourSum_nil (ψ : W → K) :
    colourSum (n := 1) c γ col [ψ] [] = ∑ a, ψ (col a) * γ a := by
  unfold colourSum slotSum
  rw [show wordOp (n := 1) c [] = 1 from rfl, Matrix.mul_one, Matrix.trace_diagonal,
    ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_one]
  rfl

/-- A new last strand contributes a factor at its neighbour. -/
theorem colourSum_addStrand {m : ℕ} (w : List (Fin m × Bool)) (L : List Bool) (l : List (W → K))
    (hl : l.length = m) (χ ψ η : W → K)
    (h : ∀ x y, ∑ z, ψ (col z) * γ z * crossings c L (x, z) (y, z) =
      η (col x) * (1 : Matrix ι ι K) x y) :
    colourSum (n := m + 2) c γ col (l ++ [χ, ψ]) (addStrand w L) =
      colourSum (n := m + 1) c γ col (l ++ [χ * η]) w := by
  subst hl
  have h1 : (fun (j : Fin (l.length + 2)) a => (l ++ [χ, ψ]).getD j 1 (col a) * γ a) =
      Fin.snoc (fun (j : Fin (l.length + 1)) a => (l ++ [χ]).getD j 1 (col a) * γ a)
        (fun a => ψ (col a) * γ a) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      simp
    · rw [Fin.snoc_castSucc]
      have h2 : (l ++ [χ, ψ]).getD j 1 = (l ++ [χ]).getD j 1 := by
        rw [show l ++ [χ, ψ] = (l ++ [χ]) ++ [ψ] by simp,
          List.getD_append _ _ _ _ (by simpa using j.isLt)]
      rw [Fin.val_castSucc, h2]
  unfold colourSum
  rw [h1, slotSum_addStrand c w L _ _ (fun a => η (col a)) h]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Function.update_self]
    funext a
    simp [mul_right_comm]
  · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, Fin.val_castSucc,
      List.getD_append _ _ _ _ j.isLt, List.getD_append _ _ _ _ j.isLt]

/-- Conjugation with a letter exchanges two colours. -/
theorem colourSum_conj (hc : IsUnit c.det)
    (hex : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hγ : ∀ p q, c p q ≠ 0 → γ p.1 * γ p.2 = γ q.1 * γ q.2) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (l l' : List (W → K)) (hl : l.length = i)
    (χ ψ : W → K) :
    colourSum (n := n) c γ col (l ++ χ :: ψ :: l') ((i, false) :: (w ++ [(i, true)])) =
      colourSum (n := n) c γ col (l ++ ψ :: χ :: l') w := by
  have h1 : (fstSlot i : ℕ) = l.length := hl.symm
  have h2 : (sndSlot i : ℕ) = l.length + 1 := by rw [hl]; rfl
  have e1 : (l ++ χ :: ψ :: l').getD l.length 1 = χ := by simp
  have e2 : (l ++ χ :: ψ :: l').getD (l.length + 1) 1 = ψ := by
    rw [List.getD_append_right _ _ _ _ (Nat.le_succ _)]
    simp
  unfold colourSum
  rw [slotSum_conj hc]
  · congr 1
    funext j
    by_cases hj : j = fstSlot i
    · subst hj
      rw [Function.comp_apply, Equiv.swap_apply_left, h1, h2, e2]
      simp
    · by_cases hj' : j = sndSlot i
      · subst hj'
        rw [Function.comp_apply, Equiv.swap_apply_right, h1, h2, e1,
          List.getD_append_right _ _ _ _ (Nat.le_succ _)]
        simp
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj hj']
        have h3 : (j : ℕ) ≠ l.length := fun h => hj (Fin.ext (h.trans h1.symm))
        have h4 : (j : ℕ) ≠ l.length + 1 := fun h => hj' (Fin.ext (h.trans h2.symm))
        have h5 : (l ++ χ :: ψ :: l').getD j 1 = (l ++ ψ :: χ :: l').getD j 1 := by
          rcases lt_or_ge (j : ℕ) l.length with h6 | h6
          · rw [List.getD_append _ _ _ _ h6, List.getD_append _ _ _ _ h6]
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h6
            rw [List.getD_append_right _ _ _ _ h6, List.getD_append_right _ _ _ _ h6, hd,
              Nat.add_sub_cancel_left]
            match d with
            | 0 => omega
            | 1 => omega
            | d + 2 => rfl
        rw [h5]
  · intro p q hpq
    obtain ⟨h3, h4⟩ := hex p q hpq
    have h5 := hγ p q hpq
    rw [h1, h2, e1, e2, h3, h4]
    linear_combination χ (col q.2) * ψ (col q.1) * h5

end Weights

/-- The conjugate of a braid word by a letter. -/
def conjWord {m : ℕ} (i : Fin m) (w : List (Fin m × Bool)) : List (Fin m × Bool) :=
  (i, false) :: (w ++ [(i, true)])

/-- A ring around the last strand of a braid word, with two kinks of the sign `b`. -/
def ringWord {m : ℕ} (w : List (Fin m × Bool)) (b : Bool) : List (Fin (m + 3) × Bool) :=
  addStrand (addStrand (addStrand w [true, true]) [b]) [b]

/-- The part of the word `treeWord` with the first node and its two leaves. -/
def treeWord.node : List (Fin 6 × Bool) :=
  conjWord 5 (conjWord 4 (conjWord 3
    (ringWord (addStrand (addStrand (addStrand [] [true]) [true]) [true, true]) false)))

/-- A braid word on 14 strands that closes up to a tree of six rings: two joined nodes with the
framing `0`, each with two leaves, of framings `2` and `-2`. -/
def treeWord : List (Fin (14 - 1) × Bool) :=
  ringWord (conjWord 9 (conjWord 8 (conjWord 7 (ringWord
    (addStrand treeWord.node [true, true]) true)))) false

section Tree

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*}
  {c : Matrix (ι × ι) (ι × ι) K} {γ : ι → K} {col : ι → W}

/-- **The state sum of the tree of rings.**  Let `R ψ` be the scalar of a ring with the colour
`ψ`, and `T b` that of a kink of the sign `b`.  The leaves give the factors `R (ψ * T b * T b)` at
their nodes, and so on up to the first leaf. -/
theorem colourSum_treeWord (hc : IsUnit c.det)
    (hex : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hγ : ∀ p q, c p q ≠ 0 → γ p.1 * γ p.2 = γ q.1 * γ q.2) (R : (W → K) → W → K)
    (T : Bool → W → K)
    (hR : ∀ ψ x y, ∑ z, ψ (col z) * γ z * crossings c [true, true] (x, z) (y, z) =
      R ψ (col x) * (1 : Matrix ι ι K) x y)
    (hT : ∀ b x y, ∑ z, γ z * crossings c [b] (x, z) (y, z) =
      T b (col x) * (1 : Matrix ι ι K) x y) (Ω : W → K) :
    colourSum (n := 14) c γ col [Ω, 1, 1, Ω, 1, 1, Ω, Ω, 1, 1, Ω, Ω, 1, 1] treeWord =
      ∑ a, (Ω * T true * T true * R (Ω * R (Ω * T false * T false) *
        R (Ω * R (Ω * T false * T false) * R (Ω * T true * T true)))) (col a) * γ a := by
  have hex' : ∀ b x y z, crossings c [b] (x, z) (y, z) ≠ 0 → col z = col x := by
    intro b x y z h
    cases b
    · exact (col_eq_of_inv_ne_zero col hex (x, z) (y, z) (by simpa [crossings] using h)).1.symm
    · exact (hex (x, z) (y, z) (by simpa [crossings] using h)).1.symm
  have hT' : ∀ (ψ : W → K) b x y, ∑ z, ψ (col z) * γ z * crossings c [b] (x, z) (y, z) =
      (ψ * T b) (col x) * (1 : Matrix ι ι K) x y := by
    intro ψ b x y
    rw [Pi.mul_apply, mul_assoc, ← hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : crossings c [b] (x, z) (y, z) = 0
    · simp [h]
    · rw [hex' b x y z h, mul_assoc]
  -- a leaf of the sign `b` contributes a factor at its node
  have hleaf : ∀ {m : ℕ} (w : List (Fin m × Bool)) (b : Bool) (l : List (W → K))
      (_ : l.length = m) (χ : W → K), colourSum (n := m + 4) c γ col (l ++ [χ, Ω, 1, 1])
        (ringWord w b) = colourSum (n := m + 1) c γ col (l ++ [χ * R (Ω * T b * T b)]) w := by
    intro m w b l hl χ
    have e1 : l ++ [χ, Ω, 1, 1] = (l ++ [χ, Ω]) ++ [1, 1] := by simp
    have e2 : (l ++ [χ, Ω]) ++ [1 * (1 * T b)] = (l ++ [χ]) ++ [Ω, 1 * (1 * T b)] := by simp
    have e3 : (l ++ [χ]) ++ [Ω * (1 * (1 * T b) * T b)] = l ++ [χ, Ω * T b * T b] := by
      simp [mul_assoc]
    rw [ringWord, e1, colourSum_addStrand c γ col _ _ _ (by simp [hl]) _ _ _ (hT' 1 b), e2,
      colourSum_addStrand c γ col _ _ _ (by simp [hl]) _ _ _ (hT' _ b), e3,
      colourSum_addStrand c γ col _ _ _ hl _ _ _ (hR _)]
  have hconj := fun {n : ℕ} => colourSum_conj c γ col hc hex hγ (n := n)
  -- the second node and its leaves
  refine (hleaf _ false [Ω, 1, 1, Ω, 1, 1, Ω, Ω, 1, 1] rfl Ω).trans ?_
  refine (hconj (n := 11) _ 9 [Ω, 1, 1, Ω, 1, 1, Ω, Ω, 1] [] rfl 1 _).trans ?_
  refine (hconj (n := 11) _ 8 [Ω, 1, 1, Ω, 1, 1, Ω, Ω] [1] rfl 1 _).trans ?_
  refine (hconj (n := 11) _ 7 [Ω, 1, 1, Ω, 1, 1, Ω] [1, 1] rfl Ω _).trans ?_
  refine (hleaf _ true [Ω, 1, 1, Ω, 1, 1, Ω] rfl _).trans ?_
  refine (colourSum_addStrand (m := 6) c γ col _ _ [Ω, 1, 1, Ω, 1, 1] rfl Ω _ _ (hR _)).trans ?_
  -- the first node and its leaves
  refine (hconj (n := 7) _ 5 [Ω, 1, 1, Ω, 1] [] rfl 1 _).trans ?_
  refine (hconj (n := 7) _ 4 [Ω, 1, 1, Ω] [1] rfl 1 _).trans ?_
  refine (hconj (n := 7) _ 3 [Ω, 1, 1] [1, 1] rfl Ω _).trans ?_
  refine (hleaf _ false [Ω, 1, 1] rfl _).trans ?_
  refine (colourSum_addStrand (m := 2) c γ col _ _ [Ω, 1] rfl 1 _ _ (hR _)).trans ?_
  refine (colourSum_addStrand (m := 1) c γ col _ _ [Ω] rfl 1 _ _ (hT' _ true)).trans ?_
  refine (colourSum_addStrand (m := 0) c γ col _ _ [] rfl Ω _ _ (hT' _ true)).trans ?_
  refine (colourSum_nil c γ col _).trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [one_mul, Pi.mul_apply]
  rw [mul_right_comm Ω (R (Ω * R _ * R _))]
  ring

end Tree

section Components

/-- The components of the closure of `treeWord`, named by the numbers `0, …, 5`: the component of
each slot. -/
def treeWord.label : Fin 14 → Fin 6 :=
  ![0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 4, 5, 5, 5]

/-- A slot on each component of the closure of `treeWord`. -/
def treeWord.slot : Fin 6 → Fin 14 :=
  ![0, 3, 6, 7, 10, 11]

theorem treeWord.label_strandPerm (j : Fin 14) :
    treeWord.label (Braid.strandPerm treeWord j) = treeWord.label j := by
  revert j
  decide +kernel

theorem treeWord.label_slot (i : Fin 6) : treeWord.label (treeWord.slot i) = i := by
  revert i
  decide

theorem treeWord.mk_slot_label (j : Fin 14) :
    ReshetikhinTuraev.Component.mk treeWord (treeWord.slot (treeWord.label j)) =
      ReshetikhinTuraev.Component.mk treeWord j := by
  refine Quotient.sound ?_
  have h : ∀ j, ∃ k ∈ Finset.range 3,
      ((Braid.strandPerm treeWord) ^ k) (treeWord.slot (treeWord.label j)) = j := by
    decide +kernel
  obtain ⟨k, -, hk⟩ := h j
  exact ⟨k, hk⟩

/-- The state sum of the tree of rings as a trace with colours. -/
theorem braidValue_treeWord {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) {col : ι → I → ℤ}
    {γ : ι → K} (hγ : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) =
      Matrix.diagonal γ) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (Ω : (I → ℤ) → K) :
    braidValue C s ρ col c treeWord (fun _ => Ω) =
      colourSum (n := 14) c γ col [Ω, 1, 1, Ω, 1, 1, Ω, Ω, 1, 1, Ω, Ω, 1, 1] treeWord := by
  rw [braidValue_eq_slotSum C s ρ hγ hc treeWord treeWord.label treeWord.slot
    treeWord.label_strandPerm treeWord.label_slot treeWord.mk_slot_label Ω]
  unfold colourSum
  congr 1
  funext j a
  congr 1
  fin_cases j <;> rfl

end Components

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
