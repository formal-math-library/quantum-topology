/-
Weighted traces of the operators of braid words, computed strand by strand.
-/
import Canon.Lemmas.QuantumInvariant.ColouredMarkovTrace

/-!
# Weighted traces of the operators of braid words

Let `c` be a matrix on the tensor square of a space with basis `ι`, in the place of a braiding, and
let `g j` be a weight on the labels of the slot `j`.  The weighted trace `slotSum c g w` of the
operator of a braid word `w` is the trace of the operator followed by the diagonal matrix of `g j`
in every slot `j`.  A braid word can be built from the word without letters on one strand by adding
a last strand that crosses only its neighbour, and by conjugation with a letter; this file says how
the weighted trace changes.

## Main results

* `Disproofs.slotSum_addStrand`: the last strand contributes a factor that depends on the
  label of its neighbour.
* `Disproofs.slotSum_conj`: conjugation with a letter exchanges the weights of two slots.
-/

namespace Disproofs

open QuantumInvariant QuantumInvariant.IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial trace over the last factor of an operator on a factor and the last factor is the
partial trace of its matrix, acting on the other factor. -/
theorem ptraceLast_pair {m : ℕ} (l : Fin m) (M : Matrix (ι × ι) (ι × ι) K) :
    ptraceLast (pair l.castSucc (Fin.last m) M) =
      single l (Matrix.of fun x y => ∑ z, M (x, z) (y, z)) := by
  ext b a
  rw [ptraceLast_apply, single_apply]
  have h : ∀ z : ι, (∀ j : Fin (m + 1), j ≠ l.castSucc → j ≠ Fin.last m →
      (Fin.snoc b z : Fin (m + 1) → ι) j = (Fin.snoc a z : Fin (m + 1) → ι) j) ↔
        ∀ j, j ≠ l → b j = a j := by
    intro z
    constructor
    · intro h j hj
      have h1 := h j.castSucc (fun hh => hj (Fin.castSucc_injective _ hh))
        (Fin.castSucc_lt_last j).ne
      simpa using h1
    · intro h j
      refine Fin.lastCases (fun _ h2 => absurd rfl h2) (fun j hj _ => ?_) j
      simpa using h j fun hh => hj (by rw [hh])
  by_cases hba : ∀ j, j ≠ l → b j = a j
  · rw [if_pos hba, Matrix.of_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pair_apply, if_pos ((h z).2 hba)]
    simp
  · rw [if_neg hba]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [pair_apply, if_neg fun hh => hba ((h z).1 hh)]

/-- The trace of the operator of a braid word, each state being weighted by the product over the
slots `j` of the weight `g j` of its label. -/
noncomputable def slotSum (c : Matrix (ι × ι) (ι × ι) K) {n : ℕ} (g : Fin n → ι → K)
    (w : List (Fin (n - 1) × Bool)) : K :=
  (Matrix.diagonal (fun f : Fin n → ι => ∏ j, g j (f j)) * wordOp c w).trace

/-- The operator of a word followed by another word. -/
theorem wordOp_append (c : Matrix (ι × ι) (ι × ι) K) {n : ℕ} (w w' : List (Fin (n - 1) × Bool)) :
    wordOp c (w ++ w') = wordOp c w' * wordOp c w := by
  induction w with
  | nil => exact (Matrix.mul_one _).symm
  | cons l w ih =>
    change wordOp c (w ++ w') * siteOp l.1 _ = wordOp c w' * (wordOp c w * siteOp l.1 _)
    rw [ih, Matrix.mul_assoc]

/-- A braid word on `m + 1` strands with a new last strand, that crosses its neighbour once for
each entry of `L` after the word: positively for `true` and negatively for `false`. -/
def addStrand {m : ℕ} (w : List (Fin m × Bool)) (L : List Bool) : List (Fin (m + 1) × Bool) :=
  w.map (fun x => (x.1.castSucc, x.2)) ++ L.map fun b => (Fin.last m, b)

/-- The matrix of a sequence of crossings of two strands. -/
noncomputable def crossings (c : Matrix (ι × ι) (ι × ι) K) : List Bool → Matrix (ι × ι) (ι × ι) K
  | [] => 1
  | b :: L => crossings c L * if b then c else c⁻¹

/-- The operator of a word with a new last strand. -/
theorem wordOp_addStrand (c : Matrix (ι × ι) (ι × ι) K) {m : ℕ} (w : List (Fin m × Bool))
    (L : List Bool) :
    wordOp (n := m + 2) c (addStrand w L) =
      pair (Fin.last m).castSucc (Fin.last (m + 1)) (crossings c L) *
        extend (wordOp (n := m + 1) c w) := by
  have h1 : wordOp (n := m + 2) c (w.map fun x => (x.1.castSucc, x.2)) =
      extend (wordOp (n := m + 1) c w) := by
    induction w with
    | nil => exact extend_one.symm
    | cons l w ih =>
      change wordOp (n := m + 2) c (w.map fun x => (x.1.castSucc, x.2)) *
          siteOp (n := m + 2) l.1.castSucc _ =
        extend (wordOp (n := m + 1) c w * siteOp (n := m + 1) l.1 _)
      rw [ih, extend_mul, siteOp_eq_pair, siteOp_eq_pair, extend_pair]
      rfl
  have h2 : wordOp (n := m + 2) c (L.map fun b => (Fin.last m, b)) =
      pair (Fin.last m).castSucc (Fin.last (m + 1)) (crossings c L) := by
    induction L with
    | nil => exact pair_one.symm
    | cons b L ih =>
      change wordOp (n := m + 2) c (L.map fun b => (Fin.last m, b)) *
          siteOp (n := m + 2) (Fin.last m) _ = pair _ _ (crossings c L * _)
      rw [ih, pair_mul (Fin.castSucc_lt_last _).ne, siteOp_eq_pair]
      rfl
  rw [addStrand, wordOp_append (n := m + 2), h1, h2]

/-- **The last strand of a closed braid.**  Let the partial trace over the second factor of the
crossings `L`, with the weight `ψ` on this factor, be the scalar `η x` on the label `x`.  Then the
last strand contributes the factor `η` at its neighbour. -/
theorem slotSum_addStrand (c : Matrix (ι × ι) (ι × ι) K) {m : ℕ} (w : List (Fin m × Bool))
    (L : List Bool) (g : Fin (m + 1) → ι → K) (ψ η : ι → K)
    (h : ∀ x y, ∑ z, ψ z * crossings c L (x, z) (y, z) = η x * (1 : Matrix ι ι K) x y) :
    slotSum (n := m + 2) c (Fin.snoc g ψ) (addStrand w L) =
      slotSum (n := m + 1) c (Function.update g (Fin.last m) (g (Fin.last m) * η)) w := by
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  have hD : (Matrix.diagonal fun f : Fin (m + 2) → ι =>
        ∏ j, (Fin.snoc g ψ : Fin (m + 2) → ι → K) j (f j)) =
      extend (Matrix.diagonal fun f : Fin (m + 1) → ι => ∏ j, g j (f j)) *
        pair (Fin.last m).castSucc (Fin.last (m + 1))
          (Matrix.diagonal fun p : ι × ι => ψ p.2) := by
    have h1 : pair (Fin.last m).castSucc (Fin.last (m + 1))
        (Matrix.diagonal fun p : ι × ι => ψ p.2) =
          Matrix.diagonal fun f : Fin (m + 2) → ι => ψ (f (Fin.last (m + 1))) := by
      ext f f'
      rw [pair_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hf : f = f'
      · subst hf
        simp
      · rw [if_neg hf]
        split_ifs with h2 h3
        · refine absurd (funext fun j => ?_) hf
          by_cases hj : j = (Fin.last m).castSucc
          · rw [hj]
            exact congrArg Prod.fst h3
          · by_cases hj' : j = Fin.last (m + 1)
            · rw [hj']
              exact congrArg Prod.snd h3
            · exact h2 j hj hj'
        · rfl
        · rfl
    rw [h1, extend_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext f
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    rfl
  have hN : (Matrix.of fun x y => ∑ z,
      ((Matrix.diagonal fun p : ι × ι => ψ p.2) * crossings c L) (x, z) (y, z)) =
        Matrix.diagonal η := by
    ext x y
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    simp only [Matrix.diagonal_mul]
    rw [h, Matrix.one_apply]
    split_ifs <;> simp
  unfold slotSum
  rw [wordOp_addStrand, hD, Matrix.mul_assoc, ← Matrix.mul_assoc (pair _ _ _), ← pair_mul hne,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← extend_mul, trace_extend_mul,
    ptraceLast_pair, hN, single_diagonal, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.diagonal_mul_diagonal]
  congr 3
  funext f
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m)),
    ← Finset.mul_prod_erase Finset.univ (fun j => Function.update g (Fin.last m) _ j (f j))
      (Finset.mem_univ (Fin.last m)), Function.update_self, Pi.mul_apply]
  rw [Finset.prod_congr rfl fun j hj => show Function.update g (Fin.last m) _ j (f j) = g j (f j) by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- **Conjugation with a letter** exchanges the weights of the two slots of the letter, if the
matrix `c` intertwines these weights. -/
theorem slotSum_conj {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c.det) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (g : Fin n → ι → K)
    (h : ∀ p q, c p q ≠ 0 → g (fstSlot i) p.1 * g (sndSlot i) p.2 =
      g (sndSlot i) q.1 * g (fstSlot i) q.2) :
    slotSum c g ((i, false) :: (w ++ [(i, true)])) =
      slotSum c (g ∘ Equiv.swap (fstSlot i) (sndSlot i)) w := by
  have hne := fstSlot_ne_sndSlot i
  have hD : (Matrix.diagonal fun f : Fin n → ι => ∏ j, g j (f j)) * siteOp i c =
      siteOp i c * Matrix.diagonal fun f : Fin n → ι =>
        ∏ j, (g ∘ Equiv.swap (fstSlot i) (sndSlot i)) j (f j) := by
    ext f f'
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, siteOp_eq_pair, pair_apply]
    split_ifs with h1
    · by_cases h2 : c (f (fstSlot i), f (sndSlot i)) (f' (fstSlot i), f' (sndSlot i)) = 0
      · rw [h2, mul_zero, zero_mul]
      · rw [prod_eq_mul_mul_prod_erase hne, prod_eq_mul_mul_prod_erase hne, h _ _ h2, mul_comm]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj2 := (Finset.mem_erase.1 hj).1
        have hj1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, h1 j hj1 hj2]
    · rw [mul_zero, zero_mul]
  have hw : wordOp c ((i, false) :: (w ++ [(i, true)])) =
      siteOp i c * wordOp c w * siteOp i c⁻¹ := by
    change wordOp c (w ++ [(i, true)]) * siteOp i c⁻¹ = _
    rw [wordOp_append]
    change 1 * siteOp i c * wordOp c w * _ = _
    rw [Matrix.one_mul]
  unfold slotSum
  rw [hw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (siteOp i c⁻¹), ← siteOp_mul, Matrix.nonsing_inv_mul c hc, siteOp_one,
    Matrix.one_mul]

/-- A labelling of the slots that is constant along the strands of a braid word is constant on the
components of its closure. -/
theorem eq_of_component_mk_eq {n k : ℕ} {w : List (Fin (n - 1) × Bool)} {lab : Fin n → Fin k}
    (h1 : ∀ j, lab (Braid.strandPerm w j) = lab j) {a b : Fin n}
    (h : ReshetikhinTuraev.Component.mk w a = ReshetikhinTuraev.Component.mk w b) :
    lab a = lab b := by
  have h4 : ∀ (m : ℕ) (x : Fin n), lab ((Braid.strandPerm w ^ m) x) = lab x := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro x
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih, h1]
  obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (Quotient.exact h)
  rw [← hm, h4]

/-- **The state sum of a closed braid as a weighted trace.**  Let the slots `sec i` represent the
components of the closure of `w`, one each: `lab` is constant along the strands, and the slot `j`
lies on the component of `sec (lab j)`.  In a module with a basis on which `K_{-2ρ}` is the
diagonal matrix `γ`, the state sum with the colour `Ω` on every component is the weighted trace
with the weights `γ` in every slot and `Ω` in the slots `sec i`. -/
theorem braidValue_eq_slotSum {I : Type*} [Fintype I] [DecidableEq I]
    (C : QuantumGroup.CartanDatum I) (s : Kˣ)
    (ρ : QuantumGroup.Uq K (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    {col : ι → I → ℤ} {γ : ι → K}
    (hγ : ρ (QuantumGroup.Uq.K K (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C)
      (-C.twoRho)) = Matrix.diagonal γ) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) {n k : ℕ}
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → Fin k)
    (sec : Fin k → Fin n) (h1 : ∀ j, lab (Braid.strandPerm w j) = lab j)
    (h2 : ∀ i, lab (sec i) = i)
    (h3 : ∀ j, ReshetikhinTuraev.Component.mk w (sec (lab j)) = ReshetikhinTuraev.Component.mk w j)
    (Ω : (I → ℤ) → K) :
    braidValue C s ρ col c w (fun _ => Ω) =
      slotSum c (fun j a => (if j = sec (lab j) then Ω (col a) else 1) * γ a) w := by
  have hG : ∀ a b, ρ (QuantumGroup.Uq.K K (s ^ C.index) (QuantumGroup.RootDatum.rootLattice C)
      (-C.twoRho)) a b ≠ 0 → col a = col b := by
    intro a b hab
    rw [hγ, Matrix.diagonal_apply] at hab
    split_ifs at hab with h
    · rw [h]
    · exact absurd rfl hab
  have hbij : Function.Bijective fun i => ReshetikhinTuraev.Component.mk w (sec i) := by
    refine ⟨fun i i' h => ?_, fun k => ?_⟩
    · rw [← h2 i, ← h2 i']
      exact eq_of_component_mk_eq h1 h
    · obtain ⟨j, rfl⟩ := Quotient.exists_rep k
      exact ⟨lab j, h3 j⟩
  let e := Equiv.ofBijective _ hbij
  refine (sum_first_slot_mul_eq_sum_section col hG hc w (fun _ => Ω) (fun k => sec (e.symm k))
    fun k => e.apply_symm_apply k).trans ?_
  unfold slotSum Matrix.trace
  refine Finset.sum_congr rfl fun f _ => ?_
  have hp : (powOp (Matrix.diagonal γ) : Matrix (Fin n → ι) (Fin n → ι) K) =
      Matrix.diagonal fun f => ∏ j, γ (f j) := by
    ext f f'
    rw [powOp_apply, Matrix.diagonal_apply]
    by_cases h : f = f'
    · subst h
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne _ hj)
  rw [hγ, hp, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, Finset.prod_mul_distrib,
    mul_assoc]
  congr 1
  rw [← Finset.prod_filter, ← e.prod_comp]
  refine Finset.prod_nbij (fun i => sec i) (fun i _ => ?_) (fun i _ i' _ h => ?_) (fun j hj => ?_)
    fun i _ => ?_
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [h2]⟩
  · rw [← h2 i, ← h2 i']
    exact congrArg lab h
  · exact ⟨lab j, Finset.mem_coe.2 (Finset.mem_univ _), ((Finset.mem_filter.1 hj).2).symm⟩
  · rw [e.symm_apply_apply]

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
