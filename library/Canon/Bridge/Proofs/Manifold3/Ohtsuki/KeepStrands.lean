import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.SelfCrossing
import Canon.Other.Proofs.Lemmas.Braid.BlockCable.DeletedBurau
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitKink
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The kept strands of a braid that is not pure

A set of positions that a braid keeps, given by a function to `Bool`, leaves a braid on as many
strands. This is multiplicative, the function carried along by the permutation, so it does not
depend on a word. The class presented by the kept strands is invariant under the Markov moves and
under the trade of a self-crossing of a component for an unknot, which is kept.

## Main definitions

* `Canon.BraidGroup.keepBraid`: the braid on the kept strands.
* `Canon.BraidGroup.keepClass`: the class it presents with the numbers at the kept positions.

## Main results

* `Canon.BraidGroup.keepBraid_ofWord`, `Canon.BraidGroup.keepBraid_mul`.
* `Canon.BraidGroup.keepClass_conj`, `Canon.BraidGroup.keepClass_stabilization`,
  `Canon.BraidGroup.keepClass_selfCrossing`, `Canon.BraidGroup.keepClass_selfCrossing_neg`.
-/

noncomputable section

open Function

namespace Canon.BraidGroup

open BraidWord CableFormula

variable {n N k : ℕ}

/-- One place at each kept position. -/
def keptSizes (s : Fin n → Bool) : Fin n → ℕ := fun p => cond (s p) 1 0

/-- The number of kept positions. -/
def keptCount (s : Fin n → Bool) : ℕ := ∑ p, keptSizes s p

/-- Permuting the positions does not change the number of kept ones. -/
theorem keptCount_comp (s : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    keptCount (s ∘ π) = keptCount s :=
  Equiv.sum_comp π (keptSizes s)

/-- Functions of the kept sets of size at most `N` to the braids on `N` strands. -/
abbrev KeepFun (n N : ℕ) : Type :=
  {s : Fin n → Bool // keptCount s ≤ N} → BraidGroup N

/-- A permutation carries the kept sets along. -/
def keepAction (n N : ℕ) : Equiv.Perm (Fin n) →* MulAut (KeepFun n N) where
  toFun π :=
    { toFun := fun f s => f ⟨s.1 ∘ π, (keptCount_comp s.1 π).trans_le s.2⟩
      invFun := fun f s => f ⟨s.1 ∘ π.symm, (keptCount_comp s.1 π.symm).trans_le s.2⟩
      left_inv := fun f => funext fun s => congrArg f (Subtype.ext (funext fun p => by simp))
      right_inv := fun f => funext fun s => congrArg f (Subtype.ext (funext fun p => by simp))
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The letter between two kept positions, in its new place. -/
def keepLetter (N : ℕ) (i : Fin (n - 1)) (s : {s : Fin n → Bool // keptCount s ≤ N}) :
    BraidGroup N :=
  if s.1 (left i) = true ∧ s.1 (right i) = true then
    natGen N (blockStart (keptSizes s.1) (left i)) else 1

/-- The sizes of the kept blocks after a reindexing are the reindexed sizes. -/
theorem keptSizes_comp (s : Fin n → Bool) (f : Fin n → Fin n) :
    keptSizes (s ∘ f) = keptSizes s ∘ f :=
  rfl

/-- All kept strands of the braids at once, with the permutation. -/
def keepHom (n N : ℕ) :
    BraidGroup n →* KeepFun n N ⋊[keepAction n N] Equiv.Perm (Fin n) :=
  lift (fun i => ⟨keepLetter N i, Equiv.swap (left i) (right i)⟩)
    (fun i j h => by
      refine SemidirectProduct.ext (funext fun s => ?_) ?_
      · obtain ⟨s, hs⟩ := s
        show keepLetter N i ⟨s, hs⟩ * keepLetter N j ⟨s ∘ Equiv.swap (left i) (right i), _⟩ =
          keepLetter N j ⟨s, hs⟩ * keepLetter N i ⟨s ∘ Equiv.swap (left j) (right j), _⟩
        have hne : ∀ {a : Fin n}, (a : ℕ) = j ∨ (a : ℕ) = j + 1 →
            Equiv.swap (left i) (right i) a = a := fun ha =>
          Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff]; omega)
            (by simp [right, Fin.ext_iff]; omega)
        have hne' : ∀ {a : Fin n}, (a : ℕ) = i ∨ (a : ℕ) = i + 1 →
            Equiv.swap (left j) (right j) a = a := fun ha =>
          Equiv.swap_apply_of_ne_of_ne (by simp [left, Fin.ext_iff]; omega)
            (by simp [right, Fin.ext_iff]; omega)
        simp only [keepLetter, keptSizes_comp, comp_apply,
          hne (a := left j) (.inl rfl), hne (a := right j) (.inr rfl),
          hne' (a := left i) (.inl rfl), hne' (a := right i) (.inr rfl),
          blockStart_comp_swap (keptSizes s) i (p := left j)
            (by simp [left, right, Fin.ext_iff]; omega),
          blockStart_comp_swap (keptSizes s) j (p := left i)
            (by simp [left, right, Fin.ext_iff]; omega)]
        split_ifs with hi hj <;> try simp
        refine (commute_natGen (Or.inl ?_)).eq
        have hle : blockStart (keptSizes s) (left i) + keptSizes s (left i) +
            keptSizes s (right i) ≤ blockStart (keptSizes s) (left j) := by
          have h₁ := blockStart_right (keptSizes s) i
          have h₂ := blockStart_add_le (keptSizes s)
            (show right i < left j by simp [left, right, Fin.lt_def]; omega)
          omega
        simp only [keptSizes, hi.1, hi.2, cond_true] at hle
        omega
      · have := congrArg toPerm (commute_σ (n := n) (i := i) (j := j) (Or.inl h)).eq
        simpa [SemidirectProduct.mul_right] using this)
    (fun i j h => by
      refine SemidirectProduct.ext (funext fun s => ?_) ?_
      · obtain ⟨s, hs⟩ := s
        show keepLetter N i ⟨s, hs⟩ * keepLetter N j ⟨s ∘ Equiv.swap (left i) (right i), _⟩ *
            keepLetter N i ⟨(s ∘ Equiv.swap (left i) (right i)) ∘
              Equiv.swap (left j) (right j), _⟩ =
          keepLetter N j ⟨s, hs⟩ * keepLetter N i ⟨s ∘ Equiv.swap (left j) (right j), _⟩ *
            keepLetter N j ⟨(s ∘ Equiv.swap (left j) (right j)) ∘
              Equiv.swap (left i) (right i), _⟩
        have hj : left j = right i := Fin.ext (by simp [left, right]; omega)
        have e₁ : Equiv.swap (left i) (right i) (right j) = right j :=
          Equiv.swap_apply_of_ne_of_ne (by simp [left, right, Fin.ext_iff]; omega)
            (by simp [right, Fin.ext_iff]; omega)
        have e₂ : Equiv.swap (right i) (right j) (left i) = left i :=
          Equiv.swap_apply_of_ne_of_ne (by simp [left, right, Fin.ext_iff])
            (by simp [left, right, Fin.ext_iff]; omega)
        have hne : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
        have hi' : left i ≠ right i := by simp [left, right, Fin.ext_iff]
        have hfar : ∀ t : Fin n → ℕ, blockStart (t ∘ Equiv.swap (left i) (right i)) (left i) =
            blockStart t (left i) := fun t => blockStart_comp_swap t i hi'
        have hfar' : ∀ t : Fin n → ℕ, blockStart (t ∘ Equiv.swap (right i) (right j)) (left i) =
            blockStart t (left i) := fun t => hj ▸ blockStart_comp_swap t j hne
        simp only [keepLetter, keptSizes_comp, comp_apply, blockStart_right, hfar, hfar', hj,
          Equiv.swap_apply_left, Equiv.swap_apply_right, e₁, e₂]
        have hb : s (left i) = true → s (right i) = true → s (right j) = true →
            natGen N (blockStart (keptSizes s) (left i)) *
              natGen N (blockStart (keptSizes s) (left i) + 1) *
              natGen N (blockStart (keptSizes s) (left i)) =
            natGen N (blockStart (keptSizes s) (left i) + 1) *
              natGen N (blockStart (keptSizes s) (left i)) *
              natGen N (blockStart (keptSizes s) (left i) + 1) := fun h₁ h₂ h₃ => by
          refine natGen_braid ?_
          have h₄ := blockStart_right (keptSizes s) i
          have h₅ := blockStart_right (keptSizes s) j
          have h₆ := add_le_sum (keptSizes s) (right j)
          rw [hj] at h₅
          have h₇ : keptCount s ≤ N := hs
          simp only [keptCount, keptSizes, h₁, h₂, h₃, cond_true] at h₄ h₅ h₆ h₇
          omega
        rcases Bool.eq_false_or_eq_true (s (left i)) with h₁ | h₁ <;>
          rcases Bool.eq_false_or_eq_true (s (right i)) with h₂ | h₂ <;>
          rcases Bool.eq_false_or_eq_true (s (right j)) with h₃ | h₃ <;>
          simp only [h₁, h₂, h₃, keptSizes, cond_true, cond_false, and_self, and_true,
            and_false, if_true, if_false, one_mul, mul_one, add_zero,
            Bool.false_eq_true]
        exact hb h₁ h₂ h₃
      · show Equiv.swap (left i) (right i) * Equiv.swap (left j) (right j) *
            Equiv.swap (left i) (right i) =
          Equiv.swap (left j) (right j) * Equiv.swap (left i) (right i) *
            Equiv.swap (left j) (right j)
        have := congrArg toPerm (σ_braid (n := n) (i := i) (j := j) h)
        simpa using this)

/-- The permutation component of the keeping homomorphism is that of the braid. -/
theorem keepHom_right (β : BraidGroup n) : (keepHom n N β).right = toPerm β :=
  DFunLike.congr_fun (f := SemidirectProduct.rightHom.comp (keepHom n N)) (g := toPerm)
    (hom_ext fun i => by simp [keepHom]) β

/-- The braid on `N` strands of the kept strands; trivial when too many are kept. -/
def keepBraid (N : ℕ) (β : BraidGroup n) (s : Fin n → Bool) : BraidGroup N :=
  if h : keptCount s ≤ N then (keepHom n N β).left ⟨s, h⟩ else 1

/-- Keeping is multiplicative, with the kept set carried along by the first permutation. -/
theorem keepBraid_mul (β γ : BraidGroup n) (s : Fin n → Bool) :
    keepBraid N (β * γ) s = keepBraid N β s * keepBraid N γ (s ∘ toPerm β) := by
  unfold keepBraid
  by_cases h : keptCount s ≤ N
  · rw [dif_pos h, dif_pos h, dif_pos ((keptCount_comp s _).trans_le h), map_mul,
      SemidirectProduct.mul_left, Pi.mul_apply, keepHom_right]
    rfl
  · rw [dif_neg h, dif_neg h, dif_neg (by rwa [keptCount_comp]), mul_one]

/-- The trivial braid keeps the trivial braid. -/
@[simp]
theorem keepBraid_one (s : Fin n → Bool) : keepBraid N 1 s = 1 := by
  unfold keepBraid
  split_ifs <;> simp

/-- The kept braid of an inverse is the inverse of the kept braid, read at the carried set. -/
theorem keepBraid_inv (β : BraidGroup n) (s : Fin n → Bool) :
    keepBraid N β⁻¹ (s ∘ toPerm β) = (keepBraid N β s)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← keepBraid_mul, mul_inv_cancel, keepBraid_one])

/-- A generator keeps a generator when both of its strands are kept, and the trivial braid
otherwise. -/
theorem keepBraid_σ (i : Fin (n - 1)) (s : Fin n → Bool) (h : keptCount s ≤ N) :
    keepBraid N (σ i) s = if s (left i) = true ∧ s (right i) = true then
      natGen N (blockStart (keptSizes s) (left i)) else 1 := by
  rw [keepBraid, dif_pos h, keepHom, lift_σ]
  rfl

/-- The numbered generator keeps a generator when both of its strands are kept, and the trivial
braid otherwise. -/
theorem keepBraid_natGen {i : ℕ} (hi : i < n - 1) (s : Fin n → Bool) (h : keptCount s ≤ N) :
    keepBraid N (natGen n i) s = if s (left ⟨i, hi⟩) = true ∧ s (right ⟨i, hi⟩) = true then
      natGen N (blockStart (keptSizes s) (left ⟨i, hi⟩)) else 1 := by
  rw [natGen_of_lt hi, keepBraid_σ _ _ h]

/-- The kept strands are the cable by at most one place a position. -/
theorem keepBraid_ofWord : ∀ (w : BraidWord n) (s : Fin n → Bool), keptCount s ≤ N →
    keepBraid N (ofWord w) s = cableValue N w (keptSizes s)
  | [], s, _ => by rw [ofWord_nil, keepBraid_one, cableValue_nil]
  | (i, b) :: w, s, h => by
    have hπ : toPerm (cond b (σ i) (σ i)⁻¹) = Equiv.swap (left i) (right i) := by
      cases b <;> simp
    rw [ofWord_cons, keepBraid_mul, hπ,
      keepBraid_ofWord w _ ((keptCount_comp s _).trans_le h), keptSizes_comp, cableValue_cons]
    congr 1
    have hinv : keepBraid N (σ i)⁻¹ s =
        (keepBraid N (σ i) (s ∘ Equiv.swap (left i) (right i)))⁻¹ := by
      have e := keepBraid_inv (N := N) (σ i) (s ∘ Equiv.swap (left i) (right i))
      rwa [toPerm_σ, comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self,
        Equiv.Perm.coe_one, comp_id] at e
    have hl : left i ≠ right i := by simp [left, right, Fin.ext_iff]
    cases b
    · rw [cond_false, hinv, keepBraid_σ _ _ ((keptCount_comp s _).trans_le h),
        keptSizes_comp, blockStart_comp_swap _ _ hl]
      simp only [comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, blockGrid, keptSizes]
      cases s (left i) <;> cases s (right i) <;>
        simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement]
    · rw [cond_true, keepBraid_σ _ _ h]
      simp only [blockGrid, keptSizes]
      cases s (left i) <;> cases s (right i) <;>
        simp [gridLetters, rowLetters, List.range_succ, lettersValue, letterElement]

/-- Keeping every strand gives the braid back. -/
theorem keepBraid_all (β : BraidGroup n) : keepBraid n β (fun _ => true) = β := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [keepBraid_ofWord w _ (le_of_eq (by simp [keptCount, keptSizes]))]
  exact cableValue_of_forall_eq_one w _ fun _ => rfl

/-- The kept strands move as their positions do. -/
theorem toPerm_keepBraid_apply (β : BraidGroup n) (s : Fin n → Bool) (hk : keptCount s = k)
    {q : Fin n} (hq : s (toPerm β q) = true) (y : Fin k)
    (hy : (y : ℕ) = blockStart (keptSizes (s ∘ toPerm β)) q) :
    (toPerm (keepBraid k β s) y : ℕ) = blockStart (keptSizes s) (toPerm β q) := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [keepBraid_ofWord w s hk.le,
    toPerm_cableValue_apply w (keptSizes s) hk q (k := 0) (by simp [keptSizes, hq]) y
      (by rw [add_zero]; exact hy), add_zero]

/-- A straight strand at the end, kept or not. -/
theorem keepBraid_inclusion {s : Fin n → Bool} {x : Bool} (hN : k ≤ N) (β : BraidGroup n)
    (hk : keptCount s = k) (h : keptCount (Fin.snoc s x : Fin (n + 1) → Bool) ≤ N) :
    keepBraid N (inclusion n.le_succ β) (Fin.snoc s x) = inclusion hN (keepBraid k β s) := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [← ofWord_map_inclusion n.le_succ w (widenLetter n.le_succ) fun _ => rfl,
    keepBraid_ofWord _ _ h, keepBraid_ofWord w s hk.le,
    cableValue_map_inclusion hN (widenLetter n.le_succ) (fun _ => rfl) n.le_succ w (keptSizes s)
      _ (fun p => ?_) hk]
  show cond ((Fin.snoc s x : Fin (n + 1) → Bool) p.castSucc) 1 0 = _
  rw [Fin.snoc_castSucc]
  rfl

/-- A last position adds one to the kept count exactly when it is kept. -/
theorem keptCount_snoc (s : Fin n → Bool) (x : Bool) :
    keptCount (Fin.snoc s x : Fin (n + 1) → Bool) = keptCount s + cond x 1 0 := by
  simp [keptCount, keptSizes, Fin.sum_univ_castSucc]

/-- The last position starts after all kept positions before it. -/
theorem blockStart_snoc_last (s : Fin n → Bool) (x : Bool) :
    blockStart (keptSizes (Fin.snoc s x : Fin (n + 1) → Bool)) (Fin.last n) = keptCount s := by
  rw [blockStart, keptCount]
  refine (Finset.sum_bij (fun p _ => p.castSucc) (fun p _ => Finset.mem_Iio.2 p.castSucc_lt_last)
    (fun p _ q _ h => Fin.castSucc_inj.1 h) (fun q hq => ?_) fun p _ => by simp [keptSizes]).symm
  exact ⟨q.castPred (Finset.mem_Iio.1 hq).ne, Finset.mem_univ _, Fin.castSucc_castPred _ _⟩

/-- An earlier position starts at the same kept place after a position is appended. -/
theorem blockStart_snoc_castSucc (s : Fin n → Bool) (x : Bool) (p : Fin n) :
    blockStart (keptSizes (Fin.snoc s x : Fin (n + 1) → Bool)) p.castSucc =
      blockStart (keptSizes s) p := by
  rw [blockStart, blockStart]
  refine (Finset.sum_bij (fun q _ => q.castSucc) (fun q hq => ?_)
    (fun p _ q _ h => Fin.castSucc_inj.1 h) (fun q hq => ?_) fun q _ => by simp [keptSizes]).symm
  · exact Finset.mem_Iio.2 (Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_Iio.1 hq))
  · have hne : q ≠ Fin.last n :=
      ((Finset.mem_Iio.1 hq).trans p.castSucc_lt_last).ne
    exact ⟨q.castPred hne, Finset.mem_Iio.2 (Fin.castSucc_lt_castSucc_iff.1
      (by rw [Fin.castSucc_castPred]; exact Finset.mem_Iio.1 hq)), Fin.castSucc_castPred _ _⟩

open Classical in
/-- The numbers at the kept positions, in their order. -/
def keepValues (φ : Fin n → ℤ) (s : Fin n → Bool) (N : ℕ) : Fin N → ℤ := fun a =>
  if h : ∃ p, s p = true ∧ blockStart (keptSizes s) p = a then φ h.choose else 0

/-- The kept numbers at the place of a kept position are the number of that position. -/
theorem keepValues_apply (φ : Fin n → ℤ) {s : Fin n → Bool} {p : Fin n} (hp : s p = true)
    (a : Fin N) (ha : (a : ℕ) = blockStart (keptSizes s) p) : keepValues φ s N a = φ p := by
  have hex : ∃ q, s q = true ∧ blockStart (keptSizes s) q = a := ⟨p, hp, ha.symm⟩
  rw [keepValues, dif_pos hex]
  congr 1
  obtain ⟨hq, hqa⟩ := hex.choose_spec
  exact keptPlace_injective (s := keptSizes s) rfl (by simp [keptSizes, hq])
    (by simp [keptSizes, hp]) (Fin.ext (hqa.trans ha))

/-- The kept numbers are determined by their values at the kept positions. -/
theorem keepValues_eq {φ : Fin n → ℤ} {s : Fin n → Bool} (hk : keptCount s = k) {ψ : Fin k → ℤ}
    (hψ : ∀ p, s p = true → ∀ a : Fin k, (a : ℕ) = blockStart (keptSizes s) p → ψ a = φ p) :
    keepValues φ s k = ψ := by
  funext a
  obtain ⟨p, hp, rfl⟩ := exists_keptPlace_eq (s := keptSizes s)
    (fun q => by unfold keptSizes; cases s q <;> simp) hk a
  have hp' : s p = true := by
    cases h : s p <;> simp [keptSizes, h] at hp ⊢
  rw [keepValues_apply φ hp' _ rfl, hψ p hp' _ rfl]

/-- The class presented by the kept strands. -/
def keepClass (β : BraidGroup n) (φ : Fin n → ℤ) (s : Fin n → Bool) : HomologySphereClass →₀ ℚ :=
  closureClass (keepBraid (keptCount s) β s) (keepValues φ s _)

/-- The kept class is the closure class of the kept braid with the kept numbers, for any form of
the count. -/
theorem keepClass_eq (β : BraidGroup n) (φ : Fin n → ℤ) {s : Fin n → Bool}
    (hk : keptCount s = k) :
    keepClass β φ s = closureClass (keepBraid k β s) (keepValues φ s k) := by
  subst hk
  rfl

/-- Keeping every strand gives the closure class of the braid. -/
theorem keepClass_all (β : BraidGroup n) (φ : Fin n → ℤ) :
    keepClass β φ (fun _ => true) = closureClass β φ := by
  have hk : keptCount (fun _ : Fin n => true) = n := by simp [keptCount, keptSizes]
  rw [keepClass_eq β φ hk, keepBraid_all, keepValues_eq hk fun p _ a ha => ?_]
  congr 1
  refine Fin.ext (ha.trans ?_)
  simp [blockStart, keptSizes]

/-- Conjugate braids have conjugate kept strands. -/
theorem keepClass_conj (β g : BraidGroup n) (φ : Fin n → ℤ) {s : Fin n → Bool}
    (hs : ∀ p, s (toPerm β p) = s p) :
    keepClass (g⁻¹ * β * g) (φ ∘ toPerm g) (s ∘ toPerm g) = keepClass β φ s := by
  have hk : keptCount (s ∘ toPerm g) = keptCount s := keptCount_comp _ _
  rw [keepClass_eq _ _ hk, keepClass_eq β φ rfl, keepBraid_mul, keepBraid_mul, keepBraid_inv]
  have e₁ : ((s ∘ toPerm g) ∘ toPerm g⁻¹ : Fin n → Bool) = s := by
    rw [comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.coe_one, comp_id]
  have e₂ : ((s ∘ toPerm g) ∘ toPerm (g⁻¹ * β) : Fin n → Bool) = s := by
    rw [map_mul, Equiv.Perm.coe_mul, ← comp_assoc, e₁]
    exact funext hs
  rw [e₁, e₂]
  rw [show keepValues (φ ∘ toPerm g) (s ∘ toPerm g) (keptCount s) =
      keepValues φ s _ ∘ toPerm (keepBraid (keptCount s) g s) from
    keepValues_eq hk fun q hq a ha => ?_, closureClass_conj]
  exact keepValues_apply φ (p := toPerm g q) hq _ (toPerm_keepBraid_apply g s rfl hq a ha)

/-- Appending a kept position appends its number to the kept numbers. -/
theorem keepValues_snoc_true (φ : Fin n → ℤ) (s : Fin n → Bool) (a : ℤ) :
    keepValues (Fin.snoc φ a) (Fin.snoc s true) (keptCount s + 1) =
      Fin.snoc (keepValues φ s (keptCount s)) a := by
  refine keepValues_eq (keptCount_snoc s true) fun q hq b hb => ?_
  induction q using Fin.lastCases with
  | last =>
    rw [blockStart_snoc_last] at hb
    rw [Fin.snoc_last, show b = Fin.last _ from Fin.ext hb, Fin.snoc_last]
  | cast q =>
    rw [blockStart_snoc_castSucc] at hb
    rw [Fin.snoc_castSucc] at hq
    rw [Fin.snoc_castSucc]
    have hlt : (b : ℕ) < keptCount s := by
      have := add_le_sum (keptSizes s) q
      simp only [keptSizes, hq, cond_true] at this
      rw [hb]
      exact this
    rw [show b = Fin.castSucc (⟨b, hlt⟩ : Fin (keptCount s)) from Fin.ext rfl, Fin.snoc_castSucc]
    exact keepValues_apply φ hq _ hb

/-- Appending a position that is not kept leaves the kept numbers. -/
theorem keepValues_snoc_false (φ : Fin n → ℤ) (s : Fin n → Bool) (a : ℤ) :
    keepValues (Fin.snoc φ a) (Fin.snoc s false) (keptCount s) =
      keepValues φ s (keptCount s) := by
  refine keepValues_eq (keptCount_snoc s false) fun q hq b hb => ?_
  induction q using Fin.lastCases with
  | last => simp at hq
  | cast q =>
    rw [blockStart_snoc_castSucc] at hb
    rw [Fin.snoc_castSucc] at hq
    rw [Fin.snoc_castSucc]
    exact keepValues_apply φ hq _ hb

/-- A split strand with a number `±1` changes nothing, kept or not. -/
theorem keepClass_inclusion (β : BraidGroup n) (φ : Fin n → ℤ) (s : Fin n → Bool) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (x : Bool) :
    keepClass (inclusion n.le_succ β) (Fin.snoc φ ε) (Fin.snoc s x) = keepClass β φ s := by
  cases x
  · rw [keepClass_eq _ _ (show keptCount (Fin.snoc s false : Fin (n + 1) → Bool) = keptCount s from
        keptCount_snoc s false), keepValues_snoc_false,
      keepBraid_inclusion le_rfl β rfl (keptCount_snoc s false).le, inclusion_le_rfl]
    rfl
  · rw [keepClass_eq _ _ (show keptCount (Fin.snoc s true : Fin (n + 1) → Bool) =
        keptCount s + 1 from
        keptCount_snoc s true), keepValues_snoc_true,
      keepBraid_inclusion (Nat.le_succ _) β rfl (keptCount_snoc s true).le]
    exact closureClass_inclusion _ _ hε

/-- A set equal at the last two positions is unchanged by the last transposition. -/
theorem comp_toPerm_natGen_last (s : Fin (n + 2) → Bool)
    (hs : s (Fin.last n).castSucc = s (Fin.last (n + 1))) :
    s ∘ toPerm (natGen (n + 2) n) = s := by
  funext p
  rw [comp_apply, toPerm_natGen _ n.lt_succ_self, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · exact hs.symm.trans (congrArg s h₁.symm)
  · exact hs.trans (congrArg s h₂.symm)
  · rfl

/-- The crossing of the last two positions, both kept or not both. -/
theorem keepBraid_natGen_last (s : Fin n → Bool) (x y : Bool)
    (h : keptCount (Fin.snoc (Fin.snoc s x) y : Fin (n + 2) → Bool) ≤ N) :
    keepBraid N (natGen (n + 2) n) (Fin.snoc (Fin.snoc s x) y) =
      if x = true ∧ y = true then natGen N (keptCount s) else 1 := by
  rw [keepBraid_natGen (show n < n + 2 - 1 by omega) _ h]
  have hl : left (⟨n, by omega⟩ : Fin (n + 2 - 1)) = (Fin.last n).castSucc := Fin.ext rfl
  have hr : right (⟨n, by omega⟩ : Fin (n + 2 - 1)) = Fin.last (n + 1) := Fin.ext rfl
  rw [hl, hr, blockStart_snoc_castSucc, blockStart_snoc_last, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.snoc_last]

/-- Stabilisation, the new strand kept with the last one. -/
theorem keepClass_stabilization (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ)
    (s : Fin (n + 1) → Bool) (hs : ∀ p, s (toPerm β p) = s p) (o : Bool) :
    keepClass (stabilization n.succ_pos β o) (Fin.snoc φ (φ (Fin.last n)))
        (Fin.snoc s (s (Fin.last n))) = keepClass β φ s := by
  obtain ⟨s₀, x, rfl⟩ : ∃ s₀ x, s = Fin.snoc s₀ x :=
    ⟨Fin.init s, s (Fin.last n), (Fin.snoc_init_self s).symm⟩
  rw [Fin.snoc_last]
  set g := natGen (n + 2) n
  have hσ : (σ ⟨n + 1 - 1, by omega⟩ : BraidGroup (n + 2)) = g :=
    (natGen_of_lt (show n < n + 2 - 1 by omega)).symm
  have hst : stabilization n.succ_pos β o = inclusion (n + 1).le_succ β * cond o g g⁻¹ := by
    rw [stabilization, hσ]
  have hcomp : (Fin.snoc (Fin.snoc s₀ x) x : Fin (n + 2) → Bool) ∘
      toPerm (inclusion (n + 1).le_succ β) = Fin.snoc (Fin.snoc s₀ x) x := by
    rw [snoc_comp_toPerm_inclusion, show (Fin.snoc s₀ x : Fin (n + 1) → Bool) ∘ toPerm β =
      Fin.snoc s₀ x from funext hs]
  have hgs : (Fin.snoc (Fin.snoc s₀ x) x : Fin (n + 2) → Bool) ∘ toPerm g =
      Fin.snoc (Fin.snoc s₀ x) x := comp_toPerm_natGen_last _ (by simp)
  have hg : ∀ (N : ℕ), keptCount (Fin.snoc (Fin.snoc s₀ x) x : Fin (n + 2) → Bool) ≤ N →
      keepBraid N (cond o g g⁻¹) (Fin.snoc (Fin.snoc s₀ x) x) =
        if x = true then cond o (natGen N (keptCount s₀)) (natGen N (keptCount s₀))⁻¹
        else 1 := fun N hN => by
    cases o
    · rw [cond_false, ← congrArg (keepBraid N g⁻¹) hgs, keepBraid_inv,
        keepBraid_natGen_last _ _ _ hN]
      cases x <;> simp
    · rw [cond_true, keepBraid_natGen_last _ _ _ hN]
      cases x <;> simp
  rw [hst]
  cases x
  · have hk₁ : keptCount (Fin.snoc (Fin.snoc s₀ false) false : Fin (n + 2) → Bool) =
        keptCount (Fin.snoc s₀ false : Fin (n + 1) → Bool) := keptCount_snoc _ false
    rw [keepClass_eq _ _ hk₁, keepValues_snoc_false, keepBraid_mul,
      keepBraid_inclusion le_rfl β rfl hk₁.le, hcomp, hg _ hk₁.le, if_neg Bool.false_ne_true,
      mul_one, inclusion_le_rfl]
    rfl
  · have hk₀ : keptCount (Fin.snoc s₀ true : Fin (n + 1) → Bool) = keptCount s₀ + 1 :=
      keptCount_snoc _ true
    have hk₁ : keptCount (Fin.snoc (Fin.snoc s₀ true) true : Fin (n + 2) → Bool) =
        keptCount s₀ + 1 + 1 := by rw [keptCount_snoc, hk₀]; rfl
    rw [keepClass_eq _ _ hk₁, keepClass_eq β φ hk₀, keepBraid_mul,
      keepBraid_inclusion (Nat.le_succ _) β hk₀ hk₁.le, hcomp, hg _ hk₁.le, if_pos rfl]
    have hval : keepValues (Fin.snoc φ (φ (Fin.last n))) (Fin.snoc (Fin.snoc s₀ true) true)
        (keptCount s₀ + 1 + 1) = Fin.snoc (keepValues φ (Fin.snoc s₀ true) (keptCount s₀ + 1))
          (φ (Fin.last n)) := by
      have h := keepValues_snoc_true φ (Fin.snoc s₀ true : Fin (n + 1) → Bool) (φ (Fin.last n))
      rwa [hk₀] at h
    have hlast : φ (Fin.last n) = keepValues φ (Fin.snoc s₀ true) (keptCount s₀ + 1)
        (Fin.last (keptCount s₀)) :=
      (keepValues_apply φ (p := Fin.last n) (Fin.snoc_last _ _) _
        (blockStart_snoc_last s₀ true).symm).symm
    rw [hval, hlast]
    refine Eq.trans ?_ (closureClass_stabilization _ _ o)
    congr 1
    unfold stabilization
    cases o <;> simp [natGen_of_lt (show keptCount s₀ < keptCount s₀ + 1 + 1 - 1 by omega)]

/-- A set invariant under a braid sending the last strand but one to the last is equal at the last
two positions. -/
theorem exists_snoc_snoc_eq {A : BraidGroup (n + 2)}
    (hA : toPerm A (Fin.last n).castSucc = Fin.last (n + 1)) {s : Fin (n + 2) → Bool}
    (hs : ∀ p, s (toPerm A p) = s p) : ∃ s₀ x, s = Fin.snoc (Fin.snoc s₀ x) x := by
  refine ⟨Fin.init (Fin.init s), s (Fin.last (n + 1)), ?_⟩
  have e : Fin.init s (Fin.last n) = s (Fin.last (n + 1)) := by
    rw [Fin.init, ← hA, hs]
  conv_rhs => rw [← e, Fin.snoc_init_self, e, Fin.snoc_init_self]

/-- The numbers at the kept positions are constant on the cycles of the kept strands. -/
theorem keepValues_apply_toPerm (A : BraidGroup n) {φ : Fin n → ℤ}
    (hφ : ∀ p, φ (toPerm A p) = φ p) {s : Fin n → Bool} (hs : ∀ p, s (toPerm A p) = s p)
    (y : Fin (keptCount s)) :
    keepValues φ s _ (toPerm (keepBraid (keptCount s) A s) y) =
      keepValues φ s (keptCount s) y := by
  obtain ⟨q, hq, e⟩ := exists_keptPlace_eq (s := keptSizes s)
    (fun q => by unfold keptSizes; cases s q <;> simp) rfl y
  have hy : (y : ℕ) = blockStart (keptSizes s) q := (congrArg Fin.val e).symm
  have hq' : s q = true := by cases h : s q <;> simp [keptSizes, h] at hq ⊢
  have hp : s (toPerm A q) = true := by rw [hs, hq']
  rw [keepValues_apply φ hq' y hy, keepValues_apply φ hp _
    (toPerm_keepBraid_apply A s rfl hp y (by rw [show s ∘ toPerm A = s from funext hs, hy])), hφ]

/-- The kept strands of the circle of a trade. -/
theorem keepBraid_tradeLoops (s : Fin n → Bool) (x : Bool)
    (h : keptCount (Fin.snoc (Fin.snoc (Fin.snoc s x) x) true : Fin (n + 3) → Bool) ≤ N) :
    keepBraid N (natGen (n + 3) (n + 1) ^ 2) (Fin.snoc (Fin.snoc (Fin.snoc s x) x) true) =
        (if x = true then natGen N (keptCount s + 1) ^ 2 else 1) ∧
      keepBraid N (lastLoop (n + 2) (Fin.last n).castSucc)
          (Fin.snoc (Fin.snoc (Fin.snoc s x) x) true) =
        if x = true then natGen N (keptCount s + 1) * natGen N (keptCount s) ^ 2 *
          (natGen N (keptCount s + 1))⁻¹ else 1 := by
  set S : Fin (n + 3) → Bool := Fin.snoc (Fin.snoc (Fin.snoc s x) x) true
  set S' : Fin (n + 3) → Bool := Fin.snoc (Fin.snoc (Fin.snoc s x) true) x
  have ht : S ∘ toPerm (natGen (n + 3) (n + 1)) = S' := snoc_snoc_comp_toPerm_natGen _ _ _
  have hs : S' ∘ toPerm (natGen (n + 3) n) = Fin.snoc (Fin.snoc (Fin.snoc s true) x) x := by
    rw [← inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega),
      snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
  have hs2 : (Fin.snoc (Fin.snoc (Fin.snoc s true) x) x : Fin (n + 3) → Bool) ∘
      toPerm (natGen (n + 3) n) = S' := by
    rw [← hs, comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, ← pow_two, toPerm_natGen_sq,
      Equiv.Perm.coe_one, comp_id]
  have ht2 : S' ∘ toPerm (natGen (n + 3) (n + 1)) = S := by
    rw [← ht, comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, ← pow_two, toPerm_natGen_sq,
      Equiv.Perm.coe_one, comp_id]
  have hS' : keptCount S' ≤ N := ht ▸ (keptCount_comp _ _).trans_le h
  have hS'' : keptCount (Fin.snoc (Fin.snoc (Fin.snoc s true) x) x : Fin (n + 3) → Bool) ≤ N :=
    hs ▸ (keptCount_comp _ _).trans_le hS'
  have hcs : keptCount (Fin.snoc s x : Fin (n + 1) → Bool) = keptCount s + cond x 1 0 :=
    keptCount_snoc s x
  have kt : keepBraid N (natGen (n + 3) (n + 1)) S =
      if x = true then natGen N (keptCount s + 1) else 1 := by
    rw [keepBraid_natGen_last _ _ _ h, hcs]
    cases x <;> simp
  have kt' : keepBraid N (natGen (n + 3) (n + 1)) S' =
      if x = true then natGen N (keptCount s + 1) else 1 := by
    rw [keepBraid_natGen_last _ _ _ hS', hcs]
    cases x <;> simp
  have hmid : ∀ (a b c : Bool),
      keptCount (Fin.snoc (Fin.snoc (Fin.snoc s a) b) c : Fin (n + 3) → Bool) ≤ N →
      keepBraid N (natGen (n + 3) n) (Fin.snoc (Fin.snoc (Fin.snoc s a) b) c) =
        if a = true ∧ b = true then natGen N (keptCount s) else 1 := fun a b c hc => by
    rw [keepBraid_natGen (show n < n + 3 - 1 by omega) _ hc]
    have hl : left (⟨n, by omega⟩ : Fin (n + 3 - 1)) = (Fin.last n).castSucc.castSucc :=
      Fin.ext rfl
    have hr : right (⟨n, by omega⟩ : Fin (n + 3 - 1)) = (Fin.last (n + 1)).castSucc := Fin.ext rfl
    rw [hl, hr, blockStart_snoc_castSucc, blockStart_snoc_castSucc, blockStart_snoc_last,
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨?_, ?_⟩
  · rw [pow_two, keepBraid_mul, ht, kt, kt']
    cases x <;> simp [pow_two]
  · rw [lastLoop_castSucc_last, keepBraid_mul, keepBraid_mul, ht, pow_two, keepBraid_mul, hs,
      map_mul, map_mul, Equiv.Perm.coe_mul, ← comp_assoc, ht, Equiv.Perm.coe_mul, ← comp_assoc,
      hs, hs2]
    have hinv := keepBraid_inv (N := N) (natGen (n + 3) (n + 1)) S
    rw [ht] at hinv
    rw [hinv, kt, hmid _ _ _ hS', hmid _ _ _ hS'']
    cases x <;> simp [pow_two]

/-- **Trading a negative self-crossing**, seen on the kept strands; the new one is kept. -/
theorem keepClass_selfCrossing_neg (A : BraidGroup (n + 2))
    (hA : toPerm A (Fin.last n).castSucc = Fin.last (n + 1)) (φ : Fin (n + 2) → ℤ)
    (hφ : ∀ p, φ (toPerm A p) = φ p) (s : Fin (n + 2) → Bool) (hs : ∀ p, s (toPerm A p) = s p) :
    keepClass (A * (natGen (n + 2) n ^ 2)⁻¹) φ s =
      keepClass (inclusion (n + 2).le_succ A *
        (lastLoop (n + 2) (Fin.last n).castSucc * (natGen (n + 3) (n + 1) ^ 2)⁻¹))
        (Fin.snoc φ (-1)) (Fin.snoc s true) := by
  obtain ⟨s₀, x, rfl⟩ := exists_snoc_snoc_eq hA hs
  set s := (Fin.snoc (Fin.snoc s₀ x) x : Fin (n + 2) → Bool) with hsdef
  have hAs : s ∘ toPerm A = s := funext hs
  have hinc : (Fin.snoc s true : Fin (n + 3) → Bool) ∘ toPerm (inclusion (n + 2).le_succ A) =
      Fin.snoc s true := by rw [snoc_comp_toPerm_inclusion, hAs]
  set k := keptCount s₀
  have hk0 : keptCount s = k + cond x 1 0 + cond x 1 0 := by
    rw [hsdef, keptCount_snoc, keptCount_snoc]
  have hk1 : keptCount (Fin.snoc s true : Fin (n + 3) → Bool) = keptCount s + 1 :=
    keptCount_snoc s true
  obtain ⟨htt, hL⟩ := keepBraid_tradeLoops (N := keptCount s + 1) s₀ x (by rw [← hsdef, hk1])
  rw [← hsdef] at htt hL
  have hpt : (Fin.snoc s true : Fin (n + 3) → Bool) ∘
      toPerm (lastLoop (n + 2) (Fin.last n).castSucc) = Fin.snoc s true := by
    rw [toPerm_lastLoop, Equiv.Perm.coe_one, comp_id]
  have htinv : keepBraid (keptCount s + 1) (natGen (n + 3) (n + 1) ^ 2)⁻¹ (Fin.snoc s true) =
      (if x = true then natGen (keptCount s + 1) (k + 1) ^ 2 else 1)⁻¹ := by
    rw [← htt]
    have h := keepBraid_inv (N := keptCount s + 1) (natGen (n + 3) (n + 1) ^ 2)
      (Fin.snoc s true : Fin (n + 3) → Bool)
    rwa [toPerm_natGen_sq, Equiv.Perm.coe_one, comp_id] at h
  have hsg : s ∘ toPerm (natGen (n + 2) n) = s := comp_toPerm_natGen_last _ (by simp [hsdef])
  have hsqinv : keepBraid (keptCount s) (natGen (n + 2) n ^ 2)⁻¹ s =
      (if x = true then natGen (keptCount s) k ^ 2 else 1)⁻¹ := by
    have h := keepBraid_inv (N := keptCount s) (natGen (n + 2) n ^ 2) s
    rw [toPerm_natGen_sq, Equiv.Perm.coe_one, comp_id] at h
    rw [h, pow_two, keepBraid_mul, hsg, hsdef, keepBraid_natGen_last _ _ _ (le_of_eq rfl)]
    cases x <;> simp [pow_two, k]
  rw [keepClass_eq _ φ rfl, keepClass_eq _ _ hk1, keepValues_snoc_true, keepBraid_mul, hAs,
    hsqinv, keepBraid_mul, hinc, keepBraid_inclusion (Nat.le_succ _) A rfl hk1.le,
    keepBraid_mul, hpt, hL, htinv]
  cases x
  · simp only [Bool.false_eq_true, if_false, inv_one, mul_one]
    exact (closureClass_inclusion _ _ (.inr rfl)).symm
  · simp only [if_true]
    simp only [cond_true] at hk0
    suffices key : ∀ m, m = k + 1 + 1 → ∀ (B : BraidGroup m) (ψ : Fin m → ℤ),
        (∀ y : Fin m, (y : ℕ) = k → (toPerm B y : ℕ) = k + 1) → (∀ y, ψ (toPerm B y) = ψ y) →
        closureClass (B * (natGen m k ^ 2)⁻¹) ψ = closureClass (inclusion m.le_succ B *
          (natGen (m + 1) (k + 1) * natGen (m + 1) k ^ 2 * (natGen (m + 1) (k + 1))⁻¹ *
            (natGen (m + 1) (k + 1) ^ 2)⁻¹)) (Fin.snoc ψ (-1)) by
      refine key _ hk0 _ _ (fun y hy => ?_) fun y => ?_
      · have h := toPerm_keepBraid_apply A s rfl (q := (Fin.last n).castSucc)
          (by rw [hA, hsdef, Fin.snoc_last]) y (by
            rw [hAs, hy, hsdef, blockStart_snoc_castSucc, blockStart_snoc_last])
        rw [h, hA, hsdef, blockStart_snoc_last, keptCount_snoc]
        rfl
      · exact keepValues_apply_toPerm A hφ hs y
    rintro m rfl B ψ hB hψ
    have hBl : toPerm B (Fin.last k).castSucc = Fin.last (k + 1) := Fin.ext (hB _ rfl)
    rw [closureClass_selfCrossing_neg B
      (hBl ▸ (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).symm) ψ hψ, lastLoop_castSucc_last]

/-- **Trading a positive self-crossing**, seen on the kept strands; the new one is kept. -/
theorem keepClass_selfCrossing (A : BraidGroup (n + 2))
    (hA : toPerm A (Fin.last n).castSucc = Fin.last (n + 1)) (φ : Fin (n + 2) → ℤ)
    (hφ : ∀ p, φ (toPerm A p) = φ p) (s : Fin (n + 2) → Bool) (hs : ∀ p, s (toPerm A p) = s p) :
    keepClass (A * natGen (n + 2) n ^ 2) φ s =
      keepClass (inclusion (n + 2).le_succ A *
        (natGen (n + 3) (n + 1) ^ 2 * (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹))
        (Fin.snoc φ 1) (Fin.snoc s true) := by
  obtain ⟨s₀, x, rfl⟩ := exists_snoc_snoc_eq hA hs
  set s := (Fin.snoc (Fin.snoc s₀ x) x : Fin (n + 2) → Bool) with hsdef
  have hAs : s ∘ toPerm A = s := funext hs
  have hinc : (Fin.snoc s true : Fin (n + 3) → Bool) ∘ toPerm (inclusion (n + 2).le_succ A) =
      Fin.snoc s true := by rw [snoc_comp_toPerm_inclusion, hAs]
  set k := keptCount s₀
  have hk0 : keptCount s = k + cond x 1 0 + cond x 1 0 := by
    rw [hsdef, keptCount_snoc, keptCount_snoc]
  have hk1 : keptCount (Fin.snoc s true : Fin (n + 3) → Bool) = keptCount s + 1 :=
    keptCount_snoc s true
  obtain ⟨htt, hL⟩ := keepBraid_tradeLoops (N := keptCount s + 1) s₀ x (by rw [← hsdef, hk1])
  rw [← hsdef] at htt hL
  have hpt : (Fin.snoc s true : Fin (n + 3) → Bool) ∘ toPerm (natGen (n + 3) (n + 1) ^ 2) =
      Fin.snoc s true := by rw [toPerm_natGen_sq, Equiv.Perm.coe_one, comp_id]
  have hLinv : keepBraid (keptCount s + 1) (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹
      (Fin.snoc s true) = (if x = true then natGen (keptCount s + 1) (k + 1) *
        natGen (keptCount s + 1) k ^ 2 * (natGen (keptCount s + 1) (k + 1))⁻¹ else 1)⁻¹ := by
    rw [← hL]
    have h := keepBraid_inv (N := keptCount s + 1) (lastLoop (n + 2) (Fin.last n).castSucc)
      (Fin.snoc s true : Fin (n + 3) → Bool)
    rwa [toPerm_lastLoop, Equiv.Perm.coe_one, comp_id] at h
  have hsg : s ∘ toPerm (natGen (n + 2) n) = s := comp_toPerm_natGen_last _ (by simp [hsdef])
  have hsq : keepBraid (keptCount s) (natGen (n + 2) n ^ 2) s =
      if x = true then natGen (keptCount s) k ^ 2 else 1 := by
    rw [pow_two, keepBraid_mul, hsg, hsdef, keepBraid_natGen_last _ _ _ (le_of_eq rfl)]
    cases x <;> simp [pow_two, k]
  rw [keepClass_eq _ φ rfl, keepClass_eq _ _ hk1, keepValues_snoc_true, keepBraid_mul, hAs,
    hsq, keepBraid_mul, hinc, keepBraid_inclusion (Nat.le_succ _) A rfl hk1.le,
    keepBraid_mul, hpt, htt, hLinv]
  cases x
  · simp only [Bool.false_eq_true, if_false, inv_one, mul_one]
    exact (closureClass_inclusion _ _ (.inl rfl)).symm
  · simp only [if_true]
    simp only [cond_true] at hk0
    suffices key : ∀ m, m = k + 1 + 1 → ∀ (B : BraidGroup m) (ψ : Fin m → ℤ),
        (∀ y : Fin m, (y : ℕ) = k → (toPerm B y : ℕ) = k + 1) → (∀ y, ψ (toPerm B y) = ψ y) →
        closureClass (B * natGen m k ^ 2) ψ = closureClass (inclusion m.le_succ B *
          (natGen (m + 1) (k + 1) ^ 2 * (natGen (m + 1) (k + 1) * natGen (m + 1) k ^ 2 *
            (natGen (m + 1) (k + 1))⁻¹)⁻¹)) (Fin.snoc ψ 1) by
      refine key _ hk0 _ _ (fun y hy => ?_) fun y => ?_
      · have h := toPerm_keepBraid_apply A s rfl (q := (Fin.last n).castSucc)
          (by rw [hA, hsdef, Fin.snoc_last]) y (by
            rw [hAs, hy, hsdef, blockStart_snoc_castSucc, blockStart_snoc_last])
        rw [h, hA, hsdef, blockStart_snoc_last, keptCount_snoc]
        rfl
      · exact keepValues_apply_toPerm A hφ hs y
    rintro m rfl B ψ hB hψ
    have hBl : toPerm B (Fin.last k).castSucc = Fin.last (k + 1) := Fin.ext (hB _ rfl)
    rw [closureClass_selfCrossing B
      (hBl ▸ (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).symm) ψ hψ, lastLoop_castSucc_last]

end Canon.BraidGroup

end
