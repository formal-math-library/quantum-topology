import Canon.Lemmas.Complexity.CircuitAcceptance.Defs
import Canon.Lemmas.Quantum.Register.Measure

/-!
# Soundness of the symbolic executor of instruction words

The symbolic executor `Complexity.CircuitAcceptance.srun` follows a word of pointer instructions
on a list of slots and records the gates that meet simulated qubits. This file proves that it
describes the circuit of the word: when the slots hold every simulated qubit exactly once
(`IsLayout`), the state `embed W S φ` of the register is sent by the circuit of the word to
`embed W S' φ'`, where `S'` is the final list of slots and `φ'` the state obtained from `φ` by the
recorded gates (`circuitMatrix_decodeFrom_mulVec_embed`).

The main statement is `Complexity.CircuitAcceptance.measureProb_srun`: if the symbolic run from
the slots "bits of the program, then the simulated qubits" ends with the simulated qubit `e` in
the first slot, then the probability that the circuit of the word, on the basis state of the
program, gives `1` at the first qubit is the probability that the recorded gates, on the all-zero
state of the simulated qubits, give `1` at the qubit `e`.
-/

namespace Complexity.CircuitAcceptance

open Quantum Quantum.Register Matrix

variable {N : ℕ}

/-! ### Circuits and placed permutation matrices -/

/-- The circuit of a list of steps applies its first step first. -/
theorem circuitMatrix_cons_mulVec (G : Fin N → Gate) (W : ℕ) (s : Fin N × ℕ)
    (c : List (Fin N × ℕ)) (v : (Fin W → Bool) → ℂ) :
    circuitMatrix G W (s :: c) *ᵥ v = circuitMatrix G W c *ᵥ (stepMatrix G W s *ᵥ v) := by
  change (circuitMatrix G W c * stepMatrix G W s) *ᵥ v = _
  rw [Matrix.mulVec_mulVec]

/-- The matrix of a permutation `e` of the bit strings of `k` qubits, placed on the qubits
`p, …, p + k - 1` of a register, sends a state `v` to the state whose amplitude at `x` is the
amplitude of `v` at the bit string obtained from `x` by applying `e⁻¹` to these `k` qubits. -/
theorem place_permMatrix_mulVec {k n p : ℕ} (e : Equiv.Perm (Fin k → Bool)) (h : p + k ≤ n)
    (v : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    (place (permMatrix e) n p h *ᵥ v) x = v (splice p x (e.symm (window h x))) := by
  rw [Matrix.mulVec, dotProduct]
  have key : ∀ y : Fin n → Bool, place (permMatrix e) n p h x y * v y =
      if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
        permMatrix e (window h x) (window h y) * v y else 0 := by
    intro y
    rw [place_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y _ => key y, sum_agree h x]
  simp only [window_splice, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm (window h x))]
  · simp
  · intro u _ hu
    rw [if_neg, zero_mul]
    intro h'
    apply hu
    rw [h', Equiv.symm_apply_apply]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-! ### Layouts -/

/-- A list of slots is a layout of a register of `W` qubits when it has `W` slots and every
simulated qubit is held by exactly one slot. -/
structure IsLayout {X : Type} (W : ℕ) (S : List (Slot X)) : Prop where
  /-- There is one slot for each qubit of the register. -/
  length_eq : S.length = W
  /-- Every simulated qubit is held by a slot. -/
  mem : ∀ e : X, Slot.coord e ∈ S
  /-- No simulated qubit is held by two slots. -/
  inj : ∀ (j k : ℕ) (e : X), S[j]? = some (.coord e) → S[k]? = some (.coord e) → j = k

/-- The bit string `x` shows the bits of the program at the slots that hold them. -/
def Shows {X : Type} {W : ℕ} (S : List (Slot X)) (x : Fin W → Bool) : Prop :=
  ∀ (k : ℕ) (b : Bool), S[k]? = some (.bit b) → bitAt x k = b

/-- The bits that the bit string `x` shows at the slots of the simulated qubits. -/
def readOff {X : Type} [DecidableEq X] {W : ℕ} (S : List (Slot X)) (x : Fin W → Bool) :
    X → Bool :=
  fun e => bitAt x (S.idxOf (.coord e))

open Classical in
/-- The amplitudes of the state `embed W S φ`. -/
theorem embed_apply {X : Type} [DecidableEq X] (W : ℕ) (S : List (Slot X))
    (φ : (X → Bool) → ℂ) (x : Fin W → Bool) :
    embed W S φ x = if Shows S x then φ (readOff S x) else 0 :=
  rfl

/-- The bit of a bit string at a place inside the register. -/
theorem bitAt_of_lt {W : ℕ} (x : Fin W → Bool) {k : ℕ} (h : k < W) : bitAt x k = x ⟨k, h⟩ := by
  rw [bitAt, dif_pos h]

/-- The bit of a bit string at a place beyond the register is `false`. -/
theorem bitAt_of_le {W : ℕ} (x : Fin W → Bool) {k : ℕ} (h : W ≤ k) : bitAt x k = false := by
  rw [bitAt, dif_neg (by omega)]

namespace IsLayout

variable {X : Type} [DecidableEq X] {W : ℕ} {S : List (Slot X)}

/-- The slot at the index of a simulated qubit holds it. -/
theorem getElem?_idxOf (hS : IsLayout W S) (e : X) :
    S[S.idxOf (Slot.coord e)]? = some (.coord e) :=
  List.getElem?_idxOf (hS.mem e)

/-- The index of a simulated qubit is the place of the slot that holds it. -/
theorem idxOf_eq (hS : IsLayout W S) {k : ℕ} {e : X} (h : S[k]? = some (.coord e)) :
    S.idxOf (Slot.coord e) = k :=
  hS.inj _ _ e (hS.getElem?_idxOf e) h

omit [DecidableEq X] in
/-- A slot of a layout lies inside the register. -/
theorem lt_of_getElem? (hS : IsLayout W S) {k : ℕ} {a : Slot X} (h : S[k]? = some a) : k < W := by
  rw [← hS.length_eq]
  exact (List.getElem?_eq_some_iff.1 h).1

/-- What a bit string shows at the slot that holds the simulated qubit `e`. -/
theorem readOff_eq (hS : IsLayout W S) {k : ℕ} {e : X} (h : S[k]? = some (.coord e))
    (x : Fin W → Bool) : readOff S x e = bitAt x k := by
  rw [readOff, hS.idxOf_eq h]

/-- Exchanging two slots of a layout gives a layout. -/
theorem of_swap (hS : IsLayout W S) {S' : List (Slot X)} (hlen : S'.length = W) (i j : ℕ)
    (h : ∀ k, S'[k]? = S[Equiv.swap i j k]?) : IsLayout W S' := by
  refine ⟨hlen, fun e => ?_, fun a b e ha hb => ?_⟩
  · rw [List.mem_iff_getElem?]
    refine ⟨Equiv.swap i j (S.idxOf (Slot.coord e)), ?_⟩
    rw [h, Equiv.swap_apply_self]
    exact hS.getElem?_idxOf e
  · rw [h] at ha hb
    exact (Equiv.swap i j).injective (hS.inj _ _ e ha hb)

end IsLayout

/-- Exchanging the slots `i` and `j` of a layout and the bits `i` and `j` of a bit string does
not change the amplitude. -/
theorem embed_swap {X : Type} [DecidableEq X] {W : ℕ} {S S' : List (Slot X)}
    (hS : IsLayout W S) (hS' : IsLayout W S') (i j : ℕ)
    (h : ∀ k, S'[k]? = S[Equiv.swap i j k]?) (x x' : Fin W → Bool)
    (hx : ∀ k, bitAt x' k = bitAt x (Equiv.swap i j k)) (φ : (X → Bool) → ℂ) :
    embed W S φ x' = embed W S' φ x := by
  have hshow : Shows S x' ↔ Shows S' x := by
    constructor
    · intro hs k b hk
      rw [h] at hk
      have := hs _ b hk
      rwa [hx, Equiv.swap_apply_self] at this
    · intro hs k b hk
      have hk' : S'[Equiv.swap i j k]? = some (.bit b) := by
        rw [h, Equiv.swap_apply_self]
        exact hk
      rw [hx]
      exact hs _ b hk'
  have hread : readOff S x' = readOff S' x := by
    funext e
    have hk' : S'[Equiv.swap i j (S.idxOf (Slot.coord e))]? = some (.coord e) := by
      rw [h, Equiv.swap_apply_self]
      exact hS.getElem?_idxOf e
    rw [hS'.readOff_eq hk', readOff, hx]
  rw [embed_apply, embed_apply, hread]
  by_cases hs : Shows S x'
  · rw [if_pos hs, if_pos (hshow.1 hs)]
  · rw [if_neg hs, if_neg (mt hshow.2 hs)]

/-- The slots of a list in which the entries at the places `i` and `j` have been exchanged. -/
theorem getElem?_set_set {α : Type} (S : List α) (i j : ℕ) (a b : α) (hi : S[i]? = some a)
    (hj : S[j]? = some b) (k : ℕ) : ((S.set i b).set j a)[k]? = S[Equiv.swap i j k]? := by
  have hil : i < S.length := (List.getElem?_eq_some_iff.1 hi).1
  have hjl : j < S.length := (List.getElem?_eq_some_iff.1 hj).1
  rw [List.getElem?_set, List.getElem?_set, List.length_set]
  by_cases hkj : j = k
  · subst hkj
    rw [if_pos rfl, if_pos hjl, Equiv.swap_apply_right, hi]
  · rw [if_neg hkj]
    by_cases hki : i = k
    · subst hki
      rw [if_pos rfl, if_pos hil, Equiv.swap_apply_left, hj]
    · rw [if_neg hki, Equiv.swap_apply_of_ne_of_ne (Ne.symm hki) (Ne.symm hkj)]

/-! ### One step -/

section Step

variable {X : Type} [DecidableEq X] {W : ℕ}

/-- The bits of a bit string in which the bits of the places `p` and `p + 1` have been
exchanged by a placed SWAP. -/
theorem bitAt_splice_swapPerm {p : ℕ} (h : p + 2 ≤ W) (x : Fin W → Bool) (k : ℕ) :
    bitAt (splice p x (swapPerm.symm (window h x))) k = bitAt x (Equiv.swap p (p + 1) k) := by
  have hsymm : swapPerm.symm (window h x) = fun i => window h x (Equiv.swap 0 1 i) := rfl
  by_cases hk : k < W
  · by_cases hkp : k = p
    · subst hkp
      rw [Equiv.swap_apply_left, bitAt_of_lt _ hk, bitAt_of_lt _ (by omega), splice,
        dif_pos ⟨le_rfl, show k < k + 2 by omega⟩, hsymm]
      simp only [Nat.sub_self, window]
      rfl
    · by_cases hkp1 : k = p + 1
      · subst hkp1
        rw [Equiv.swap_apply_right, bitAt_of_lt _ hk, bitAt_of_lt _ (by omega), splice,
          dif_pos ⟨show p ≤ p + 1 by omega, show p + 1 < p + 2 by omega⟩, hsymm]
        simp only [Nat.add_sub_cancel_left, window]
        rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hkp hkp1, bitAt_of_lt _ hk, bitAt_of_lt _ hk,
          splice_agree]
        change k < p ∨ p + 2 ≤ k
        omega
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), bitAt_of_le _ (by omega),
      bitAt_of_le _ (by omega)]

/-- The bits of a spliced bit string at the spliced places. -/
theorem bitAt_splice_add {k n p : ℕ} (h : p + k ≤ n) (x : Fin n → Bool) (u : Fin k → Bool)
    (j : Fin k) : bitAt (splice p x u) (p + j) = u j := by
  have hj := j.isLt
  rw [bitAt_of_lt _ (by omega), splice,
    dif_pos ⟨show p ≤ p + (j : ℕ) by omega, show p + (j : ℕ) < p + k by omega⟩]
  congr 1
  ext
  simp

/-- The bits of a spliced bit string at the other places. -/
theorem bitAt_splice_of_not {k n p : ℕ} (x : Fin n → Bool) (u : Fin k → Bool) {i : ℕ}
    (hi : i < p ∨ p + k ≤ i) : bitAt (splice p x u) i = bitAt x i := by
  by_cases hin : i < n
  · rw [bitAt_of_lt _ hin, bitAt_of_lt _ hin, splice_agree]
    exact hi
  · rw [bitAt_of_le _ (by omega), bitAt_of_le _ (by omega)]

/-- The bits of the restriction of a bit string to some qubits. -/
theorem window_eq_bitAt {k n p : ℕ} (h : p + k ≤ n) (x : Fin n → Bool) (j : Fin k) :
    window h x j = bitAt x (p + j) :=
  (bitAt_of_lt x _).symm

/-- The bits of a bit string to which a placed FREDKIN has been applied: the bits of the places
`p + 1` and `p + 2` are exchanged when the bit of the place `p` is set. -/
theorem bitAt_splice_fredkinPerm {p : ℕ} (h : p + 3 ≤ W) (x : Fin W → Bool) (k : ℕ) :
    bitAt (splice p x (fredkinPerm.symm (window h x))) k =
      if bitAt x p then bitAt x (Equiv.swap (p + 1) (p + 2) k) else bitAt x k := by
  have hsymm : ∀ i : Fin 3, fredkinPerm.symm (window h x) i =
      if window h x 0 then window h x (Equiv.swap 1 2 i) else window h x i := fun _ => rfl
  have h0 : window h x 0 = bitAt x p := window_eq_bitAt h x 0
  have h1 : window h x 1 = bitAt x (p + 1) := window_eq_bitAt h x 1
  have h2 : window h x 2 = bitAt x (p + 2) := window_eq_bitAt h x 2
  by_cases hk : k < p ∨ p + 3 ≤ k
  · rw [bitAt_splice_of_not x _ hk, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ite_self]
  · obtain rfl | rfl | rfl : k = p ∨ k = p + 1 ∨ k = p + 2 := by omega
    · have := bitAt_splice_add h x (fredkinPerm.symm (window h x)) 0
      rw [Fin.val_zero, Nat.add_zero] at this
      rw [this, hsymm, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), ite_self, h0,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ite_self]
    · have := bitAt_splice_add h x (fredkinPerm.symm (window h x)) 1
      rw [Fin.val_one] at this
      rw [this, hsymm, Equiv.swap_apply_left, h0, h1, h2, Equiv.swap_apply_left]
    · have := bitAt_splice_add h x (fredkinPerm.symm (window h x)) 2
      rw [Fin.val_two] at this
      rw [this, hsymm, Equiv.swap_apply_right, h0, h1, h2, Equiv.swap_apply_right]

/-- A placed SWAP exchanges the two slots at its place. -/
theorem place_swapPerm_mulVec_embed {S : List (Slot X)} (hS : IsLayout W S) {p : ℕ}
    {a b : Slot X} (ha : S[p]? = some a) (hb : S[p + 1]? = some b) (h : p + 2 ≤ W)
    (φ : (X → Bool) → ℂ) :
    IsLayout W ((S.set p b).set (p + 1) a) ∧
      place (permMatrix swapPerm) W p h *ᵥ embed W S φ =
        embed W ((S.set p b).set (p + 1) a) φ := by
  have hget := getElem?_set_set S p (p + 1) a b ha hb
  have hS' : IsLayout W ((S.set p b).set (p + 1) a) :=
    hS.of_swap (by simp [hS.length_eq]) p (p + 1) hget
  refine ⟨hS', ?_⟩
  funext x
  rw [place_permMatrix_mulVec]
  exact embed_swap hS hS' p (p + 1) hget x _ (bitAt_splice_swapPerm h x) φ

/-- A placed FREDKIN whose control slot holds the bit `c` of the program exchanges the two next
slots when `c` is set, and does nothing otherwise. -/
theorem place_fredkinPerm_mulVec_embed {S : List (Slot X)} (hS : IsLayout W S) {p : ℕ}
    {c : Bool} {a b : Slot X} (hc : S[p]? = some (.bit c)) (ha : S[p + 1]? = some a)
    (hb : S[p + 2]? = some b) (h : p + 3 ≤ W) (φ : (X → Bool) → ℂ) :
    IsLayout W (if c then (S.set (p + 1) b).set (p + 2) a else S) ∧
      place (permMatrix fredkinPerm) W p h *ᵥ embed W S φ =
        embed W (if c then (S.set (p + 1) b).set (p + 2) a else S) φ := by
  cases c
  · refine ⟨hS, ?_⟩
    funext x
    rw [place_permMatrix_mulVec]
    show embed W S φ _ = embed W S φ x
    by_cases hxp : bitAt x p = true
    · rw [embed_apply, embed_apply, if_neg, if_neg]
      · intro hs
        have := hs p false hc
        rw [hxp] at this
        cases this
      · intro hs
        have := hs p false hc
        rw [bitAt_splice_fredkinPerm, if_pos hxp,
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hxp] at this
        cases this
    · have hx' : splice p x (fredkinPerm.symm (window h x)) = x := by
        funext i
        have := bitAt_splice_fredkinPerm h x i
        rwa [if_neg hxp, bitAt_of_lt _ i.isLt, bitAt_of_lt _ i.isLt] at this
      rw [hx']
  · have hget := getElem?_set_set S (p + 1) (p + 2) a b ha hb
    have hS' : IsLayout W ((S.set (p + 1) b).set (p + 2) a) :=
      hS.of_swap (by simp [hS.length_eq]) (p + 1) (p + 2) hget
    refine ⟨hS', ?_⟩
    funext x
    rw [place_permMatrix_mulVec]
    show embed W S φ _ = embed W ((S.set (p + 1) b).set (p + 2) a) φ x
    by_cases hxp : bitAt x p = true
    · exact embed_swap hS hS' (p + 1) (p + 2) hget x _
        (fun k => by rw [bitAt_splice_fredkinPerm, if_pos hxp]) φ
    · have hc' : ((S.set (p + 1) b).set (p + 2) a)[p]? = some (.bit true) := by
        rw [hget, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact hc
      rw [embed_apply, embed_apply, if_neg, if_neg]
      · intro hs
        exact hxp (hs p true hc')
      · intro hs
        have := hs p true hc
        rw [bitAt_splice_fredkinPerm, if_neg hxp] at this
        exact hxp this

omit [DecidableEq X] in
open Classical in
/-- The entries of the matrix `opAt g ι`. -/
theorem opAt_apply {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (ι : Fin k → X)
    (x y : X → Bool) :
    opAt g ι x y =
      if ∀ e : X, (∀ m, ι m ≠ e) → x e = y e then g (fun m => x (ι m)) (fun m => y (ι m))
      else 0 :=
  rfl

/-- A matrix placed on qubits whose slots hold the simulated qubits `ι 0, …, ι (k - 1)` acts on
the state of the simulated qubits, at these qubits. -/
theorem place_mulVec_embed [Fintype X] {S : List (Slot X)} (hS : IsLayout W S) {k : ℕ}
    (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) {p : ℕ} (h : p + k ≤ W) (ι : Fin k → X)
    (hι : ∀ m : Fin k, S[p + m]? = some (.coord (ι m))) (φ : (X → Bool) → ℂ) :
    place g W p h *ᵥ embed W S φ = embed W S (opAt g ι *ᵥ φ) := by
  funext x
  have hshow : ∀ u : Fin k → Bool, Shows S (splice p x u) ↔ Shows S x := by
    intro u
    have key : ∀ (i : ℕ) (b : Bool), S[i]? = some (.bit b) →
        bitAt (splice p x u) i = bitAt x i := by
      intro i b hi
      apply bitAt_splice_of_not
      by_contra hcon
      have hlt : i - p < k := by omega
      have h1 := hι ⟨i - p, hlt⟩
      rw [show p + ((⟨i - p, hlt⟩ : Fin k) : ℕ) = i from by
        show p + (i - p) = i
        omega, hi] at h1
      cases h1
    exact ⟨fun hs i b hi => (key i b hi).symm.trans (hs i b hi),
      fun hs i b hi => (key i b hi).trans (hs i b hi)⟩
  have hin : ∀ (u : Fin k → Bool) (m : Fin k), readOff S (splice p x u) (ι m) = u m := by
    intro u m
    rw [hS.readOff_eq (hι m), bitAt_splice_add h]
  have hout : ∀ (u : Fin k → Bool) (e : X), (∀ m, ι m ≠ e) →
      readOff S (splice p x u) e = readOff S x e := by
    intro u e he
    rw [readOff, readOff]
    apply bitAt_splice_of_not
    by_contra hcon
    have hlt : S.idxOf (Slot.coord e) - p < k := by omega
    have h1 := hι ⟨_, hlt⟩
    rw [show p + ((⟨S.idxOf (Slot.coord e) - p, hlt⟩ : Fin k) : ℕ) = S.idxOf (Slot.coord e) from by
      show p + (S.idxOf (Slot.coord e) - p) = S.idxOf (Slot.coord e)
      omega, hS.getElem?_idxOf e] at h1
    injection h1 with h1
    injection h1 with h1
    exact he _ h1.symm
  have hwin : (fun m => readOff S x (ι m)) = window h x := by
    funext m
    rw [hS.readOff_eq (hι m), window_eq_bitAt]
  rw [Matrix.mulVec, dotProduct]
  have key : ∀ y : Fin W → Bool, place g W p h x y * embed W S φ y =
      if ∀ i : Fin W, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
        g (window h x) (window h y) * embed W S φ y else 0 := by
    intro y
    rw [place_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun y _ => key y, sum_agree h x]
  simp only [window_splice]
  rw [embed_apply]
  by_cases hs : Shows S x
  · rw [if_pos hs, Matrix.mulVec, dotProduct]
    have lhs : ∀ u : Fin k → Bool, embed W S φ (splice p x u) = φ (readOff S (splice p x u)) :=
      fun u => by rw [embed_apply, if_pos ((hshow u).2 hs)]
    simp only [lhs, opAt_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter, hwin]
    symm
    have hinv : ∀ z : X → Bool, (∀ e : X, (∀ m, ι m ≠ e) → readOff S x e = z e) →
        readOff S (splice p x fun m => z (ι m)) = z := by
      intro z hz
      funext e
      by_cases he : ∃ m, ι m = e
      · obtain ⟨m, rfl⟩ := he
        exact hin _ m
      · rw [hout _ e (not_exists.1 he)]
        exact hz e (not_exists.1 he)
    refine Finset.sum_bij' (fun z _ => fun m => z (ι m))
      (fun u _ => readOff S (splice p x u)) ?_ ?_ ?_ ?_ ?_
    · intro z _
      exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      exact (hout u e he).symm
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hinv z hz
    · intro u _
      funext m
      exact hin u m
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hinv z hz]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [embed_apply, if_neg (mt (hshow u).1 hs), mul_zero]

/-- The matrix of a step of a circuit whose gate fits into the register. -/
theorem stepMatrix_eq_place (G : Fin N → Gate) (i : Fin N) (p : ℕ) {k : ℕ}
    {U : Matrix.unitaryGroup (Fin k → Bool) ℂ} (hG : G i = ⟨k, U⟩) (h : p + k ≤ W) :
    stepMatrix G W (i, p) = place U.1 W p h := by
  have key : ∀ g : Gate, g = ⟨k, U⟩ →
      (if h' : p + g.1 ≤ W then placeGate g.2.1 W p h' else 1) = place U.1 W p h := by
    rintro g rfl
    rw [dif_pos h]
    rfl
  exact key _ hG

/-- A recorded gate acts after the gates recorded before it. -/
theorem applyTrace_append_singleton [Fintype X] (G : Fin N → Gate)
    (t : List (Fin N × X × X × X)) (s : Fin N × X × X × X) (φ : (X → Bool) → ℂ) :
    applyTrace G (t ++ [s]) φ = applyEntry G s (applyTrace G t φ) := by
  rw [applyTrace, List.foldl_append]
  rfl

/-- One instruction: the circuit of a word that begins with the instruction `ins` sends the
state described by a symbolic state `s` to the image, under the circuit of the rest of the
word, of the state described by the symbolic state after `ins`. -/
theorem sstep_sound [Fintype X] (G : Fin N → Gate) {iS iF : Fin N} (hS : G iS = swapGate)
    (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3) (φ₀ : (X → Bool) → ℂ) (ins : Instr N)
    (s s₁ : SymState N X) (hs : IsLayout W s.slots) (h : sstep ins s = some s₁)
    (w : List (Instr N)) :
    IsLayout W s₁.slots ∧
      circuitMatrix G W (decodeFrom iS iF s.pos (ins :: w)) *ᵥ
          embed W s.slots (applyTrace G s.log φ₀) =
        circuitMatrix G W (decodeFrom iS iF s₁.pos w) *ᵥ
          embed W s₁.slots (applyTrace G s₁.log φ₀) := by
  cases ins with
  | inc =>
    simp only [sstep, Option.some.injEq] at h
    subst h
    exact ⟨hs, rfl⟩
  | dec =>
    simp only [sstep] at h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hs, rfl⟩
  | sw =>
    cases ha : s.slots[s.pos]? with
    | none => simp [sstep, ha] at h
    | some a =>
      cases hb : s.slots[s.pos + 1]? with
      | none => simp [sstep, ha, hb] at h
      | some b =>
        simp only [sstep, ha, hb, Option.some.injEq] at h
        subst h
        have hW : s.pos + 2 ≤ W := hs.lt_of_getElem? hb
        obtain ⟨hs', hmul⟩ := place_swapPerm_mulVec_embed hs ha hb hW (applyTrace G s.log φ₀)
        refine ⟨hs', ?_⟩
        show circuitMatrix G W ((iS, s.pos) :: decodeFrom iS iF s.pos w) *ᵥ _ = _
        rw [circuitMatrix_cons_mulVec, stepMatrix_eq_place G iS s.pos hS hW]
        exact congrArg _ hmul
  | fr =>
    cases hc : s.slots[s.pos]? with
    | none => simp [sstep, hc] at h
    | some c' =>
      cases c' with
      | coord e => simp [sstep, hc] at h
      | bit c =>
        cases ha : s.slots[s.pos + 1]? with
        | none => simp [sstep, hc, ha] at h
        | some a =>
          cases hb : s.slots[s.pos + 2]? with
          | none => simp [sstep, hc, ha, hb] at h
          | some b =>
            simp only [sstep, hc, ha, hb, Option.some.injEq] at h
            have hW : s.pos + 3 ≤ W := hs.lt_of_getElem? hb
            obtain ⟨hs', hmul⟩ :=
              place_fredkinPerm_mulVec_embed hs hc ha hb hW (applyTrace G s.log φ₀)
            have hstep : stepMatrix G W (iF, s.pos) *ᵥ embed W s.slots (applyTrace G s.log φ₀) =
                embed W (if c then (s.slots.set (s.pos + 1) b).set (s.pos + 2) a else s.slots)
                  (applyTrace G s.log φ₀) := by
              rw [stepMatrix_eq_place G iF s.pos hF hW]
              exact hmul
            subst h
            cases c
            · refine ⟨hs', ?_⟩
              show circuitMatrix G W ((iF, s.pos) :: decodeFrom iS iF s.pos w) *ᵥ _ = _
              rw [circuitMatrix_cons_mulVec, hstep]
              rfl
            · refine ⟨hs', ?_⟩
              show circuitMatrix G W ((iF, s.pos) :: decodeFrom iS iF s.pos w) *ᵥ _ = _
              rw [circuitMatrix_cons_mulVec, hstep]
              rfl
  | gate i =>
    cases h0 : s.slots[s.pos]? with
    | none => simp [sstep, h0] at h
    | some c₀ =>
      cases c₀ with
      | bit c => simp [sstep, h0] at h
      | coord e₀ =>
        cases h1 : s.slots[s.pos + 1]? with
        | none => simp [sstep, h0, h1] at h
        | some c₁ =>
          cases c₁ with
          | bit c => simp [sstep, h0, h1] at h
          | coord e₁ =>
            cases h2 : s.slots[s.pos + 2]? with
            | none => simp [sstep, h0, h1, h2] at h
            | some c₂ =>
              cases c₂ with
              | bit c => simp [sstep, h0, h1, h2] at h
              | coord e₂ =>
                simp only [sstep, h0, h1, h2, Option.some.injEq] at h
                subst h
                have hW : s.pos + 3 ≤ W := hs.lt_of_getElem? h2
                have h3i := h3 i
                have hk : s.pos + (G i).1 ≤ W := by omega
                have hι : ∀ m : Fin (G i).1,
                    s.slots[s.pos + m]? = some (.coord (pick (e₀, e₁, e₂) m)) := by
                  intro m
                  have hm := m.isLt
                  obtain hm0 | hm1 | hm2 : (m : ℕ) = 0 ∨ (m : ℕ) = 1 ∨ (m : ℕ) = 2 := by omega
                  · rw [hm0]
                    exact h0
                  · rw [hm1]
                    exact h1
                  · rw [hm2]
                    exact h2
                refine ⟨hs, ?_⟩
                show circuitMatrix G W ((i, s.pos) :: decodeFrom iS iF s.pos w) *ᵥ _ =
                  circuitMatrix G W (decodeFrom iS iF s.pos w) *ᵥ
                    embed W s.slots (applyTrace G (s.log ++ [(i, e₀, e₁, e₂)]) φ₀)
                rw [circuitMatrix_cons_mulVec, stepMatrix_eq_place G i s.pos rfl hk,
                  applyTrace_append_singleton,
                  place_mulVec_embed hs _ hk (fun m => pick (e₀, e₁, e₂) m) hι]
                rfl

/-- The circuit of a word of instructions sends the state described by a symbolic state to the
state described by the symbolic state at the end of the symbolic run of the word. -/
theorem circuitMatrix_decodeFrom_mulVec_embed [Fintype X] (G : Fin N → Gate) {iS iF : Fin N}
    (hS : G iS = swapGate) (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3)
    (φ₀ : (X → Bool) → ℂ) (w : List (Instr N)) :
    ∀ s s' : SymState N X, IsLayout W s.slots → srun w s = some s' →
      IsLayout W s'.slots ∧
        circuitMatrix G W (decodeFrom iS iF s.pos w) *ᵥ
            embed W s.slots (applyTrace G s.log φ₀) =
          embed W s'.slots (applyTrace G s'.log φ₀) := by
  induction w with
  | nil =>
    intro s s' hs h
    have hss : s = s' := by simpa [srun] using h
    subst hss
    exact ⟨hs, Matrix.one_mulVec _⟩
  | cons ins w ih =>
    intro s s' hs h
    have h' : ∃ s₁, sstep ins s = some s₁ ∧ srun w s₁ = some s' := by
      simpa [srun, List.foldlM_cons, Option.bind_eq_some_iff] using h
    obtain ⟨s₁, h₁, h₂⟩ := h'
    obtain ⟨hs₁, hstep⟩ := sstep_sound G hS hF h3 φ₀ ins s s₁ hs h₁ w
    obtain ⟨hs', hrun⟩ := ih s₁ s' hs₁ h₂
    exact ⟨hs', hstep.trans hrun⟩

end Step

/-! ### Bit strings of a layout -/

section Assemble

variable {X : Type} [DecidableEq X] {W : ℕ} {S : List (Slot X)}

/-- The bit string that shows the bits of the program at their slots and the bits `z` at the
slots of the simulated qubits. -/
def assemble {X : Type} {W : ℕ} (S : List (Slot X)) (z : X → Bool) : Fin W → Bool :=
  fun i =>
    match S[(i : ℕ)]? with
    | some (.bit b) => b
    | some (.coord e) => z e
    | none => false

omit [DecidableEq X] in
/-- The assembled bit string at a slot that holds a bit of the program. -/
theorem IsLayout.bitAt_assemble_bit (hS : IsLayout W S) (z : X → Bool) {k : ℕ} {b : Bool}
    (h : S[k]? = some (.bit b)) : bitAt (assemble S z : Fin W → Bool) k = b := by
  rw [bitAt_of_lt _ (hS.lt_of_getElem? h)]
  simp only [assemble, h]

omit [DecidableEq X] in
/-- The assembled bit string at a slot that holds a simulated qubit. -/
theorem IsLayout.bitAt_assemble_coord (hS : IsLayout W S) (z : X → Bool) {k : ℕ} {e : X}
    (h : S[k]? = some (.coord e)) : bitAt (assemble S z : Fin W → Bool) k = z e := by
  rw [bitAt_of_lt _ (hS.lt_of_getElem? h)]
  simp only [assemble, h]

/-- The assembled bit string shows the bits `z` at the slots of the simulated qubits. -/
theorem IsLayout.readOff_assemble (hS : IsLayout W S) (z : X → Bool) :
    readOff S (assemble S z : Fin W → Bool) = z := by
  funext e
  exact hS.bitAt_assemble_coord z (hS.getElem?_idxOf e)

/-- A bit string that shows the bits of the program is assembled from the bits that it shows at
the slots of the simulated qubits. -/
theorem IsLayout.assemble_readOff (hS : IsLayout W S) {y : Fin W → Bool} (hy : Shows S y) :
    assemble S (readOff S y) = y := by
  funext i
  have hi : (i : ℕ) < S.length := by
    rw [hS.length_eq]
    exact i.isLt
  cases h : S[(i : ℕ)]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at h
    omega
  | some a =>
    cases a with
    | bit b =>
      rw [← bitAt_of_lt (assemble S (readOff S y)) i.isLt, hS.bitAt_assemble_bit _ h,
        ← hy _ b h, bitAt_of_lt _ i.isLt]
    | coord e =>
      rw [← bitAt_of_lt (assemble S (readOff S y)) i.isLt, hS.bitAt_assemble_coord _ h,
        hS.readOff_eq h, bitAt_of_lt _ i.isLt]

open Classical in
/-- A sum over the bit strings of the register that show the bits of the program is a sum over
the bit strings of the simulated qubits. -/
theorem IsLayout.sum_shows {M : Type*} [AddCommMonoid M] [Fintype X] (hS : IsLayout W S)
    (F : (X → Bool) → M) :
    (∑ y : Fin W → Bool, if Shows S y then F (readOff S y) else 0) = ∑ z : X → Bool, F z := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => readOff S y) (fun z _ => assemble S z) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_univ _
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro k b hk
    exact hS.bitAt_assemble_bit z hk
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hS.assemble_readOff hy
  · intro z _
    exact hS.readOff_assemble z
  · intro y _
    rfl

/-- The state of the register described by a basis state of the simulated qubits is a basis
state. -/
theorem IsLayout.embed_single [Fintype X] (hS : IsLayout W S) (z : X → Bool) :
    embed W S (Pi.single z 1) = Pi.single (assemble S z) 1 := by
  funext y
  rw [embed_apply]
  by_cases hy : y = assemble S z
  · subst hy
    have hsh : Shows S (assemble S z : Fin W → Bool) := fun k b hk => hS.bitAt_assemble_bit z hk
    rw [if_pos hsh, hS.readOff_assemble, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hy]
    by_cases hs : Shows S y
    · rw [if_pos hs, Pi.single_eq_of_ne]
      intro hz
      exact hy (by rw [← hz, hS.assemble_readOff hs])
    · rw [if_neg hs]

omit [DecidableEq X] in
/-- The slots "bits of the program, then the simulated qubits" form a layout. -/
theorem isLayout_append (bits : List Bool) (cs : List X) (hcs : cs.Nodup) (hall : ∀ e, e ∈ cs) :
    IsLayout (bits.length + cs.length) (bits.map Slot.bit ++ cs.map Slot.coord) := by
  have key : ∀ (i : ℕ) (e : X), (bits.map Slot.bit ++ cs.map Slot.coord)[i]? = some (.coord e) →
      bits.length ≤ i ∧ cs[i - bits.length]? = some e := by
    intro i e hi
    by_cases hlt : i < bits.length
    · rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map] at hi
      cases hb : bits[i]? with
      | none => simp [hb] at hi
      | some b => simp [hb] at hi
    · rw [List.getElem?_append_right (by simpa using hlt), List.getElem?_map,
        List.length_map] at hi
      refine ⟨by omega, ?_⟩
      cases hc : cs[i - bits.length]? with
      | none => simp [hc] at hi
      | some c =>
        rw [hc] at hi
        simp only [Option.map_some, Option.some.injEq, Slot.coord.injEq] at hi
        rw [hi]
  refine ⟨by simp, fun e => ?_, fun j k e hj hk => ?_⟩
  · exact List.mem_append_right _ (List.mem_map_of_mem (hall e))
  · obtain ⟨hj1, hj2⟩ := key j e hj
    obtain ⟨hk1, hk2⟩ := key k e hk
    have hlt : j - bits.length < cs.length := (List.getElem?_eq_some_iff.1 hj2).1
    have := (List.getElem?_inj hlt hcs).1 (hj2.trans hk2.symm)
    omega

omit [DecidableEq X] in
/-- The bit string assembled from the all-zero state of the simulated qubits, for the slots
"bits of the program, then the simulated qubits", is the program followed by zeros. -/
theorem assemble_append (bits : List Bool) (cs : List X) :
    (assemble (bits.map Slot.bit ++ cs.map Slot.coord) (fun _ => false) :
        Fin (bits.length + cs.length) → Bool) =
      fun i : Fin (bits.length + cs.length) => bits.getD (i : ℕ) false := by
  funext i
  simp only [assemble]
  by_cases hlt : (i : ℕ) < bits.length
  · rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map,
      List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]
    rfl
  · rw [List.getElem?_append_right (by simpa using hlt), List.getElem?_map,
      List.getD_eq_default _ _ (by omega)]
    cases cs[(i : ℕ) - (bits.map Slot.bit).length]? <;> rfl

end Assemble

/-! ### The main statement -/

/-- Soundness of the symbolic executor. Let `G` be a gate set with the SWAP gate at the index
`iS` and the FREDKIN gate at the index `iF`, all of whose gates have at most three qubits.
Suppose that the symbolic run of the word `w`, from the pointer `0` and the slots "the bits
`bits`, then the simulated qubits in the order `cs`", ends with the simulated qubit `e` in the
first slot and the recorded gates `t`. Then the circuit of `w`, on the basis state that shows
`bits` followed by zeros, gives `1` at the first qubit with the probability that the recorded
gates, on the all-zero state of the simulated qubits, give `1` at the qubit `e`. -/
theorem measureProb_srun (G : Fin N → Gate) {iS iF : Fin N} (hS : G iS = swapGate)
    (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3) {X : Type} [Fintype X] [DecidableEq X]
    (bits : List Bool) (cs : List X) (hcs : cs.Nodup) (hall : ∀ e, e ∈ cs) (w : List (Instr N))
    (p' : ℕ) (e : X) (S' : List (Slot X)) (t : List (Fin N × X × X × X))
    (hrun : srun w ⟨0, bits.map .bit ++ cs.map .coord, []⟩ = some ⟨p', .coord e :: S', t⟩) :
    measureProb (circuitMatrix G (bits.length + cs.length) (decodeFrom iS iF 0 w))
        (fun i => bits.getD i false) {y | (List.ofFn y).take 1 = [true]} =
      ∑ z : X → Bool,
        if z e then Complex.normSq (applyTrace G t (Pi.single (fun _ => false) 1) z) else 0 := by
  classical
  have hS₀ := isLayout_append bits cs hcs hall
  obtain ⟨hS₁, hmul⟩ := circuitMatrix_decodeFrom_mulVec_embed G hS hF h3
    (Pi.single (fun _ => false) 1) w _ _ hS₀ hrun
  change circuitMatrix G (bits.length + cs.length) (decodeFrom iS iF 0 w) *ᵥ
      embed _ (bits.map Slot.bit ++ cs.map Slot.coord) (Pi.single (fun _ => false) 1) =
    embed _ (Slot.coord e :: S') (applyTrace G t (Pi.single (fun _ => false) 1)) at hmul
  rw [hS₀.embed_single, assemble_append, Matrix.mulVec_single_one] at hmul
  have hS₁ : IsLayout (bits.length + cs.length) (Slot.coord e :: S') := hS₁
  have hW : 0 < bits.length + cs.length := by
    rw [← hS₁.length_eq]
    exact Nat.succ_pos _
  have hterm : ∀ y : Fin (bits.length + cs.length) → Bool,
      Set.indicator {y : Fin (bits.length + cs.length) → Bool | (List.ofFn y).take 1 = [true]}
        (fun y => Complex.normSq
          (circuitMatrix G (bits.length + cs.length) (decodeFrom iS iF 0 w) y
            fun i => bits.getD i false)) y =
      if Shows (Slot.coord e :: S') y then
        (fun z : X → Bool =>
          if z e then Complex.normSq (applyTrace G t (Pi.single (fun _ => false) 1) z) else 0)
          (readOff (Slot.coord e :: S') y)
      else 0 := by
    intro y
    have hval : circuitMatrix G (bits.length + cs.length) (decodeFrom iS iF 0 w) y
        (fun i => bits.getD i false) =
        embed _ (Slot.coord e :: S') (applyTrace G t (Pi.single (fun _ => false) 1)) y := by
      rw [← hmul]
      rfl
    have hre : readOff (Slot.coord e :: S') y e = y ⟨0, hW⟩ := by
      rw [hS₁.readOff_eq (k := 0) rfl, bitAt_of_lt _ hW]
    have hmem : y ∈ {y : Fin (bits.length + cs.length) → Bool | (List.ofFn y).take 1 = [true]} ↔
        y ⟨0, hW⟩ = true := by
      show (List.ofFn y).take 1 = [true] ↔ _
      rw [take_one_ofFn hW]
      simp
    by_cases hy0 : y ⟨0, hW⟩ = true
    · rw [Set.indicator_of_mem (hmem.2 hy0), hval, embed_apply]
      by_cases hs : Shows (Slot.coord e :: S') y
      · rw [if_pos hs, if_pos hs]
        show _ = if readOff (Slot.coord e :: S') y e = true then _ else 0
        rw [hre, if_pos hy0]
      · rw [if_neg hs, if_neg hs, map_zero]
    · rw [Set.indicator_of_notMem (mt hmem.1 hy0)]
      by_cases hs : Shows (Slot.coord e :: S') y
      · rw [if_pos hs]
        show _ = if readOff (Slot.coord e :: S') y e = true then _ else 0
        rw [hre, if_neg hy0]
      · rw [if_neg hs]
  unfold measureProb
  rw [Finset.sum_congr rfl fun y _ => hterm y]
  exact hS₁.sum_shows fun z : X → Bool =>
    if z e then Complex.normSq (applyTrace G t (Pi.single (fun _ => false) 1) z) else 0

end Complexity.CircuitAcceptance
