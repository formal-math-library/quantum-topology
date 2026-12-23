/-
Splitting a slot with several contacts.
-/
import Canon.Lemmas.Braid.MarkedWord.Data
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Splitting a slot

A slot `x` with several contacts is split in two: the contacts are moved around the cycle until
those after the first contact of `x` come first, a slot `y` is added next to `x` in the cycle,
the contacts are moved back and the slots `x`, `y` are exchanged. The contacts of `x` after the
first are then contacts of `y`, which follows `x` in the cycle, and the Gauss word is unchanged.

## Main definitions

* `Braid.MarkedWord.Data.excess`: the number of contacts beyond one, added over the slots.
-/

namespace Braid

namespace MarkedWord

namespace Data

variable {n m k : ℕ}

/-- The number of contacts beyond the first, added over the slots: it is zero when no slot has
two contacts. -/
def excess (d : Data n k) : ℕ :=
  ∑ x : Fin n, ((turnMarks d.contacts x).length - 1)

/-! ### The marks of a turn -/

/-- The marks of a turn in a list of contacts put end to end. -/
private theorem turnMarks_append (l₁ l₂ : List (Fin k × Fin n × Fin n)) (x : Fin n) :
    turnMarks (l₁ ++ l₂) x = turnMarks l₁ x ++ turnMarks l₂ x := by
  simp [turnMarks]

/-- The marks of a turn after the first contact, when it touches the slot. -/
private theorem turnMarks_cons_of_mem (c : Fin k × Fin n × Fin n)
    (cs : List (Fin k × Fin n × Fin n)) {x : Fin n} (h : c.2.1 = x ∨ c.2.2 = x) :
    turnMarks (c :: cs) x = c.1 :: turnMarks cs x := by
  simp [turnMarks, h]

/-- The marks of a turn after the first contact, when it does not touch the slot. -/
private theorem turnMarks_cons_of_not_mem (c : Fin k × Fin n × Fin n)
    (cs : List (Fin k × Fin n × Fin n)) {x : Fin n} (h : ¬(c.2.1 = x ∨ c.2.2 = x)) :
    turnMarks (c :: cs) x = turnMarks cs x := by
  simp [turnMarks, h]

/-- The marks of a turn after an injective renaming of the slots. -/
private theorem turnMarks_map_of_injective {h : Fin n → Fin m} (hh : Function.Injective h)
    (cs : List (Fin k × Fin n × Fin n)) (y : Fin n) :
    turnMarks (cs.map (relabelC h)) (h y) = turnMarks cs y := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons]
    by_cases hc : c.2.1 = y ∨ c.2.2 = y
    · have hc' : (relabelC h c).2.1 = h y ∨ (relabelC h c).2.2 = h y :=
        hc.imp (congrArg h) (congrArg h)
      rw [turnMarks_cons_of_mem _ _ hc, turnMarks_cons_of_mem _ _ hc', ih]
      rfl
    · have hc' : ¬((relabelC h c).2.1 = h y ∨ (relabelC h c).2.2 = h y) := fun h' =>
        hc (h'.imp (fun e => hh e) fun e => hh e)
      rw [turnMarks_cons_of_not_mem _ _ hc, turnMarks_cons_of_not_mem _ _ hc', ih]

/-- A slot that is not a new name has no contact after a renaming of the slots. -/
private theorem turnMarks_map_of_forall_ne {h : Fin n → Fin m} {z : Fin m} (hz : ∀ s, h s ≠ z)
    (cs : List (Fin k × Fin n × Fin n)) : turnMarks (cs.map (relabelC h)) z = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, turnMarks_cons_of_not_mem _ _ (by
      rintro (h' | h')
      · exact hz _ h'
      · exact hz _ h'), ih]

/-- A renaming of the slots does not change the marks of the contacts. -/
private theorem map_fst_map_relabelC (h : Fin n → Fin m) (cs : List (Fin k × Fin n × Fin n)) :
    (cs.map (relabelC h)).map Prod.fst = cs.map Prod.fst := by
  rw [List.map_map]
  rfl

/-- A list of contacts with a contact at the slot `x` is cut after the first such contact. -/
private theorem exists_first_contact {cs : List (Fin k × Fin n × Fin n)} {x : Fin n}
    (h : turnMarks cs x ≠ []) :
    ∃ l₁ c l₂, cs = l₁ ++ c :: l₂ ∧ turnMarks l₁ x = [] ∧ (c.2.1 = x ∨ c.2.2 = x) := by
  induction cs with
  | nil => exact absurd rfl h
  | cons c cs ih =>
    by_cases hc : c.2.1 = x ∨ c.2.2 = x
    · exact ⟨[], c, cs, rfl, rfl, hc⟩
    · rw [turnMarks_cons_of_not_mem _ _ hc] at h
      obtain ⟨l₁, c', l₂, rfl, h1, h2⟩ := ih h
      exact ⟨c :: l₁, c', l₂, rfl, by rw [turnMarks_cons_of_not_mem _ _ hc, h1], h2⟩

/-! ### The permutation of the split list -/

/-- The extension of a permutation by a fixed last slot acts as the permutation on the old
slots. -/
private theorem upPerm_castSucc (p : Equiv.Perm (Fin n)) (y : Fin n) :
    upPerm p y.castSucc = (p y).castSucc :=
  p.viaFintypeEmbedding_apply_image Fin.castSuccEmb y

/-- The extension of a permutation by a fixed last slot fixes the last slot. -/
private theorem upPerm_last (p : Equiv.Perm (Fin n)) : upPerm p (Fin.last n) = Fin.last n := by
  refine p.viaFintypeEmbedding_apply_notMem_range Fin.castSuccEmb ?_
  rintro ⟨y, hy⟩
  exact Fin.castSucc_ne_last y hy

/-- The permutation after the split sends the new slot to the successor of `x`. -/
private theorem splitPerm_last (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (upPerm p * Equiv.swap x.castSucc (Fin.last n)) (Fin.last n) = (p x).castSucc := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, upPerm_castSucc]

/-- The permutation after the split acts as before on the slots other than `x`. -/
private theorem splitPerm_castSucc_of_ne (p : Equiv.Perm (Fin n)) {x y : Fin n} (h : y ≠ x) :
    (upPerm p * Equiv.swap x.castSucc (Fin.last n)) y.castSucc = (p y).castSucc := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
    (fun e => h (Fin.castSucc_injective n e)) (Fin.castSucc_ne_last y), upPerm_castSucc]

/-- Starting from the new slot, the permutation after the split runs through the cycle of `x`:
after `τ + 1 ≤ n` steps it is at the slot reached from `x` after `τ + 1` steps. -/
private theorem splitPerm_pow_last {p : Equiv.Perm (Fin n)}
    (hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n))) (x : Fin n) {τ : ℕ}
    (hτ : τ < n) :
    ((upPerm p * Equiv.swap x.castSucc (Fin.last n)) ^ (τ + 1)) (Fin.last n) =
      ((p ^ (τ + 1)) x).castSucc := by
  induction τ with
  | zero => simpa using splitPerm_last p x
  | succ τ ih =>
    have hne : (p ^ (τ + 1)) x ≠ x := by
      intro h
      have hdvd := (hp.pow_apply_eq (Finset.mem_univ x)).1 h
      rw [Finset.card_univ, Fintype.card_fin] at hdvd
      exact absurd (Nat.le_of_dvd (Nat.succ_pos τ) hdvd) (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), splitPerm_castSucc_of_ne p hne,
      pow_succ' p (τ + 1), Equiv.Perm.mul_apply]

/-! ### The split list of contacts -/

/-- The new names of the slots in the contacts that come after the first contact of the slot
`x`: the slot `x` becomes the new last slot, the other slots keep their names. -/
private def splitMap (x : Fin n) (s : Fin n) : Fin (n + 1) :=
  if s = x then Fin.last n else s.castSucc

/-- The slot `x` is renamed to the new slot. -/
private theorem splitMap_self (x : Fin n) : splitMap x x = Fin.last n := by
  simp [splitMap]

/-- The slots other than `x` keep their names. -/
private theorem splitMap_of_ne {x s : Fin n} (h : s ≠ x) : splitMap x s = s.castSucc := by
  simp [splitMap, h]

/-- The renaming is injective. -/
private theorem splitMap_injective (x : Fin n) : Function.Injective (splitMap x) := by
  intro s t h
  by_cases hs : s = x <;> by_cases ht : t = x
  · rw [hs, ht]
  · rw [hs, splitMap_self, splitMap_of_ne ht] at h
    exact absurd h.symm (Fin.castSucc_ne_last t)
  · rw [ht, splitMap_self, splitMap_of_ne hs] at h
    exact absurd h (Fin.castSucc_ne_last s)
  · rw [splitMap_of_ne hs, splitMap_of_ne ht] at h
    exact Fin.castSucc_injective n h

/-- No slot is renamed to the old name of `x`. -/
private theorem splitMap_ne_castSucc (x s : Fin n) : splitMap x s ≠ x.castSucc := by
  by_cases hs : s = x
  · rw [hs, splitMap_self]
    exact (Fin.castSucc_ne_last x).symm
  · rw [splitMap_of_ne hs]
    exact fun e => hs (Fin.castSucc_injective n e)

/-- Exchanging the old name of `x` and the new slot undoes the renaming. -/
private theorem swap_splitMap (x s : Fin n) :
    Equiv.swap x.castSucc (Fin.last n) (splitMap x s) = s.castSucc := by
  by_cases hs : s = x
  · rw [hs, splitMap_self, Equiv.swap_apply_right]
  · rw [splitMap_of_ne hs, Equiv.swap_apply_of_ne_of_ne
      (fun e => hs (Fin.castSucc_injective n e)) (Fin.castSucc_ne_last s)]

/-- Exchanging the old name of `x` and the new slot gives the renaming. -/
private theorem swap_castSucc (x s : Fin n) :
    Equiv.swap x.castSucc (Fin.last n) s.castSucc = splitMap x s := by
  by_cases hs : s = x
  · rw [hs, splitMap_self, Equiv.swap_apply_left]
  · rw [splitMap_of_ne hs, Equiv.swap_apply_of_ne_of_ne
      (fun e => hs (Fin.castSucc_injective n e)) (Fin.castSucc_ne_last s)]

/-- Two renamings of the slots of a list of contacts, one after the other. -/
private theorem map_relabelC_map_relabelC {l : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin l)
    (f' : Fin n → Fin l) (h : ∀ s, g (f s) = f' s) (cs : List (Fin k × Fin n × Fin n)) :
    (cs.map (relabelC f)).map (relabelC g) = cs.map (relabelC f') := by
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  show (c.1, g (f c.2.1), g (f c.2.2)) = (c.1, f' c.2.1, f' c.2.2)
  rw [h, h]

/-- The contacts `A ++ B` with the slot `x` split after the contacts `A`: one more slot, which
follows `x` in the cycle and takes the contacts of `x` in `B`. -/
private def splitData (A B : List (Fin k × Fin n × Fin n)) (p : Equiv.Perm (Fin n))
    (x : Fin n) : Data (n + 1) k :=
  ⟨A.map (relabelC Fin.castSucc) ++ B.map (relabelC (splitMap x)),
    upPerm p * Equiv.swap x.castSucc (Fin.last n)⟩

/-- Moving the first contacts of a list to its end, one by one. -/
private theorem IsMoveClosed.rot_append {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (A B : List (Fin k × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) :
    R ⟨n, ⟨A ++ B, p⟩⟩ ⟨n, ⟨B ++ A.map (relabelC p.symm), p⟩⟩ := by
  induction A generalizing B with
  | nil => simpa using hR.equiv.refl _
  | cons c A ih =>
    have h1 := hR.rot c (A ++ B) p
    have h2 := ih (B ++ [relabelC p.symm c])
    have e1 : A ++ (B ++ [relabelC p.symm c]) = A ++ B ++ [relabelC p.symm c] :=
      (List.append_assoc _ _ _).symm
    have e2 : B ++ [relabelC p.symm c] ++ A.map (relabelC p.symm) =
        B ++ (c :: A).map (relabelC p.symm) := by
      rw [List.append_assoc]
      rfl
    rw [e1, e2] at h2
    exact hR.equiv.trans h1 h2

/-- The split list is related to the list it comes from. -/
private theorem IsMoveClosed.rel_splitData {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (A B : List (Fin k × Fin n × Fin n)) (p : Equiv.Perm (Fin n))
    (x : Fin n) : R ⟨n, ⟨A ++ B, p⟩⟩ ⟨n + 1, splitData A B p x⟩ := by
  -- the contacts of `A` go to the end
  have h1 := hR.rot_append A B p
  -- a new slot just before `x`
  have h2 : R ⟨n, ⟨B ++ A.map (relabelC p.symm), p⟩⟩
      ⟨n + 1, ⟨B.map (relabelC Fin.castSucc) ++
        (A.map (relabelC p.symm)).map (relabelC Fin.castSucc),
        Equiv.swap x.castSucc (Fin.last n) * upPerm p⟩⟩ := by
    have h := hR.stab ⟨B ++ A.map (relabelC p.symm), p⟩ x
    rw [Data.stab, List.map_append] at h
    exact h
  -- the contacts of `A` come back
  have h3 := hR.rot_append (A.map (relabelC (splitMap x))) (B.map (relabelC Fin.castSucc))
    (Equiv.swap x.castSucc (Fin.last n) * upPerm p)
  have e3 : (A.map (relabelC (splitMap x))).map
      (relabelC (Equiv.swap x.castSucc (Fin.last n) * upPerm p).symm) =
      (A.map (relabelC p.symm)).map (relabelC Fin.castSucc) := by
    rw [map_relabelC_map_relabelC _ _ (fun s => (p.symm s).castSucc) (fun s => ?_),
      map_relabelC_map_relabelC _ _ (fun s => (p.symm s).castSucc) (fun s => rfl)]
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, upPerm_castSucc, Equiv.apply_symm_apply,
      swap_castSucc]
  rw [e3] at h3
  -- the old name of `x` and the new slot are exchanged
  have h4 := hR.relabel
    ⟨A.map (relabelC (splitMap x)) ++ B.map (relabelC Fin.castSucc),
      Equiv.swap x.castSucc (Fin.last n) * upPerm p⟩ (Equiv.swap x.castSucc (Fin.last n))
  have e4 : (⟨A.map (relabelC (splitMap x)) ++ B.map (relabelC Fin.castSucc),
      Equiv.swap x.castSucc (Fin.last n) * upPerm p⟩ : Data (n + 1) k).relabel
      (Equiv.swap x.castSucc (Fin.last n)) = splitData A B p x := by
    rw [Data.relabel, splitData, List.map_append,
      map_relabelC_map_relabelC _ _ Fin.castSucc (fun s => swap_splitMap x s),
      map_relabelC_map_relabelC _ _ (splitMap x) (fun s => swap_castSucc x s)]
    congr 1
    rw [Equiv.swap_inv, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [e4] at h4
  exact hR.equiv.trans h1 (hR.equiv.trans h2 (hR.equiv.trans (hR.equiv.symm h3) h4))

/-- The contacts of a slot other than `x` are not changed by the split. -/
private theorem turnMarks_splitData_castSucc_of_ne (A B : List (Fin k × Fin n × Fin n))
    (p : Equiv.Perm (Fin n)) {x y : Fin n} (h : y ≠ x) :
    turnMarks (splitData A B p x).contacts y.castSucc = turnMarks (A ++ B) y := by
  rw [splitData, turnMarks_append, turnMarks_append,
    turnMarks_map_of_injective (Fin.castSucc_injective n), ← splitMap_of_ne h,
    turnMarks_map_of_injective (splitMap_injective x)]

/-- After the split the slot `x` keeps its contacts in `A`. -/
private theorem turnMarks_splitData_castSucc_self (A B : List (Fin k × Fin n × Fin n))
    (p : Equiv.Perm (Fin n)) (x : Fin n) :
    turnMarks (splitData A B p x).contacts x.castSucc = turnMarks A x := by
  rw [splitData, turnMarks_append, turnMarks_map_of_injective (Fin.castSucc_injective n),
    turnMarks_map_of_forall_ne (splitMap_ne_castSucc x), List.append_nil]

/-- After the split the new slot has the contacts of `x` in `B`. -/
private theorem turnMarks_splitData_last (A B : List (Fin k × Fin n × Fin n))
    (p : Equiv.Perm (Fin n)) (x : Fin n) :
    turnMarks (splitData A B p x).contacts (Fin.last n) = turnMarks B x := by
  rw [splitData, turnMarks_append, turnMarks_map_of_forall_ne Fin.castSucc_ne_last,
    List.nil_append, ← splitMap_self x, turnMarks_map_of_injective (splitMap_injective x)]

/-! ### The Gauss word of the split list -/

/-- The slots of a valid list of contacts form one cycle of the permutation. -/
private theorem Valid.isCycleOn {d : Data n k} {k₀ : Fin n} (hd : d.Valid k₀) :
    d.perm.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
  refine ⟨?_, fun a _ b _ => (hd.cycle a).symm.trans (hd.cycle b)⟩
  rw [Finset.coe_univ]
  exact d.perm.bijective.bijOn_univ

/-- A cycle through all `n` slots comes back after `n` steps. -/
private theorem pow_card_apply_of_isCycleOn {p : Equiv.Perm (Fin n)}
    (hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n))) (y : Fin n) :
    (p ^ n) y = y := by
  have h := hp.pow_card_apply (Finset.mem_univ y)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- A cycle through all `n` slots does not come back after fewer than `n` steps. -/
private theorem pow_apply_ne_of_isCycleOn {p : Equiv.Perm (Fin n)}
    (hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n))) (y : Fin n) {τ : ℕ}
    (h0 : 0 < τ) (hτ : τ < n) : (p ^ τ) y ≠ y := by
  intro h
  have hdvd := (hp.pow_apply_eq (Finset.mem_univ y)).1 h
  rw [Finset.card_univ, Fintype.card_fin] at hdvd
  exact absurd (Nat.le_of_dvd h0 hdvd) (by omega)

/-- The Gauss word read from the next slot of the cycle is a rotation of the Gauss word. -/
private theorem gauss_apply_isRotated (cs : List (Fin k × Fin n × Fin n))
    {p : Equiv.Perm (Fin n)} (hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
    (y : Fin n) : gauss ⟨cs, p⟩ (p y) ~r gauss ⟨cs, p⟩ y := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := y.isLt; omega⟩
  have hcard := pow_card_apply_of_isCycleOn hp y
  have hstep : ∀ τ, (p ^ τ) (p y) = (p ^ (τ + 1)) y := fun τ => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have e1 : gauss ⟨cs, p⟩ (p y) =
      ((List.range n).flatMap fun τ => turnMarks cs ((p ^ (τ + 1)) y)) ++ turnMarks cs y := by
    simp only [gauss, hstep]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, hcard]
  have e2 : gauss ⟨cs, p⟩ y =
      turnMarks cs y ++ (List.range n).flatMap fun τ => turnMarks cs ((p ^ (τ + 1)) y) := by
    simp only [gauss]
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, pow_zero,
      Equiv.Perm.one_apply]
  rw [e1, e2]
  exact List.isRotated_append

/-- The Gauss word read from another slot of the cycle is a rotation of the Gauss word. -/
private theorem gauss_pow_apply_isRotated (cs : List (Fin k × Fin n × Fin n))
    {p : Equiv.Perm (Fin n)} (hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
    (y : Fin n) (t : ℕ) : gauss ⟨cs, p⟩ ((p ^ t) y) ~r gauss ⟨cs, p⟩ y := by
  induction t with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (gauss_apply_isRotated cs hp _).trans ih

/-- The Gauss word of the split list, read from the new slot, is a rotation of the Gauss word
read from the slot `x`. -/
private theorem gauss_splitData_last (A B : List (Fin k × Fin n × Fin n))
    {p : Equiv.Perm (Fin n)} (hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)))
    (x : Fin n) : gauss (splitData A B p x) (Fin.last n) ~r gauss ⟨A ++ B, p⟩ x := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := x.isLt; omega⟩
  have hcard := pow_card_apply_of_isCycleOn hp x
  have hperm : (splitData A B p x).perm = upPerm p * Equiv.swap x.castSucc (Fin.last (n + 1)) :=
    rfl
  have hturn : ∀ τ ∈ List.range n, turnMarks (splitData A B p x).contacts
      (((splitData A B p x).perm ^ (τ + 1)) (Fin.last (n + 1))) =
      turnMarks (A ++ B) ((p ^ (τ + 1)) x) := by
    intro τ hτ
    have hτ' : τ < n := List.mem_range.1 hτ
    rw [hperm, splitPerm_pow_last hp x (by omega), turnMarks_splitData_castSucc_of_ne A B p
      (pow_apply_ne_of_isCycleOn hp x (Nat.succ_pos τ) (by omega))]
  have hlast : turnMarks (splitData A B p x).contacts
      (((splitData A B p x).perm ^ (n + 1)) (Fin.last (n + 1))) = turnMarks A x := by
    rw [hperm, splitPerm_pow_last hp x (Nat.lt_succ_self n), hcard,
      turnMarks_splitData_castSucc_self]
  have e1 : gauss (splitData A B p x) (Fin.last (n + 1)) = turnMarks B x ++
      (((List.range n).flatMap fun τ => turnMarks (A ++ B) ((p ^ (τ + 1)) x)) ++
        turnMarks A x) := by
    simp only [gauss]
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, pow_zero,
      Equiv.Perm.one_apply, turnMarks_splitData_last, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    show _ ++ (((List.range n).flatMap fun τ => turnMarks (splitData A B p x).contacts
      (((splitData A B p x).perm ^ (τ + 1)) (Fin.last (n + 1)))) ++
      turnMarks (splitData A B p x).contacts
        (((splitData A B p x).perm ^ (n + 1)) (Fin.last (n + 1)))) = _
    rw [List.flatMap_congr hturn, hlast]
  have e2 : gauss ⟨A ++ B, p⟩ x = turnMarks A x ++ (turnMarks B x ++
      (List.range n).flatMap fun τ => turnMarks (A ++ B) ((p ^ (τ + 1)) x)) := by
    simp only [gauss]
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, pow_zero,
      Equiv.Perm.one_apply, turnMarks_append, List.append_assoc]
  rw [e1, e2, ← List.append_assoc]
  exact List.isRotated_append

/-- The split list is valid at the new slot. -/
private theorem valid_splitData {A B : List (Fin k × Fin n × Fin n)} {p : Equiv.Perm (Fin n)}
    {k₀ : Fin n} (hd : (⟨A ++ B, p⟩ : Data n k).Valid k₀) (x : Fin n) :
    (splitData A B p x).Valid (Fin.last n) := by
  have hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := hd.isCycleOn
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hc' : c ∈ A.map (relabelC Fin.castSucc) ++ B.map (relabelC (splitMap x)) := hc
    rw [List.mem_append, List.mem_map, List.mem_map] at hc'
    rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · exact fun e => hd.ne c' (List.mem_append_left _ hc') (Fin.castSucc_injective n e)
    · exact fun e => hd.ne c' (List.mem_append_right _ hc') (splitMap_injective x e)
  · intro j
    have h := hd.marks j
    show ((A.map (relabelC Fin.castSucc) ++ B.map (relabelC (splitMap x))).map Prod.fst).count j
      = 1
    rw [List.map_append, map_fst_map_relabelC, map_fst_map_relabelC, ← List.map_append]
    exact h
  · intro s
    induction s using Fin.lastCases with
    | last => exact Equiv.Perm.SameCycle.refl _ _
    | cast y =>
      obtain ⟨τ, hτ, hy⟩ : ∃ τ < n, (p ^ (τ + 1)) x = y := by
        obtain ⟨j, hj, hjy⟩ := hp.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
        rw [Finset.card_univ, Fintype.card_fin] at hj
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · refine ⟨n - 1, by omega, ?_⟩
          rw [show n - 1 + 1 = n by omega, pow_card_apply_of_isCycleOn hp x]
          simpa using hjy
        · exact ⟨j - 1, by omega, by rw [show j - 1 + 1 = j by omega]; exact hjy⟩
      refine ⟨((τ + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast]
      show ((upPerm p * Equiv.swap x.castSucc (Fin.last n)) ^ (τ + 1)) (Fin.last n) = _
      rw [splitPerm_pow_last hp x hτ, hy]

/-- A valid list of contacts in which every slot has a contact and the slot `x` has several is
related, by every equivalence relation closed under the six moves, to a valid list on one more
slot with the same Gauss word up to rotation, in which every slot has a contact and the excess
is smaller. -/
theorem IsMoveClosed.exists_split_step {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (d : Data n k) (k₀ : Fin n) (hd : d.Valid k₀)
    (hne : ∀ y, turnMarks d.contacts y ≠ []) (x : Fin n)
    (hx : 2 ≤ (turnMarks d.contacts x).length) :
    ∃ (e : Data (n + 1) k) (x₀ : Fin (n + 1)), e.Valid x₀ ∧
      (∀ y, turnMarks e.contacts y ≠ []) ∧ e.excess < d.excess ∧
      e.gauss x₀ ~r d.gauss k₀ ∧ R ⟨n, d⟩ ⟨n + 1, e⟩ := by
  obtain ⟨cs, p⟩ := d
  obtain ⟨l₁, c, l₂, rfl, hl₁, hc⟩ := exists_first_contact (hne x)
  have hcs : l₁ ++ c :: l₂ = l₁ ++ [c] ++ l₂ := by simp
  rw [hcs] at hd hne hx ⊢
  have hne' : ∀ y, turnMarks (l₁ ++ [c] ++ l₂) y ≠ [] := hne
  have hA : turnMarks (l₁ ++ [c]) x = [c.1] := by
    rw [turnMarks_append, hl₁, turnMarks_cons_of_mem _ _ hc]
    rfl
  have hB : 1 ≤ (turnMarks l₂ x).length := by
    have hx' : 2 ≤ (turnMarks (l₁ ++ [c] ++ l₂) x).length := hx
    rw [turnMarks_append, hA, List.length_append, List.length_singleton] at hx'
    omega
  have hp : p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := hd.isCycleOn
  refine ⟨splitData (l₁ ++ [c]) l₂ p x, Fin.last n, valid_splitData hd x, ?_, ?_, ?_,
    hR.rel_splitData _ _ p x⟩
  · intro z
    induction z using Fin.lastCases with
    | last =>
      rw [turnMarks_splitData_last]
      exact List.ne_nil_of_length_pos hB
    | cast y =>
      by_cases hy : y = x
      · rw [hy, turnMarks_splitData_castSucc_self, hA]
        exact List.cons_ne_nil _ _
      · rw [turnMarks_splitData_castSucc_of_ne _ _ p hy]
        exact hne' y
  · have hsum : ∑ y ∈ Finset.univ.erase x,
        ((turnMarks (splitData (l₁ ++ [c]) l₂ p x).contacts y.castSucc).length - 1) =
        ∑ y ∈ Finset.univ.erase x, ((turnMarks (l₁ ++ [c] ++ l₂) y).length - 1) :=
      Finset.sum_congr rfl fun y hy => by
        rw [turnMarks_splitData_castSucc_of_ne _ _ p (Finset.ne_of_mem_erase hy)]
    have hL : (splitData (l₁ ++ [c]) l₂ p x).excess =
        ∑ y ∈ Finset.univ.erase x, ((turnMarks (l₁ ++ [c] ++ l₂) y).length - 1) +
          ((turnMarks l₂ x).length - 1) := by
      rw [excess, Fin.sum_univ_castSucc, turnMarks_splitData_last,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        turnMarks_splitData_castSucc_self, hA, hsum]
      simp
    have hRt : (⟨l₁ ++ [c] ++ l₂, p⟩ : Data n k).excess = (turnMarks l₂ x).length +
        ∑ y ∈ Finset.univ.erase x, ((turnMarks (l₁ ++ [c] ++ l₂) y).length - 1) := by
      rw [excess, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      show (turnMarks (l₁ ++ [c] ++ l₂) x).length - 1 + _ = _
      rw [turnMarks_append, hA]
      simp
    rw [hL, hRt]
    omega
  · obtain ⟨t, -, ht⟩ := hp.exists_pow_eq (Finset.mem_univ k₀) (Finset.mem_univ x)
    have h1 := gauss_splitData_last (l₁ ++ [c]) l₂ hp x
    have h2 := gauss_pow_apply_isRotated (l₁ ++ [c] ++ l₂) hp k₀ t
    rw [ht] at h2
    exact h1.trans h2

end Data

end MarkedWord

end Braid
