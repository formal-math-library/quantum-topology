import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit

/-!
# Circuit acceptance: the five copies and the majority counter

The gates that the universal circuit records on the program of a circuit `c` act on a product
state: the six qubits of the majority counter, and five copies of a register of `L + 3` qubits.
Each copy runs the circuit `copyCircuit c` on its own register, and the end of the universal
circuit is a permutation of basis states that puts the majority of the five answers into the
first qubit of the counter. So the first qubit of the counter is measured as `1` with the
probability that at least three of five independent runs of `copyCircuit c` give the answer `1`.

* `opAt_mulVec_apply`: the matrix of a gate applied to some qubits of a labelled register, as a
  sum over the values of these qubits.
* `sum_normSq_applyTrace_fullTrace`: the acceptance probability of the recorded gates is
  `maj5` of the acceptance probability of one copy.
-/

namespace Complexity.CircuitAcceptance

open Quantum

variable {N : ℕ}

/-! ### Gates applied to some qubits of a labelled register -/

section OpAt

variable {X : Type} {k : ℕ}

/-- The bit string that shows `u m` at the qubit `ι m` and agrees with `x` at the qubits that
are not of this form. -/
noncomputable def override (x : X → Bool) (ι : Fin k → X) (u : Fin k → Bool) : X → Bool :=
  fun e => open Classical in if h : ∃ m, ι m = e then u h.choose else x e

/-- At the qubit `ι m` the bit string `override x ι u` shows `u m`. -/
theorem override_apply {ι : Fin k → X} (hι : Function.Injective ι) (x : X → Bool)
    (u : Fin k → Bool) (m : Fin k) : override x ι u (ι m) = u m := by
  have h : ∃ m', ι m' = ι m := ⟨m, rfl⟩
  simp only [override, dif_pos h]
  rw [hι h.choose_spec]

/-- Away from the qubits `ι m` the bit string `override x ι u` agrees with `x`. -/
theorem override_of_forall_ne {ι : Fin k → X} (x : X → Bool) (u : Fin k → Bool) {e : X}
    (he : ∀ m, ι m ≠ e) : override x ι u e = x e := by
  have h : ¬∃ m, ι m = e := fun ⟨m, hm⟩ => he m hm
  simp only [override, dif_neg h]

/-- A bit string that agrees with `x` away from the qubits `ι m` is obtained from `x` by
writing its own values at these qubits. -/
theorem override_comp_of_agree {ι : Fin k → X} (hι : Function.Injective ι) {x y : X → Bool}
    (h : ∀ e : X, (∀ m, ι m ≠ e) → x e = y e) : override x ι (fun m => y (ι m)) = y := by
  funext e
  by_cases he : ∃ m, ι m = e
  · obtain ⟨m, rfl⟩ := he
    rw [override_apply hι]
  · rw [override_of_forall_ne _ _ fun m hm => he ⟨m, hm⟩]
    exact h e fun m hm => he ⟨m, hm⟩

/-- The matrix of `g` applied to the qubits `ι 0, …, ι (k - 1)` of a labelled register, applied
to a state: a sum over the values `u` of these qubits. -/
theorem opAt_mulVec_apply [Fintype X] [DecidableEq X] (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    {ι : Fin k → X} (hι : Function.Injective ι) (φ : (X → Bool) → ℂ) (x : X → Bool) :
    (opAt g ι).mulVec φ x =
      ∑ u : Fin k → Bool, g (fun m => x (ι m)) u * φ (override x ι u) := by
  have hinj : Function.Injective fun u : Fin k → Bool => override x ι u := by
    intro u v huv
    funext m
    have := congrFun huv (ι m)
    simpa only [override_apply hι] using this
  simp only [Matrix.mulVec, dotProduct]
  symm
  refine Fintype.sum_of_injective _ hinj _ _ ?_ ?_
  · intro y hy
    have hagree : ¬∀ e : X, (∀ m, ι m ≠ e) → x e = y e := fun h =>
      hy ⟨fun m => y (ι m), override_comp_of_agree hι h⟩
    simp only [opAt, Matrix.of_apply, if_neg hagree, zero_mul]
  · intro u
    have hagree : ∀ e : X, (∀ m, ι m ≠ e) → x e = override x ι u e := fun e he =>
      (override_of_forall_ne x u he).symm
    simp only [opAt, Matrix.of_apply, if_pos hagree, override_apply hι]

/-- A permutation gate applied to some qubits of a labelled register permutes the basis
states. -/
theorem opAt_permMatrix_mulVec [Fintype X] [DecidableEq X] (e : Equiv.Perm (Fin k → Bool)) {ι : Fin k → X}
    (hι : Function.Injective ι) (φ : (X → Bool) → ℂ) (x : X → Bool) :
    (opAt (permMatrix e) ι).mulVec φ x = φ (override x ι (e.symm fun m => x (ι m))) := by
  rw [opAt_mulVec_apply _ hι, Finset.sum_eq_single (e.symm fun m => x (ι m))]
  · simp [permMatrix]
  · intro u _ hu
    have : (fun m => x (ι m)) ≠ e u := fun h => hu (by rw [h, Equiv.symm_apply_apply])
    simp [permMatrix, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A gate applied to consecutive qubits of a register of `n` qubits is the gate placed in the
register. -/
theorem opAt_eq_placeGate {n : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (p : ℕ)
    (h : p + k ≤ n) :
    opAt g (fun m : Fin k => (⟨p + m, by omega⟩ : Fin n)) = placeGate g n p h := by
  ext x y
  have hiff : (∀ e : Fin n, (∀ m : Fin k, (⟨p + m, by omega⟩ : Fin n) ≠ e) → x e = y e) ↔
      ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i := by
    refine forall_congr' fun e => imp_congr_left ?_
    constructor
    · intro he
      by_contra hcon
      exact he ⟨(e : ℕ) - p, by omega⟩ (Fin.ext (by simp; omega))
    · intro he m hm
      have := congrArg Fin.val hm
      simp at this
      omega
  simp only [opAt, placeGate, Matrix.of_apply]
  by_cases hc : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i
  · rw [if_pos hc, if_pos (hiff.2 hc)]
  · rw [if_neg hc, if_neg fun h' => hc (hiff.1 h')]

end OpAt

/-! ### Product states of the counter and the five copies -/

section Product

variable {L : ℕ}

/-- The product state of a state `κ` of the six qubits of the counter and states `ψ j` of the
registers of the five copies. -/
noncomputable def prodState (κ : (Fin 6 → Bool) → ℂ) (ψ : Fin 5 → (Fin (L + 3) → Bool) → ℂ) :
    (Coord L → Bool) → ℂ :=
  fun z => κ (fun a => z (.inl a)) * ∏ j, ψ j fun q => z (.inr (j, q))

/-- A gate applied to qubits of the register of the copy `j` acts on the factor `j` of a
product state. -/
theorem opAt_mulVec_prodState {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (j : Fin 5)
    {ι : Fin k → Fin (L + 3)} (hι : Function.Injective ι) (κ : (Fin 6 → Bool) → ℂ)
    (ψ : Fin 5 → (Fin (L + 3) → Bool) → ℂ) :
    (opAt g fun m => (Sum.inr (j, ι m) : Coord L)).mulVec (prodState κ ψ) =
      prodState κ (Function.update ψ j ((opAt g ι).mulVec (ψ j))) := by
  funext x
  have hinj : Function.Injective fun m => (Sum.inr (j, ι m) : Coord L) := fun a b h =>
    hι (by simpa using h)
  have h1 : ∀ (u : Fin k → Bool) (a : Fin 6),
      override x (fun m => (Sum.inr (j, ι m) : Coord L)) u (.inl a) = x (.inl a) := fun u a =>
    override_of_forall_ne _ _ (by simp)
  have h2 : ∀ (u : Fin k → Bool) (j' : Fin 5), j' ≠ j → ∀ q : Fin (L + 3),
      override x (fun m => (Sum.inr (j, ι m) : Coord L)) u (.inr (j', q)) = x (.inr (j', q)) :=
    fun u j' hj q => override_of_forall_ne _ _ fun m hm => hj (by
      have := Sum.inr_injective hm
      exact (congrArg Prod.fst this).symm)
  have h3 : ∀ u : Fin k → Bool,
      (fun q => override x (fun m => (Sum.inr (j, ι m) : Coord L)) u (.inr (j, q))) =
        override (fun q => x (.inr (j, q))) ι u := by
    intro u
    funext q
    by_cases hq : ∃ m, ι m = q
    · obtain ⟨m, rfl⟩ := hq
      rw [override_apply hι]
      exact override_apply hinj x u m
    · rw [override_of_forall_ne _ _ fun m hm => hq ⟨m, hm⟩]
      exact override_of_forall_ne _ _ fun m hm => hq ⟨m, by
        have := Sum.inr_injective hm
        exact congrArg Prod.snd this⟩
  rw [opAt_mulVec_apply _ hinj]
  simp only [prodState, h1]
  have hL : ∀ u : Fin k → Bool,
      ∏ j', ψ j' (fun q => override x (fun m => (Sum.inr (j, ι m) : Coord L)) u (.inr (j', q))) =
        ψ j (override (fun q => x (.inr (j, q))) ι u) *
          ∏ j' ∈ Finset.univ.erase j, ψ j' fun q => x (.inr (j', q)) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h3]
    congr 1
    refine Finset.prod_congr rfl fun j' hj' => ?_
    simp only [h2 u j' (Finset.ne_of_mem_erase hj')]
  have hR : ∏ j', Function.update ψ j ((opAt g ι).mulVec (ψ j)) j' (fun q => x (.inr (j', q))) =
      (opAt g ι).mulVec (ψ j) (fun q => x (.inr (j, q))) *
        ∏ j' ∈ Finset.univ.erase j, ψ j' fun q => x (.inr (j', q)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j' hj' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [hR, opAt_mulVec_apply _ hι, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hL]
  ring

/-- A gate recorded on three consecutive qubits of the register of the copy `j` acts on the
factor `j` of a product state as the corresponding step of a circuit. -/
theorem applyEntry_prodState (G : Fin N → Gate) (h3 : ∀ i, (G i).1 ≤ 3) (s : Fin N × ℕ)
    (j : Fin 5) (hs : s.2 + 3 ≤ L + 3) (κ : (Fin 6 → Bool) → ℂ)
    (ψ : Fin 5 → (Fin (L + 3) → Bool) → ℂ) :
    applyEntry G (s.1, rcoord L j s.2, rcoord L j (s.2 + 1), rcoord L j (s.2 + 2))
        (prodState κ ψ) =
      prodState κ (Function.update ψ j ((stepMatrix G (L + 3) s).mulVec (ψ j))) := by
  have hfit : s.2 + (G s.1).1 ≤ L + 3 := by
    have := h3 s.1
    omega
  have hι : (fun m : Fin (G s.1).1 =>
      pick (rcoord L j s.2, rcoord L j (s.2 + 1), rcoord L j (s.2 + 2)) m.val) =
      fun m : Fin (G s.1).1 =>
        (Sum.inr (j, (⟨s.2 + m, by omega⟩ : Fin (L + 3))) : Coord L) := by
    funext m
    obtain ⟨m, hm⟩ := m
    have hm3 : m < 3 := lt_of_lt_of_le hm (h3 s.1)
    have hmod : ∀ (a : ℕ) (ha : a < L + 3), Fin.ofNat (L + 3) a = ⟨a, ha⟩ := fun a ha =>
      Fin.ext (Nat.mod_eq_of_lt ha)
    interval_cases m
    · simp only [pick, rcoord, if_true, add_zero]
      rw [hmod _ (by omega)]
    · simp only [pick, rcoord, one_ne_zero, if_false, if_true]
      rw [hmod _ (by omega)]
    · simp only [pick, rcoord, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false]
      rw [hmod _ (by omega)]
  have hinj : Function.Injective fun m : Fin (G s.1).1 => (⟨s.2 + m, by omega⟩ : Fin (L + 3)) :=
    fun a b h => Fin.ext (by simpa using h)
  unfold applyEntry
  simp only
  rw [hι, opAt_mulVec_prodState _ j hinj, opAt_eq_placeGate _ _ hfit]
  unfold stepMatrix
  rw [dif_pos hfit]

end Product

/-! ### The gates recorded on the copies -/

section Tracks

variable {L : ℕ} (G : Fin N → Gate)

/-- No recorded gate leaves a state unchanged. -/
theorem applyTrace_nil {X : Type} [Fintype X] [DecidableEq X] (φ : (X → Bool) → ℂ) :
    applyTrace G [] φ = φ :=
  rfl

/-- The first recorded gate of a list is applied first. -/
theorem applyTrace_cons {X : Type} [Fintype X] [DecidableEq X] (s : Fin N × X × X × X)
    (t : List (Fin N × X × X × X)) (φ : (X → Bool) → ℂ) :
    applyTrace G (s :: t) φ = applyTrace G t (applyEntry G s φ) :=
  rfl

/-- The recorded gates of a concatenated list are applied one list after the other. -/
theorem applyTrace_append {X : Type} [Fintype X] [DecidableEq X]
    (t t' : List (Fin N × X × X × X)) (φ : (X → Bool) → ℂ) :
    applyTrace G (t ++ t') φ = applyTrace G t' (applyTrace G t φ) :=
  List.foldl_append ..

/-- The recorded gates `t` act on every product state as the circuit `c` on the register of
each copy, and not on the counter. -/
def Tracks (L : ℕ) (t : List (Fin N × Coord L × Coord L × Coord L)) (c : List (Fin N × ℕ)) :
    Prop :=
  ∀ (κ : (Fin 6 → Bool) → ℂ) (ψ : Fin 5 → (Fin (L + 3) → Bool) → ℂ),
    applyTrace G t (prodState κ ψ) =
      prodState κ fun j => (circuitMatrix G (L + 3) c).mulVec (ψ j)

variable {G}

/-- No recorded gate is the empty circuit on every copy. -/
theorem Tracks.nil : Tracks G L [] [] := fun κ ψ => by
  simp [applyTrace_nil, circuitMatrix]

/-- Recorded gates that follow one another make the copies run the concatenated circuits. -/
theorem Tracks.append {t t' : List (Fin N × Coord L × Coord L × Coord L)}
    {c c' : List (Fin N × ℕ)} (h : Tracks G L t c) (h' : Tracks G L t' c') :
    Tracks G L (t ++ t') (c ++ c') := fun κ ψ => by
  rw [applyTrace_append, h, h', circuitMatrix_append_mul]
  simp only [Matrix.mulVec_mulVec]

/-- Recorded gates that are repeated make the copies run the repeated circuit. -/
theorem Tracks.rep {t : List (Fin N × Coord L × Coord L × Coord L)} {c : List (Fin N × ℕ)}
    (h : Tracks G L t c) (n : ℕ) : Tracks G L (rep n t) (rep n c) := by
  induction n with
  | zero => exact Tracks.nil
  | succ n ih =>
    rw [rep_succ, rep_succ]
    exact h.append ih

/-- Recorded gates and circuits that are concatenated over a list correspond to each other when
their pieces do. -/
theorem Tracks.flatMap {α : Type} (l : List α)
    {f : α → List (Fin N × Coord L × Coord L × Coord L)} {g : α → List (Fin N × ℕ)}
    (h : ∀ a ∈ l, Tracks G L (f a) (g a)) : Tracks G L (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact Tracks.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- The same gate recorded at the same place of each copy in turn is one step of the circuit
of every copy. -/
theorem tracks_copies (h3 : ∀ i, (G i).1 ≤ 3) (s : Fin N × ℕ) (hs : s.2 + 3 ≤ L + 3) :
    Tracks G L ((List.finRange 5).map fun j =>
      (s.1, rcoord L j s.2, rcoord L j (s.2 + 1), rcoord L j (s.2 + 2))) [s] := by
  have key : ∀ (l : List (Fin 5)), l.Nodup → ∀ (κ : (Fin 6 → Bool) → ℂ)
      (ψ : Fin 5 → (Fin (L + 3) → Bool) → ℂ),
      applyTrace G (l.map fun j =>
        (s.1, rcoord L j s.2, rcoord L j (s.2 + 1), rcoord L j (s.2 + 2))) (prodState κ ψ) =
      prodState κ fun j => if j ∈ l then (stepMatrix G (L + 3) s).mulVec (ψ j) else ψ j := by
    intro l
    induction l with
    | nil => intro _ κ ψ; simp [applyTrace_nil]
    | cons a l ih =>
      intro hl κ ψ
      rw [List.nodup_cons] at hl
      rw [List.map_cons, applyTrace_cons, applyEntry_prodState G h3 s a hs, ih hl.2]
      congr 1
      funext j
      by_cases hj : j = a
      · subst hj
        simp [hl.1]
      · simp [hj]
  intro κ ψ
  rw [key _ (List.nodup_finRange 5)]
  simp [circuitMatrix]

/-- The step of the circuit of a copy for the flag of the gate `i'` of a symbol of the program:
the step of the symbol, moved by three places, when the flag is set, and the gate `i'` on the
bench otherwise. -/
def symStep (σ : Option (Fin N × ℕ)) (i' : Fin N) : Fin N × ℕ :=
  match σ with
  | some (i, p) => if i' = i then (i, p + 3) else (i', 0)
  | none => (i', 0)

/-- The gates recorded for a symbol of the program are, for each flag of the symbol in turn, the
step `symStep` of that flag recorded on every copy. -/
theorem symTrace_eq (σ : Option (Fin N × ℕ)) :
    symTrace L σ = (List.finRange N).flatMap fun i' => (List.finRange 5).map fun j =>
      ((symStep σ i').1, rcoord L j (symStep σ i').2, rcoord L j ((symStep σ i').2 + 1),
        rcoord L j ((symStep σ i').2 + 2)) := by
  unfold symTrace
  congr 1
  funext i'
  congr 1
  funext j
  rcases σ with _ | ⟨i, p⟩
  · rfl
  · simp only [symStep]
    split_ifs <;> rfl

/-- The gates recorded for a symbol of the program make every copy run the steps `symStep` of
its flags. -/
theorem tracks_symTrace (h3 : ∀ i, (G i).1 ≤ 3) (σ : Option (Fin N × ℕ))
    (hσ : ∀ s, σ = some s → s.2 + 3 ≤ L) :
    Tracks G L (symTrace L σ) ((List.finRange N).map (symStep σ)) := by
  rw [symTrace_eq, List.map_eq_flatMap]
  refine Tracks.flatMap _ fun i' _ => tracks_copies h3 _ ?_
  rcases σ with _ | ⟨i, p⟩
  · simp [symStep]
  · have := hσ (i, p) rfl
    simp only [symStep]
    split_ifs
    · simp only
      omega
    · simp

/-- The gates recorded while the program of `c` is worked off make every copy run the circuit
`copyCircuit c`. -/
theorem tracks_gateTrace (h3 : ∀ i, (G i).1 ≤ 3) (c : List (Fin N × ℕ))
    (hL : ∀ s ∈ c, s.2 + 3 ≤ L) : Tracks G L (gateTrace L c) (copyCircuit c) := by
  unfold gateTrace copyCircuit
  refine Tracks.flatMap _ fun s hs => ?_
  have hnone : Tracks G L (symTrace L none) ((List.finRange N).map fun i' => (i', 0)) :=
    tracks_symTrace h3 none (by simp)
  have hsome : Tracks G L (symTrace L (some s))
      ((List.finRange N).map fun i' => if i' = s.1 then (s.1, s.2 + 3) else (i', 0)) :=
    tracks_symTrace h3 (some s) (by
      intro s' hs'
      obtain rfl : s = s' := by simpa using hs'
      exact hL s hs)
  exact ((hnone.rep s.2).append hsome).append (hnone.rep s.2)

/-- The basis state with all bits `0` is the product of the basis states with all bits `0`. -/
theorem single_eq_prodState :
    (Pi.single (fun _ => false) 1 : (Coord L → Bool) → ℂ) =
      prodState (Pi.single (fun _ => false) 1) fun _ => Pi.single (fun _ => false) 1 := by
  funext z
  by_cases hz : z = fun _ => false
  · subst hz
    simp [prodState]
  · rw [Pi.single_eq_of_ne hz]
    obtain ⟨e, he⟩ : ∃ e, z e ≠ false := by
      by_contra hcon
      exact hz (funext fun e => by_contra fun h => hcon ⟨e, h⟩)
    rcases e with a | ⟨j, q⟩
    · have : (fun a => z (.inl a)) ≠ fun _ => false := fun h => he (congrFun h a)
      simp [prodState, Pi.single_eq_of_ne this]
    · have : (fun q => z (.inr (j, q))) ≠ fun _ => false := fun h => he (congrFun h q)
      simp only [prodState]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne this _), mul_zero]

end Tracks

/-! ### Permutation gates recorded on basis states -/

section Classical

variable {X : Type} [Fintype X] [DecidableEq X] (G : Fin N → Gate)

/-- A recorded NOT gate acts on states by negating the bit of its first qubit. -/
theorem applyEntry_not {iX : Fin N} (hX : G iX = notGate) (a b c : X) (φ : (X → Bool) → ℂ) :
    applyEntry G (iX, a, b, c) φ = fun z => φ (Function.update z a (!z a)) := by
  have hinj : Function.Injective fun m : Fin 1 => pick (a, b, c) m.val := fun m m' _ =>
    Subsingleton.elim m m'
  unfold applyEntry
  simp only
  rw [hX]
  funext z
  change (opAt (permMatrix notPerm) fun m : Fin 1 => pick (a, b, c) m.val).mulVec φ z = _
  rw [opAt_permMatrix_mulVec _ hinj]
  congr 1
  funext e
  by_cases he : e = a
  · subst he
    have h0 : pick (e, b, c) ((0 : Fin 1) : ℕ) = e := rfl
    have := override_apply hinj z (notPerm.symm fun m => z (pick (e, b, c) m.val)) 0
    rw [h0] at this
    rw [this, Function.update_self]
    change (!z (pick (e, b, c) ((0 : Fin 1) : ℕ))) = _
    rw [h0]
  · rw [Function.update_of_ne he]
    exact override_of_forall_ne _ _ fun m hm => he (by
      rw [← hm, Subsingleton.elim m 0]
      simp [pick])

/-- A recorded FREDKIN gate on three different qubits acts on states by exchanging the bits of
its second and third qubits when the bit of its first qubit is set. -/
theorem applyEntry_fredkin {iF : Fin N} (hF : G iF = fredkinGate) {a b c : X} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (φ : (X → Bool) → ℂ) :
    applyEntry G (iF, a, b, c) φ = fun z => φ (if z a then z ∘ Equiv.swap b c else z) := by
  have h0 : pick (a, b, c) ((0 : Fin 3) : ℕ) = a := rfl
  have h1 : pick (a, b, c) ((1 : Fin 3) : ℕ) = b := rfl
  have h2 : pick (a, b, c) ((2 : Fin 3) : ℕ) = c := rfl
  have hinj : Function.Injective fun m : Fin 3 => pick (a, b, c) m.val := by
    intro m m' h
    fin_cases m <;> fin_cases m' <;>
      first
      | rfl
      | exact absurd h hab
      | exact absurd h.symm hab
      | exact absurd h hac
      | exact absurd h.symm hac
      | exact absurd h hbc
      | exact absurd h.symm hbc
  unfold applyEntry
  simp only
  rw [hF]
  funext z
  change (opAt (permMatrix fredkinPerm) fun m : Fin 3 => pick (a, b, c) m.val).mulVec φ z = _
  rw [opAt_permMatrix_mulVec _ hinj]
  congr 1
  funext e
  have hov := override_apply hinj z (fredkinPerm.symm fun m => z (pick (a, b, c) m.val))
  have hsymm : ∀ v : Fin 3 → Bool, fredkinPerm.symm v =
      fun i => if v 0 then v (Equiv.swap 1 2 i) else v i := fun v => rfl
  by_cases hea : e = a
  · subst hea
    have := hov 0
    rw [h0] at this
    rw [this, hsymm]
    simp only [h0]
    split_ifs with hz
    · rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 from by decide, h0, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hab hac]
    · rfl
  by_cases heb : e = b
  · subst heb
    have := hov 1
    rw [h1] at this
    rw [this, hsymm]
    simp only [h0]
    split_ifs with hz
    · rw [show Equiv.swap (1 : Fin 3) 2 1 = 2 from by decide, h2, Function.comp_apply,
        Equiv.swap_apply_left]
    · rw [h1]
  by_cases hec : e = c
  · subst hec
    have := hov 2
    rw [h2] at this
    rw [this, hsymm]
    simp only [h0]
    split_ifs with hz
    · rw [show Equiv.swap (1 : Fin 3) 2 2 = 1 from by decide, h1, Function.comp_apply,
        Equiv.swap_apply_right]
    · rw [h2]
  · rw [override_of_forall_ne _ _ fun m hm => by
      fin_cases m
      · exact hea hm.symm
      · exact heb hm.symm
      · exact hec hm.symm]
    split_ifs with hz
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne heb hec]
    · rfl

/-- The effect on a bit string of a recorded NOT gate (index `iX`) or FREDKIN gate (any other
index). -/
def cmap (iX : Fin N) (s : Fin N × X × X × X) (z : X → Bool) : X → Bool :=
  if s.1 = iX then Function.update z s.2.1 (!z s.2.1)
  else if z s.2.1 then z ∘ Equiv.swap s.2.2.1 s.2.2.2 else z

/-- A recorded gate that is a NOT gate, or a FREDKIN gate whose control qubit is not one of the
two qubits that it exchanges. -/
def IsPermEntry (iX iF : Fin N) (s : Fin N × X × X × X) : Prop :=
  s.1 = iX ∨ (s.1 = iF ∧ s.2.1 ≠ s.2.2.1 ∧ s.2.1 ≠ s.2.2.2 ∧ s.2.2.1 ≠ s.2.2.2)

variable {G}

/-- The NOT gate and the FREDKIN gate have different indices. -/
theorem ne_of_notGate_of_fredkinGate {iX iF : Fin N} (hX : G iX = notGate)
    (hF : G iF = fredkinGate) : iF ≠ iX := by
  rintro rfl
  have := congrArg Sigma.fst (hX.symm.trans hF)
  exact absurd this (by decide)

/-- A recorded NOT or FREDKIN gate acts on states through its effect `cmap` on bit strings. -/
theorem applyEntry_of_isPermEntry {iX iF : Fin N} (hX : G iX = notGate)
    (hF : G iF = fredkinGate) {s : Fin N × X × X × X} (hs : IsPermEntry iX iF s)
    (φ : (X → Bool) → ℂ) : applyEntry G s φ = fun z => φ (cmap iX s z) := by
  obtain ⟨i, a, b, c⟩ := s
  rcases hs with h | ⟨h, hab, hac, hbc⟩
  · obtain rfl : i = iX := h
    rw [applyEntry_not G hX]
    simp [cmap]
  · obtain rfl : i = iF := h
    rw [applyEntry_fredkin G hF hab hac hbc]
    simp [cmap, ne_of_notGate_of_fredkinGate hX hF]

omit [Fintype X] in
/-- The effect on bit strings of a recorded NOT or FREDKIN gate is an involution. -/
theorem cmap_involutive {iX iF : Fin N} (hne : iF ≠ iX) {s : Fin N × X × X × X}
    (hs : IsPermEntry iX iF s) : Function.Involutive (cmap iX s) := by
  obtain ⟨i, a, b, c⟩ := s
  intro z
  rcases hs with h | ⟨h, hab, hac, -⟩
  · obtain rfl : i = iX := h
    simp [cmap]
  · obtain rfl : i = iF := h
    simp only [cmap, if_neg hne]
    by_cases hz : z a
    · have : (z ∘ Equiv.swap b c) a = true := by
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hab hac, hz]
      rw [if_pos hz, if_pos this]
      funext e
      simp
    · simp [hz]

/-- The probability of an event after recorded NOT and FREDKIN gates is the probability, before
the gates, of the event that they carry to it. -/
theorem sum_mul_normSq_applyTrace {iX iF : Fin N} (hX : G iX = notGate)
    (hF : G iF = fredkinGate) (F : (X → Bool) → ℝ) (t : List (Fin N × X × X × X))
    (ht : ∀ s ∈ t, IsPermEntry iX iF s) (φ : (X → Bool) → ℂ) :
    ∑ z, F z * Complex.normSq (applyTrace G t φ z) =
      ∑ w, F (t.foldl (fun w s => cmap iX s w) w) * Complex.normSq (φ w) := by
  induction t generalizing φ with
  | nil => rfl
  | cons s t ih =>
    have hs := ht s List.mem_cons_self
    have hinv := cmap_involutive (ne_of_notGate_of_fredkinGate hX hF) hs
    rw [applyTrace_cons, ih (fun s' hs' => ht s' (List.mem_cons_of_mem s hs')),
      applyEntry_of_isPermEntry hX hF hs]
    rw [← Equiv.sum_comp (hinv.toPerm _) fun w =>
      F ((s :: t).foldl (fun w s => cmap iX s w) w) * Complex.normSq (φ w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Function.Involutive.coe_toPerm, List.foldl_cons, hinv w]

end Classical

/-! ### The majority counter -/

section Majority

variable {L : ℕ}

/-- The counter with the bit `m` negated. -/
def kNot (m : Fin 6) (k : Fin 6 → Bool) : Fin 6 → Bool :=
  Function.update k m (!k m)

/-- The counter with the bits `m` and `m'` exchanged when `b` is set. -/
def kSw (b : Bool) (m m' : Fin 6) (k : Fin 6 → Bool) : Fin 6 → Bool :=
  if b then k ∘ Equiv.swap m m' else k

/-- The counter rotated by one place to the right when `b` is set. -/
def kRot (b : Bool) (k : Fin 6 → Bool) : Fin 6 → Bool :=
  kSw b 0 1 (kSw b 1 2 (kSw b 2 3 (kSw b 3 4 (kSw b 4 5 k))))

/-- The first bit of the counter after the end of the universal circuit, the answers of the
five copies being `b`. -/
def majBit (b : Fin 5 → Bool) : Bool :=
  (List.finRange 5).foldl (fun k j => kRot (b j) k) (kNot 3 (kNot 2 (kNot 1 fun _ => false))) 0

/-- The first bit of the counter is the majority of the five answers. -/
theorem majBit_cons (b₀ b₁ b₂ b₃ b₄ : Bool) (e : Fin 0 → Bool) :
    majBit (Fin.cons b₀ (Fin.cons b₁ (Fin.cons b₂ (Fin.cons b₃ (Fin.cons b₄ e))))) =
      decide (3 ≤ b₀.toNat + b₁.toNat + b₂.toNat + b₃.toNat + b₄.toNat) := by
  obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
  revert b₀ b₁ b₂ b₃ b₄
  decide +kernel

/-- A NOT gate recorded on a qubit of the counter negates that bit of the counter. -/
theorem cmap_not_elim (iX : Fin N) (m : Fin 6) (e e' : Coord L) (k : Fin 6 → Bool)
    (r : Fin 5 × Fin (L + 3) → Bool) :
    cmap iX (iX, .inl m, e, e') (Sum.elim k r) = Sum.elim (kNot m k) r := by
  simp only [cmap, if_true, Sum.elim_inl, kNot, Sum.update_elim_inl]

/-- A FREDKIN gate recorded on a qubit of a copy and two qubits of the counter exchanges these
two bits of the counter when the bit of the copy is set. -/
theorem cmap_fredkin_elim {iX iF : Fin N} (hne : iF ≠ iX) (p : Fin 5 × Fin (L + 3))
    (m m' : Fin 6) (k : Fin 6 → Bool) (r : Fin 5 × Fin (L + 3) → Bool) :
    cmap iX (iF, (.inr p : Coord L), .inl m, .inl m') (Sum.elim k r) =
      Sum.elim (kSw (r p) m m' k) r := by
  by_cases h : r p
  · simp only [cmap, if_neg hne, Sum.elim_inr, kSw, h, if_true]
    funext e
    rcases e with t | t
    · rw [Function.comp_apply, Sum.inl_injective.swap_apply, Sum.elim_inl, Sum.elim_inl,
        Function.comp_apply]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Sum.elim_inr,
        Sum.elim_inr]
  · simp only [cmap, if_neg hne, Sum.elim_inr, kSw, h, Bool.false_eq_true, if_false]

/-- The end of the universal circuit carries a basis state to the basis state with the same
bits in the copies and the counter rotated once for every answer `1`. -/
theorem foldl_cmap_majTrace {iX iF : Fin N} (hne : iF ≠ iX) (k : Fin 6 → Bool)
    (r : Fin 5 × Fin (L + 3) → Bool) :
    (majTrace L iX iF).foldl (fun w s => cmap iX s w) (Sum.elim k r) =
      Sum.elim ((List.finRange 5).foldl (fun k j => kRot (r (j, Fin.ofNat (L + 3) 3)) k)
        (kNot 3 (kNot 2 (kNot 1 k)))) r := by
  have key : ∀ (l : List (Fin 5)) (k : Fin 6 → Bool),
      (l.flatMap fun j =>
        [(iF, rcoord L j 3, (.inl 4 : Coord L), (.inl 5 : Coord L)),
          (iF, rcoord L j 3, .inl 3, .inl 4), (iF, rcoord L j 3, .inl 2, .inl 3),
          (iF, rcoord L j 3, .inl 1, .inl 2), (iF, rcoord L j 3, .inl 0, .inl 1)]).foldl
        (fun w s => cmap iX s w) (Sum.elim k r) =
      Sum.elim (l.foldl (fun k j => kRot (r (j, Fin.ofNat (L + 3) 3)) k) k) r := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons j l ih =>
      intro k
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, rcoord,
        cmap_fredkin_elim hne]
      exact ih _
  unfold majTrace
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, cmap_not_elim]
  exact key _ _

/-- The gates recorded by the end of the universal circuit are NOT gates and FREDKIN gates on
three different qubits. -/
theorem isPermEntry_majTrace (iX iF : Fin N) :
    ∀ s ∈ majTrace L iX iF, IsPermEntry iX iF s := by
  intro s hs
  simp only [majTrace, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    true_and, List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl | rfl) | ⟨j, rfl | rfl | rfl | rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  all_goals exact Or.inr ⟨rfl, by simp [rcoord], by simp [rcoord], by simp⟩

end Majority

/-! ### Five independent runs -/

section Probability

/-- A sum over the tuples `ρ` of a function of the tuple of bits `a (ρ j)` with product weights,
as a sum over the tuples of bits. -/
theorem sum_pi_mul_prod {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y → Bool)
    (P : Y → ℝ) (h : (Fin n → Bool) → ℝ) :
    ∑ ρ : Fin n → Y, h (fun j => a (ρ j)) * ∏ j, P (ρ j) =
      ∑ b : Fin n → Bool, h b * ∏ j, ∑ y, if a y = b j then P y else 0 := by
  have hprod : ∀ b : Fin n → Bool, ∏ j, ∑ y, (if a y = b j then P y else 0) =
      ∑ ρ : Fin n → Y, if (fun j => a (ρ j)) = b then ∏ j, P (ρ j) else 0 := by
    intro b
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hb : (fun j => a (ρ j)) = b
    · rw [if_pos hb]
      exact Finset.prod_congr rfl fun j _ => if_pos (congrFun hb j)
    · rw [if_neg hb]
      obtain ⟨j, hj⟩ : ∃ j, a (ρ j) ≠ b j := by
        by_contra hcon
        exact hb (funext fun j => by_contra fun h => hcon ⟨j, h⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp only [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A sum over tuples of length `n + 1`, as a sum over the first entry and the other entries. -/
theorem sum_pi_succ {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (f : (Fin (n + 1) → Y) → ℝ) :
    ∑ ρ, f ρ = ∑ y, ∑ ρ' : Fin n → Y, f (Fin.cons y ρ') := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Y) f, Fintype.sum_prod_type]
  rfl

/-- The probability that the majority of five independent bits is `1`, the bit `b` having the
probability `W b`. -/
theorem sum_majBit_mul_prod (W : Bool → ℝ) :
    ∑ b : Fin 5 → Bool, (if majBit b then (1 : ℝ) else 0) * ∏ j, W (b j) =
      10 * W true ^ 3 * W false ^ 2 + 5 * W true ^ 4 * W false + W true ^ 5 := by
  simp only [sum_pi_succ, Fintype.sum_bool, majBit_cons, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.prod_empty, Bool.toNat_true,
    Bool.toNat_false]
  norm_num
  ring

end Probability

/-! ### The acceptance probability of the recorded gates -/

/-- The gates that the universal circuit records on the program of a circuit `c` send the
all-zero state of the simulated qubits to a state in which the first qubit of the counter is
measured as `1` with the probability that at least three of five independent runs of the
circuit `copyCircuit c` give the answer `1` at the qubit `3`. -/
theorem sum_normSq_applyTrace_fullTrace (G : Fin N → Gate) {iX iF : Fin N} (hX : G iX = notGate)
    (hF : G iF = fredkinGate) (h3 : ∀ i, (G i).1 ≤ 3) (L : ℕ) (hL0 : 0 < L)
    (c : List (Fin N × ℕ)) (hL : ∀ s ∈ c, s.2 + 3 ≤ L) :
    (∑ z : Coord L → Bool,
        if z (.inl 0) then
          Complex.normSq (applyTrace G (fullTrace L iX iF c) (Pi.single (fun _ => false) 1) z)
        else 0) =
      maj5 (measureProb (circuitMatrix G (L + 3) (copyCircuit c)) (fun _ => false)
        {y | bitAt y 3 = true}) := by
  have hne := ne_of_notGate_of_fredkinGate hX hF
  set U := circuitMatrix G (L + 3) (copyCircuit c) with hU
  have hUu : U ∈ Matrix.unitaryGroup (Fin (L + 3) → Bool) ℂ := circuitMatrix_unitary G (L + 3) _
  set P : (Fin (L + 3) → Bool) → ℝ := fun y => Complex.normSq (U y fun _ => false) with hP
  -- the state before the end of the universal circuit
  have hφ : applyTrace G (gateTrace L c) (Pi.single (fun _ => false) 1) =
      prodState (Pi.single (fun _ => false) 1)
        fun _ => U.mulVec (Pi.single (fun _ => false) 1) := by
    rw [single_eq_prodState, tracks_gateTrace h3 c hL]
  -- the end of the universal circuit permutes the basis states
  have h1 : (∑ z : Coord L → Bool,
        if z (.inl 0) then
          Complex.normSq (applyTrace G (fullTrace L iX iF c) (Pi.single (fun _ => false) 1) z)
        else 0) =
      ∑ z : Coord L → Bool, (if z (.inl 0) then (1 : ℝ) else 0) *
        Complex.normSq (applyTrace G (majTrace L iX iF)
          (prodState (Pi.single (fun _ => false) 1)
            fun _ => U.mulVec (Pi.single (fun _ => false) 1)) z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [fullTrace, applyTrace_append, hφ]
    split_ifs <;> simp
  rw [h1, sum_mul_normSq_applyTrace hX hF _ _ (isPermEntry_majTrace iX iF)]
  -- the sum over the bits of the counter and of the copies
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 5 × Fin (L + 3)) Bool).symm,
    Fintype.sum_prod_type]
  have h2 : ∀ (k : Fin 6 → Bool) (r : Fin 5 × Fin (L + 3) → Bool),
      (if (majTrace L iX iF).foldl (fun w s => cmap iX s w)
            ((Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 5 × Fin (L + 3)) Bool).symm (k, r))
            (.inl 0) then (1 : ℝ) else 0) *
        Complex.normSq (prodState (Pi.single (fun _ => false) 1)
          (fun _ => U.mulVec (Pi.single (fun _ => false) 1))
          ((Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 5 × Fin (L + 3)) Bool).symm (k, r))) =
      if k = fun _ => false then
        (if majBit (fun j => r (j, Fin.ofNat (L + 3) 3)) then (1 : ℝ) else 0) *
          ∏ j, P fun q => r (j, q)
      else 0 := by
    intro k r
    change (if (majTrace L iX iF).foldl (fun w s => cmap iX s w) (Sum.elim k r) (.inl 0) then
        (1 : ℝ) else 0) * Complex.normSq (prodState (Pi.single (fun _ => false) 1)
          (fun _ => U.mulVec (Pi.single (fun _ => false) 1)) (Sum.elim k r)) = _
    rw [foldl_cmap_majTrace hne]
    simp only [prodState, Sum.elim_inl, Sum.elim_inr, mulVec_single_one]
    by_cases hk : k = fun _ => false
    · subst hk
      rw [if_pos rfl, Pi.single_eq_same, one_mul, map_prod]
      rfl
    · rw [if_neg hk, Pi.single_eq_of_ne hk, zero_mul, map_zero, mul_zero]
  simp only [h2]
  rw [Finset.sum_eq_single (fun _ => false) (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [if_true]
  -- the sum over the bits of the five copies
  rw [← Equiv.sum_comp (Equiv.curry (Fin 5) (Fin (L + 3)) Bool).symm]
  have h3' : (3 : ℕ) < L + 3 := by omega
  have h4 : ∀ ρ : Fin 5 → Fin (L + 3) → Bool,
      (if majBit (fun j => (Equiv.curry (Fin 5) (Fin (L + 3)) Bool).symm ρ
          (j, Fin.ofNat (L + 3) 3)) then (1 : ℝ) else 0) *
        ∏ j, P (fun q => (Equiv.curry (Fin 5) (Fin (L + 3)) Bool).symm ρ (j, q)) =
      (fun b : Fin 5 → Bool => if majBit b then (1 : ℝ) else 0)
          (fun j => (fun y : Fin (L + 3) → Bool => bitAt y 3) (ρ j)) * ∏ j, P (ρ j) := by
    intro ρ
    have : ∀ j, (Equiv.curry (Fin 5) (Fin (L + 3)) Bool).symm ρ (j, Fin.ofNat (L + 3) 3) =
        bitAt (ρ j) 3 := by
      intro j
      rw [bitAt, dif_pos h3']
      change ρ j (Fin.ofNat (L + 3) 3) = _
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt h3')
    simp only [this]
    rfl
  simp only [h4]
  rw [sum_pi_mul_prod (fun y : Fin (L + 3) → Bool => bitAt y 3) P
    (fun b => if majBit b then (1 : ℝ) else 0),
    sum_majBit_mul_prod fun b' => ∑ y : Fin (L + 3) → Bool, if bitAt y 3 = b' then P y else 0]
  -- the two probabilities
  have hp : (∑ y : Fin (L + 3) → Bool, if bitAt y 3 = true then P y else 0) =
      measureProb U (fun _ => false) {y | bitAt y 3 = true} := by
    simp only [measureProb, Set.indicator_apply, Set.mem_ofPred_eq, hP]
  have hq : (∑ y : Fin (L + 3) → Bool, if bitAt y 3 = false then P y else 0) =
      1 - measureProb U (fun _ => false) {y | bitAt y 3 = true} := by
    rw [← hp, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← sum_normSq_col hUu fun _ => false]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases bitAt y 3 <;> simp [hP]
  simp only [hp, hq, maj5]
  ring

end Complexity.CircuitAcceptance
