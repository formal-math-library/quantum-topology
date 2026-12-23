/-
Removing a slot without contacts.
-/
import Canon.Lemmas.Braid.MarkedWord.Data
import Mathlib.Data.List.Rotate

/-!
# Removing a slot without contacts

A slot without contacts of a valid list of contacts on at least two slots is removed by the
inverse of the move that adds a slot: after a renaming of the slots it is the last slot, and the
list is obtained by adding it to the list on the other slots, whose cycle skips it.
-/

namespace Braid

namespace MarkedWord

/-- The permutation `upPerm p` moves the first slots as `p` does. -/
private theorem upPerm_castSucc {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    upPerm p x.castSucc = (p x).castSucc :=
  Equiv.Perm.viaFintypeEmbedding_apply_image p Fin.castSuccEmb x

/-- The permutation `upPerm p` fixes the last slot. -/
private theorem upPerm_last {n : ℕ} (p : Equiv.Perm (Fin n)) :
    upPerm p (Fin.last n) = Fin.last n :=
  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range p Fin.castSuccEmb (by
    rintro ⟨x, hx⟩
    exact (Fin.castSucc_lt_last x).ne hx)

/-- A permutation of `m + 1` slots that fixes the last slot is `upPerm p` for a permutation `p`
of the first `m` slots. -/
private theorem exists_upPerm_eq {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hσ : σ (Fin.last m) = Fin.last m) : ∃ p : Equiv.Perm (Fin m), upPerm p = σ := by
  have h1 : ∀ x : Fin m, σ x.castSucc ≠ Fin.last m := fun x hx =>
    (Fin.castSucc_lt_last x).ne (σ.injective (hx.trans hσ.symm))
  have h2 : ∀ x : Fin m, σ.symm x.castSucc ≠ Fin.last m := fun x hx => by
    have h3 : x.castSucc = Fin.last m := by rw [← hσ, ← hx, Equiv.apply_symm_apply]
    exact (Fin.castSucc_lt_last x).ne h3
  refine ⟨⟨fun x => (σ x.castSucc).castPred (h1 x), fun x => (σ.symm x.castSucc).castPred (h2 x),
    fun x => by simp, fun x => by simp⟩, ?_⟩
  ext x
  induction x using Fin.lastCases with
  | last => rw [upPerm_last, hσ]
  | cast x =>
    rw [upPerm_castSucc]
    simp

/-- A permutation of `Fin n` all of whose points lie in the cycle of `k₀` is a cycle on all
points. -/
private theorem isCycleOn_univ_of_sameCycle {n : ℕ} {p : Equiv.Perm (Fin n)} {k₀ : Fin n}
    (hp : ∀ s, p.SameCycle k₀ s) :
    p.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
  refine ⟨?_, fun x _ y _ => (hp x).symm.trans (hp y)⟩
  rw [Finset.coe_univ]
  exact p.bijective.bijOn_univ

namespace Data

variable {n m k : ℕ}

/-! ### Marks of a turn and Gauss words under renaming -/

/-- Renaming the slots by an injective map does not change the marks met in a turn. -/
private theorem turnMarks_map_relabelC {h : Fin n → Fin m} (hh : Function.Injective h)
    (cs : List (Fin k × Fin n × Fin n)) (x : Fin n) :
    turnMarks (cs.map (relabelC h)) (h x) = turnMarks cs x := by
  unfold turnMarks
  rw [List.filter_map, List.map_map]
  have h1 : ((fun c : Fin k × Fin m × Fin m => decide (c.2.1 = h x ∨ c.2.2 = h x)) ∘ relabelC h) =
      fun c => decide (c.2.1 = x ∨ c.2.2 = x) := by
    funext c
    simp [relabelC, hh.eq_iff]
  rw [h1]
  rfl

/-- A slot meets no mark exactly when it is not a slot of any contact. -/
private theorem turnMarks_eq_nil_iff (cs : List (Fin k × Fin n × Fin n)) (x : Fin n) :
    turnMarks cs x = [] ↔ ∀ c ∈ cs, c.2.1 ≠ x ∧ c.2.2 ≠ x := by
  simp [turnMarks, List.filter_eq_nil_iff]

/-- Renaming the slots does not change the Gauss word. -/
private theorem gauss_relabel (d : Data n k) (h : Equiv.Perm (Fin n)) (k₀ : Fin n) :
    (d.relabel h).gauss (h k₀) = d.gauss k₀ := by
  unfold gauss
  congr 1
  funext τ
  have h1 : ((d.relabel h).perm ^ τ) (h k₀) = h ((d.perm ^ τ) k₀) := by
    simp [relabel, conj_pow]
  rw [h1]
  exact turnMarks_map_relabelC h.injective _ _

/-- Renaming the slots of a valid list of contacts gives a valid list. -/
private theorem Valid.relabel {d : Data n k} {k₀ : Fin n} (hd : d.Valid k₀)
    (h : Equiv.Perm (Fin n)) : (d.relabel h).Valid (h k₀) where
  ne := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact fun h' => hd.ne c' hc' (h.injective h')
  marks := by
    intro j
    have h1 : (d.relabel h).contacts.map Prod.fst = d.contacts.map Prod.fst := by
      simp [Data.relabel, List.map_map, Function.comp_def, relabelC]
    rw [h1]
    exact hd.marks j
  cycle := by
    intro s
    have h1 := hd.cycle (h⁻¹ s)
    show (h * d.perm * h⁻¹).SameCycle (h k₀) s
    rw [Equiv.Perm.sameCycle_conj]
    simpa using h1

/-! ### The base point of the Gauss word -/

/-- Starting one slot later along the cycle rotates the Gauss word. -/
private theorem gauss_apply_isRotated (d : Data n k) (s : Fin n) (hs : (d.perm ^ n) s = s) :
    d.gauss (d.perm s) ~r d.gauss s := by
  cases n with
  | zero => exact s.elim0
  | succ n =>
    have h1 : d.gauss s = turnMarks d.contacts s ++
        (List.range n).flatMap fun τ => turnMarks d.contacts ((d.perm ^ (τ + 1)) s) := by
      simp [gauss, List.range_succ_eq_map, List.flatMap_map]
    have h2 : d.gauss (d.perm s) =
        ((List.range n).flatMap fun τ => turnMarks d.contacts ((d.perm ^ (τ + 1)) s)) ++
          turnMarks d.contacts s := by
      have h3 : (d.perm ^ n) (d.perm s) = s := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ]
        exact hs
      simp [gauss, List.range_succ, pow_succ, h3]
    rw [h1, h2]
    exact List.isRotated_append

/-- The Gauss words of a list of contacts whose slots form one cycle, read from two slots, are
rotations of each other. -/
private theorem gauss_isRotated (d : Data n k) {k₀ : Fin n} (hcyc : ∀ s, d.perm.SameCycle k₀ s)
    (s : Fin n) : d.gauss s ~r d.gauss k₀ := by
  obtain ⟨i, rfl⟩ := (hcyc s).exists_nat_pow_eq
  induction i with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine (gauss_apply_isRotated d _ ?_).trans ih
    have h1 := (isCycleOn_univ_of_sameCycle hcyc).pow_card_apply
      (Finset.mem_univ ((d.perm ^ i) k₀))
    simpa using h1

/-! ### The cycle of a list with an added slot -/

/-- In a list with an added slot, the added slot is followed by the slot `a`. -/
private theorem stab_perm_last (e : Data m k) (a : Fin m) :
    (e.stab a).perm (Fin.last m) = a.castSucc := by
  simp [stab, upPerm_last]

/-- In a list with an added slot, a slot not followed by `a` is followed by the same slot as
before. -/
private theorem stab_perm_castSucc_of_ne (e : Data m k) (a : Fin m) {x : Fin m}
    (hx : e.perm x ≠ a) : (e.stab a).perm x.castSucc = (e.perm x).castSucc := by
  simp only [stab, Equiv.Perm.mul_apply, upPerm_castSucc]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (Fin.castSucc_injective m h))
    (Fin.castSucc_lt_last _).ne

/-- In a list with an added slot, the slot that was followed by `a` is followed by the added
slot. -/
private theorem stab_perm_castSucc_of_eq (e : Data m k) (a : Fin m) {x : Fin m}
    (hx : e.perm x = a) : (e.stab a).perm x.castSucc = Fin.last m := by
  simp [stab, upPerm_castSucc, hx]

/-- In a list with an added slot, the cycle of `a` runs as before as long as it does not come
back to `a`. -/
private theorem stab_perm_pow_castSucc (e : Data m k) (a : Fin m) (t : ℕ)
    (h : ∀ τ, 0 < τ → τ ≤ t → (e.perm ^ τ) a ≠ a) :
    ((e.stab a).perm ^ t) a.castSucc = ((e.perm ^ t) a).castSucc := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih fun τ h0 hτ => h τ h0 (by omega), pow_succ',
      Equiv.Perm.mul_apply]
    refine stab_perm_castSucc_of_ne e a ?_
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    exact h (t + 1) (by omega) le_rfl

/-- If the slots of a list with an added slot form one cycle, the cycle of `a` in the list
without the added slot does not come back to `a` before all slots are visited. -/
private theorem perm_pow_ne_of_stab (e : Data m k) (a : Fin m) {k₀ : Fin (m + 1)}
    (hcyc : ∀ s, (e.stab a).perm.SameCycle k₀ s) :
    ∀ t, 0 < t → t < m → (e.perm ^ t) a ≠ a := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h0 hm heq
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 := stab_perm_pow_castSucc e a t' fun τ hτ0 hτ => ih τ (by omega) hτ0 (by omega)
    have h2 : ((e.stab a).perm ^ (t' + 1)) a.castSucc = Fin.last m := by
      rw [pow_succ', Equiv.Perm.mul_apply, h1]
      refine stab_perm_castSucc_of_eq e a ?_
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact heq
    have h3 : ((e.stab a).perm ^ (t' + 1 + 1)) a.castSucc = a.castSucc := by
      rw [pow_succ', Equiv.Perm.mul_apply, h2, stab_perm_last]
    have h4 := ((isCycleOn_univ_of_sameCycle hcyc).pow_apply_eq (Finset.mem_univ _)).1 h3
    simp only [Finset.card_univ, Fintype.card_fin] at h4
    exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

/-- If the slots of a list with an added slot form one cycle, so do the slots of the list
without the added slot. -/
private theorem sameCycle_of_stab (e : Data m k) (a : Fin m) {k₀ : Fin (m + 1)}
    (hcyc : ∀ s, (e.stab a).perm.SameCycle k₀ s) (s : Fin m) : e.perm.SameCycle a s := by
  have hne := perm_pow_ne_of_stab e a hcyc
  have hlt : ∀ i j : ℕ, i < j → j < m → (e.perm ^ i) a ≠ (e.perm ^ j) a := by
    intro i j hij hj heq
    have h1 : j = i + (j - i) := by omega
    rw [h1, pow_add, Equiv.Perm.mul_apply] at heq
    exact hne (j - i) (by omega) (by omega) ((e.perm ^ i).injective heq).symm
  have hinj : Function.Injective fun i : Fin m => (e.perm ^ (i : ℕ)) a := by
    intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with h | h
    · exact hlt i j h j.isLt hij
    · exact hlt j i h i.isLt hij.symm
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) s
  exact ⟨(i : ℕ), by simpa using hi⟩

/-- If the slots of a list with an added slot form one cycle, its Gauss word read from the added
slot is the Gauss word of the list without the added slot, read from the slot `a`. -/
private theorem gauss_stab_last (e : Data m k) (a : Fin m) {k₀ : Fin (m + 1)}
    (hcyc : ∀ s, (e.stab a).perm.SameCycle k₀ s) :
    (e.stab a).gauss (Fin.last m) = e.gauss a := by
  have hne := perm_pow_ne_of_stab e a hcyc
  have h0 : turnMarks (e.stab a).contacts (Fin.last m) = [] := by
    rw [turnMarks_eq_nil_iff]
    intro c hc
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
    exact ⟨(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne⟩
  unfold gauss
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, pow_zero, Equiv.Perm.one_apply,
    h0, List.nil_append]
  refine List.flatMap_congr fun τ hτ => ?_
  have hτ' := List.mem_range.1 hτ
  show turnMarks _ (((e.stab a).perm ^ (τ + 1)) (Fin.last m)) = _
  rw [pow_succ, Equiv.Perm.mul_apply, stab_perm_last,
    stab_perm_pow_castSucc e a τ fun t h0 ht => hne t h0 (by omega)]
  exact turnMarks_map_relabelC (Fin.castSucc_injective m) _ _

/-! ### Removing the slot -/

/-- A valid list of contacts on at least two slots, one of which has no contact, is related, by
every equivalence relation closed under the six moves, to a valid list on one slot less with the
same Gauss word up to rotation. -/
theorem IsMoveClosed.exists_remove_step {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (d : Data (m + 1) k) (k₀ : Fin (m + 1)) (hd : d.Valid k₀)
    (hm : 1 ≤ m) (y : Fin (m + 1)) (hy : turnMarks d.contacts y = []) :
    ∃ (e : Data m k) (x₀ : Fin m), e.Valid x₀ ∧ e.gauss x₀ ~r d.gauss k₀ ∧
      R ⟨m, e⟩ ⟨m + 1, d⟩ := by
  -- rename the slots so that the slot without contacts is the last one
  set h : Equiv.Perm (Fin (m + 1)) := Equiv.swap y (Fin.last m) with hh
  have hd' : (d.relabel h).Valid (h k₀) := hd.relabel h
  have hlast : turnMarks (d.relabel h).contacts (Fin.last m) = [] := by
    have h1 : h y = Fin.last m := Equiv.swap_apply_left _ _
    rw [← h1]
    exact (turnMarks_map_relabelC h.injective _ _).trans hy
  -- the last slot is not alone in its cycle
  have hq : (d.relabel h).perm (Fin.last m) ≠ Fin.last m := by
    intro hfix
    have h1 : h k₀ = Fin.last m := (hd'.cycle (Fin.last m)).eq_of_right hfix
    have h2 := hd'.cycle (0 : Fin (m + 1))
    rw [h1] at h2
    have h3 := congrArg Fin.val (h2.eq_of_left hfix)
    simp at h3
    omega
  obtain ⟨a, ha⟩ : ∃ a : Fin m, a.castSucc = (d.relabel h).perm (Fin.last m) :=
    ⟨Fin.castPred _ hq, Fin.castSucc_castPred _ _⟩
  -- the cycle without the last slot, and the contacts read on the first `m` slots
  obtain ⟨p, hp⟩ := exists_upPerm_eq (Equiv.swap a.castSucc (Fin.last m) * (d.relabel h).perm)
    (by rw [Equiv.Perm.mul_apply, ← ha, Equiv.swap_apply_left])
  obtain ⟨cs, hcs⟩ : (d.relabel h).contacts ∈
      Set.range (List.map (relabelC (Fin.castSucc : Fin m → Fin (m + 1)))) := by
    rw [Set.range_list_map]
    intro c hc
    obtain ⟨h1, h2⟩ := (turnMarks_eq_nil_iff _ _).1 hlast c hc
    exact ⟨(c.1, c.2.1.castPred h1, c.2.2.castPred h2), by simp [relabelC]⟩
  have hstab : (⟨cs, p⟩ : Data m k).stab a = d.relabel h := by
    show (⟨cs.map (relabelC Fin.castSucc), Equiv.swap a.castSucc (Fin.last m) * upPerm p⟩ :
      Data (m + 1) k) = _
    rw [hcs, hp, Equiv.swap_mul_self_mul]
  have hcyc : ∀ s, ((⟨cs, p⟩ : Data m k).stab a).perm.SameCycle (h k₀) s := by
    rw [hstab]
    exact hd'.cycle
  refine ⟨⟨cs, p⟩, a, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc h'
    exact hd'.ne (relabelC Fin.castSucc c) (by rw [← hcs]; exact List.mem_map_of_mem hc)
      (congrArg Fin.castSucc h')
  · intro j
    have h1 : cs.map Prod.fst = (d.relabel h).contacts.map Prod.fst := by
      rw [← hcs, List.map_map]
      rfl
    show (cs.map Prod.fst).count j = 1
    rw [h1]
    exact hd'.marks j
  · exact sameCycle_of_stab ⟨cs, p⟩ a hcyc
  · rw [← gauss_stab_last ⟨cs, p⟩ a hcyc, hstab, ← gauss_relabel d h k₀]
    exact gauss_isRotated _ hd'.cycle _
  · have h1 := hR.stab ⟨cs, p⟩ a
    rw [hstab] at h1
    exact hR.equiv.trans h1 (hR.equiv.symm (hR.relabel d h))

end Data

end MarkedWord

end Braid
