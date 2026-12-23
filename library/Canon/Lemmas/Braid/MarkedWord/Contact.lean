/-
Contacts: the marked letters between two arbitrary slots.
-/
import Canon.Lemmas.Braid.MarkedWord.PermHom
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Contacts in the monoid of marked braid words

A marked letter is a crossing preceded by a *contact* of its two strands. Conjugating by
permutations gives a contact `Braid.MarkedWord.contact j a b` of the mark `j` between any two
different slots `a`, `b`; it depends on the set `{a, b}` only, contacts between disjoint pairs of
slots commute, and permutations move contacts by renaming their slots. These are the relations
of a semidirect product, in which every class has the normal form "contacts, then a
permutation".

## Main definitions and results

* `Braid.MarkedWord.permConj`: conjugation by the class of a permutation.
* `Braid.MarkedWord.letterContact i j`: the contact of the two slots of the generator `i`, the
  marked letter `(i, j)` followed by the transposition of its slots.
* `Braid.MarkedWord.exists_contact`: the contacts between arbitrary slots and their relations.
* `Braid.MarkedWord.contact`: the contact with the mark `j` of the strands in two slots.
-/

namespace Braid

namespace MarkedWord

open BraidGroup

variable {n k : ℕ}

/-! ### Permutations of `Fin n` -/

/-- A subgroup of the symmetric group that contains the transpositions of the neighbours `l`,
`l + 1` for all `l ≥ m₀` contains every permutation that fixes the points below `m₀`. -/
theorem mem_of_forall_lt_apply_eq (H : Subgroup (Equiv.Perm (Fin n))) (m₀ : ℕ)
    (hH : ∀ l : Fin (n - 1), m₀ ≤ l.val → adjSwap n l ∈ H) (g : Equiv.Perm (Fin n))
    (hg : ∀ x : Fin n, x.val < m₀ → g x = x) : g ∈ H := by
  have key : ∀ d m : ℕ, m₀ ≤ m → m + d = n → ∀ g : Equiv.Perm (Fin n),
      (∀ x : Fin n, x.val < m → g x = x) → g ∈ H := by
    intro d
    induction d with
    | zero =>
      intro m _ hmn g hg
      have h1 : g = 1 := Equiv.ext fun x => hg x (by have := x.isLt; omega)
      rw [h1]
      exact H.one_mem
    | succ d ih =>
      intro m hm hmn g hg
      have hmn' : m < n := by omega
      -- the image of the point `m` is not below `m`
      have hy : m ≤ (g ⟨m, hmn'⟩).val := by
        by_contra hlt
        have h1 := hg (g ⟨m, hmn'⟩) (by omega)
        have h2 := congrArg Fin.val (g.injective h1)
        simp only at h2
        omega
      -- a product of transpositions of neighbours that sends `m` to a given point above it
      have hex : ∀ y : ℕ, m ≤ y → ∀ hy : y < n, ∃ h ∈ H, h ⟨m, hmn'⟩ = ⟨y, hy⟩ ∧
          ∀ x : Fin n, x.val < m → h x = x := by
        intro y hmy
        induction y, hmy using Nat.le_induction with
        | base => exact fun _ => ⟨1, H.one_mem, rfl, fun _ _ => rfl⟩
        | succ y hmy ihy =>
          intro hy
          obtain ⟨h, hh, h1, h2⟩ := ihy (by omega)
          refine ⟨adjSwap n ⟨y, by omega⟩ * h, H.mul_mem (hH _ (hm.trans hmy)) hh, ?_, ?_⟩
          · rw [Equiv.Perm.mul_apply, h1]
            exact Equiv.swap_apply_left _ _
          · intro x hx
            rw [Equiv.Perm.mul_apply, h2 x hx]
            exact Equiv.swap_apply_of_ne_of_ne (by rw [Ne, Fin.ext_iff]; simp only; omega)
              (by rw [Ne, Fin.ext_iff]; simp only; omega)
      obtain ⟨h, hh, h1, h2⟩ := hex _ hy (g ⟨m, hmn'⟩).isLt
      have hmem : h⁻¹ * g ∈ H := by
        refine ih (m + 1) (by omega) (by omega) _ fun x hx => ?_
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
        · rw [hg x hx, h2 x hx]
        · obtain rfl : x = ⟨m, hmn'⟩ := Fin.ext hx
          rw [h1]
      have h3 : g = h * (h⁻¹ * g) := by rw [mul_inv_cancel_left]
      rw [h3]
      exact H.mul_mem hh hmem
  rcases le_or_gt m₀ n with h | h
  · exact key (n - m₀) m₀ le_rfl (by omega) g hg
  · have h1 : g = 1 := Equiv.ext fun x => hg x (by have := x.isLt; omega)
    rw [h1]
    exact H.one_mem

/-- Two different points are sent to two given different points by a permutation that fixes all
the other points. -/
theorem exists_perm_apply_eq_and_fixes {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b) :
    ∃ g : Equiv.Perm (Fin n), g x = a ∧ g y = b ∧
      ∀ z, z ≠ x → z ≠ y → z ≠ a → z ≠ b → g z = z := by
  have h1 : Equiv.swap x a y ≠ a := fun h =>
    hxy ((Equiv.swap x a).injective ((Equiv.swap_apply_left x a).trans h.symm))
  have h2 : Equiv.swap x a y = y ∨ Equiv.swap x a y = x := by
    by_cases hya : y = a
    · right
      rw [hya, Equiv.swap_apply_right]
    · left
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) hya
  refine ⟨Equiv.swap (Equiv.swap x a y) b * Equiv.swap x a, ?_, ?_, fun z hzx hzy hza hzb => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) hab
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hza]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hzb
    rcases h2 with h2 | h2 <;> rw [h2] <;> assumption

/-- The product of the transpositions of `i`, `i + 1` and of `i + 1`, `i + 2` sends the slot
`i` to the slot `i + 1`. -/
theorem adjSwap_mul_adjSwap_apply_left (i i' : Fin (n - 1)) (h : i.val + 1 = i'.val) :
    (adjSwap n i * adjSwap n i') (left i) = left i' := by
  have h1 : adjSwap n i' (left i) = left i :=
    Equiv.swap_apply_of_ne_of_ne (by rw [Ne, Fin.ext_iff]; simp only [left]; omega)
      (by rw [Ne, Fin.ext_iff]; simp only [left]; omega)
  rw [Equiv.Perm.mul_apply, h1]
  exact (Equiv.swap_apply_left _ _).trans (Fin.ext h)

/-- The product of the transpositions of `i`, `i + 1` and of `i + 1`, `i + 2` sends the slot
`i + 1` to the slot `i + 2`. -/
theorem adjSwap_mul_adjSwap_apply_right (i i' : Fin (n - 1)) (h : i.val + 1 = i'.val) :
    (adjSwap n i * adjSwap n i') (right i) = right i' := by
  have h1 : adjSwap n i' (right i) = right i' := by
    have e : right i = left i' := Fin.ext h
    rw [e]
    exact Equiv.swap_apply_left _ _
  have h2 : adjSwap n i (right i') = right i' :=
    Equiv.swap_apply_of_ne_of_ne (by rw [Ne, Fin.ext_iff]; simp only [right]; omega)
      (by rw [Ne, Fin.ext_iff]; simp only [right]; omega)
  rw [Equiv.Perm.mul_apply, h1, h2]

/-! ### Conjugation by permutations -/

/-- Conjugation by the class of a permutation, an automorphism of the monoid of marked words
modulo the local relations. -/
noncomputable def permConj (n k : ℕ) : Equiv.Perm (Fin n) →* MulAut (Q n k) :=
  (MulDistribMulAction.toMulAut (ConjAct (Q n k)ˣ) (Q n k)).comp
    ((ConjAct.toConjAct (G := (Q n k)ˣ)).toMonoidHom.comp (permHom n k))

/-- Conjugation by the class of `g` sends `x` to `y` exactly when the class of `g`, moved from
the left of `x` to the right, turns `x` into `y`. -/
theorem permConj_eq_iff (g : Equiv.Perm (Fin n)) (x y : Q n k) :
    permConj n k g x = y ↔ (permHom n k g : Q n k) * x = y * permHom n k g :=
  Units.mul_inv_eq_iff_eq_mul (permHom n k g)

/-- Conjugation by a product of permutations. -/
theorem permConj_mul (g h : Equiv.Perm (Fin n)) (x : Q n k) :
    permConj n k (g * h) x = permConj n k g (permConj n k h x) := by
  rw [map_mul, MulAut.mul_apply]

/-- The class of the transposition of two neighbours is an involution. -/
theorem permHom_adjSwap_mul_self (i : Fin (n - 1)) :
    (permHom n k (adjSwap n i) : Q n k) * permHom n k (adjSwap n i) = 1 := by
  rw [← Units.val_mul, ← map_mul, adjSwap, Equiv.swap_mul_self, map_one, Units.val_one]

/-! ### The contact of two neighbouring slots -/

/-- The contact with the mark `j` of the two slots of the generator `i`: the marked letter
`(i, j)` followed by the transposition of its two slots. -/
noncomputable def letterContact (i : Fin (n - 1)) (j : Fin k) : Q n k :=
  mkQ [(i, Sum.inr j)] * permHom n k (adjSwap n i)

/-- A marked letter is the contact of its two slots followed by their transposition. -/
theorem mkQ_inr_eq_letterContact_mul (i : Fin (n - 1)) (j : Fin k) :
    mkQ [(i, (Sum.inr j : Bool ⊕ Fin k))] = letterContact i j * permHom n k (adjSwap n i) := by
  rw [letterContact, mul_assoc, permHom_adjSwap_mul_self, mul_one]

/-- A marked letter commutes with the transposition of its two slots. -/
theorem mkQ_inr_mul_permHom_adjSwap (i : Fin (n - 1)) (j : Fin k) :
    mkQ [(i, (Sum.inr j : Bool ⊕ Fin k))] * permHom n k (adjSwap n i) =
      permHom n k (adjSwap n i) * mkQ [(i, Sum.inr j)] := by
  rw [← mkQ_inl i true]
  exact mkQ_eq_of_rel (Rel.same i true j)

/-- The contact of two neighbouring slots is not changed by their transposition. -/
theorem permConj_adjSwap_letterContact (i : Fin (n - 1)) (j : Fin k) :
    permConj n k (adjSwap n i) (letterContact i j) = letterContact i j := by
  rw [permConj_eq_iff, letterContact, ← mul_assoc, ← mkQ_inr_mul_permHom_adjSwap]

/-- The contact of two neighbouring slots is not changed by the transposition of two neighbours
to the right of them. -/
theorem permConj_adjSwap_letterContact_of_le (i l : Fin (n - 1)) (j : Fin k)
    (h : i.val + 2 ≤ l.val) :
    permConj n k (adjSwap n l) (letterContact i j) = letterContact i j := by
  have h1 : mkQ [(i, (Sum.inr j : Bool ⊕ Fin k))] * permHom n k (adjSwap n l) =
      permHom n k (adjSwap n l) * mkQ [(i, Sum.inr j)] := by
    rw [← mkQ_inl l true]
    exact mkQ_eq_of_rel (Rel.far i l (Sum.inr j) (Sum.inl true) h)
  have h2 : (permHom n k (adjSwap n i) : Q n k) * permHom n k (adjSwap n l) =
      permHom n k (adjSwap n l) * permHom n k (adjSwap n i) := by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, adjSwap_comm n i l h]
  rw [permConj_eq_iff, letterContact, ← mul_assoc, ← h1, mul_assoc, ← h2, mul_assoc]

/-- Contacts of two pairs of neighbouring slots that are not neighbours commute. -/
theorem letterContact_commute (i l : Fin (n - 1)) (j j' : Fin k) (h : i.val + 2 ≤ l.val) :
    Commute (letterContact i j) (letterContact l j') := by
  have far : ∀ x y : Bool ⊕ Fin k, Commute (mkQ [(i, x)] : Q n k) (mkQ [(l, y)]) := fun x y =>
    mkQ_eq_of_rel (Rel.far i l x y h)
  unfold letterContact
  rw [← mkQ_inl i true, ← mkQ_inl l true]
  exact ((far _ _).mul_right (far _ _)).mul_left ((far _ _).mul_right (far _ _))

/-- The contact of the slots `i + 1`, `i + 2` is the contact of the slots `i`, `i + 1` conjugated
by a permutation that moves the first pair of slots to the second. -/
theorem permConj_letterContact_succ (i i' : Fin (n - 1)) (j : Fin k) (h : i.val + 1 = i'.val) :
    permConj n k (adjSwap n i * adjSwap n i') (letterContact i j) = letterContact i' j := by
  have h1 := permHom_adjSwap_mul_self (k := k) i
  have h2 := permHom_adjSwap_mul_self (k := k) i'
  have h3 : (permHom n k (adjSwap n i) : Q n k) * permHom n k (adjSwap n i') *
      permHom n k (adjSwap n i) = permHom n k (adjSwap n i') * permHom n k (adjSwap n i) *
        permHom n k (adjSwap n i') := by
    simp only [← Units.val_mul, ← map_mul, adjSwap_braid n i i' h]
  have h6 : mkQ [(i, (Sum.inr j : Bool ⊕ Fin k))] * permHom n k (adjSwap n i') *
      permHom n k (adjSwap n i) = permHom n k (adjSwap n i') * permHom n k (adjSwap n i) *
        mkQ [(i', Sum.inr j)] := by
    rw [← mkQ_inl i true, ← mkQ_inl i' true]
    exact mkQ_eq_of_rel (Rel.braid i i' (Sum.inr j) h)
  rw [permConj_eq_iff, map_mul, Units.val_mul, letterContact, letterContact]
  generalize (permHom n k (adjSwap n i) : Q n k) = si at *
  generalize (permHom n k (adjSwap n i') : Q n k) = sj at *
  generalize (mkQ [(i, (Sum.inr j : Bool ⊕ Fin k))] : Q n k) = ti at *
  generalize (mkQ [(i', (Sum.inr j : Bool ⊕ Fin k))] : Q n k) = tj at *
  have e : tj = si * sj * (ti * sj * si) := by
    rw [h6, ← mul_assoc, ← mul_assoc, mul_assoc si sj sj, h2, mul_one, h1, one_mul]
  have key : sj * si * sj * si * sj = si := by
    rw [← h3, mul_assoc (si * sj) si si, h1, mul_one, mul_assoc, h2, mul_one]
  calc si * sj * (ti * si) = si * sj * ti * (sj * si * sj * si * sj) := by
        rw [key, mul_assoc (si * sj)]
    _ = si * sj * (ti * sj * si) * sj * (si * sj) := by simp only [mul_assoc]
    _ = tj * sj * (si * sj) := by rw [← e]

/-! ### The contact of the first two slots and its conjugates -/

/-- The contact of the first two slots is not changed by a permutation that fixes them. -/
theorem permConj_letterContact_zero_of_apply_eq (hn : 2 ≤ n) (j : Fin k)
    (g : Equiv.Perm (Fin n)) (h0 : g ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (h1 : g ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    permConj n k g (letterContact ⟨0, by omega⟩ j) = letterContact ⟨0, by omega⟩ j := by
  have hmem : g ∈ (MulAction.stabilizer (MulAut (Q n k))
      (letterContact (⟨0, by omega⟩ : Fin (n - 1)) j)).comap (permConj n k) := by
    refine mem_of_forall_lt_apply_eq _ 2 (fun l hl => ?_) g fun x hx => ?_
    · exact permConj_adjSwap_letterContact_of_le _ l j hl
    · have hx' : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
        rw [Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
      rcases hx' with e | e
      · rw [e]
        exact h0
      · rw [e]
        exact h1
  exact hmem

/-- The conjugate of the contact of the first two slots by a permutation depends only on the
images of the two slots. -/
theorem permConj_letterContact_zero_congr (hn : 2 ≤ n) (j : Fin k) {g g' : Equiv.Perm (Fin n)}
    (h0 : g ⟨0, by omega⟩ = g' ⟨0, by omega⟩) (h1 : g ⟨1, by omega⟩ = g' ⟨1, by omega⟩) :
    permConj n k g (letterContact ⟨0, by omega⟩ j) =
      permConj n k g' (letterContact ⟨0, by omega⟩ j) := by
  have h2 : permConj n k (g⁻¹ * g') (letterContact ⟨0, by omega⟩ j) =
      letterContact ⟨0, by omega⟩ j :=
    permConj_letterContact_zero_of_apply_eq hn j (g⁻¹ * g')
      (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h0])
      (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h1])
  calc permConj n k g (letterContact ⟨0, by omega⟩ j)
      = permConj n k g (permConj n k (g⁻¹ * g') (letterContact ⟨0, by omega⟩ j)) := by rw [h2]
    _ = permConj n k (g * (g⁻¹ * g')) (letterContact ⟨0, by omega⟩ j) :=
        (permConj_mul _ _ _).symm
    _ = permConj n k g' (letterContact ⟨0, by omega⟩ j) := by rw [mul_inv_cancel_left]

/-- The conjugate of the contact of the first two slots by a permutation does not change when
the images of the two slots are exchanged. -/
theorem permConj_letterContact_zero_swap (hn : 2 ≤ n) (j : Fin k) {g g' : Equiv.Perm (Fin n)}
    (h0 : g ⟨0, by omega⟩ = g' ⟨1, by omega⟩) (h1 : g ⟨1, by omega⟩ = g' ⟨0, by omega⟩) :
    permConj n k g (letterContact ⟨0, by omega⟩ j) =
      permConj n k g' (letterContact ⟨0, by omega⟩ j) := by
  have e0 : (g' * adjSwap n ⟨0, by omega⟩) ⟨0, by omega⟩ = g' ⟨1, by omega⟩ := by
    rw [Equiv.Perm.mul_apply]
    exact congrArg g' (Equiv.swap_apply_left _ _)
  have e1 : (g' * adjSwap n ⟨0, by omega⟩) ⟨1, by omega⟩ = g' ⟨0, by omega⟩ := by
    rw [Equiv.Perm.mul_apply]
    exact congrArg g' (Equiv.swap_apply_right _ _)
  calc permConj n k g (letterContact ⟨0, by omega⟩ j)
      = permConj n k (g' * adjSwap n ⟨0, by omega⟩) (letterContact ⟨0, by omega⟩ j) :=
        permConj_letterContact_zero_congr hn j (h0.trans e0.symm) (h1.trans e1.symm)
    _ = permConj n k g' (permConj n k (adjSwap n ⟨0, by omega⟩)
          (letterContact ⟨0, by omega⟩ j)) := permConj_mul _ _ _
    _ = permConj n k g' (letterContact ⟨0, by omega⟩ j) := by
        rw [permConj_adjSwap_letterContact]

/-- The contact of two neighbouring slots is the conjugate of the contact of the first two
slots by any permutation that sends the first two slots to them. -/
theorem letterContact_eq_permConj (hn : 2 ≤ n) (j : Fin k) (i : Fin (n - 1))
    (g : Equiv.Perm (Fin n)) (h0 : g ⟨0, by omega⟩ = left i) (h1 : g ⟨1, by omega⟩ = right i) :
    letterContact i j = permConj n k g (letterContact ⟨0, by omega⟩ j) := by
  obtain ⟨v, hv⟩ := i
  induction v generalizing g with
  | zero => exact (permConj_letterContact_zero_of_apply_eq hn j g h0 h1).symm
  | succ v ih =>
    have hv' : v < n - 1 := by omega
    have e0 := adjSwap_mul_adjSwap_apply_left (n := n) ⟨v, hv'⟩ ⟨v + 1, hv⟩ rfl
    have e1 := adjSwap_mul_adjSwap_apply_right (n := n) ⟨v, hv'⟩ ⟨v + 1, hv⟩ rfl
    have h2 := ih ((adjSwap n ⟨v, hv'⟩ * adjSwap n ⟨v + 1, hv⟩)⁻¹ * g) hv'
      (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h0, e0])
      (by rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h1, e1])
    rw [← permConj_letterContact_succ ⟨v, hv'⟩ ⟨v + 1, hv⟩ j rfl, h2, ← permConj_mul,
      mul_inv_cancel_left]

/-! ### Contacts -/

/-- There are elements `c j a b` of the monoid of marked words modulo the local relations - the
contact with the mark `j` of the strands in the slots `a` and `b` - that are trivial when the
two slots are equal, symmetric in the two slots, are moved by the permutations according to the
slots, commute when their pairs of slots are disjoint, and give the marked letter `(i, j)` as
the contact of its two slots followed by their transposition. -/
theorem exists_contact (n k : ℕ) : ∃ c : Fin k → Fin n → Fin n → Q n k,
    (∀ j a, c j a a = 1) ∧
    (∀ j a b, c j a b = c j b a) ∧
    (∀ (g : Equiv.Perm (Fin n)) j a b,
      (permHom n k g : Q n k) * c j a b = c j (g a) (g b) * permHom n k g) ∧
    (∀ j j' a b a' b', a ≠ a' → a ≠ b' → b ≠ a' → b ≠ b' → Commute (c j a b) (c j' a' b')) ∧
    (∀ (i : Fin (n - 1)) (j : Fin k), mkQ [(i, Sum.inr j)] =
      c j (left i) (right i) * permHom n k (BraidGroup.adjSwap n i)) := by
  rcases lt_or_ge n 2 with hn | hn
  · -- there are no letters
    exact ⟨fun _ _ _ => 1, fun _ _ => rfl, fun _ _ _ => rfl,
      fun g _ _ _ => by rw [mul_one, one_mul], fun _ _ _ _ _ _ _ _ _ _ => Commute.one_left _,
      fun i => absurd i.isLt (by omega)⟩
  -- a permutation that sends the first two slots to two given slots
  have hex : ∀ a b : Fin n, a ≠ b →
      ∃ g : Equiv.Perm (Fin n), g ⟨0, by omega⟩ = a ∧ g ⟨1, by omega⟩ = b := fun a b hab => by
    obtain ⟨g, h0, h1, -⟩ := exists_perm_apply_eq_and_fixes (x := (⟨0, by omega⟩ : Fin n))
      (y := ⟨1, by omega⟩) (by rw [Ne, Fin.ext_iff]; simp) hab
    exact ⟨g, h0, h1⟩
  classical
  let c : Fin k → Fin n → Fin n → Q n k := fun j a b =>
    if hab : a = b then 1
    else permConj n k (Classical.choose (hex a b hab)) (letterContact ⟨0, by omega⟩ j)
  have hc1 : ∀ j a b, a = b → c j a b = 1 := fun j a b hab => dif_pos hab
  have hc : ∀ j a b (g : Equiv.Perm (Fin n)), a ≠ b → g ⟨0, by omega⟩ = a →
      g ⟨1, by omega⟩ = b → c j a b = permConj n k g (letterContact ⟨0, by omega⟩ j) := by
    intro j a b g hab h0 h1
    have hs := Classical.choose_spec (hex a b hab)
    have e : c j a b = permConj n k (Classical.choose (hex a b hab))
        (letterContact ⟨0, by omega⟩ j) := dif_neg hab
    rw [e]
    exact permConj_letterContact_zero_congr hn j (hs.1.trans h0.symm) (hs.2.trans h1.symm)
  refine ⟨c, fun j a => hc1 j a a rfl, fun j a b => ?_, fun g j a b => ?_,
    fun j j' a b a' b' h1 h2 h3 h4 => ?_, fun i j => ?_⟩
  · -- symmetry
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨g, h0, h1⟩ := hex a b hab
    obtain ⟨g', h0', h1'⟩ := hex b a (Ne.symm hab)
    rw [hc j a b g hab h0 h1, hc j b a g' (Ne.symm hab) h0' h1']
    exact permConj_letterContact_zero_swap hn j (h0.trans h1'.symm) (h1.trans h0'.symm)
  · -- permutations rename the slots
    by_cases hab : a = b
    · rw [hc1 j a b hab, hc1 j (g a) (g b) (congrArg g hab), mul_one, one_mul]
    obtain ⟨h, h0, h1⟩ := hex a b hab
    rw [hc j a b h hab h0 h1, hc j (g a) (g b) (g * h) (fun e => hab (g.injective e))
      (by rw [Equiv.Perm.mul_apply, h0]) (by rw [Equiv.Perm.mul_apply, h1]), ← permConj_eq_iff,
      permConj_mul]
  · -- contacts of disjoint pairs of slots commute
    by_cases hab : a = b
    · rw [hc1 j a b hab]
      exact Commute.one_left _
    by_cases hab' : a' = b'
    · rw [hc1 j' a' b' hab']
      exact Commute.one_right _
    obtain ⟨g, h0, h1'⟩ := hex a b hab
    -- seen from the first two slots, the other two slots lie to the right of them
    have hge : ∀ x : Fin n, x ≠ a → x ≠ b → 2 ≤ (g.symm x).val := by
      intro x hxa hxb
      by_contra hlt
      have hx : g.symm x = ⟨0, by omega⟩ ∨ g.symm x = ⟨1, by omega⟩ := by
        rw [Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
      rcases hx with e | e
      · exact hxa (by rw [← h0, ← e, Equiv.apply_symm_apply])
      · exact hxb (by rw [← h1', ← e, Equiv.apply_symm_apply])
    have h2a := hge a' (Ne.symm h1) (Ne.symm h3)
    have h2b := hge b' (Ne.symm h2) (Ne.symm h4)
    have hne : g.symm a' ≠ g.symm b' := fun e => hab' (g.symm.injective e)
    have hn4 : 4 ≤ n := by
      have ha := (g.symm a').isLt
      have hb := (g.symm b').isLt
      have hv : (g.symm a').val ≠ (g.symm b').val := fun e => hne (Fin.ext e)
      omega
    -- a permutation that fixes the first two slots and sends the next two to them
    obtain ⟨h, hh2, hh3, hfix⟩ := exists_perm_apply_eq_and_fixes (x := (⟨2, by omega⟩ : Fin n))
      (y := ⟨3, by omega⟩) (by rw [Ne, Fin.ext_iff]; simp) hne
    have hh0 : h ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      hfix _ (by rw [Ne, Fin.ext_iff]; simp) (by rw [Ne, Fin.ext_iff]; simp)
        (by rw [Ne, Fin.ext_iff]; simp only; omega) (by rw [Ne, Fin.ext_iff]; simp only; omega)
    have hh1 : h ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      hfix _ (by rw [Ne, Fin.ext_iff]; simp) (by rw [Ne, Fin.ext_iff]; simp)
        (by rw [Ne, Fin.ext_iff]; simp only; omega) (by rw [Ne, Fin.ext_iff]; simp only; omega)
    obtain ⟨g₂, hg0, hg1⟩ := hex ⟨2, by omega⟩ ⟨3, by omega⟩ (by rw [Ne, Fin.ext_iff]; simp)
    have e1 : c j a b = permConj n k (g * h) (letterContact ⟨0, by omega⟩ j) :=
      hc j a b (g * h) hab (by rw [Equiv.Perm.mul_apply, hh0, h0])
        (by rw [Equiv.Perm.mul_apply, hh1, h1'])
    have e2 : c j' a' b' = permConj n k (g * h * g₂) (letterContact ⟨0, by omega⟩ j') :=
      hc j' a' b' (g * h * g₂) hab'
        (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg0, hh2, Equiv.apply_symm_apply])
        (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg1, hh3, Equiv.apply_symm_apply])
    rw [e1, e2, permConj_mul (g * h) g₂,
      ← letterContact_eq_permConj hn j' ⟨2, by omega⟩ g₂ hg0 hg1]
    exact (letterContact_commute (⟨0, by omega⟩ : Fin (n - 1)) ⟨2, by omega⟩ j j'
      (by simp)).map (permConj n k (g * h))
  · -- a marked letter
    have hne : left i ≠ right i := by
      rw [Ne, Fin.ext_iff]
      simp [left, right]
    obtain ⟨g, h0, h1⟩ := hex _ _ hne
    rw [hc j _ _ g hne h0 h1, ← letterContact_eq_permConj hn j i g h0 h1]
    exact mkQ_inr_eq_letterContact_mul i j

/-- The contact with the mark `j` of the strands in the slots `a` and `b`. -/
noncomputable def contact (j : Fin k) (a b : Fin n) : Q n k :=
  Classical.choose (exists_contact n k) j a b

/-- The contact of a slot with itself is trivial. -/
theorem contact_self (j : Fin k) (a : Fin n) : contact j a a = 1 :=
  (Classical.choose_spec (exists_contact n k)).1 j a

/-- A contact does not depend on the order of its two slots. -/
theorem contact_comm (j : Fin k) (a b : Fin n) : contact j a b = contact j b a :=
  (Classical.choose_spec (exists_contact n k)).2.1 j a b

/-- The class of a permutation moves past a contact by renaming its slots. -/
theorem permHom_mul_contact (g : Equiv.Perm (Fin n)) (j : Fin k) (a b : Fin n) :
    (permHom n k g : Q n k) * contact j a b = contact j (g a) (g b) * permHom n k g :=
  (Classical.choose_spec (exists_contact n k)).2.2.1 g j a b

/-- Contacts between disjoint pairs of slots commute. -/
theorem contact_commute (j j' : Fin k) {a b a' b' : Fin n} (h₁ : a ≠ a') (h₂ : a ≠ b')
    (h₃ : b ≠ a') (h₄ : b ≠ b') : Commute (contact j a b) (contact j' a' b') :=
  (Classical.choose_spec (exists_contact n k)).2.2.2.1 j j' a b a' b' h₁ h₂ h₃ h₄

/-- A marked letter is the contact of its two slots followed by their transposition. -/
theorem mkQ_inr (i : Fin (n - 1)) (j : Fin k) :
    mkQ [(i, (Sum.inr j : Bool ⊕ Fin k))] =
      contact j (left i) (right i) * permHom n k (BraidGroup.adjSwap n i) :=
  (Classical.choose_spec (exists_contact n k)).2.2.2.2 i j

end MarkedWord

end Braid
