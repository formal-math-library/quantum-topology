/-
The components of the closures of a family of braid words and their linking numbers.
-/
import Canon.Lemmas.Braid.ClosedBraid.StrandSubset
import Canon.Lemmas.Braid.ColourLinking
import Canon.Lemmas.Braid.ShiftedStrand
import Canon.Lemmas.Braid.TrivialJonesComponents
import Canon.Lemmas.Braid.TrivialJonesFan
import Canon.Lemmas.Burau.TrivialJonesInner

/-!
# The components of the closed braids of `fanWord n j`

The closure of the word `Braid.TrivialJones.fanWord n j` has `j + 2` components.  The component `1`
is the closed braid of the word `Braid.TrivialJones.innerWord n`, and the component `i + 2` comes
from the word `Braid.TrivialJones.ringWord` that is added in the step number `i`.  The component `0`
has linking number `2` with each of the last `j` components and `0` with the component `1`; of the
other pairs exactly the components `i + 1` and `i + 2` are linked, with linking number `-2`.

The components are followed through the word as colours of its strands (`Braid.coloursAfter`).

## Main results

* `Braid.TrivialJones.fanColour`: the component on which a strand lies.
* `Braid.TrivialJones.exists_isClosedBraidFrom_fanWord`: a closed braid of `fanWord n j`, its
  component `1` and its linking numbers.
-/

open scoped Manifold

namespace Braid

/-! ### The cycles of a product -/

/-- If two permutations move at most one common point, the cycles of each of them lie in cycles of
their product. -/
theorem sameCycle_mul {A : Type*} [Finite A] {σ ρ : Equiv.Perm A} {p : A}
    (h : ∀ a, a ≠ p → σ a = a ∨ ρ a = a) :
    (∀ a b, σ.SameCycle a b → (σ * ρ).SameCycle a b) ∧
      ∀ a b, ρ.SameCycle a b → (σ * ρ).SameCycle a b := by
  have hstep : ∀ {π : Equiv.Perm A}, (∀ a, (σ * ρ).SameCycle a (π a)) → ∀ a b, π.SameCycle a b →
      (σ * ρ).SameCycle a b := by
    intro π hπ a b hab
    obtain ⟨i, rfl⟩ := hab.exists_nat_pow_eq
    induction i with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih ⟨i, by simp⟩).trans (hπ _)
  -- the cycle of the common point
  have hp : ∀ i : ℕ, (σ * ρ).SameCycle (σ p) ((σ ^ (i + 1)) p) := by
    intro i
    induction i with
    | zero => rw [zero_add, pow_one]
    | succ i ih =>
      rw [pow_succ' σ (i + 1), Equiv.Perm.mul_apply]
      by_cases hi : (σ ^ (i + 1)) p = p
      · rw [hi]
      · rcases h _ hi with h1 | h1
        · rwa [h1]
        · refine ih.trans ⟨1, ?_⟩
          rw [zpow_one, Equiv.Perm.mul_apply, h1]
  have hσ : ∀ a, (σ * ρ).SameCycle a (σ a) := by
    intro a
    by_cases ha : a = p
    · subst ha
      have h1 := hp (orderOf σ - 1)
      rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one, Equiv.Perm.one_apply] at h1
      exact h1.symm
    · rcases h a ha with h1 | h1
      · rw [h1]
      · exact ⟨1, by rw [zpow_one, Equiv.Perm.mul_apply, h1]⟩
  refine ⟨hstep hσ, hstep fun a => ?_⟩
  have h1 : (σ * ρ).SameCycle a ((σ * ρ) a) := ⟨1, by rw [zpow_one]⟩
  exact h1.trans (hσ (ρ a)).symm

/-- Two strands on one cycle of a word are on one cycle of the word moved to the right. -/
theorem sameCycle_map_shiftLetter {n N : ℕ} (s : ℕ) (h : s + n ≤ N) (w : List (Fin (n - 1) × Bool))
    {k l : Fin n} (hkl : (strandPerm w).SameCycle k l) {a b : Fin N} (ha : a.val = s + k.val)
    (hb : b.val = s + l.val) : (strandPerm (w.map (shiftLetter s h))).SameCycle a b := by
  obtain ⟨i, rfl⟩ := hkl.exists_nat_pow_eq
  refine ⟨i, Fin.ext ?_⟩
  rw [hb, zpow_natCast]
  clear hb hkl
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact strandPerm_map_shiftLetter_val s h w ih

namespace TrivialJones

/-! ### The colours of the strands -/

/-- The component of the closure of `fanWord n j` on which the strand `k` lies: the component `1`
runs through the strands `1, …, 6`, the component `i + 2` through the fifth and the sixth strand of
the word `ringWord` number `i`, and the component `0` through all other strands. -/
def fanColour (k : ℕ) : ℕ :=
  if 0 < k ∧ k < 7 then 1 else if (k - 8) % 5 = 2 ∨ (k - 8) % 5 = 3 then (k - 8) / 5 + 2 else 0

/-- The strands of the component `1`. -/
theorem fanColour_eq_one {k : ℕ} : fanColour k = 1 ↔ 0 < k ∧ k < 7 := by
  unfold fanColour
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- The letters of `fanWord n (j + 1)`. -/
theorem map_fanWord_succ (n j : ℕ) : (fanWord n (j + 1)).map (fun x => (x.1.val, x.2)) =
    (fanWord n j).map (fun x => (x.1.val, x.2)) ++
      (ringWord.map fun x => (x.1.val, x.2)).map fun x => (6 + 5 * j + x.1, x.2) := by
  simp [fanWord, pairSum, shiftLetter, Function.comp_def]

/-- The colours of the seven strands of a word `ringWord` in `fanWord n (j + 1)`. -/
theorem fanColour_add (j : ℕ) {k : ℕ} (hk : k < 7) : fanColour (6 + 5 * j + k) =
    if k = 0 then j + 1 else if k = 4 ∨ k = 5 then j + 2 else 0 := by
  unfold fanColour
  split_ifs <;> omega

/-- A word `ringWord` in `fanWord n (j + 1)` keeps the colours of the positions. -/
theorem coloursAfter_ringWord (j : ℕ) :
    coloursAfter (fun k => fanColour (6 + 5 * j + k)) (ringWord.map fun x => (x.1.val, x.2)) =
      fun k => fanColour (6 + 5 * j + k) := by
  let col : ℕ → ℕ := fun k =>
    if k = 0 then 1 else if k = 4 ∨ k = 5 then 2 else if k < 7 then 0 else k
  let g : ℕ → ℕ := fun c => if c = 1 then j + 1 else if c = 2 then j + 2 else if c = 0 then 0 else
    fanColour (6 + 5 * j + c)
  have hg : (fun k => fanColour (6 + 5 * j + k)) = g ∘ col := by
    funext k
    rcases lt_or_ge k 7 with hk | hk
    · rw [fanColour_add j hk]
      simp only [g, col, Function.comp_apply]
      split_ifs <;> first | rfl | omega
    · have hc : col k = k := by
        simp only [col]
        split_ifs <;> omega
      rw [Function.comp_apply, hc]
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [hg, coloursAfter_comp, coloursAfter_eq (N := 7) (col' := col) (by decide +kernel)
    (by decide +kernel) fun _ _ => rfl]

/-- The crossings of a word `ringWord` in `fanWord n (j + 1)` between two colours. -/
theorem colourCrossings_ringWord (j : ℕ) {c d : ℕ} (hcd : c < d) :
    colourCrossings c d (fun k => fanColour (6 + 5 * j + k))
      (ringWord.map fun x => (x.1.val, x.2)) =
      if d = j + 2 then (if c = 0 then 4 else if c = j + 1 then -4 else 0) else 0 := by
  have hw : ∀ x ∈ ringWord.map (fun x => (x.1.val, x.2)), x.1 + 1 < 7 := by decide +kernel
  have hcol : ∀ k < 7, fanColour (6 + 5 * j + k) = 0 ∨ fanColour (6 + 5 * j + k) = j + 1 ∨
      fanColour (6 + 5 * j + k) = j + 2 := fun k hk => by
    rw [fanColour_add j hk]
    split_ifs <;> simp
  -- a colour that does not occur
  by_cases hc : c = 0 ∨ c = j + 1
  swap
  · have h0 : colourCrossings c d (fun k => fanColour (6 + 5 * j + k))
        (ringWord.map fun x => (x.1.val, x.2)) = 0 := by
      by_cases hc2 : c = j + 2
      · rw [colourCrossings_comm]
        refine colourCrossings_of_forall_ne _ hw fun k hk => ?_
        have := hcol k hk
        omega
      · refine colourCrossings_of_forall_ne _ hw fun k hk => ?_
        have := hcol k hk
        omega
    rw [h0]
    split_ifs <;> omega
  by_cases hd : d = j + 1 ∨ d = j + 2
  swap
  · rw [colourCrossings_comm, colourCrossings_of_forall_ne _ hw fun k hk => ?_, if_neg (by omega)]
    have := hcol k hk
    omega
  -- the three colours that occur
  let col : ℕ → Fin 3 := fun k => if k = 0 then 1 else if k = 4 ∨ k = 5 then 2 else 0
  let g : Fin 3 → ℕ := ![0, j + 1, j + 2]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
  have hval : ∀ a b : Fin 3, colourCrossings (g a) (g b) (fun k => fanColour (6 + 5 * j + k))
      (ringWord.map fun x => (x.1.val, x.2)) =
      colourCrossings a b col (ringWord.map fun x => (x.1.val, x.2)) := fun a b => by
    rw [← colourCrossings_comp hg]
    refine colourCrossings_congr _ _ hw fun k hk => ?_
    rw [fanColour_add j hk, Function.comp_apply]
    simp only [g, col]
    split_ifs <;> rfl
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · rw [if_neg (by omega)]
    exact (hval 0 1).trans (by decide +kernel)
  · rw [if_pos rfl, if_pos rfl]
    exact (hval 0 2).trans (by decide +kernel)
  · exact absurd hcd (lt_irrefl _)
  · rw [if_pos rfl, if_neg (by omega), if_pos rfl]
    exact (hval 1 2).trans (by decide +kernel)

/-- The letters of `blockWord n`. -/
theorem map_blockWord (n : ℕ) : (blockWord n).map (fun x => (x.1.val, x.2)) =
    (conjWord ++ headWord).map (fun x => (x.1.val, x.2)) ++ (List.replicate (n + 1) (4, true) ++
      (List.replicate 1 (5, false) ++ (List.replicate (n + 2) (4, false) ++
        (tailWord ++ conjInvWord).map fun x => (x.1.val, x.2)))) := by
  simp [blockWord, coreWord]

/-- The word `blockWord n` keeps the colours of the positions, the crossings between its two
components cancel, and the word `innerWord n` is left of it if only the strands of the component `1`
are kept. -/
theorem blockWord_colours (n : ℕ) :
    coloursAfter fanColour ((blockWord n).map fun x => (x.1.val, x.2)) = fanColour ∧
      colourCrossings 0 1 fanColour ((blockWord n).map fun x => (x.1.val, x.2)) = 0 ∧
      keptLetters ((fun c => decide (c = 1)) ∘ fanColour)
          ((blockWord n).map fun x => (x.1.val, x.2)) =
        (innerWord n).map fun x => (x.1.val, x.2) := by
  -- the colours at the two powers in the word
  let col : ℕ → ℕ := fun k => if k = 2 ∨ k = 3 then 0 else if k < 8 then 1 else fanColour k
  have h₁ : coloursAfter fanColour ((conjWord ++ headWord).map fun x => (x.1.val, x.2)) = col :=
    coloursAfter_eq (N := 8) (by decide +kernel) (by decide +kernel) fun k hk => by
      simp only [col]
      rw [if_neg (by omega), if_neg (by omega)]
  have h₂ : coloursAfter col ((tailWord ++ conjInvWord).map fun x => (x.1.val, x.2)) = fanColour :=
    coloursAfter_eq (N := 8) (by decide +kernel) (by decide +kernel) fun k hk => by
      simp only [col]
      rw [if_neg (by omega), if_neg (by omega)]
  have hp := coloursAfter_replicate (col := col) (i := 4) rfl
  have hq := coloursAfter_replicate (col := col) (i := 5) rfl
  rw [map_blockWord]
  refine ⟨?_, ?_, ?_⟩
  · simp only [coloursAfter_append, h₁, hp, hq, h₂]
  · simp only [colourCrossings_append, h₁, hp, hq]
    rw [colourCrossings_replicate zero_ne_one rfl, colourCrossings_replicate zero_ne_one rfl,
      colourCrossings_replicate zero_ne_one rfl, zero_add, zero_add, zero_add]
    decide +kernel
  · have h₃ : keptLetters ((fun c => decide (c = 1)) ∘ fanColour)
        ((conjWord ++ headWord).map fun x => (x.1.val, x.2)) =
        [(0, false), (1, false), (2, false), (3, false), (4, false), (3, true), (2, true),
          (1, true), (0, true)] := by decide +kernel
    have h₄ : keptLetters ((fun c => decide (c = 1)) ∘ col)
        ((tailWord ++ conjInvWord).map fun x => (x.1.val, x.2)) =
        [(3, true), (3, true), (1, false), (4, true), (2, false), (3, true), (2, false),
          (1, true)] := by decide +kernel
    have h₅ : Nat.count (((fun c => decide (c = 1)) ∘ col) · = true) 4 = 2 := by decide +kernel
    have h₆ : Nat.count (((fun c => decide (c = 1)) ∘ col) · = true) 5 = 3 := by decide +kernel
    simp only [keptLetters_append, coloursAfter_comp, h₁, hp, hq, h₃, h₄]
    rw [keptLetters_replicate rfl rfl, keptLetters_replicate rfl rfl, keptLetters_replicate rfl rfl,
      h₅, h₆]
    simp [innerWord]

/-- Twice the linking numbers in the closure of `fanWord n j`. -/
theorem fanWord_colours (n j : ℕ) :
    coloursAfter fanColour ((fanWord n j).map fun x => (x.1.val, x.2)) = fanColour ∧
      ∀ c d, c < d → colourCrossings c d fanColour ((fanWord n j).map fun x => (x.1.val, x.2)) =
        if d < j + 2 then (if c = 0 ∧ 2 ≤ d then 4 else if 1 ≤ c ∧ d = c + 1 then -4 else 0)
        else 0 := by
  induction j with
  | zero =>
    refine ⟨(blockWord_colours n).1, fun c d hcd => ?_⟩
    have h0 : colourCrossings c d fanColour ((fanWord n 0).map fun x => (x.1.val, x.2)) = 0 := by
      rcases Nat.lt_or_ge d 2 with hd | hd
      · obtain rfl : c = 0 := by omega
        obtain rfl : d = 1 := by omega
        exact (blockWord_colours n).2.1
      · rw [colourCrossings_comm]
        refine colourCrossings_of_forall_ne (N := 8) _ (fun x hx => ?_) fun k hk => ?_
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
          have := y.1.isLt
          simp only
          omega
        · unfold fanColour
          split_ifs <;> omega
    rw [h0]
    split_ifs <;> omega
  | succ j ih =>
    rw [map_fanWord_succ, coloursAfter_append, ih.1,
      coloursAfter_map_add_eq_self (coloursAfter_ringWord j)]
    refine ⟨rfl, fun c d hcd => ?_⟩
    rw [colourCrossings_append, ih.1, ih.2 c d hcd, colourCrossings_map_add,
      colourCrossings_ringWord j hcd]
    split_ifs <;> omega

/-- Two strands of `fanWord n j` of the same colour lie on one component of the closure. -/
theorem sameCycle_of_fanColour_eq (n j : ℕ) : ∀ k l : Fin (6 + 5 * j + 2),
    fanColour k = fanColour l → (strandPerm (fanWord n j)).SameCycle k l := by
  induction j with
  | zero =>
    exact strandPerm_blockWord_induction (p := fun π => ∀ k l : Fin 8,
      fanColour k = fanColour l → π.SameCycle k l) (by decide +kernel) (by decide +kernel) n
  | succ j ih =>
    let ρ : Equiv.Perm (Fin (6 + 5 * (j + 1) + 2)) :=
      strandPerm ((fanWord n j).map (shiftLetter 0 (by omega)))
    let σ : Equiv.Perm (Fin (6 + 5 * (j + 1) + 2)) :=
      strandPerm (ringWord.map (shiftLetter (6 + 5 * j) (by omega)))
    have hπ : strandPerm (fanWord n (j + 1)) = σ * ρ := strandPerm_append _ _
    -- the only strand that is moved by both words
    let p : Fin (6 + 5 * (j + 1) + 2) := ⟨6 + 5 * j + 1, by omega⟩
    have hp : fanColour p = 0 := fanColour_add j (k := 1) (by omega)
    obtain ⟨hσ, hρ⟩ := sameCycle_mul (σ := σ) (ρ := ρ) (p := p) fun a ha => by
      have ha' : a.val ≠ 6 + 5 * j + 1 := fun h => ha (Fin.ext h)
      rcases lt_trichotomy a.val (6 + 5 * j) with h | h | h
      · exact Or.inl (strandPerm_map_shiftLetter_of_notMem _ _ _ (Or.inl h))
      · refine Or.inl (Fin.ext ?_)
        have h0 : (strandPerm ringWord 0).val = 0 := by decide +kernel
        exact (strandPerm_map_shiftLetter_val _ _ ringWord (j := 0) h).trans
          (by rw [h0]; exact h.symm)
      · exact Or.inr (strandPerm_map_shiftLetter_of_notMem _ _ _ (Or.inr (by omega)))
    have hρ' : ∀ k l : Fin (6 + 5 * (j + 1) + 2), k.val < 6 + 5 * j + 2 → l.val < 6 + 5 * j + 2 →
        fanColour k = fanColour l → (σ * ρ).SameCycle k l := fun k l hk hl hkl =>
      hρ _ _ (sameCycle_map_shiftLetter 0 _ _ (ih ⟨k, hk⟩ ⟨l, hl⟩ hkl) (zero_add _).symm
        (zero_add _).symm)
    have hring : ∀ k l : Fin 7, 0 < k → 0 < l → ((k = 4 ∨ k = 5) ↔ (l = 4 ∨ l = 5)) →
        (strandPerm ringWord).SameCycle k l := by decide +kernel
    have hσ' : ∀ k l : Fin (6 + 5 * (j + 1) + 2), 6 + 5 * j < k.val → 6 + 5 * j < l.val →
        fanColour k = fanColour l → (σ * ρ).SameCycle k l := by
      intro k l hk hl hkl
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt hk
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hl
      have ha7 : a + 1 < 7 := by omega
      have hb7 : b + 1 < 7 := by omega
      have ea := fanColour_add j ha7
      have eb := fanColour_add j hb7
      rw [← add_assoc] at ea eb
      rw [ha, hb, ea, eb, if_neg (Nat.succ_ne_zero a), if_neg (Nat.succ_ne_zero b)] at hkl
      refine hσ _ _ (sameCycle_map_shiftLetter (6 + 5 * j) _ ringWord
        (hring ⟨a + 1, ha7⟩ ⟨b + 1, hb7⟩ (Nat.succ_pos a) (Nat.succ_pos b) ?_) ha hb)
      simp only [Fin.ext_iff]
      change (a + 1 = 4 ∨ a + 1 = 5) ↔ (b + 1 = 4 ∨ b + 1 = 5)
      split_ifs at hkl <;> omega
    have h0 : ∀ k : Fin (6 + 5 * (j + 1) + 2), fanColour k = 0 → (σ * ρ).SameCycle k p := by
      intro k hk
      rcases Nat.lt_or_ge k.val (6 + 5 * j + 2) with h | h
      · exact hρ' k p h (Nat.lt_succ_self _) (hk.trans hp.symm)
      · exact hσ' k p (by omega) (Nat.lt_succ_self _) (hk.trans hp.symm)
    intro k l hkl
    rw [hπ]
    by_cases hk : fanColour k = 0
    · exact (h0 k hk).trans (h0 l (hkl.symm.trans hk)).symm
    · have hcol : ∀ k : ℕ, fanColour k ≠ 0 → (6 + 5 * j + 1 < k ↔ j + 2 ≤ fanColour k) := by
        intro k hk
        unfold fanColour at hk ⊢
        split_ifs at hk ⊢ <;> omega
      have h1 := hcol k hk
      have h2 := hcol l (hkl ▸ hk)
      rw [← hkl, ← h1] at h2
      rcases Nat.lt_or_ge k.val (6 + 5 * j + 2) with h | h
      · exact hρ' k l h (by omega) hkl
      · exact hσ' k l (by omega) (by omega) hkl

/-- If only the strands of the component `1` of the closure of `fanWord n j` are kept, the word
`innerWord n` is left. -/
theorem keptLetters_fanWord (n j : ℕ) :
    keptLetters ((fun c => decide (c = 1)) ∘ fanColour)
        ((fanWord n j).map fun x => (x.1.val, x.2)) =
      (innerWord n).map fun x => (x.1.val, x.2) := by
  induction j with
  | zero => exact (blockWord_colours n).2.2
  | succ j ih =>
    -- at most the first strand of the added word is kept
    have hring : keptLetters (fun k => ((fun c => decide (c = 1)) ∘ fanColour) (6 + 5 * j + k))
        (ringWord.map fun x => (x.1.val, x.2)) = [] := by
      have h : (fun k => ((fun c => decide (c = 1)) ∘ fanColour) (6 + 5 * j + k)) =
          fun k => decide (j = 0) && decide (k = 0) := by
        funext k
        rw [← Bool.decide_and, Function.comp_apply, decide_eq_decide, fanColour_eq_one]
        omega
      rw [h]
      cases decide (j = 0) <;> decide +kernel
    rw [map_fanWord_succ, keptLetters_append, ih, coloursAfter_comp, (fanWord_colours n j).1,
      keptLetters_map_add, hring, List.map_nil, List.append_nil]

open ClosedBraid in
/-- **The closed braids of `fanWord n j`.**  The word has a closed braid with `j + 2` components
whose component `1` is isotopic to a closed braid of `innerWord n`.  The component `0` has linking
number `2` with the components `2, …, j + 1`, the components `a` and `a + 1` have linking number
`-2` for `a ≥ 1`, and all other linking numbers are zero. -/
theorem exists_isClosedBraidFrom_fanWord (n j : ℕ) :
    ∃ (f : Fin (j + 2) → Fin (6 + 5 * j + 2))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (j + 2)),
      IsClosedBraidFrom (fanWord n j) f L ∧
      (∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsClosedBraid (innerWord n) K ∧ K.IsotopicB (L.component 1)) ∧
      ∀ a b : Fin (j + 2), a < b → L.linkingNumber a b =
        if a.val = 0 ∧ 2 ≤ b.val then 2 else if 1 ≤ a.val ∧ b.val = a.val + 1 then -2 else 0 := by
  have hcyc : ∀ k l : Fin (6 + 5 * j + 2),
      fanColour k = fanColour l ↔ (strandPerm (fanWord n j)).SameCycle k l := fun k l =>
    ⟨sameCycle_of_fanColour_eq n j k l, colour_eq_of_sameCycle (fanWord_colours n j).1⟩
  -- the slots in which the components start
  let f : Fin (j + 2) → Fin (6 + 5 * j + 2) := fun c =>
    ⟨if c.val < 2 then c.val else 5 * c.val, by have := c.isLt; split_ifs <;> omega⟩
  have hf : ∀ c, fanColour (f c) = c := fun c => by
    simp only [f]
    unfold fanColour
    split_ifs <;> omega
  have hf' : ∀ k : Fin (6 + 5 * j + 2), ∃! c : Fin (j + 2),
      (strandPerm (fanWord n j)).SameCycle (f c) k := fun k => by
    have hk : fanColour k < j + 2 := by
      have := k.isLt
      unfold fanColour
      split_ifs <;> omega
    refine ⟨⟨fanColour k, hk⟩, (hcyc _ _).1 (hf _), fun c hc => Fin.ext ?_⟩
    rw [← hf, (hcyc _ _).2 hc]
  have hL := isClosedBraidFrom_closedBraid (fanWord n j) f hf'
  refine ⟨f, _, hL, ?_, fun a b hab => ?_⟩
  · have h1 : fanColour (f 1) = 1 := hf 1
    refine hL.exists_isClosedBraid_component 1 (keep := (fun c => decide (c = 1)) ∘ fanColour)
      (fun k => ?_) ?_ (innerWord n) (keptLetters_fanWord n j).symm
    · rw [← hcyc, h1, Function.comp_apply, decide_eq_true_iff, eq_comm]
    · -- the kept slots are the slots `1, …, 6`
      rw [Nat.count_eq_card_filter_range, show 5 + 1 = (Finset.Ico 1 7).card from rfl]
      congr 1
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Function.comp_apply,
        decide_eq_true_iff, fanColour_eq_one]
      omega
  · have h2 := hL.two_mul_linkingNumber hcyc hab.ne
    rw [hf, hf, (fanWord_colours n j).2 a b hab, if_pos b.isLt] at h2
    split_ifs at h2 ⊢ <;> omega

end TrivialJones

end Braid
