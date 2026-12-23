import Canon.Lemmas.Braid.ConfLoop.HolonomyCompare
import Canon.Lemmas.Braid.MarkedWord

/-!
# The marked word of a family of paths of configurations

Let the paths of a finite family of paths of configurations have the same radii and differ, at
the angles at which two points are at the same distance from the axis, only in the order of the
heights at finitely many crossings. Then the holonomies of the family are the braids of the
braid words of one marked word (`Braid.Holonomy.exists_markedWord`): the crossing number `j`
gives the letter with the mark `j`. The marked letters come in the order of the angles of the
crossings, and the two strands of the letter with the mark `j` start in the slots of the two
points of the crossing `j` at the first angle of the path.

## Main definitions

* `Braid.MarkedWord.ofWord`: a braid word as a marked word without marks.
* `Braid.MarkedWord.mapMarks`: the marked word with renumbered marks.

## Main results

* `Braid.Holonomy.exists_markedWord_of_strictMono`: the marked word of a family whose crossings
  are numbered in the order of their angles.
* `Braid.Holonomy.exists_markedWord`: the marked word of a family whose crossings are at
  pairwise distinct angles.
-/

open Set

namespace Braid

variable {m : ℕ}

/-! ### Lists -/

/-- A list with exactly one entry that has a given property has exactly one place at which the
entry has the property. -/
theorem existsUnique_get_of_countP_eq_one {α : Type*} {p : α → Prop} [DecidablePred p] :
    ∀ {l : List α}, l.countP (fun x => decide (p x)) = 1 → ∃! i : Fin l.length, p (l.get i)
  | [], h => by simp at h
  | a :: l, h => by
    rw [List.countP_cons] at h
    by_cases ha : p a
    · have h0 : l.countP (fun x => decide (p x)) = 0 := by simpa [ha] using h
      rw [List.countP_eq_zero] at h0
      refine ⟨⟨0, by simp⟩, ha, fun i hi => ?_⟩
      rcases i with ⟨_ | i, hlt⟩
      · rfl
      · exact absurd hi (by simpa using h0 _ (List.getElem_mem (by simpa using hlt)))
    · have h1 : l.countP (fun x => decide (p x)) = 1 := by simpa [ha] using h
      obtain ⟨j, hj, huniq⟩ := existsUnique_get_of_countP_eq_one h1
      refine ⟨j.succ, hj, fun i hi => ?_⟩
      rcases i with ⟨_ | i, hlt⟩
      · exact absurd hi ha
      · have := huniq ⟨i, by simpa using hlt⟩ hi
        rw [← this]
        rfl

/-! ### Marked words without marks, renumbered marks, concatenations -/

namespace MarkedWord

variable {n k k' : ℕ}

/-- A braid word as a marked word: no letter carries a mark. -/
def ofWord (u : List (Fin (n - 1) × Bool)) : MarkedWord n k :=
  u.map fun l => (l.1, Sum.inl l.2)

/-- The marked word in which the mark `j` is renumbered to `f j`. -/
def mapMarks (f : Fin k → Fin k') (w : MarkedWord n k) : MarkedWord n k' :=
  w.map fun l => (l.1, Sum.map id f l.2)

/-- A braid word and its marked word have the same length. -/
@[simp]
theorem length_ofWord (u : List (Fin (n - 1) × Bool)) : (ofWord (k := k) u).length = u.length := by
  simp [ofWord]

/-- Renumbering the marks does not change the length. -/
@[simp]
theorem length_mapMarks (f : Fin k → Fin k') (w : MarkedWord n k) :
    (w.mapMarks f).length = w.length := by
  simp [mapMarks]

/-- The braid words of the marked word of a braid word are the braid word. -/
theorem resolve_ofWord (u : List (Fin (n - 1) × Bool)) (ε : Fin k → Bool) :
    (ofWord u).resolve ε = u := by
  simp only [ofWord, resolve, List.map_map]
  exact List.map_id'' (fun _ => rfl) u

/-- The braid words of a marked word with renumbered marks. -/
theorem resolve_mapMarks (f : Fin k → Fin k') (w : MarkedWord n k) (ε : Fin k' → Bool) :
    (w.mapMarks f).resolve ε = w.resolve (ε ∘ f) := by
  simp only [mapMarks, resolve, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  rcases l with ⟨i, x | j⟩ <;> rfl

/-- The generator word of a concatenation. -/
theorem top_append (w₁ w₂ : MarkedWord n k) : top (w₁ ++ w₂) = w₁.top ++ w₂.top :=
  List.map_append

/-- The generator word of the marked word of a braid word with generators only. -/
theorem top_ofWord (u : List (Fin (n - 1) × Bool)) : (ofWord (k := k) u).top = u :=
  resolve_ofWord _ _

/-- Renumbering the marks does not change the generator word. -/
theorem top_mapMarks (f : Fin k → Fin k') (w : MarkedWord n k) : (w.mapMarks f).top = w.top :=
  resolve_mapMarks f w _

/-- The place of a mark that a word carries does not change when a word is appended. -/
theorem markIdx_append_of_lt {w₁ : MarkedWord n k} (w₂ : MarkedWord n k) {j : Fin k}
    (h : w₁.markIdx j < w₁.length) : markIdx (w₁ ++ w₂) j = w₁.markIdx j := by
  unfold markIdx at h ⊢
  rw [List.map_append, List.findIdx_append, if_pos (by simpa using h)]

/-- The place of a mark that a word does not carry, in the word with a second word appended. -/
theorem markIdx_append_of_eq {w₁ : MarkedWord n k} (w₂ : MarkedWord n k) {j : Fin k}
    (h : w₁.markIdx j = w₁.length) : markIdx (w₁ ++ w₂) j = w₁.length + w₂.markIdx j := by
  unfold markIdx at h ⊢
  rw [List.map_append, List.findIdx_append, if_neg (by simp [h]), List.length_map, add_comm]

/-- The marked word of a braid word carries no mark. -/
theorem markIdx_ofWord (u : List (Fin (n - 1) × Bool)) (j : Fin k) :
    (ofWord (k := k) u).markIdx j = u.length := by
  unfold markIdx ofWord
  rw [List.findIdx_eq_length_of_false, List.length_map, List.length_map]
  intro x hx
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨l, -, rfl⟩ := hx
  simp

/-- A word that begins with the letter with the mark `j` has this mark at the place `0`. -/
theorem markIdx_cons_self (i : Fin (n - 1)) (j : Fin k) (w : MarkedWord n k) :
    markIdx ((i, Sum.inr j) :: w) j = 0 := by
  simp [markIdx, List.findIdx_cons]

/-- Renumbering the marks injectively does not change their places. -/
theorem markIdx_mapMarks {f : Fin k → Fin k'} (hf : Function.Injective f) (w : MarkedWord n k)
    (j : Fin k) : (w.mapMarks f).markIdx (f j) = w.markIdx j := by
  unfold markIdx mapMarks
  rw [List.map_map, List.findIdx_map, List.findIdx_map]
  congr 1
  funext l
  rcases l with ⟨i, x | j'⟩ <;> simp [hf.eq_iff]

/-- A word with renumbered marks does not carry a mark that is not a new number. -/
theorem markIdx_mapMarks_of_forall_ne {f : Fin k → Fin k'} (w : MarkedWord n k) {j : Fin k'}
    (h : ∀ j', f j' ≠ j) : (w.mapMarks f).markIdx j = w.length := by
  unfold markIdx mapMarks
  rw [List.findIdx_eq_length_of_false, List.length_map, List.length_map]
  intro x hx
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨l, -, rfl⟩ := hx
  rcases l with ⟨i, x | j'⟩ <;> simp [h]

/-- The marked word of a braid word has no letter with a mark. -/
theorem countP_ofWord (u : List (Fin (n - 1) × Bool)) (j : Fin k) :
    (ofWord (k := k) u).countP (fun y => decide (y.2 = Sum.inr j)) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  simp

/-- Renumbering the marks injectively does not change the number of letters with a mark. -/
theorem countP_mapMarks {f : Fin k → Fin k'} (hf : Function.Injective f) (w : MarkedWord n k)
    (j : Fin k) : (w.mapMarks f).countP (fun y => decide (y.2 = Sum.inr (f j))) =
      w.countP (fun y => decide (y.2 = Sum.inr j)) := by
  unfold mapMarks
  rw [List.countP_map]
  congr 1
  funext l
  rcases l with ⟨i, x | j'⟩ <;> simp [hf.eq_iff]

/-- A word with renumbered marks has no letter with a mark that is not a new number. -/
theorem countP_mapMarks_of_forall_ne {f : Fin k → Fin k'} (w : MarkedWord n k) {j : Fin k'}
    (h : ∀ j', f j' ≠ j) : (w.mapMarks f).countP (fun y => decide (y.2 = Sum.inr j)) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  rcases l with ⟨i, x | j'⟩ <;> simp [h]

/-- The slots of the two strands of a letter of a word do not change when a word is
appended. -/
theorem slotAt_append_left (w₁ w₂ : MarkedWord n k) {l : ℕ} (hl : l < w₁.length)
    (hl' : l < (w₁ ++ w₂).length) (b : Bool) :
    slotAt (w₁ ++ w₂) ⟨l, hl'⟩ b = w₁.slotAt ⟨l, hl⟩ b := by
  unfold slotAt
  have h1 : (top (w₁ ++ w₂)).take l = w₁.top.take l := by
    rw [top_append, List.take_append_of_le_length (by simp; omega)]
  have h2 : (List.get (w₁ ++ w₂) ⟨l, hl'⟩).1 = (w₁.get ⟨l, hl⟩).1 := by
    simp [List.getElem_append_left hl]
  simp only [h1, h2]

/-- Renumbering the marks does not change the slots of the two strands of a letter. -/
theorem slotAt_mapMarks (f : Fin k → Fin k') (w : MarkedWord n k) {l : ℕ} (hl : l < w.length)
    (hl' : l < (w.mapMarks f).length) (b : Bool) :
    (w.mapMarks f).slotAt ⟨l, hl'⟩ b = w.slotAt ⟨l, hl⟩ b := by
  unfold slotAt
  have h2 : (List.get (w.mapMarks f) ⟨l, hl'⟩).1 = (w.get ⟨l, hl⟩).1 := by
    simp [mapMarks]
  simp only [top_mapMarks, h2]

/-- The strands of a letter that follows a word `w₁` and a braid word `u`: a strand that starts
in the slot of the letter is, after `w₁` and `u`, at the left position of the letter if `b` is
true and at its right position otherwise. -/
theorem strandPerm_slotAt_append (w₁ : MarkedWord n k) (u : List (Fin (n - 1) × Bool))
    (y : Fin (n - 1) × (Bool ⊕ Fin k)) (w₃ : MarkedWord n k)
    (hl : w₁.length + u.length < (w₁ ++ (ofWord u ++ y :: w₃)).length) (b : Bool) :
    (strandPerm u (strandPerm w₁.top
      (slotAt (w₁ ++ (ofWord u ++ y :: w₃)) ⟨w₁.length + u.length, hl⟩ b))).val =
      y.1.val + if b then 0 else 1 := by
  have h := strandPerm_take_slotAt (w₁ ++ (ofWord u ++ y :: w₃)) ⟨w₁.length + u.length, hl⟩ b
  have h1 : (top (w₁ ++ (ofWord u ++ y :: w₃))).take (w₁.length + u.length) = w₁.top ++ u := by
    rw [top_append, top_append, top_ofWord, ← List.append_assoc]
    apply List.take_left'
    simp
  have h2 : (List.get (w₁ ++ (ofWord u ++ y :: w₃)) ⟨w₁.length + u.length, hl⟩).1 = y.1 := by
    simp [List.getElem_append_right]
  simp only [h1, h2, strandPerm_append, Equiv.Perm.mul_apply] at h
  exact h

end MarkedWord

/-! ### The marked word -/

/-- The braid of a word with one letter. -/
theorem mk_singleton (i : Fin (m + 1 - 1)) (c : Bool) :
    BraidGroup.mk (m + 1) (FreeGroup.mk [(i, c)]) =
      cond c (BraidGroup.σ (n := m + 1) i) (BraidGroup.σ (n := m + 1) i)⁻¹ := by
  cases c
  · have h3 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (m + 1 - 1))) =
        (FreeGroup.of i)⁻¹ := rfl
    rw [h3, map_inv, BraidGroup.mk_of]
    rfl
  · rfl

/-- **The holonomies of a family of paths that differ at finitely many crossings are the braids
of one marked word**, for crossings that are numbered in the order of their angles. Let a finite
family of paths of configurations have the same continuous radii. At the angles
`θ 0 < ⋯ < θ (k - 1)` between `α` and `β` let the points `a j`, `b j` be at the same distance
from the axis, where no third point is at this distance, let `a j` be outside `b j` just before
`θ j` and inside just after, and let the sign `s j x` say which of the two is the lower one at
`θ j` in the path `x`: the point `a j` if `s j x` is true. Let the heights of any two points at
the same distance from the axis be in the same strict order in all the paths, at all angles from
`α` to `β`, except for `a j`, `b j` at `θ j`. Then there is a marked word, with every mark on
exactly one letter and the marked letters in the order of their marks, such that the holonomy of
every path `x` from `α` to `β` is the braid of the word in which the letter with the mark `j` has
the sign `s j x`; the strands at the left and at the right position of the letter with the mark
`j` start in the slots of the points `a j` and `b j` at the angle `α`. -/
theorem Holonomy.exists_markedWord_of_strictMono {ι : Type*} [Finite ι]
    {r : Fin (m + 1) → ℝ → ℝ} {z : ι → Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    (hz : ∀ x a, Continuous (z x a)) {k : ℕ} {α β : ℝ} {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθm : ∀ j, θ j ∈ Ioo α β) {a b : Fin k → Fin (m + 1)} (hab : ∀ j, a j ≠ b j)
    (htie0 : ∀ j, r (a j) (θ j) = r (b j) (θ j))
    (hcross : ∀ j, ∃ η : ℝ, 0 < η ∧ (∀ t ∈ Ico (θ j - η) (θ j), r (b j) t < r (a j) t) ∧
      ∀ t ∈ Ioc (θ j) (θ j + η), r (a j) t < r (b j) t)
    (hno3 : ∀ j c, c ≠ a j → c ≠ b j → r c (θ j) ≠ r (a j) (θ j)) (s : Fin k → ι → Bool)
    (hs : ∀ j x, if s j x then z x (a j) (θ j) < z x (b j) (θ j)
      else z x (b j) (θ j) < z x (a j) (θ j))
    (htie : ∀ x x' c d, c ≠ d → ∀ t ∈ Icc α β, r c t = r d t →
      (∀ j, ¬(t = θ j ∧ (c = a j ∧ d = b j ∨ c = b j ∧ d = a j))) →
        0 < (z x c t - z x d t) * (z x' c t - z x' d t)) :
    ∃ w : MarkedWord (m + 1) k,
      (∀ j, w.countP (fun y => decide (y.2 = Sum.inr j)) = 1) ∧
      (∀ j j', j < j' → w.markIdx j < w.markIdx j') ∧
      ∀ x g, Holonomy r (z x) α β g →
        g = BraidGroup.mk (m + 1) (FreeGroup.mk (w.resolve fun j => s j x)) ∧
        ∀ j (hj : w.markIdx j < w.length),
          w.slotAt ⟨w.markIdx j, hj⟩ true =
            (slotPerm (fun c => r c α) fun c => z x c α)⁻¹ (a j) ∧
          w.slotAt ⟨w.markIdx j, hj⟩ false =
            (slotPerm (fun c => r c α) fun c => z x c α)⁻¹ (b j) := by
  classical
  have hword : ∀ g : BraidGroup (m + 1), ∃ U : List (Fin (m + 1 - 1) × Bool),
      BraidGroup.mk (m + 1) (FreeGroup.mk U) = g := fun g => by
    obtain ⟨f, rfl⟩ := BraidGroup.mk_surjective (m + 1) g
    obtain ⟨L, rfl⟩ := Quot.exists_rep f
    exact ⟨L, rfl⟩
  induction k generalizing β with
  | zero =>
    by_cases hex : ∃ x₀ g₀, Holonomy r (z x₀) α β g₀
    · obtain ⟨x₀, g₀, h₀⟩ := hex
      obtain ⟨V, hV⟩ := hword g₀
      refine ⟨MarkedWord.ofWord V, fun j => j.elim0, fun j => j.elim0,
        fun x g h => ⟨?_, fun j => j.elim0⟩⟩
      rw [MarkedWord.resolve_ofWord, hV]
      exact Holonomy.eq_of_tie hr h h₀ fun c d hcd t ht hrcd =>
        htie x x₀ c d hcd t ht hrcd fun j => j.elim0
    · exact ⟨[], fun j => j.elim0, fun j => j.elim0, fun x g h => absurd ⟨x, g, h⟩ hex⟩
  | succ k ih =>
    -- an angle between the last special angle and the ones before it
    obtain ⟨γ, hαγ, hγθ, hγ⟩ : ∃ γ : ℝ, α < γ ∧ γ < θ (Fin.last k) ∧
        ∀ j : Fin k, θ j.castSucc < γ := by
      obtain ⟨η, hη, hle⟩ := exists_pos_le_of_finite
        (fun o : Option (Fin k) =>
          o.elim (θ (Fin.last k) - α) fun j => θ (Fin.last k) - θ j.castSucc)
        (fun o => by
          cases o with
          | none => exact sub_pos.2 (hθm _).1
          | some j => exact sub_pos.2 (hθ (Fin.castSucc_lt_last j)))
      refine ⟨θ (Fin.last k) - η / 2, ?_, by linarith, fun j => ?_⟩
      · have := hle none
        simp only [Option.elim] at this
        linarith
      · have := hle (some j)
        simp only [Option.elim] at this
        linarith
    have hγβ : γ ≤ β := hγθ.le.trans (hθm _).2.le
    obtain ⟨w', hc', ho', H'⟩ := ih (β := γ) (θ := fun j => θ j.castSucc)
      (hθ.comp (Fin.strictMono_castSucc)) (fun j => ⟨(hθm _).1, hγ j⟩)
      (a := fun j => a j.castSucc) (b := fun j => b j.castSucc) (fun j => hab _)
      (fun j => htie0 _) (fun j => hcross _) (fun j => hno3 _) (fun j => s j.castSucc)
      (fun j => hs _) (fun x x' c d hcd t ht hrcd hsp =>
        htie x x' c d hcd t ⟨ht.1, ht.2.trans hγβ⟩ hrcd fun j => by
          induction j using Fin.lastCases with
          | last => exact fun h => (ht.2.trans_lt hγθ).ne h.1
          | cast j => exact hsp j)
    obtain ⟨(i₀ : Fin (m + 1 - 1)), U, V, H₀⟩ := Holonomy.exists_mul_crossing hr hz (α := γ)
      (β := β) (θ₀ := θ (Fin.last k)) ⟨hγθ, (hθm _).2⟩ (hab _) (htie0 _) (hcross _) (hno3 _)
      (s (Fin.last k)) (hs _) (fun x x' c d hcd t ht hrcd hsp =>
        htie x x' c d hcd t ⟨hαγ.le.trans ht.1, ht.2⟩ hrcd fun j => by
          induction j using Fin.lastCases with
          | last => exact hsp
          | cast j => exact fun h => ((hγ j).trans_le ht.1).ne' h.1)
    obtain ⟨Uw, hUw⟩ := hword U
    obtain ⟨Vw, hVw⟩ := hword V
    have hw'm : w'.IsMarked := fun j => existsUnique_get_of_countP_eq_one (hc' j)
    have hne : ∀ j' : Fin k, j'.castSucc ≠ Fin.last k := fun j' => (Fin.castSucc_lt_last j').ne
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : MarkedWord (m + 1) (k + 1), w₁ = w'.mapMarks Fin.castSucc :=
      ⟨_, rfl⟩
    have hlen₁ : w₁.length = w'.length := by rw [hw₁, MarkedWord.length_mapMarks]
    -- the places of the marks
    have hmc : ∀ (j : Fin k) (w₂ : MarkedWord (m + 1) (k + 1)),
        MarkedWord.markIdx (w₁ ++ w₂) j.castSucc = w'.markIdx j := by
      intro j w₂
      have h1 : w₁.markIdx j.castSucc = w'.markIdx j := by
        rw [hw₁, MarkedWord.markIdx_mapMarks (Fin.castSucc_injective k)]
      rw [MarkedWord.markIdx_append_of_lt w₂ (by rw [h1, hlen₁]; exact hw'm.markIdx_lt j), h1]
    have hml : MarkedWord.markIdx (w₁ ++ (MarkedWord.ofWord Uw ++
        (i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw)) (Fin.last k) =
        w₁.length + Uw.length := by
      rw [MarkedWord.markIdx_append_of_eq _ (by
          rw [hw₁, MarkedWord.markIdx_mapMarks_of_forall_ne w' hne,
            MarkedWord.length_mapMarks]),
        MarkedWord.markIdx_append_of_eq _ (by
          rw [MarkedWord.markIdx_ofWord, MarkedWord.length_ofWord]),
        MarkedWord.markIdx_cons_self, MarkedWord.length_ofWord, add_zero]
    refine ⟨w₁ ++ (MarkedWord.ofWord Uw ++ (i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw),
      fun j => ?_, fun j j' hjj' => ?_, fun x g h => ?_⟩
    · -- every mark is on exactly one letter
      rw [List.countP_append, List.countP_append, List.countP_cons, MarkedWord.countP_ofWord,
        MarkedWord.countP_ofWord]
      induction j using Fin.lastCases with
      | last =>
        rw [hw₁, MarkedWord.countP_mapMarks_of_forall_ne w' hne]
        simp
      | cast j =>
        rw [hw₁, MarkedWord.countP_mapMarks (Fin.castSucc_injective k), hc' j]
        simp [(hne j).symm]
    · -- the marked letters are in the order of their marks
      induction j' using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hjj' (lt_irrefl _)
        | cast j =>
          rw [hmc, hml, hlen₁]
          have := hw'm.markIdx_lt j
          omega
      | cast j' =>
        induction j using Fin.lastCases with
        | last => exact absurd hjj' (lt_asymm (Fin.castSucc_lt_last j'))
        | cast j =>
          rw [hmc, hmc]
          exact ho' j j' (Fin.castSucc_lt_castSucc_iff.1 hjj')
    · obtain ⟨g₁, g₂, h1, h2, rfl⟩ := h.split ⟨hαγ.le, hγβ⟩
      obtain ⟨e1, hsl1⟩ := H' x g₁ h1
      obtain ⟨e2, hsa, hsb⟩ := H₀ x g₂ h2
      refine ⟨?_, fun j hj => ?_⟩
      · -- the braid of the word
        have happ : ∀ u v : MarkedWord (m + 1) (k + 1), MarkedWord.resolve (u ++ v)
            (fun j => s j x) = u.resolve (fun j => s j x) ++ v.resolve fun j => s j x :=
          fun _ _ => List.map_append
        rw [happ, happ, hw₁, MarkedWord.resolve_mapMarks, MarkedWord.resolve_ofWord]
        have h3 : MarkedWord.resolve ((i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw :
            MarkedWord (m + 1) (k + 1)) (fun j => s j x) =
            [(i₀, s (Fin.last k) x)] ++ Vw := by
          have h4 := MarkedWord.resolve_ofWord (k := k + 1) Vw (fun j => s j x)
          rw [MarkedWord.resolve] at h4 ⊢
          rw [List.map_cons, h4]
          rfl
        rw [h3, ← FreeGroup.mul_mk, map_mul, ← FreeGroup.mul_mk, map_mul, ← FreeGroup.mul_mk,
          map_mul, hUw, hVw, mk_singleton, e2, e1]
        simp only [mul_assoc]
        rfl
      · -- the slots of the strands of the marked letters
        induction j using Fin.lastCases with
        | last =>
          have hl : w₁.length + Uw.length < (w₁ ++ (MarkedWord.ofWord Uw ++
              (i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw)).length := by
            rw [← hml]
            exact hj
          have hidx : (⟨_, hj⟩ : Fin (w₁ ++ (MarkedWord.ofWord Uw ++
              (i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw)).length) =
              ⟨w₁.length + Uw.length, hl⟩ := Fin.ext hml
          rw [hidx]
          -- the permutations of the two words before the letter
          have hp1 : strandPerm w₁.top = ((slotPerm (fun c => r c α) fun c => z x c α)⁻¹ *
              slotPerm (fun c => r c γ) fun c => z x c γ)⁻¹ := by
            rw [hw₁, MarkedWord.top_mapMarks, MarkedWord.strandPerm_top,
              ← MarkedWord.strandPerm_resolve w' (fun j => s j.castSucc x),
              strandPerm_eq_toPerm_inv, ← e1, h1.toPerm_eq]
          have hp2 : strandPerm Uw = (BraidGroup.toPerm (m + 1) U)⁻¹ := by
            rw [strandPerm_eq_toPerm_inv, hUw]
          have key : ∀ (c : Fin (m + 1)) (q : Fin (m + 1)),
              BraidGroup.toPerm (m + 1) U q =
                (slotPerm (fun c => r c γ) fun c => z x c γ)⁻¹ c →
              strandPerm Uw (strandPerm w₁.top
                ((slotPerm (fun c => r c α) fun c => z x c α)⁻¹ c)) = q := by
            intro c q hq
            rw [hp1, hp2, Equiv.Perm.inv_eq_iff_eq, hq]
            simp
          constructor
          · apply (strandPerm w₁.top).injective
            apply (strandPerm Uw).injective
            rw [key _ _ hsa]
            apply Fin.ext
            rw [MarkedWord.strandPerm_slotAt_append]
            simp
          · apply (strandPerm w₁.top).injective
            apply (strandPerm Uw).injective
            rw [key _ _ hsb]
            apply Fin.ext
            rw [MarkedWord.strandPerm_slotAt_append]
            simp
        | cast j =>
          have hlt := hw'm.markIdx_lt j
          have hl₁ : w'.markIdx j < w₁.length := by rw [hlen₁]; exact hlt
          have hl : w'.markIdx j < (w₁ ++ (MarkedWord.ofWord Uw ++
              (i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw)).length := by
            rw [← hmc j]
            exact hj
          have hidx : (⟨_, hj⟩ : Fin (w₁ ++ (MarkedWord.ofWord Uw ++
              (i₀, Sum.inr (Fin.last k)) :: MarkedWord.ofWord Vw)).length) =
              ⟨w'.markIdx j, hl⟩ := Fin.ext (hmc j _)
          rw [hidx, MarkedWord.slotAt_append_left w₁ _ hl₁ hl,
            MarkedWord.slotAt_append_left w₁ _ hl₁ hl]
          subst hw₁
          rw [MarkedWord.slotAt_mapMarks Fin.castSucc w' hlt, MarkedWord.slotAt_mapMarks
            Fin.castSucc w' hlt]
          exact hsl1 j hlt

/-- **The holonomies of a family of paths that differ at finitely many crossings are the braids
of one marked word.** Let a finite family of paths of configurations have the same continuous
radii. At pairwise distinct angles `θ j` between `α` and `β` let the points `a j`, `b j` be at
the same distance from the axis, where no third point is at this distance, let `a j` be outside
`b j` just before `θ j` and inside just after, and let the sign `s j x` say which of the two is
the lower one at `θ j` in the path `x`: the point `a j` if `s j x` is true. Let the heights of
any two points at the same distance from the axis be in the same strict order in all the paths,
at all angles from `α` to `β`, except for `a j`, `b j` at `θ j`. Then there is a marked word,
with every mark on exactly one letter and the marked letters in the order of the angles `θ j`,
such that the holonomy of every path `x` from `α` to `β` is the braid of the word in which the
letter with the mark `j` has the sign `s j x`; the strands at the left and at the right position
of the letter with the mark `j` start in the slots of the points `a j` and `b j` at the angle
`α`. -/
theorem Holonomy.exists_markedWord {ι : Type*} [Finite ι] {r : Fin (m + 1) → ℝ → ℝ}
    {z : ι → Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    (hz : ∀ x a, Continuous (z x a)) {k : ℕ} {α β : ℝ} {θ : Fin k → ℝ}
    (hθ : Function.Injective θ) (hθm : ∀ j, θ j ∈ Ioo α β) {a b : Fin k → Fin (m + 1)}
    (hab : ∀ j, a j ≠ b j) (htie0 : ∀ j, r (a j) (θ j) = r (b j) (θ j))
    (hcross : ∀ j, ∃ η : ℝ, 0 < η ∧ (∀ t ∈ Ico (θ j - η) (θ j), r (b j) t < r (a j) t) ∧
      ∀ t ∈ Ioc (θ j) (θ j + η), r (a j) t < r (b j) t)
    (hno3 : ∀ j c, c ≠ a j → c ≠ b j → r c (θ j) ≠ r (a j) (θ j)) (s : Fin k → ι → Bool)
    (hs : ∀ j x, if s j x then z x (a j) (θ j) < z x (b j) (θ j)
      else z x (b j) (θ j) < z x (a j) (θ j))
    (htie : ∀ x x' c d, c ≠ d → ∀ t ∈ Icc α β, r c t = r d t →
      (∀ j, ¬(t = θ j ∧ (c = a j ∧ d = b j ∨ c = b j ∧ d = a j))) →
        0 < (z x c t - z x d t) * (z x' c t - z x' d t)) :
    ∃ w : MarkedWord (m + 1) k, w.IsMarked ∧
      (∀ j j', θ j < θ j' → w.markIdx j < w.markIdx j') ∧
      ∀ x g, Holonomy r (z x) α β g →
        g = BraidGroup.mk (m + 1) (FreeGroup.mk (w.resolve fun j => s j x)) ∧
        ∀ j (hj : w.markIdx j < w.length),
          w.slotAt ⟨w.markIdx j, hj⟩ true =
            (slotPerm (fun c => r c α) fun c => z x c α)⁻¹ (a j) ∧
          w.slotAt ⟨w.markIdx j, hj⟩ false =
            (slotPerm (fun c => r c α) fun c => z x c α)⁻¹ (b j) := by
  classical
  -- the crossings in the order of their angles
  set τ : Equiv.Perm (Fin k) := Tuple.sort θ with hτ
  have hmono : StrictMono fun j => θ (τ j) :=
    (Tuple.monotone_sort θ).strictMono_of_injective (hθ.comp τ.injective)
  obtain ⟨w₀, hc₀, ho₀, H₀⟩ := Holonomy.exists_markedWord_of_strictMono hr hz hmono
    (fun j => hθm (τ j)) (a := fun j => a (τ j)) (b := fun j => b (τ j)) (fun j => hab _)
    (fun j => htie0 _) (fun j => hcross _) (fun j => hno3 _) (fun j => s (τ j))
    (fun j => hs _) (fun x x' c d hcd t ht hrcd hsp => htie x x' c d hcd t ht hrcd fun j => by
      have := hsp (τ.symm j)
      rwa [Equiv.apply_symm_apply] at this)
  have hidx : ∀ j, (w₀.mapMarks τ).markIdx j = w₀.markIdx (τ.symm j) := fun j => by
    conv_lhs => rw [← τ.apply_symm_apply j]
    exact MarkedWord.markIdx_mapMarks τ.injective w₀ _
  refine ⟨w₀.mapMarks τ, fun j => ?_, fun j j' hjj' => ?_, fun x g h => ?_⟩
  · -- every mark is on exactly one letter
    apply existsUnique_get_of_countP_eq_one
      (p := fun y : Fin (m + 1 - 1) × (Bool ⊕ Fin k) => y.2 = Sum.inr j)
    conv_lhs => rw [← τ.apply_symm_apply j]
    rw [MarkedWord.countP_mapMarks τ.injective]
    exact hc₀ _
  · -- the marked letters are in the order of the angles
    rw [hidx, hidx]
    apply ho₀
    rw [← hmono.lt_iff_lt]
    simpa using hjj'
  · obtain ⟨e, hsl⟩ := H₀ x g h
    refine ⟨?_, fun j hj => ?_⟩
    · rw [MarkedWord.resolve_mapMarks]
      exact e
    · have hj₀ : w₀.markIdx (τ.symm j) < w₀.length := by
        rw [← hidx, ← MarkedWord.length_mapMarks τ w₀]
        exact hj
      have hfin : (⟨_, hj⟩ : Fin (w₀.mapMarks τ).length) =
          ⟨w₀.markIdx (τ.symm j), by rw [← hidx]; exact hj⟩ := Fin.ext (hidx j)
      rw [hfin, MarkedWord.slotAt_mapMarks τ w₀ hj₀, MarkedWord.slotAt_mapMarks τ w₀ hj₀]
      have := hsl (τ.symm j) hj₀
      simpa using this

end Braid
