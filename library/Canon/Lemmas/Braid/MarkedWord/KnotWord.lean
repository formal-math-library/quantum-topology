/-
The moves between marked braid words preserve the words whose closure is a singular knot.
-/
import Canon.Lemmas.Braid.MarkedWord.Moves
import Canon.Lemmas.Braid.MarkedWord.StabCycle

/-!
# Moves and knot words

A move of `Braid.MarkedWord.Step` changes neither the number of letters that carry a given mark
nor the number of cycles of the permutation of the strands, so it preserves, in both directions,
the marked words whose closure is a singular knot with one double point for every mark.

## Main results

* `Braid.MarkedWord.isMarked_iff_forall_countP`: every mark is carried by exactly one letter
  exactly when the word counts every mark once.
* `Braid.MarkedWord.LocStep.isMarked_iff`, `Braid.MarkedWord.LocStep.perm_eq`: a local relation
  inside a word changes neither the marks nor the permutation of the strands.
* `Braid.MarkedWord.perm_rot`: a rotation conjugates the permutation of the strands.
* `Braid.MarkedWord.Step.isKnotWord_iff`: the moves preserve the knot words.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- Every mark is carried by exactly one letter exactly when the word counts every mark once. -/
theorem isMarked_iff_forall_countP (w : MarkedWord n k) :
    w.IsMarked ↔ ∀ j : Fin k, (w.countP fun l => decide (l.2 = Sum.inr j)) = 1 :=
  forall_congr' fun j =>
    existsUnique_get_iff_countP (fun l : Fin (n - 1) × (Bool ⊕ Fin k) => l.2 = Sum.inr j) w

/-- The two sides of a local relation carry every mark the same number of times. -/
theorem Rel.countP_eq {x y : MarkedWord n k} (h : Rel n k x y) (j : Fin k) :
    (x.countP fun l => decide (l.2 = Sum.inr j)) =
      y.countP fun l => decide (l.2 = Sum.inr j) := by
  cases h with
  | flip i b => simp
  | cancel i => simp
  | far i i' x y h => simp only [List.countP_cons, List.countP_nil]; omega
  | braid i i' x h => simp [List.countP_cons]
  | same i b j' => simp [List.countP_cons]

/-- A local relation inside a word does not change the number of letters with a given mark. -/
theorem LocStep.countP_eq {a b : MarkedWord n k} (h : LocStep a b) (j : Fin k) :
    (a.countP fun l => decide (l.2 = Sum.inr j)) =
      b.countP fun l => decide (l.2 = Sum.inr j) := by
  obtain ⟨u, v, x, y, hxy, rfl, rfl⟩ := h
  simp only [List.countP_append, hxy.countP_eq j]

/-- A local relation inside a word keeps the property that every mark is carried once. -/
theorem LocStep.isMarked_iff {a b : MarkedWord n k} (h : LocStep a b) :
    a.IsMarked ↔ b.IsMarked := by
  simp only [isMarked_iff_forall_countP, h.countP_eq]

/-- The two sides of a local relation have the same permutation of the strands. -/
theorem Rel.perm_eq {x y : MarkedWord n k} (h : Rel n k x y) : x.perm = y.perm := by
  cases h with
  | flip i b => rfl
  | cancel i =>
    simp only [perm_cons, perm_nil, one_mul]
    exact Equiv.swap_mul_self _ _
  | far i j x y h =>
    simp only [perm_cons, perm_nil, one_mul]
    exact (BraidGroup.adjSwap_comm n i j h).symm
  | braid i j x h =>
    simp only [perm_cons, perm_nil, one_mul]
    exact BraidGroup.adjSwap_braid n i j h
  | same i b j => rfl

/-- A local relation inside a word does not change the permutation of the strands. -/
theorem LocStep.perm_eq {a b : MarkedWord n k} (h : LocStep a b) : a.perm = b.perm := by
  obtain ⟨u, v, x, y, hxy, rfl, rfl⟩ := h
  simp only [perm_append, hxy.perm_eq]

/-- Renumbering the marks does not change the permutation of the strands. -/
theorem perm_rename (σ : Fin k → Fin k) (u : MarkedWord n k) : (u.rename σ).perm = u.perm := by
  refine strandPerm_eq_of_map_fst_eq ?_
  simp only [rename, top, resolve, List.map_map]
  rfl

/-- Renumbering the marks by a permutation keeps the property that every mark is carried
once. -/
theorem isMarked_rename (σ : Equiv.Perm (Fin k)) (u : MarkedWord n k) :
    (u.rename σ).IsMarked ↔ u.IsMarked := by
  rw [isMarked_iff_forall_countP, isMarked_iff_forall_countP]
  have key : ∀ j, ((u.rename σ).countP fun l => decide (l.2 = Sum.inr j)) =
      u.countP fun l => decide (l.2 = Sum.inr (σ.symm j)) := by
    intro j
    rw [rename, List.countP_map]
    refine List.countP_congr fun l _ => ?_
    rcases l with ⟨i, b | j'⟩ <;> simp [Equiv.eq_symm_apply]
  constructor
  · intro h j
    have h' := h (σ j)
    rwa [key, Equiv.symm_apply_apply] at h'
  · intro h j
    rw [key]
    exact h _

/-- A stabilisation keeps the property that every mark is carried once. -/
theorem isMarked_stab (hn : 0 < n) (u : MarkedWord n k) (b : Bool) :
    (u.lift ++ [(⟨n - 1, by omega⟩, Sum.inl b)] : MarkedWord (n + 1) k).IsMarked ↔
      u.IsMarked := by
  rw [isMarked_iff_forall_countP, isMarked_iff_forall_countP]
  refine forall_congr' fun j => ?_
  rw [List.countP_append, lift, List.countP_map]
  simp only [List.countP_cons, List.countP_nil]
  simp
  rfl

/-- A rotation keeps the property that every mark is carried once. -/
theorem isMarked_rot (a : Fin (n - 1) × (Bool ⊕ Fin k)) (u : MarkedWord n k) :
    (u ++ [a]).IsMarked ↔ IsMarked (a :: u) := by
  rw [isMarked_iff_forall_countP, isMarked_iff_forall_countP]
  refine forall_congr' fun j => ?_
  rw [(List.perm_append_singleton a u).countP_eq]

/-- A rotation conjugates the permutation of the strands. -/
theorem perm_rot (a : Fin (n - 1) × (Bool ⊕ Fin k)) (u : MarkedWord n k) :
    (u ++ [a]).perm =
      BraidGroup.adjSwap n a.1 * perm (a :: u) * (BraidGroup.adjSwap n a.1)⁻¹ := by
  rw [perm_append, perm_cons, perm_cons, perm_nil, one_mul, mul_assoc, mul_assoc,
    mul_inv_cancel, mul_one]

/-- A permutation and its conjugates have one cycle together. -/
theorem exists_sameCycle_conj_iff {α : Type*} (g π : Equiv.Perm α) :
    (∃ k₀, ∀ s, (g * π * g⁻¹).SameCycle k₀ s) ↔ ∃ k₀, ∀ s, π.SameCycle k₀ s := by
  constructor
  · rintro ⟨k₀, h⟩
    refine ⟨g⁻¹ k₀, fun s => ?_⟩
    simpa [Equiv.Perm.sameCycle_conj] using h (g s)
  · rintro ⟨k₀, h⟩
    refine ⟨g k₀, fun s => ?_⟩
    simpa [Equiv.Perm.sameCycle_conj] using h (g⁻¹ s)

/-- The moves preserve, in both directions, the property that every mark is carried once and
the strands form one cycle. -/
theorem Step.isKnotWord_iff {x y : Σ n, MarkedWord n k} (h : Step k x y) :
    IsKnotWord x ↔ IsKnotWord y := by
  cases h with
  | loc h =>
    unfold IsKnotWord
    simp only
    rw [h.isMarked_iff, h.perm_eq]
  | rot a u =>
    unfold IsKnotWord
    simp only
    rw [← isMarked_rot a u, perm_rot a u, exists_sameCycle_conj_iff]
  | stab hn u b =>
    unfold IsKnotWord
    simp only
    rw [isMarked_stab hn u b, exists_sameCycle_stab_iff hn u b]
  | rename σ u =>
    unfold IsKnotWord
    simp only
    rw [isMarked_rename σ u, perm_rename]

end MarkedWord

end Braid
