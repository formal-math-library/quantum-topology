import Canon.CobordismProgram.Wall.Proofs.Planar.SlabReading
import Canon.CobordismProgram.Wall.Proofs.Planar.WalkHeights

/-!
# The walk read from the height of a walk

The slab of the height of a walk at a time is the number of levels above it.  Read between two
integers it gives the crossings of the walk between them, so the height of the total of a chain
reads as the chain between its cuts.

## Main definitions

* `CobordismProgram.Walls.Planar.heightSlab l s`: the slab of the height of a walk.

## Main results

* `CobordismProgram.Walls.Planar.readBetween_heightSlab`: the walk read between two integers.
-/

open Set CobordismLow.DimensionOne.Lists

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {k : ℕ}

/-- A straight walk over one crossing is that crossing. -/
theorem straight_inn_out (p : Mark k) : straight k p.inn p.out = [p] := by
  obtain ⟨⟨i, hi⟩, b⟩ := p
  cases b
  · rw [show Mark.inn (⟨⟨i, hi⟩, false⟩ : Mark k) = i + 1 from rfl,
      show Mark.out (⟨⟨i, hi⟩, false⟩ : Mark k) = i from rfl, straight_cons_down (by omega) hi]
    simp
  · rw [show Mark.inn (⟨⟨i, hi⟩, true⟩ : Mark k) = i from rfl,
      show Mark.out (⟨⟨i, hi⟩, true⟩ : Mark k) = i + 1 from rfl, straight_cons_up (by omega) hi]
    simp

/-- The walk keeps to the slabs. -/
theorem walk_le_of_le {α : Type*} {a b : ℕ} {l : List (Crossing k α)} (h : Walk a l b)
    (ha : a ≤ k + 1) : b ≤ k + 1 := by
  induction l generalizing a with
  | nil => exact (walk_nil.1 h) ▸ ha
  | cons p l ih => exact ih h.2 p.1.out_le

variable (l : List (Crossing k Unit)) (s : ℕ)

/-- The slab of the height of a walk: the levels, from the top, above the height. -/
def heightSlab (t : ℝ) : ℕ :=
  positiveCount fun i : Fin (k + 1) ↦ ((Fin.rev i : ℕ) : ℝ) - wallHeight l s t

/-- The slab is a slab. -/
theorem heightSlab_le (t : ℝ) : heightSlab l s t ≤ k + 1 :=
  positiveCount_le _

/-- The slab is known from the levels above the height. -/
theorem heightSlab_eq {t : ℝ} {m : ℕ} (hm : m ≤ k + 1)
    (h : ∀ i : Fin (k + 1), wallHeight l s t < (k : ℝ) - (i : ℕ) ↔ (i : ℕ) < m) :
    heightSlab l s t = m := by
  classical
  have e : heightSlab l s t =
      ((Finset.univ : Finset (Fin (k + 1))).filter fun i : Fin (k + 1) ↦ (i : ℕ) < m).card := by
    unfold heightSlab positiveCount
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    rw [sub_pos, Fin.val_rev, show k + 1 - ((i : ℕ) + 1) = k - i by omega,
      Nat.cast_sub (Fin.is_le i)]
    exact h i
  rcases hm.eq_or_lt with rfl | hlt
  · rw [e, Finset.filter_eq_self.2 fun i _ ↦ Fin.is_lt i, Finset.card_univ, Fintype.card_fin]
  · rw [e]
    exact (congrArg Finset.card (Finset.ext fun i ↦ by simp [Fin.lt_def])).trans
      (Fin.card_Iio ⟨m, hlt⟩)

variable {l s}

/-- Near an integer the slab is that after the crossings beyond it. -/
theorem heightSlab_near {b m : ℕ} {P Q : List (Crossing k Unit)} (hb : b ≤ k + 1)
    (hP : Walk b P m) (hQ : Walk m Q s) {t : ℝ} (ht : |t - Q.length| < 1 / 2) :
    heightSlab (P ++ Q) s t = m := by
  obtain ⟨h₁, h₂⟩ := wallHeight_mem_Ioo hP hQ ht
  refine heightSlab_eq _ _ (walk_le_of_le hP hb) fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_contra h
    have : (m : ℝ) ≤ (i : ℕ) := Nat.cast_le.2 (not_lt.1 h)
    by_cases hmi : m = (i : ℕ)
    · rw [hmi] at h₁
      linarith
    · have : (m : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast show m + 1 ≤ (i : ℕ) by omega
      linarith
  · have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hi
    linarith

/-- At a crossing the slab is the lower of its two. -/
theorem heightSlab_crossing (P : List (Crossing k Unit)) (p : Crossing k Unit)
    (Q : List (Crossing k Unit)) :
    heightSlab (P ++ p :: Q) s (Q.length + 1 / 2) = p.1.1 := by
  refine heightSlab_eq _ _ (by omega) fun i ↦ ?_
  rw [(wallHeight_crossing P p Q).1, sub_lt_sub_iff_left, Nat.cast_lt]

/-- **Read between two integers the slab gives the crossings between them.** -/
theorem readBetween_heightSlab {b m' : ℕ} (hb : b ≤ k + 1) :
    ∀ (R : List (Crossing k Unit)) {P S : List (Crossing k Unit)} {m : ℕ},
      Walk b P m → Walk m R m' → Walk m' S s →
        IsReadable (heightSlab (P ++ (R ++ S)) s) S.length (R.length + S.length) ∧
          readBetween k (heightSlab (P ++ (R ++ S)) s) S.length (R.length + S.length) = R
  | [], P, S, _, _, _, _ => by
    rw [List.length_nil, Nat.cast_zero, zero_add]
    exact ⟨⟨[_], trivial, rfl, rfl⟩, readBetween_self (heightSlab_le _ _) _⟩
  | p :: R, P, S, m, hP, hR, hS => by
    obtain ⟨rfl, hR⟩ := hR
    have hP' : Walk b (P ++ [p]) p.1.out := walk_append.2 ⟨_, hP, rfl, rfl⟩
    have hRS : Walk p.1.out (R ++ S) s := walk_append.2 ⟨_, hR, hS⟩
    obtain ⟨hrd, hread⟩ := readBetween_heightSlab hb R hP' hR hS
    rw [show P ++ [p] ++ (R ++ S) = P ++ (p :: R ++ S) by simp] at hrd hread
    set c := heightSlab (P ++ (p :: R ++ S)) s
    set d : ℝ := R.length + S.length
    have hd : d = (R ++ S).length := by simp [d]
    -- the slab between the two integers around the crossing
    have hlow : ∀ t, |t - d| < 1 / 2 → c t = p.1.out := fun t ht ↦ by
      rw [hd] at ht
      simpa [c] using heightSlab_near hb hP' hRS ht
    have hhigh : ∀ t, |t - (d + 1)| < 1 / 2 → c t = p.1.inn := fun t ht ↦
      heightSlab_near (Q := p :: R ++ S) hb hP ⟨rfl, hRS⟩ (by
        simpa [d, add_assoc, add_comm, add_left_comm] using ht)
    have hmid : c (d + 1 / 2) = p.1.1 := by
      rw [hd]
      exact heightSlab_crossing P p (R ++ S)
    have hval : ∀ t ∈ Icc d (d + 1), (t < d + 1 / 2 ∧ c t = p.1.out) ∨
        (t = d + 1 / 2 ∧ c t = p.1.1) ∨ (d + 1 / 2 < t ∧ c t = p.1.inn) := fun t ht ↦ by
      rcases lt_trichotomy t (d + 1 / 2) with h | rfl | h
      · exact Or.inl ⟨h, hlow t (by rw [abs_lt]; constructor <;> linarith [ht.1])⟩
      · exact Or.inr (Or.inl ⟨rfl, hmid⟩)
      · exact Or.inr (Or.inr ⟨h, hhigh t (by rw [abs_lt]; constructor <;> linarith [ht.2])⟩)
    have hfine : IsFineList c [d + 1, d] := by
      refine ⟨by linarith, ?_, trivial⟩
      cases hs : p.1.2
      · refine Or.inl fun t ht t' ht' htt ↦ ?_
        rcases hval t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
          rcases hval t' ht' with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ <;>
          rw [e, e'] <;> simp [Mark.inn, Mark.out, hs] <;> linarith
      · refine Or.inr fun t ht t' ht' htt ↦ ?_
        rcases hval t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
          rcases hval t' ht' with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ <;>
          rw [e, e'] <;> simp [Mark.inn, Mark.out, hs] <;> linarith
    have hone : readBetween k c d (d + 1) = [p] := by
      rw [readBetween_eq (heightSlab_le _ _) hfine (b := d + 1) (a := d) rfl rfl]
      simp only [List.map_cons, List.map_nil, expand, List.append_nil]
      change List.map _ (straight k (c (d + 1)) (c d)) = _
      rw [hhigh (d + 1) (by norm_num), hlow d (by norm_num), straight_inn_out]
      rfl
    have hrd' : IsReadable c d (d + 1) := ⟨_, hfine, rfl, rfl⟩
    rw [show (((p :: R).length : ℕ) : ℝ) + S.length = d + 1 by simp [d]; ring]
    refine ⟨hrd.trans hrd', ?_⟩
    rw [readBetween_append (heightSlab_le _ _) hrd hrd', hone, hread]
    rfl

end CobordismProgram.Walls.Planar
