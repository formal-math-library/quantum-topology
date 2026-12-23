/-
Linking and the Maslov component of chords as signs of differences of directions.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.RayPairs

/-!
# Signs of directions and chords

The positions of the boundary circle are numbered against the angle.  So twice the multiplicity
of a point in a chord is a difference of two signs, and the defects of the squares and of the
diagonals, added over the pushes to both sides, are twice the linking and twice the Maslov
component, the latter up to the differences of the two sides to which the ends of each chord are
pushed.

## Main results

* `BorderedFloer.Strips.Adjunction.square_defect`: squares give the linking.
* `BorderedFloer.Strips.Adjunction.sum_level_defect`: diagonals give the Maslov component.
-/

open Set
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {n : ℕ} {θ : Fin n → ℝ} {σ : Fin n → ℤ}

/-- A small shift to both sides does not change the average side. -/
theorem side_add_sub {x s : ℝ} (hs : s ≠ 0) (h : x = 0 ∨ |s| < |x|) :
    side (x + s) + side (x - s) = 2 * side x := by
  rcases h with rfl | h
  · rcases lt_or_gt_of_ne hs with hn | hp
    · rw [side_zero, side_of_neg (by linarith), side_of_pos (by linarith)]; norm_num
    · rw [side_zero, side_of_pos (by linarith), side_of_neg (by linarith)]; norm_num
  · rcases lt_trichotomy x 0 with hn | rfl | hp
    · rw [abs_of_neg hn] at h
      have := abs_lt.1 h
      rw [side_of_neg hn, side_of_neg (by linarith), side_of_neg (by linarith)]; norm_num
    · simp at h
      linarith [abs_nonneg s]
    · rw [abs_of_pos hp] at h
      have := abs_lt.1 h
      rw [side_of_pos hp, side_of_pos (by linarith), side_of_pos (by linarith)]; norm_num

/-- The side of a difference of directions is the reversed order of the positions. -/
theorem side_angle (hθ : StrictAnti θ) (i j : Fin n) :
    side (θ i - θ j) = if i < j then 1 else if j < i then -1 else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [side_of_pos (sub_pos.2 (hθ h)), if_pos h]
  · simp [side_zero]
  · rw [side_of_neg (sub_neg.2 (hθ h)), if_neg h.not_gt, if_pos h]

/-- Twice the multiplicity of a point in a chord as a difference of sides. -/
theorem twiceMultiplicity_eq (hθ : StrictAnti θ) {c : Fin n × Fin n} (hc : c.1 < c.2) (p : Fin n) :
    twiceMultiplicity c p = side (θ c.1 - θ p) - side (θ c.2 - θ p) := by
  rw [side_angle hθ, side_angle hθ, twiceMultiplicity]
  split_ifs <;> omega

/-- A shift so small that it keeps the order of all the directions. -/
def IsSmallShift (θ : Fin n → ℝ) (s : ℝ) : Prop :=
  s ≠ 0 ∧ ∀ i j, i ≠ j → |s| < |θ i - θ j|

/-- A small shift by a sign has the size of the shift. -/
theorem abs_mul_sign (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (s : ℝ) (i : Fin n) :
    |s * σ i| = |s| := by
  rcases hσ i with e | e <;> simp [e]

/-- A small shift keeps the side of a difference of different directions. -/
theorem IsSmallShift.side_eq {s : ℝ} (h : IsSmallShift θ s) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {i j : Fin n} (hij : i ≠ j) : side (θ i + s * σ i - θ j) = side (θ i - θ j) := by
  have hlt := h.2 i j hij
  rw [← abs_mul_sign hσ s i] at hlt
  have h1 := abs_lt.1 hlt
  rcases lt_or_gt_of_ne (fun e : θ i - θ j = 0 =>
    (abs_nonneg (s * σ i)).not_gt (by rwa [e, abs_zero] at hlt)) with hn | hp
  · rw [abs_of_neg hn] at h1
    rw [side_of_neg hn, side_of_neg (by linarith)]
  · rw [abs_of_pos hp] at h1
    rw [side_of_pos hp, side_of_pos (by linarith)]

/-- A small shift, taken to both sides, gives the sign of the difference. -/
theorem IsSmallShift.side_add_sub {s : ℝ} (h : IsSmallShift θ s) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (i j : Fin n) :
    side (θ i + s * σ i - θ j) + side (θ i + -s * σ i - θ j) = 2 * side (θ i - θ j) := by
  rw [show θ i + s * σ i - θ j = θ i - θ j + s * σ i by ring,
    show θ i + -s * σ i - θ j = θ i - θ j - s * σ i by ring]
  refine Adjunction.side_add_sub (mul_ne_zero h.1 ?_) ?_
  · rcases hσ i with e | e <;> simp [e]
  rcases eq_or_ne i j with rfl | hij
  · exact Or.inl (sub_self _)
  · exact Or.inr (by rw [abs_mul_sign hσ]; exact h.2 i j hij)

/-- The change round the square of the chord `b` at an earlier and `a` at a later time, each end
of the earlier one turned by `s` to its side `σ`. -/
def squareDefect (θ : Fin n → ℝ) (σ : Fin n → ℤ) (a b : Fin n × Fin n) (s : ℝ) : ℤ :=
  side (θ b.1 + s * σ b.1 - θ a.2) - side (θ b.1 + s * σ b.1 - θ a.1) -
    side (θ b.2 + s * σ b.2 - θ a.2) + side (θ b.2 + s * σ b.2 - θ a.1)

/-- **Squares give the linking.** -/
theorem square_defect (hθ : StrictAnti θ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {a b : Fin n × Fin n}
    (ha : a.1 < a.2) {s : ℝ} (hs : IsSmallShift θ s) :
    squareDefect θ σ a b s + squareDefect θ σ a b (-s) = -2 * twiceLink {b} {a} := by
  have h1 := hs.side_add_sub hσ b.1 a.2
  have h2 := hs.side_add_sub hσ b.1 a.1
  have h3 := hs.side_add_sub hσ b.2 a.2
  have h4 := hs.side_add_sub hσ b.2 a.1
  simp only [twiceLink, Finset.sum_singleton, twiceMultiplicity_eq hθ ha, squareDefect]
  have k : ∀ i j, side (θ i - θ j) = -side (θ j - θ i) := fun i j => by
    rw [side_angle hθ, side_angle hθ]
    split_ifs <;> omega
  rw [k a.1 b.2, k a.2 b.2, k a.1 b.1, k a.2 b.1]
  linarith

/-- The defect of the diagonal for the ordered pair of chords `a` and, each end turned by `s` to
its side `σ`, `b` at one level: in terms of which of the two is the wider, and, for a chord with
its own copy, of the change of the side along it. -/
def levelDefect (θ : Fin n → ℝ) (σ : Fin n → ℤ) (dominant : Prop) [Decidable dominant]
    (a b : Fin n × Fin n) (s : ℝ) : ℤ :=
  (if dominant then side (θ b.1 + s * σ b.1 - θ a.1) - side (θ b.1 + s * σ b.1 - θ a.2)
    else side (θ b.2 + s * σ b.2 - θ a.2) - side (θ b.1 + s * σ b.1 - θ a.2)) +
  if a = b ∧ 0 < s then σ a.2 - σ a.1 else 0

/-- The summand of twice the Maslov component at an ordered pair. -/
def iotaTerm (a b : Fin n × Fin n) : ℤ :=
  (if a.1 < b.1 ∧ b.2 < a.2 then 2 else 0) - twiceMultiplicity b a.1

/-- Twice the Maslov component as a sum over ordered pairs. -/
theorem twiceIota_eq_sum (ρ : Finset (Fin n × Fin n)) :
    twiceIota ρ = ∑ a ∈ ρ, ∑ b ∈ ρ, iotaTerm a b := by
  rw [twiceIota]
  simp only [iotaTerm, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- The strict order of two chords by width: a narrower one, or one as wide that starts first. -/
def Narrower (θ : Fin n → ℝ) (a b : Fin n × Fin n) : Prop :=
  θ a.1 - θ a.2 < θ b.1 - θ b.2 ∨ (θ a.1 - θ a.2 = θ b.1 - θ b.2 ∧ a.1 ≤ b.1)

/-- Two chords at one level with different initial and final points: the defects of both orders
on both sides. -/
theorem level_pair_defect (hθ : StrictAnti θ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {a b : Fin n × Fin n} (ha : a.1 < a.2) (hb : b.1 < b.2) (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2)
    (hab : Narrower θ a b) {s : ℝ} (hs : IsSmallShift θ s) :
    (levelDefect θ σ True a b s + levelDefect θ σ True a b (-s)) +
        (levelDefect θ σ False b a s + levelDefect θ σ False b a (-s)) =
      2 * (iotaTerm a b + iotaTerm b a) := by
  have e1 := hs.side_add_sub hσ b.1 a.1
  have e2 := hs.side_add_sub hσ b.1 a.2
  have e3 := hs.side_add_sub hσ a.2 b.2
  have e4 := hs.side_add_sub hσ a.1 b.2
  have hd : ∀ t : ℝ, ¬(a = b ∧ 0 < t) ∧ ¬(b = a ∧ 0 < t) := fun t =>
    ⟨fun h => h1 (congrArg Prod.fst h.1), fun h => h1 (congrArg Prod.fst h.1).symm⟩
  have hnest : ¬(a.1 < b.1 ∧ b.2 < a.2) := fun h => by
    have k1 := hθ h.1
    have k2 := hθ h.2
    rcases hab with hw | ⟨hw, -⟩ <;> linarith
  have hsum : levelDefect θ σ True a b s + levelDefect θ σ True a b (-s) +
      (levelDefect θ σ False b a s + levelDefect θ σ False b a (-s)) =
      2 * (side (θ b.1 - θ a.1) - side (θ b.1 - θ a.2) + side (θ a.2 - θ b.2) -
        side (θ a.1 - θ b.2)) := by
    simp only [levelDefect, if_true, if_false, if_neg (hd _).1, if_neg (hd _).2, add_zero]
    linarith
  rw [hsum]
  clear hsum e1 e2 e3 e4
  simp only [side_angle hθ, iotaTerm, twiceMultiplicity, if_neg hnest]
  clear hs hab hθ
  generalize a.1 = p, a.2 = q, b.1 = u, b.2 = v at *
  rcases lt_trichotomy p u with i1 | i1 | i1 <;> rcases lt_trichotomy q v with i2 | i2 | i2 <;>
    rcases lt_trichotomy u q with i3 | i3 | i3 <;> rcases lt_trichotomy p v with i4 | i4 | i4 <;>
    omega

/-- A chord with its own turned copy. -/
theorem level_self_defect (hθ : StrictAnti θ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {a : Fin n × Fin n}
    (ha : a.1 < a.2) {s : ℝ} (hs : IsSmallShift θ s) :
    levelDefect θ σ True a a s + levelDefect θ σ True a a (-s) =
      2 * iotaTerm a a + (σ a.2 - σ a.1) := by
  have e1 := hs.side_add_sub hσ a.1 a.1
  have e2 := hs.side_add_sub hσ a.1 a.2
  have hsum : levelDefect θ σ True a a s + levelDefect θ σ True a a (-s) =
      2 * (side (θ a.1 - θ a.1) - side (θ a.1 - θ a.2)) + (σ a.2 - σ a.1) := by
    simp only [levelDefect, if_true, true_and]
    rcases lt_or_gt_of_ne hs.1 with hn | hp
    · rw [if_neg hn.not_gt, if_pos (neg_pos.2 hn)]
      linarith
    · rw [if_pos hp, if_neg (by linarith : ¬ 0 < -s)]
      linarith
  rw [hsum, side_angle hθ, side_angle hθ, iotaTerm, twiceMultiplicity]
  simp [ha, ha.ne]

open Classical in
/-- **Diagonals give the Maslov component.**  For chords at one level with different initial and
final points the defects of all ordered pairs, the narrower one dominating, add up on both sides
to twice twice the Maslov component and the changes of the side along the chords. -/
theorem sum_level_defect (hθ : StrictAnti θ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {ρ : Finset (Fin n × Fin n)}
    (hlt : ∀ a ∈ ρ, a.1 < a.2) (hne : ∀ a ∈ ρ, ∀ b ∈ ρ, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2) {s : ℝ}
    (hs : IsSmallShift θ s) :
    ∑ a ∈ ρ, ∑ b ∈ ρ, (levelDefect θ σ (Narrower θ a b) a b s +
      levelDefect θ σ (Narrower θ a b) a b (-s)) =
        2 * twiceIota ρ + ∑ a ∈ ρ, (σ a.2 - σ a.1) := by
  set D : Fin n × Fin n → Fin n × Fin n → ℤ := fun a b =>
    levelDefect θ σ (Narrower θ a b) a b s + levelDefect θ σ (Narrower θ a b) a b (-s) with hD
  set E : Fin n × Fin n → Fin n × Fin n → ℤ := fun a b => if a = b then σ a.2 - σ a.1 else 0
    with hE
  have key : ∀ a ∈ ρ, ∀ b ∈ ρ,
      D a b + D b a = 2 * (iotaTerm a b + iotaTerm b a) + (E a b + E b a) := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      have hN : Narrower θ a a := Or.inr ⟨rfl, le_rfl⟩
      have := level_self_defect hθ hσ (hlt a ha) hs
      simp only [hD, hE, levelDefect, if_pos hN, if_true] at this ⊢
      linarith
    · obtain ⟨h1, h2⟩ := hne a ha b hb hab
      have one : ∀ c d : Fin n × Fin n, c.1 ≠ d.1 → Narrower θ c d → ¬ Narrower θ d c := by
        intro c d hcd hc hd
        rcases hc with hc | ⟨hc, hc'⟩ <;> rcases hd with hd | ⟨hd, hd'⟩
        · linarith
        · linarith
        · linarith
        · exact hcd (le_antisymm hc' hd')
      by_cases hN : Narrower θ a b
      · have := level_pair_defect hθ hσ (hlt a ha) (hlt b hb) h1 h2 hN hs
        simp only [hD, hE, levelDefect, if_pos hN, if_neg (one a b h1 hN), if_neg hab,
          if_neg (Ne.symm hab), if_true, if_false] at this ⊢
        linarith
      · have hN' : Narrower θ b a := by
          rcases lt_trichotomy (θ a.1 - θ a.2) (θ b.1 - θ b.2) with h | h | h
          · exact absurd (Or.inl h) hN
          · exact Or.inr ⟨h.symm, le_of_not_ge fun hle => hN (Or.inr ⟨h, hle⟩)⟩
          · exact Or.inl h
        have := level_pair_defect hθ hσ (hlt b hb) (hlt a ha) h1.symm h2.symm hN' hs
        simp only [hD, hE, levelDefect, if_neg hN, if_pos hN', if_neg hab, if_neg (Ne.symm hab),
          if_true, if_false] at this ⊢
        linarith
  have hsumE : ∑ a ∈ ρ, ∑ b ∈ ρ, E a b = ∑ a ∈ ρ, (σ a.2 - σ a.1) :=
    Finset.sum_congr rfl fun a ha => by simp [hE, ha]
  have h2 : 2 * ∑ a ∈ ρ, ∑ b ∈ ρ, D a b =
      2 * (2 * ∑ a ∈ ρ, ∑ b ∈ ρ, iotaTerm a b + ∑ a ∈ ρ, ∑ b ∈ ρ, E a b) := by
    calc 2 * ∑ a ∈ ρ, ∑ b ∈ ρ, D a b = ∑ a ∈ ρ, ∑ b ∈ ρ, (D a b + D b a) := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun a b => D b a)]
          ring
      _ = ∑ a ∈ ρ, ∑ b ∈ ρ, (2 * (iotaTerm a b + iotaTerm b a) + (E a b + E b a)) :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => key a ha b hb
      _ = _ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun a b => iotaTerm b a),
            Finset.sum_comm (f := fun a b => E b a)]
          ring
  rw [twiceIota_eq_sum, ← hsumE]
  linarith

end BorderedFloer.Strips.Adjunction
