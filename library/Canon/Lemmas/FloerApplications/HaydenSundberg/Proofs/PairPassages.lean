/-
Passages of curves near integer polygons through the bores of the pair.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairBores
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Passages of curves through the bores of the pair

An edge of an integer polygon that runs along `x` through the centre of a bore is a passage: the
curves near it stay in the bore and are on opposite sides of the sheet near its ends.  An edge
whose ends lie together beside both bores, or beside the middle of their sweeps, keeps the curves
near it off the middles of the bores.  Both are decided by comparisons of integers.

## Main definitions and results

* `FarFloer.HaydenSundberg.IsPassage`, `FarFloer.HaydenSundberg.IsPassage.mem_bore`,
  `FarFloer.HaydenSundberg.IsPassage.across_sign`;
* `FarFloer.HaydenSundberg.OffBores`, `FarFloer.HaydenSundberg.OffBores.across_ne_zero`.
-/

open Set Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Near a segment between integer points in units of `1 / N` a linear bound on both ends holds up
to the distance. -/
private theorem coord_bound {N : ℕ} (hN : 0 < N) {A B : Point} {p q : E3} {r : ℝ}
    (hq : q ∈ segment ℝ (point (N : ℝ)⁻¹ A) (point (N : ℝ)⁻¹ B)) (hp : ‖p - q‖ ≤ r) (i : Fin 3)
    {d m : ℤ} (hd : 0 < d) :
    (d * (![A.1, A.2.1, A.2.2] i) ≤ m * (N : ℤ) ∧ d * (![B.1, B.2.1, B.2.2] i) ≤ m * (N : ℤ) →
        p i ≤ (m : ℝ) / d + r) ∧
      (m * (N : ℤ) ≤ d * (![A.1, A.2.1, A.2.2] i) ∧ m * (N : ℤ) ≤ d * (![B.1, B.2.1, B.2.2] i) →
        (m : ℝ) / d - r ≤ p i) := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := hq
  have hh := (PiLp.norm_apply_le (p - (α • point (N : ℝ)⁻¹ A + β • point (N : ℝ)⁻¹ B)) i).trans hp
  rw [PiLp.sub_apply, Real.norm_eq_abs] at hh
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hd' : (0 : ℝ) < d := Int.cast_pos.2 hd
  have he : (α • point (N : ℝ)⁻¹ A + β • point (N : ℝ)⁻¹ B) i =
      (α * (![A.1, A.2.1, A.2.2] i : ℤ) + β * (![B.1, B.2.1, B.2.2] i : ℤ)) / N := by
    fin_cases i <;> simp [point] <;> ring
  rw [he] at h₁ h₂
  have e : α * ((m : ℝ) * N) + β * ((m : ℝ) * N) = m * N := by rw [← add_mul, hsum, one_mul]
  constructor <;> rintro ⟨a, b⟩
  · have a := (Int.cast_le (R := ℝ)).2 a
    have b := (Int.cast_le (R := ℝ)).2 b
    push_cast at a b
    have : (α * (![A.1, A.2.1, A.2.2] i : ℤ) + β * (![B.1, B.2.1, B.2.2] i : ℤ)) / (N : ℝ) ≤
        (m : ℝ) / d := by
      rw [div_le_div_iff₀ hN' hd']
      nlinarith [mul_le_mul_of_nonneg_left a hα, mul_le_mul_of_nonneg_left b hβ]
    linarith
  · have a := (Int.cast_le (R := ℝ)).2 a
    have b := (Int.cast_le (R := ℝ)).2 b
    push_cast at a b
    have : (m : ℝ) / d ≤
        (α * (![A.1, A.2.1, A.2.2] i : ℤ) + β * (![B.1, B.2.1, B.2.2] i : ℤ)) / (N : ℝ) := by
      rw [div_le_div_iff₀ hd' hN']
      nlinarith [mul_le_mul_of_nonneg_left a hα, mul_le_mul_of_nonneg_left b hβ]
    linarith

/-- An edge through the centre of the bore `k` along `x`, in units of `1 / N`: its heights are
within `3/1000` of the centre, and it begins above the sheet and ends below it for `σ = 1`, the
other way round for `σ = -1`. -/
def IsPassage (N : ℕ) (k : Fin 2) (σ : ℤ) (A B : Point) : Prop :=
  (∀ P ∈ [A, B], (![3549997, 3249997] k * (N : ℤ) ≤ 1000 * P.2.1 ∧
      1000 * P.2.1 ≤ ![3550003, 3250003] k * (N : ℤ)) ∧
    -3 * (N : ℤ) ≤ 1000 * P.2.2 ∧ 1000 * P.2.2 ≤ 3 * (N : ℤ)) ∧
  ((σ = 1 ∧ ![503, 807] k * (N : ℤ) ≤ 2 * A.1 ∧ 2 * B.1 ≤ ![497, 801] k * (N : ℤ)) ∨
    (σ = -1 ∧ 2 * A.1 ≤ ![497, 801] k * (N : ℤ) ∧ ![503, 807] k * (N : ℤ) ≤ 2 * B.1))

instance (N : ℕ) (k : Fin 2) (σ : ℤ) (A B : Point) : Decidable (IsPassage N k σ A B) := by
  unfold IsPassage
  infer_instance

namespace IsPassage

variable {N : ℕ} {k : Fin 2} {σ : ℤ} {A B : Point} (h : IsPassage N k σ A B)

include h in
/-- Near a passage the coordinates across the axis are small. -/
private theorem near (hN : 0 < N) {p q : E3}
    (hq : q ∈ segment ℝ (point (N : ℝ)⁻¹ A) (point (N : ℝ)⁻¹ B)) (hp : ‖p - q‖ ≤ 1/1000) :
    |p 1 - ![3550, 3250] k| ≤ 1/200 ∧ |p 2| ≤ 1/200 := by
  have hA := h.1 A (by simp)
  have hB := h.1 B (by simp)
  have c := fun i {d m : ℤ} (hd : 0 < d) => coord_bound (d := d) (m := m) hN hq hp i hd
  have y₁ := (c 1 (d := 1000) (m := ![3550003, 3250003] k) (by norm_num)).1 ⟨hA.1.2, hB.1.2⟩
  have y₂ := (c 1 (d := 1000) (m := ![3549997, 3249997] k) (by norm_num)).2 ⟨hA.1.1, hB.1.1⟩
  have z₁ := (c 2 (d := 1000) (m := 3) (by norm_num)).1 ⟨hA.2.2, hB.2.2⟩
  have z₂ := (c 2 (d := 1000) (m := -3) (by norm_num)).2 ⟨hA.2.1, hB.2.1⟩
  norm_num at z₁ z₂
  refine ⟨abs_le.2 ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  fin_cases k <;> norm_num at y₁ y₂ ⊢ <;> exact ⟨by linarith, by linarith⟩

include h in
/-- **Near a passage a point is in the bore.** -/
theorem mem_bore (hN : 0 < N) {p q : E3}
    (hq : q ∈ segment ℝ (point (N : ℝ)⁻¹ A) (point (N : ℝ)⁻¹ B)) (hp : ‖p - q‖ ≤ 1/1000) :
    p ∈ pairSheet.bore (![2, 3] k) := by
  obtain ⟨h₁, h₂⟩ := h.near hN hq hp
  exact mem_pairBore (h₁.trans (by norm_num)) (h₂.trans (by norm_num))

include h in
/-- **At the ends of a passage the two sides of the sheet are met.** -/
theorem across_sign (hN : 0 < N) {a b : E3} (ha : ‖a - point (N : ℝ)⁻¹ A‖ ≤ 1/1000)
    (hb : ‖b - point (N : ℝ)⁻¹ B‖ ≤ 1/1000) :
    0 < (σ : ℝ) * pairSheet.across a ∧ (σ : ℝ) * pairSheet.across b < 0 := by
  obtain ⟨ya, -⟩ := h.near hN (left_mem_segment ℝ _ _) ha
  obtain ⟨yb, -⟩ := h.near hN (right_mem_segment ℝ _ _) hb
  rw [abs_le] at ya yb
  have below : ∀ {P : Point} {p : E3}, ‖p - point (N : ℝ)⁻¹ P‖ ≤ 1/1000 →
      (-(1/200) ≤ p 1 - ![3550, 3250] k ∧ p 1 - ![3550, 3250] k ≤ 1/200) →
        (2 * P.1 ≤ ![497, 801] k * (N : ℤ) → pairSheet.across p < 0) ∧
          (![503, 807] k * (N : ℤ) ≤ 2 * P.1 → 0 < pairSheet.across p) := by
    intro P p hp hy
    have c := fun {m : ℤ} =>
      coord_bound (d := 2) (m := m) hN (left_mem_segment ℝ (point (N : ℝ)⁻¹ P) _) hp 0 two_pos
        (B := P)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx' := (c (m := ![497, 801] k)).1 ⟨by simpa using hx, by simpa using hx⟩
      refine across_neg_of_pairBore (k := k) ?_ (by linarith [hy.1]) (by linarith [hy.2])
      fin_cases k <;> norm_num at hx' ⊢ <;> linarith
    · have hx' := (c (m := ![503, 807] k)).2 ⟨by simpa using hx, by simpa using hx⟩
      refine across_pos_of_pairBore (k := k) ?_ (by linarith [hy.2]) (by linarith [hy.1])
      fin_cases k <;> norm_num at hx' ⊢ <;> linarith
  rcases h.2 with ⟨rfl, hA, hB⟩ | ⟨rfl, hA, hB⟩
  · have := (below ha ya).2 hA
    have := (below hb yb).1 hB
    push_cast
    exact ⟨by linarith, by linarith⟩
  · have := (below ha ya).1 hA
    have := (below hb yb).2 hB
    push_cast
    exact ⟨by linarith, by linarith⟩

end IsPassage

/-- The two ends of an edge, in units of `1 / N`, lie together beside each bore: before or after
it along `y`, beyond the sweep of the sheet in `x`, above or below it, or beside the middle of the
sweep on a side of the centre away from the sheet. -/
def OffBores (N : ℕ) (A B : Point) : Prop :=
  ∀ k : Fin 2,
    (A.2.1 ≤ ![3545, 3245] k * (N : ℤ) ∧ B.2.1 ≤ ![3545, 3245] k * (N : ℤ)) ∨
    (![3555, 3255] k * (N : ℤ) ≤ A.2.1 ∧ ![3555, 3255] k * (N : ℤ) ≤ B.2.1) ∨
    (A.1 ≤ ![-51, 332] k * (N : ℤ) ∧ B.1 ≤ ![-51, 332] k * (N : ℤ)) ∨
    (![551, 471] k * (N : ℤ) ≤ A.1 ∧ ![551, 471] k * (N : ℤ) ≤ B.1) ∨
    (2 * (N : ℤ) ≤ A.2.2 ∧ 2 * (N : ℤ) ≤ B.2.2) ∨
    (A.2.2 ≤ -2 * (N : ℤ) ∧ B.2.2 ≤ -2 * (N : ℤ)) ∨
    ((2 * A.1 ≤ ![497, 801] k * (N : ℤ) ∧ 2 * B.1 ≤ ![497, 801] k * (N : ℤ)) ∧
      ![3549997, 3249997] k * (N : ℤ) ≤ 1000 * A.2.1 ∧
      ![3549997, 3249997] k * (N : ℤ) ≤ 1000 * B.2.1) ∨
    ((![503, 807] k * (N : ℤ) ≤ 2 * A.1 ∧ ![503, 807] k * (N : ℤ) ≤ 2 * B.1) ∧
      1000 * A.2.1 ≤ ![3550003, 3250003] k * (N : ℤ) ∧
      1000 * B.2.1 ≤ ![3550003, 3250003] k * (N : ℤ))

instance (N : ℕ) (A B : Point) : Decidable (OffBores N A B) := by
  unfold OffBores
  infer_instance

/-- **Near such an edge the middles of the bores are missed**: a point near it lies in a bore only
off the sheet. -/
theorem OffBores.across_ne_zero {N : ℕ} (hN : 0 < N) {A B : Point} (h : OffBores N A B)
    {p q : E3} (hq : q ∈ segment ℝ (point (N : ℝ)⁻¹ A) (point (N : ℝ)⁻¹ B))
    (hp : ‖p - q‖ ≤ 1/1000) (k : Fin 2) (hk : p ∈ pairSheet.bore (![2, 3] k)) :
    pairSheet.across p ≠ 0 := by
  obtain ⟨hy, hz, hx⟩ := across_ne_zero_of_mem_pairBore hk
  rw [abs_lt] at hy hz
  have c := fun i {d m : ℤ} (hd : 0 < d) => coord_bound (d := d) (m := m) hN hq hp i hd
  rcases h k with h | h | h | h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := (c 1 (d := 1) one_pos).1 (by simpa using h)
    fin_cases k <;> norm_num at this hy <;> linarith
  · have := (c 1 (d := 1) one_pos).2 (by simpa using h)
    fin_cases k <;> norm_num at this hy <;> linarith
  · have := (c 0 (d := 1) one_pos).1 (by simpa using h)
    refine hx (Or.inl ?_)
    fin_cases k <;> norm_num at this ⊢ <;> linarith
  · have := (c 0 (d := 1) one_pos).2 (by simpa using h)
    refine hx (Or.inr ?_)
    fin_cases k <;> norm_num at this ⊢ <;> linarith
  · have := (c 2 (d := 1) (m := 2) one_pos).2 (by simpa using h)
    norm_num at this
    linarith
  · have := (c 2 (d := 1) (m := -2) one_pos).1 (by simpa using h)
    norm_num at this
    linarith
  · have hx' := (c 0 (d := 2) two_pos).1 (by simpa using h)
    have hy' := (c 1 (d := 1000) (by norm_num)).2 h'
    refine (across_neg_of_pairBore (k := k) ?_ ?_ (by linarith [hy.2])).ne <;>
      fin_cases k <;> norm_num at hx' hy' ⊢ <;> linarith
  · have hx' := (c 0 (d := 2) two_pos).2 (by simpa using h)
    have hy' := (c 1 (d := 1000) (by norm_num)).1 h'
    refine (across_pos_of_pairBore (k := k) ?_ ?_ (by linarith [hy.1])).ne' <;>
      fin_cases k <;> norm_num at hx' hy' ⊢ <;> linarith

end FarFloer.HaydenSundberg

end
