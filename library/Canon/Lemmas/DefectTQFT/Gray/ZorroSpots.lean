import Canon.Lemmas.DefectTQFT.Gray.Grid.Collapse
import Canon.Lemmas.DefectTQFT.Gray.Grid.Straightening

/-!
# The markers of a Z-shaped diagram

In the drawing of the Z of a word of `n` surfaces the surfaces are born and die one pair after
the other, while the others move to equally spaced positions.  Counting all `3 n` strands from the
back, those not yet born or already dead sitting at the point where the next pair meets, the
positions at the half steps `u ≤ 4 n` are medians of affine expressions.  So are the places where
the levels `(2 j + 1) / (2 n)` of a zigzag cross the height `u / (2 n)`, in units of `1 / (2 n)`.
The two families meet at the same markers, so a piecewise affine homeomorphism increasing along
every line carries the first to the second.

## Main definitions and results

* `DefectTQFT.knotPath N v`: the piecewise affine path through the values `v`.
* `DefectTQFT.zorroSpot n k u`, `DefectTQFT.zigzagSpot n k u`: the two families at the half steps.
* `DefectTQFT.exists_zorro_markerHomeomorph`: the homeomorphism, over the quarter steps.
* `DefectTQFT.zigzagPath_legs`: the places in the zigzag in closed form.
-/

open Finset

namespace DefectTQFT

/-- The piecewise affine path through the values `v 0, …, v N` at `0, …, N`, constant outside. -/
noncomputable def knotPath (N : ℕ) (v : ℕ → ℝ) (u : ℝ) : ℝ :=
  v 0 + ∑ i ∈ range N, (v (i + 1) - v i) * max 0 (min 1 (u - i))

/-- At every parameter all paths have the same share of the same two neighbouring values. -/
theorem exists_knotPath_eq {N : ℕ} (hN : 0 < N) (u : ℝ) :
    ∃ i < N, ∃ π ∈ Set.Icc (0 : ℝ) 1,
      ∀ v : ℕ → ℝ, knotPath N v u = converge (v i) (v (i + 1)) π := by
  induction N, hN using Nat.le_induction with
  | base =>
    exact ⟨0, zero_lt_one, max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      fun v => by simp [knotPath, converge, mul_comm]⟩
  | succ N hN ih =>
    rcases le_or_gt u N with h | h
    · obtain ⟨i, hi, π, hπ, hv⟩ := ih
      refine ⟨i, hi.trans (Nat.lt_succ_self N), π, hπ, fun v => ?_⟩
      have e : max 0 (min 1 (u - N)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 h))
      simp only [knotPath] at hv ⊢
      rw [sum_range_succ, e, mul_zero, add_zero, hv]
    · refine ⟨N, Nat.lt_succ_self N, max 0 (min 1 (u - N)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun v => ?_⟩
      have hs : ∀ i ∈ range N, (v (i + 1) - v i) * max 0 (min 1 (u - i)) = v (i + 1) - v i :=
        fun i hi => by
          have : (i : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.1 hi
          rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
      rw [knotPath, sum_range_succ, sum_congr rfl hs, sum_range_sub, converge]
      ring

/-- The path passes through the values. -/
theorem knotPath_natCast (N : ℕ) (v : ℕ → ℝ) {j : ℕ} (hj : j ≤ N) : knotPath N v j = v j := by
  induction N with
  | zero => simp [Nat.le_zero.1 hj, knotPath]
  | succ N ih =>
    rcases Nat.lt_or_ge j (N + 1) with h | h
    · have : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 h
      have ih' := ih (Nat.lt_succ_iff.1 h)
      simp only [knotPath] at ih' ⊢
      rw [sum_range_succ, max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 this)), mul_zero,
        add_zero, ih']
    · obtain rfl : j = N + 1 := le_antisymm hj h
      have hs : ∀ i ∈ range (N + 1),
          (v (i + 1) - v i) * max 0 (min 1 (((N + 1 : ℕ) : ℝ) - i)) = v (i + 1) - v i :=
        fun i hi => by
          have : (i : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast mem_range.1 hi
          rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
      rw [knotPath, sum_congr rfl hs, sum_range_sub]
      ring

theorem isPiecewiseAffine_knotPath (N : ℕ) (v : ℕ → ℝ) : IsPiecewiseAffine (knotPath N v) :=
  (IsPiecewiseAffine.const (v 0)).add (IsPiecewiseAffine.finset_sum _ fun i _ =>
    ((IsPiecewiseAffine.const (0 : ℝ)).max ((IsPiecewiseAffine.const 1).min
      (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const (i : ℝ))))).const_mul _)

/-- Increasing families of paths which meet at the same knots are comparable by constants. -/
theorem exists_markerPair_knotPath {N : ℕ} (hN : 0 < N) (K : ℕ) (p q : ℕ → ℕ → ℝ)
    (hp : ∀ k < K, ∀ i ≤ N, p k i ≤ p (k + 1) i) (hq : ∀ k < K, ∀ i ≤ N, q k i ≤ q (k + 1) i)
    (hz : ∀ k < K, ∀ i ≤ N, p k i = p (k + 1) i ↔ q k i = q (k + 1) i) :
    ∃ ε M, MarkerPair K (fun k u => knotPath N (p k) u) (fun k u => knotPath N (q k) u) ε M := by
  have bound : ∀ a b : ℕ → ℕ → ℝ, (∀ k < K, ∀ i ≤ N, a k i ≤ a (k + 1) i) →
      (∀ k < K, ∀ i ≤ N, b k i ≤ b (k + 1) i) →
      (∀ k < K, ∀ i ≤ N, a k i = a (k + 1) i → b k i = b (k + 1) i) →
      ∃ M, 0 < M ∧ ∀ k < K, ∀ i ≤ N, b (k + 1) i - b k i ≤ M * (a (k + 1) i - a k i) := by
    intro a b ha hb hab
    let r := fun k i => (b (k + 1) i - b k i) / (a (k + 1) i - a k i)
    have hr : ∀ k ∈ range K, ∀ i ∈ range (N + 1), 0 ≤ r k i := fun k hk i hi =>
      div_nonneg (sub_nonneg.2 (hb k (mem_range.1 hk) i (Nat.lt_succ_iff.1 (mem_range.1 hi))))
        (sub_nonneg.2 (ha k (mem_range.1 hk) i (Nat.lt_succ_iff.1 (mem_range.1 hi))))
    refine ⟨1 + ∑ k ∈ range K, ∑ i ∈ range (N + 1), r k i,
      add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun k hk => sum_nonneg (hr k hk)),
      fun k hk i hi => ?_⟩
    have hle : r k i ≤ 1 + ∑ k ∈ range K, ∑ i ∈ range (N + 1), r k i := by
      have h₁ := single_le_sum (hr k (mem_range.2 hk)) (mem_range.2 (Nat.lt_succ_iff.2 hi))
      have h₂ := single_le_sum (fun k hk => sum_nonneg (hr k hk)) (mem_range.2 hk)
      linarith
    rcases (sub_nonneg.2 (ha k hk i hi)).eq_or_lt with h | h
    · rw [← hab k hk i hi (by linarith), sub_self, ← h, mul_zero]
    · exact (div_le_iff₀ h).1 hle
  obtain ⟨M, hM, hM'⟩ := bound p q hp hq fun k hk i hi => (hz k hk i hi).1
  obtain ⟨R, hR, hR'⟩ := bound q p hq hp fun k hk i hi => (hz k hk i hi).2
  refine ⟨R⁻¹, M, inv_pos.2 hR, hM, fun k hk u => ?_, fun k hk u => ?_, fun k hk u => ?_⟩
  all_goals
    obtain ⟨i, hi, π, ⟨h₀, h₁⟩, hv⟩ := exists_knotPath_eq hN u
    simp only [hv, converge]
    have h₁' := sub_nonneg.2 h₁
  · nlinarith [mul_nonneg h₁' (sub_nonneg.2 (hp k hk i hi.le)),
      mul_nonneg h₀ (sub_nonneg.2 (hp k hk (i + 1) hi))]
  · rw [inv_mul_le_iff₀ hR]
    nlinarith [mul_le_mul_of_nonneg_left (hR' k hk i hi.le) h₁',
      mul_le_mul_of_nonneg_left (hR' k hk (i + 1) hi) h₀]
  · nlinarith [mul_le_mul_of_nonneg_left (hM' k hk i hi.le) h₁',
      mul_le_mul_of_nonneg_left (hM' k hk (i + 1) hi) h₀]

/-- Up to the middle, the position of the marker `k` at the half step `u` in units of
`1 / (2 (n + u + 1))`. -/
def zorroHalf (n k u : ℕ) : ℤ :=
  max (2 * k + 2 * u - 4 * n) (min (2 * k) (u + 1))

/-- Up to the middle, the place of the marker `k` at the half step `u` in the zigzag in units of
`1 / (2 n)`: the ends are `0` and `6 n`, the pairs not yet born sit at `2 n`. -/
def zigzagHalf (n k u : ℕ) : ℤ :=
  if k = 0 then 0
  else if k ≤ n then min (2 * n) (2 * k - 1 + (2 * n - u))
  else if k ≤ 2 * n then max (2 * n) (2 * k - 1 - (2 * n - u))
  else if k ≤ 3 * n then 2 * k - 1
  else 6 * n

/-- The position in units of `1 / (2 (n + min u (4 n - u) + 1))`, the second half the mirror of
the first. -/
def zorroNum (n k u : ℕ) : ℤ :=
  if u ≤ 2 * n then zorroHalf n k u
  else 2 * ((n + (4 * n - u) + 1 : ℕ) : ℤ) - zorroHalf n (3 * n + 1 - k) (4 * n - u)

/-- The position of the marker `k` in the drawing of a Z at the half step `u`. -/
noncomputable def zorroSpot (n k u : ℕ) : ℝ :=
  (zorroNum n k u : ℝ) / ((2 * (n + min u (4 * n - u) + 1) : ℕ) : ℝ)

/-- The place of the marker `k` in the zigzag at the height `u / (2 n)`, times `2 n`. -/
def zigzagSpot (n k u : ℕ) : ℤ :=
  if u ≤ 2 * n then zigzagHalf n k u else 6 * n - zigzagHalf n (3 * n + 1 - k) (4 * n - u)

section Spots

variable {n k u : ℕ} (hk : k < 3 * n + 1) (hu : u ≤ 4 * n)
include hk hu

omit hu in
theorem zorroNum_le : zorroNum n k u ≤ zorroNum n (k + 1) u := by
  simp only [zorroNum, zorroHalf]
  split_ifs <;> first | contradiction | omega

theorem zigzagSpot_le : zigzagSpot n k u ≤ zigzagSpot n (k + 1) u := by
  simp only [zigzagSpot, zigzagHalf]
  split_ifs <;> first | contradiction | omega

/-- Two neighbours meet in the drawing exactly where they meet in the zigzag. -/
theorem zorroNum_eq_iff (hn : 0 < n) :
    zorroNum n k u = zorroNum n (k + 1) u ↔ zigzagSpot n k u = zigzagSpot n (k + 1) u := by
  simp only [zorroNum, zorroHalf, zigzagSpot, zigzagHalf]
  split_ifs <;> first | contradiction | omega

end Spots

/-- At the half steps the outer markers are on the two walls. -/
theorem zorroSpot_ends {n u : ℕ} (hu : u ≤ 4 * n) :
    zorroSpot n 0 u = 0 ∧ zorroSpot n (3 * n + 1) u = 1 ∧ zigzagSpot n 0 u = 0 ∧
      zigzagSpot n (3 * n + 1) u = 6 * n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zorroSpot, show zorroNum n 0 u = 0 by
      simp only [zorroNum, zorroHalf]; split_ifs <;> first | contradiction | omega]
    simp
  · rw [zorroSpot, show zorroNum n (3 * n + 1) u = ((2 * (n + min u (4 * n - u) + 1) : ℕ) : ℤ) by
      simp only [zorroNum, zorroHalf]; split_ifs <;> first | contradiction | omega]
    push_cast
    exact div_self (by positivity)
  all_goals
    simp only [zigzagSpot, zigzagHalf]
    split_ifs <;> first | contradiction | omega

/-- The half step whose positions the drawing shows at the quarter step `v`: in the first and in
the last quarter of a step nothing moves. -/
def halfStep (v : ℕ) : ℕ := 2 * (v / 4) + (v % 4 - 1)

theorem halfStep_le {n v : ℕ} (hv : v ≤ 8 * n) : halfStep v ≤ 4 * n := by
  simp only [halfStep]
  omega

/-- The place in the zigzag at the quarter step `v`, in units of `1 / (4 n)`. -/
def zigzagQuarter (n k v : ℕ) : ℤ := zigzagSpot n k (v / 2) + zigzagSpot n k ((v + 1) / 2)

/-- The position of the marker `k` over the quarter steps of a Z. -/
noncomputable def zorroPath (n k : ℕ) : ℝ → ℝ :=
  knotPath (8 * n) fun v => zorroSpot n k (halfStep v)

/-- The place of the marker `k` in the zigzag on `[0, 3]`, over the same quarter steps. -/
noncomputable def zigzagPath (n k : ℕ) : ℝ → ℝ :=
  knotPath (8 * n) fun v => (zigzagQuarter n k v : ℝ) / (4 * n)

/-- The places in the zigzag are medians of affine expressions over the whole length. -/
theorem zigzagSpot_eq {n k u : ℕ} (hk : k ≤ 3 * n + 1) (hu : u ≤ 4 * n) :
    zigzagSpot n k u =
      if k = 0 then 0
      else if k ≤ n then max (2 * k - 1 : ℤ) (min (2 * n) (2 * k - 1 + 2 * n - u))
      else if k ≤ 2 * n then max (2 * n : ℤ) (min (4 * n) (2 * k - 1 - 2 * n + u))
      else if k ≤ 3 * n then max (4 * n : ℤ) (min (2 * k - 1) (2 * k - 1 + 2 * n - u))
      else 6 * n := by
  simp only [zigzagSpot, zigzagHalf]
  split_ifs <;> first | contradiction | omega

/-- Two neighbours in the zigzag that meet at a whole step meet at the half steps beside it. -/
theorem zigzagSpot_eq_beside {n k i : ℕ} (hn : 0 < n) (hk : k < 3 * n + 1) (hi : i ≤ 2 * n)
    (h : zigzagSpot n k (2 * i) = zigzagSpot n (k + 1) (2 * i)) :
    (2 * i + 1 ≤ 4 * n → zigzagSpot n k (2 * i + 1) = zigzagSpot n (k + 1) (2 * i + 1)) ∧
      (∀ j, j + 1 = 2 * i → zigzagSpot n k j = zigzagSpot n (k + 1) j) := by
  rw [zigzagSpot_eq hk.le (by omega), zigzagSpot_eq (Nat.succ_le_of_lt hk) (by omega)] at h
  refine ⟨fun h' => ?_, fun j hj => ?_⟩ <;>
    rw [zigzagSpot_eq hk.le (by omega), zigzagSpot_eq (Nat.succ_le_of_lt hk) (by omega)] <;>
    revert h <;> split_ifs <;> first | contradiction | omega

theorem zigzagQuarter_le {n k v : ℕ} (hk : k < 3 * n + 1) (hv : v ≤ 8 * n) :
    zigzagQuarter n k v ≤ zigzagQuarter n (k + 1) v :=
  add_le_add (zigzagSpot_le hk (by omega)) (zigzagSpot_le hk (by omega))

/-- Two neighbours meet in the drawing exactly where they meet in the zigzag. -/
theorem zorroNum_halfStep_eq_iff {n k v : ℕ} (hn : 0 < n) (hk : k < 3 * n + 1) (hv : v ≤ 8 * n) :
    zorroNum n k (halfStep v) = zorroNum n (k + 1) (halfStep v) ↔
      zigzagQuarter n k v = zigzagQuarter n (k + 1) v := by
  have h₁ := zigzagSpot_le (n := n) (u := v / 2) hk (by omega)
  have h₂ := zigzagSpot_le (n := n) (u := (v + 1) / 2) hk (by omega)
  rw [zorroNum_eq_iff hk (halfStep_le hv) hn]
  simp only [zigzagQuarter]
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ : ∃ i, v = 4 * i ∨ v = 4 * i + 1 ∨ v = 4 * i + 2 ∨
      v = 4 * i + 3 := ⟨v / 4, by omega⟩
  · rw [show halfStep (4 * i) = 2 * i by simp only [halfStep]; omega,
      show 4 * i / 2 = 2 * i by omega, show (4 * i + 1) / 2 = 2 * i by omega]
    omega
  · rw [show halfStep (4 * i + 1) = 2 * i by simp only [halfStep]; omega,
      show (4 * i + 1) / 2 = 2 * i by omega, show (4 * i + 1 + 1) / 2 = 2 * i + 1 by omega] at *
    exact ⟨fun h => by rw [h, (zigzagSpot_eq_beside hn hk (by omega) h).1 (by omega)],
      fun h => by omega⟩
  · rw [show halfStep (4 * i + 2) = 2 * i + 1 by simp only [halfStep]; omega,
      show (4 * i + 2) / 2 = 2 * i + 1 by omega, show (4 * i + 2 + 1) / 2 = 2 * i + 1 by omega]
    omega
  · rw [show halfStep (4 * i + 3) = 2 * (i + 1) by simp only [halfStep]; omega,
      show (4 * i + 3) / 2 = 2 * i + 1 by omega, show (4 * i + 3 + 1) / 2 = 2 * (i + 1) by omega]
      at *
    exact ⟨fun h => by
      rw [h,
        (zigzagSpot_eq_beside hn hk (by omega) h).2 _ (by omega : 2 * i + 1 + 1 = 2 * (i + 1))],
      fun h => by omega⟩

/-- A piecewise affine homeomorphism increasing along every line carries the markers of the Z to
those of the zigzag and the walls `0`, `1` to `0`, `3`. -/
theorem exists_zorro_markerHomeomorph {n : ℕ} (hn : 0 < n) :
    ∃ Ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine Ψ ∧ IsPiecewiseAffine Ψ.symm ∧
      (∀ z, (Ψ z).2 = z.2) ∧ (∀ e, StrictMono fun x => (Ψ (x, e)).1) ∧
      (∀ k ≤ 3 * n + 1, ∀ e, Ψ (zorroPath n k e, e) = (zigzagPath n k e, e)) ∧
      (∀ x ≤ 0, ∀ e, Ψ (x, e) = (x, e)) ∧ ∀ x, 1 ≤ x → ∀ e, Ψ (x, e) = (x + 2, e) := by
  have h2 : (0 : ℝ) < 4 * n := by positivity
  obtain ⟨ε, M, h⟩ := exists_markerPair_knotPath (N := 8 * n) (by omega) (3 * n + 1)
    (fun k v => zorroSpot n k (halfStep v))
    (fun k v => (zigzagQuarter n k v : ℝ) / (4 * n))
    (fun k hk v hv => div_le_div_of_nonneg_right (Int.cast_le.2 (zorroNum_le hk))
      (Nat.cast_nonneg _))
    (fun k hk v hv => div_le_div_of_nonneg_right (Int.cast_le.2 (zigzagQuarter_le hk hv)) h2.le)
    fun k hk v hv => by
      simp only [zorroSpot]
      rw [div_left_inj' (by positivity), div_left_inj' h2.ne', Int.cast_inj, Int.cast_inj,
        zorroNum_halfStep_eq_iff hn hk hv]
  obtain ⟨Ψ, h₁, h₂, h₃, h₄, h₅, hle, hge⟩ := exists_markerHomeomorph h
    (fun k _ => isPiecewiseAffine_knotPath _ _) fun k _ => isPiecewiseAffine_knotPath _ _
  have ends : ∀ v ≤ 8 * n, zorroSpot n 0 (halfStep v) = 0 ∧
      zorroSpot n (3 * n + 1) (halfStep v) = 1 ∧ (zigzagQuarter n 0 v : ℝ) / (4 * n) = 0 ∧
      (zigzagQuarter n (3 * n + 1) v : ℝ) / (4 * n) = 3 := fun v hv => by
    obtain ⟨e₁, e₂, -, -⟩ := zorroSpot_ends (halfStep_le hv)
    obtain ⟨-, -, e₃, e₄⟩ := zorroSpot_ends (n := n) (u := v / 2) (by omega)
    obtain ⟨-, -, e₅, e₆⟩ := zorroSpot_ends (n := n) (u := (v + 1) / 2) (by omega)
    refine ⟨e₁, e₂, by simp [zigzagQuarter, e₃, e₅], ?_⟩
    rw [zigzagQuarter, e₄, e₆]
    push_cast
    field_simp
    ring
  refine ⟨Ψ, h₁, h₂, h₃, h₄, h₅, fun x hx e => ?_, fun x hx e => ?_⟩
  all_goals obtain ⟨i, hi, π, -, hv⟩ := exists_knotPath_eq (N := 8 * n) (by omega) e
  · have := hle x e
    simp [hv, converge, (ends i hi.le).1, (ends (i + 1) hi).1, (ends i hi.le).2.2.1,
      (ends (i + 1) hi).2.2.1] at this
    exact Prod.ext (this hx) (h₃ _)
  · have := hge x e
    simp [hv, converge, (ends i hi.le).2.1, (ends (i + 1) hi).2.1, (ends i hi.le).2.2.2,
      (ends (i + 1) hi).2.2.2] at this
    exact Prod.ext ((this hx).trans (by ring)) (h₃ _)

/-- Between two knots a path is linear. -/
theorem knotPath_add (N : ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : i < N) {π : ℝ} (hπ : π ∈ Set.Icc 0 1) :
    knotPath N f (i + π) = converge (f i) (f (i + 1)) π := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge i N with h | h
    · have h' : (i : ℝ) + 1 ≤ N := by exact_mod_cast h
      have ih' := ih h
      simp only [knotPath] at ih' ⊢
      rw [sum_range_succ, max_eq_left ((min_le_right _ _).trans (by linarith [hπ.2])), mul_zero,
        add_zero, ih']
    · obtain rfl : i = N := by omega
      have hs : ∀ j ∈ range i,
          (f (j + 1) - f j) * max 0 (min 1 ((i : ℝ) + π - j)) = f (j + 1) - f j := fun j hj => by
        have : (j : ℝ) + 1 ≤ i := by exact_mod_cast mem_range.1 hj
        rw [min_eq_left (by linarith [hπ.1]), max_eq_right zero_le_one, mul_one]
      rw [knotPath, sum_range_succ, sum_congr rfl hs, sum_range_sub, converge, add_sub_cancel_left,
        min_eq_right hπ.2, max_eq_right hπ.1]
      ring

/-- A clamped increasing affine expression with whole kinks is linear between whole numbers. -/
theorem converge_clamp_add (a b c v : ℤ) {π : ℝ} (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    converge ((max a (min b (c + v)) : ℤ) : ℝ) ((max a (min b (c + (v + 1))) : ℤ) : ℝ) π =
      max (a : ℝ) (min (b : ℝ) (c + (v + π))) := by
  obtain ⟨h₀, h₁⟩ := hπ
  simp only [converge]
  rcases le_or_gt (c + v + 1) a with ha | ha <;> rcases le_or_gt (c + v + 1) b with hb | hb <;>
    rcases le_or_gt b a with hab | hab <;>
    first
      | (have : ((c : ℝ) + v + 1 ≤ a) := by exact_mod_cast ha
         push_cast; grind)
      | (have : ((a : ℝ) ≤ c + v) := by exact_mod_cast (show a ≤ c + v by omega)
         have hb' : ((c : ℝ) + v + 1 ≤ b) ∨ ((b : ℝ) ≤ c + v) := by
           rcases le_or_gt (c + v + 1) b with h | h
           · exact .inl (by exact_mod_cast h)
           · exact .inr (by exact_mod_cast (show b ≤ c + v by omega))
         push_cast; grind)

/-- A clamped decreasing affine expression with whole kinks is linear between whole numbers. -/
theorem converge_clamp_sub (a b c v : ℤ) {π : ℝ} (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    converge ((max a (min b (c - v)) : ℤ) : ℝ) ((max a (min b (c - (v + 1))) : ℤ) : ℝ) π =
      max (a : ℝ) (min (b : ℝ) (c - (v + π))) := by
  have h := converge_clamp_add a b (c - 2 * v - 1) v (π := 1 - π)
    ⟨by linarith [hπ.2], by linarith [hπ.1]⟩
  rw [show c - 2 * v - 1 + v = c - (v + 1) by ring,
    show c - 2 * v - 1 + (v + 1) = c - v by ring] at h
  push_cast at h ⊢
  simp only [converge] at h ⊢
  rw [show (c : ℝ) - (v + π) = c - 2 * v - 1 + (v + (1 - π)) by ring, ← h]
  ring

/-- The place of the marker of each leg in the zigzag at the height `τ / n`: the levels are
`(2 (n - 1 - i) + 1) / (2 n)`. -/
theorem zigzagPath_legs {n i : ℕ} (hi : i < n) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (2 * n)) :
    let ρ := (2 * ((n - 1 - i : ℕ) : ℝ) + 1) / (2 * n)
    zigzagPath n (3 * n - i) (4 * τ) = max 2 (min (2 + ρ) (3 + ρ - τ / n)) ∧
      zigzagPath n (n + i + 1) (4 * τ) = max 1 (min 2 (1 + τ / n - ρ)) ∧
      zigzagPath n (n - i) (4 * τ) = max ρ (min 1 (1 - τ / n + ρ)) := by
  intro ρ
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  obtain ⟨v, hv, π, hπ, e⟩ : ∃ v < 8 * n, ∃ π ∈ Set.Icc (0 : ℝ) 1, 4 * τ = v + π := by
    rcases lt_or_eq_of_le (show 4 * τ ≤ ((8 * n : ℕ) : ℝ) by push_cast; linarith [hτ.2]) with h | h
    · exact ⟨⌊4 * τ⌋₊, (Nat.floor_lt (by linarith [hτ.1])).2 h, 4 * τ - ⌊4 * τ⌋₊,
        ⟨sub_nonneg.2 (Nat.floor_le (by linarith [hτ.1])),
          by linarith [Nat.lt_floor_add_one (4 * τ)]⟩, by ring⟩
    · exact ⟨8 * n - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by
        rw [h, Nat.cast_sub (by omega)]; ring⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = 4 * (n - 1 - i : ℕ) + 2 := ⟨_, rfl⟩
  have hρ : ρ = (r : ℝ) / (4 * n) := by
    rw [hr]
    simp only [ρ]
    push_cast
    field_simp
    ring
  have hτn : τ / n = ((v : ℤ) + π) / (4 * n) := by
    rw [Int.cast_natCast, ← e]
    field_simp
  have key : ∀ k,
      zigzagPath n k (4 * τ) =
        converge (zigzagQuarter n k v : ℝ) (zigzagQuarter n k (v + 1) : ℝ) π / (4 * n) :=
    fun k => by
      rw [zigzagPath, e, knotPath_add _ _ hv hπ, converge, converge]
      ring
  have scale : ∀ a b c x : ℝ, max a (min b (c + x)) / (4 * n) =
      max (a / (4 * n)) (min (b / (4 * n)) ((c + x) / (4 * n))) := fun a b c x => by
    rw [min_div_div_right (by positivity), max_div_div_right (by positivity)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [key]
  · rw [show (zigzagQuarter n (3 * n - i) v : ℤ) =
        max (8 * n : ℤ) (min (8 * n + r) (12 * n + r - (v : ℤ))) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega,
      show (zigzagQuarter n (3 * n - i) (v + 1) : ℤ) =
        max (8 * n : ℤ) (min (8 * n + r) (12 * n + r - ((v : ℤ) + 1))) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega,
      converge_clamp_sub _ _ _ _ hπ, sub_eq_add_neg, scale, hρ, hτn]
    push_cast
    congr 1
    · field_simp; ring
    · congr 1 <;> field_simp <;> ring
  · rw [show (zigzagQuarter n (n + i + 1) v : ℤ) =
        max (4 * n : ℤ) (min (8 * n : ℤ) (4 * n - r + (v : ℤ))) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega,
      show (zigzagQuarter n (n + i + 1) (v + 1) : ℤ) =
        max (4 * n : ℤ) (min (8 * n : ℤ) (4 * n - r + ((v : ℤ) + 1))) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega,
      converge_clamp_add _ _ _ _ hπ, scale, hρ, hτn]
    push_cast
    congr 1
    · field_simp
    · congr 1 <;> field_simp <;> ring
  · rw [show (zigzagQuarter n (n - i) v : ℤ) = max r (min (4 * n : ℤ) (4 * n + r - (v : ℤ))) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega,
      show (zigzagQuarter n (n - i) (v + 1) : ℤ) =
        max r (min (4 * n : ℤ) (4 * n + r - ((v : ℤ) + 1))) by
      rw [zigzagQuarter, zigzagSpot_eq (by omega) (by omega), zigzagSpot_eq (by omega) (by omega)]
      split_ifs <;> first | contradiction | omega,
      converge_clamp_sub _ _ _ _ hπ, sub_eq_add_neg, scale, hρ, hτn]
    push_cast
    congr 1
    congr 1 <;> field_simp <;> ring

end DefectTQFT
