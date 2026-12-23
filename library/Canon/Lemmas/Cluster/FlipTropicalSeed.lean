/-
The tropical seeds along the mutations of a flip in an m-triangulated quadrilateral.
-/
import Canon.Lemmas.Cluster.GreenRun
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The tropical seeds of a flip

The vertices of two `m`-triangulated triangles glued along an edge are points `(x, y)` with
`|x| + |y| ≤ m`, `x + y ≡ m` modulo 2, the four corners left out; the diagonal is `x = 0`, and
they are written here as pairs `(x + y, x)`.  The `i`-th step of the flip mutates at the centres
of the squares of an inscribed `i` by `m - i` rectangle.  For a tropical seed that pairs the
vertices as this quiver does, all these mutations are green, and the vector mutated at a centre
in step `i` is the sum of the `i` original vectors on a segment of the line `x + y` constant.

* `Cluster.FlipSeed.InQuad`, `Cluster.FlipSeed.IsInner`, `Cluster.FlipSeed.InStep`: the
  vertices, the mutable ones and the centres of a step.
* `Cluster.FlipSeed.after`: the seed after some steps.
* `Cluster.FlipSeed.after_succ`: a step carries `after i` to `after (i + 1)`.
-/

namespace Cluster

namespace FlipSeed

variable {L : Type*} [AddCommGroup L]

/-- `p` is a vertex of the quadrilateral with parameter `m`. -/
def InQuad (m : ℤ) (p : ℤ × ℤ) : Prop :=
  (p.1 - m) % 2 = 0 ∧ (p.1 ≤ m ∧ -m ≤ p.1 ∧ 2 * p.2 - p.1 ≤ m ∧ -m ≤ 2 * p.2 - p.1) ∧
    (p.2 < m ∧ -m < p.2) ∧ p.1 - p.2 < m ∧ -m < p.1 - p.2

/-- `p` is a vertex inside the quadrilateral. -/
def IsInner (m : ℤ) (p : ℤ × ℤ) : Prop :=
  (p.1 - m) % 2 = 0 ∧ p.1 < m ∧ -m < p.1 ∧ 2 * p.2 - p.1 < m ∧ -m < 2 * p.2 - p.1

/-- `p` is one of the centres at which step `i` of the flip mutates. -/
def InStep (m i : ℤ) (p : ℤ × ℤ) : Prop :=
  (p.1 - m) % 2 = 0 ∧ (p.2 - i) % 2 = 1 ∧ (p.2 ≤ i - 1 ∧ 1 - i ≤ p.2) ∧
    p.1 - p.2 ≤ m - 1 - i ∧ i + 1 - m ≤ p.1 - p.2

/-- Being a centre of a step is decided by integer inequalities. -/
instance decidableInStep (m i : ℤ) (p : ℤ × ℤ) : Decidable (InStep m i p) :=
  inferInstanceAs (Decidable ((p.1 - m) % 2 = 0 ∧ (p.2 - i) % 2 = 1 ∧
    (p.2 ≤ i - 1 ∧ 1 - i ≤ p.2) ∧ p.1 - p.2 ≤ m - 1 - i ∧ i + 1 - m ≤ p.1 - p.2))

/-- One if the proposition holds, zero otherwise. -/
def ind (P : Prop) [Decidable P] : ℤ :=
  if P then 1 else 0

/-- The number of arrows from `u` to `v`, less those from `v` to `u`, in the quiver of the two
triangles, when one of them is an inner vertex. -/
def pairing (u v : ℤ × ℤ) : ℤ :=
  ind (u.2 ≤ 0 ∧ v.2 ≤ 0 ∧ v.1 = u.1 + 2 ∧ u.2 = v.2 - 1)
    + ind (u.2 ≤ 0 ∧ v.2 ≤ 0 ∧ v.1 = u.1 - 2 ∧ u.2 = v.2)
    + ind (u.2 ≤ 0 ∧ v.2 ≤ 0 ∧ v.1 = u.1 ∧ u.2 = v.2 + 1)
    - ind (u.2 ≤ 0 ∧ v.2 ≤ 0 ∧ v.1 = u.1 - 2 ∧ u.2 = v.2 + 1)
    - ind (u.2 ≤ 0 ∧ v.2 ≤ 0 ∧ v.1 = u.1 + 2 ∧ u.2 = v.2)
    - ind (u.2 ≤ 0 ∧ v.2 ≤ 0 ∧ v.1 = u.1 ∧ u.2 = v.2 - 1)
    + ind (0 ≤ u.2 ∧ 0 ≤ v.2 ∧ v.1 = u.1 - 2 ∧ u.2 = v.2 + 1)
    + ind (0 ≤ u.2 ∧ 0 ≤ v.2 ∧ v.1 = u.1 + 2 ∧ u.2 = v.2)
    + ind (0 ≤ u.2 ∧ 0 ≤ v.2 ∧ v.1 = u.1 ∧ u.2 = v.2 - 1)
    - ind (0 ≤ u.2 ∧ 0 ≤ v.2 ∧ v.1 = u.1 + 2 ∧ u.2 = v.2 - 1)
    - ind (0 ≤ u.2 ∧ 0 ≤ v.2 ∧ v.1 = u.1 - 2 ∧ u.2 = v.2)
    - ind (0 ≤ u.2 ∧ 0 ≤ v.2 ∧ v.1 = u.1 ∧ u.2 = v.2 + 1)

/-- The pairing of the segment of `a ≤ t < a + n` on the line `σ` with the vertex `v`. -/
def rowPairing (σ a n : ℤ) (v : ℤ × ℤ) : ℤ :=
  ind (v.1 = σ ∧ v.2 = a - 1) + ind (v.1 = σ ∧ v.2 = a) + ind (v.1 = σ ∧ v.2 = a + n - 1)
    + ind (v.1 = σ ∧ v.2 = a + n) - 2 * ind (v.1 = σ ∧ v.2 = 0)
    + ind (v.1 = σ + 2 ∧ v.2 = 0) - ind (v.1 = σ + 2 ∧ v.2 = a)
    - ind (v.1 = σ + 2 ∧ v.2 = a + n)
    + ind (v.1 = σ - 2 ∧ v.2 = 0) - ind (v.1 = σ - 2 ∧ v.2 = a - 1)
    - ind (v.1 = σ - 2 ∧ v.2 = a + n - 1)

/-- Summing an indicator of one value along a segment. -/
theorem sum_range_ind (P : Prop) [Decidable P] (a c : ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, ind (P ∧ a + (t : ℤ) = c) = ind (P ∧ a ≤ c ∧ c < a + n) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact (if_neg (by rintro ⟨-, h1, h2⟩; omega)).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hP : P <;> simp only [ind, hP, true_and, false_and, if_false, add_zero]
    split_ifs <;> omega

/-- The pairing of a segment through `0` with a vertex is that of its few end points. -/
theorem sum_pairing (σ a : ℤ) (n : ℕ) (ha : a ≤ 0) (hb : 0 < a + n) (v : ℤ × ℤ) :
    ∑ t ∈ Finset.range n, pairing (σ, a + t) v = rowPairing σ a n v := by
  have key : ∀ (P : Prop) [Decidable P] (Q : ℕ → Prop) [DecidablePred Q] (c : ℤ),
      (∀ t, Q t ↔ P ∧ a + (t : ℤ) = c) →
      ∑ t ∈ Finset.range n, ind (Q t) = ind (P ∧ a ≤ c ∧ c < a + n) := fun P _ Q _ c h => by
    rw [← sum_range_ind P a c n]
    exact Finset.sum_congr rfl fun t _ => if_congr (h t) rfl rfl
  simp only [pairing, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [key (v.2 ≤ 0 ∧ v.2 - 1 ≤ 0 ∧ v.1 = σ + 2) _ (v.2 - 1) fun t => by omega,
    key (v.2 ≤ 0 ∧ v.1 = σ - 2) _ v.2 fun t => by omega,
    key (v.2 ≤ 0 ∧ v.2 + 1 ≤ 0 ∧ v.1 = σ) _ (v.2 + 1) fun t => by omega,
    key (v.2 ≤ 0 ∧ v.2 + 1 ≤ 0 ∧ v.1 = σ - 2) _ (v.2 + 1) fun t => by omega,
    key (v.2 ≤ 0 ∧ v.1 = σ + 2) _ v.2 fun t => by omega,
    key (v.2 ≤ 0 ∧ v.2 - 1 ≤ 0 ∧ v.1 = σ) _ (v.2 - 1) fun t => by omega,
    key (0 ≤ v.2 ∧ 0 ≤ v.2 + 1 ∧ v.1 = σ - 2) _ (v.2 + 1) fun t => by omega,
    key (0 ≤ v.2 ∧ v.1 = σ + 2) _ v.2 fun t => by omega,
    key (0 ≤ v.2 ∧ 0 ≤ v.2 - 1 ∧ v.1 = σ) _ (v.2 - 1) fun t => by omega,
    key (0 ≤ v.2 ∧ 0 ≤ v.2 - 1 ∧ v.1 = σ + 2) _ (v.2 - 1) fun t => by omega,
    key (0 ≤ v.2 ∧ v.1 = σ - 2) _ v.2 fun t => by omega,
    key (0 ≤ v.2 ∧ 0 ≤ v.2 + 1 ∧ v.1 = σ) _ (v.2 + 1) fun t => by omega]
  obtain ⟨τ, x⟩ := v
  simp only [rowPairing]
  simp only [ind]
  rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with h | h | h | h
  all_goals rcases (by omega : x < 0 ∨ x = 0 ∨ 0 < x) with h' | h' | h'
  all_goals simp (disch := omega) only [if_pos, if_neg]
  all_goals (try split_ifs)
  all_goals omega

/-- The sum of the vectors of `e` at `a ≤ t < a + n` on the line `σ`. -/
def segment (e : ℤ × ℤ → L) (σ a : ℤ) (n : ℕ) : L :=
  ∑ t ∈ Finset.range n, e (σ, a + t)

/-- A segment inside `[-M, M]` is the sum over that interval weighted by its indicator. -/
theorem segment_eq_sum (e : ℤ × ℤ → L) (σ a M : ℤ) (n : ℕ)
    (h : ∀ t < n, -M ≤ a + (t : ℤ) ∧ a + (t : ℤ) ≤ M) :
    segment e σ a n = ∑ u ∈ Finset.Icc (-M) M, ind (a ≤ u ∧ u < a + n) • e (σ, u) := by
  induction n with
  | zero =>
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [ind, if_neg (by omega), zero_smul]
  | succ n ih =>
    have h1 : segment e σ a (n + 1) = segment e σ a n + e (σ, a + n) :=
      Finset.sum_range_succ _ _
    have h2 : ∀ u, ind (a ≤ u ∧ u < a + ((n + 1 : ℕ) : ℤ)) =
        ind (a ≤ u ∧ u < a + n) + ind (u = a + n) := fun u => by
      simp only [ind]; split_ifs <;> omega
    rw [h1, ih fun t ht => h t (by omega)]
    simp only [h2, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem (a + (n : ℤ)) (Finset.mem_Icc.2 (h n (by omega)))
      fun u _ hu => by rw [ind, if_neg hu, zero_smul]]
    rw [ind, if_pos rfl, one_smul]

/-- A vertex seen as a signed segment: its sign, start and length. -/
def value (e : ℤ × ℤ → L) (σ : ℤ) (d : ℤ × ℤ × ℕ) : L :=
  d.1 • segment e σ d.2.1 d.2.2

/-- The signed segment of a vertex after `i` steps of the flip. -/
def afterData (m i : ℤ) (p : ℤ × ℤ) : ℤ × ℤ × ℕ :=
  if i < p.2 ∨ p.2 < -i then (1, p.2, 1)
  else if p.1 = m ∨ p.1 = -m ∨ 2 * p.2 - p.1 = m ∨ 2 * p.2 - p.1 = -m then
    (if (p.2 < 0 ∧ 0 < p.1 - p.2) ∨ (0 < p.2 ∧ p.1 - p.2 < 0) then
      (1, min p.2 0, (max p.2 (-p.2) + 1).toNat)
    else (1, p.2, 1))
  else if m - 1 - i < p.1 - p.2 ∨ p.1 - p.2 < i + 1 - m then
    (if 0 < p.1 - p.2 then (1, (2 * p.2 + m - p.1) / 2, 1)
    else (1, (2 * p.2 - m - p.1) / 2, 1))
  else if (p.2 - i) % 2 = 0 then (1, (p.2 - i) / 2, (i + 1).toNat)
  else (-1, (p.2 - i + 1) / 2, i.toNat)

/-- The tropical seed after `i` steps of the flip, from the vectors `e`. -/
def after (e : ℤ × ℤ → L) (m i : ℤ) (p : ℤ × ℤ) : L :=
  value e p.1 (afterData m i p)

/-- The vector mutated at the centre `p` in step `i`. -/
def stepVector (e : ℤ × ℤ → L) (i : ℤ) (p : ℤ × ℤ) : L :=
  segment e p.1 ((p.2 - i + 1) / 2) i.toNat

/-- A centre of the next step carries the segment at which it is mutated. -/
theorem after_of_inStep (e : ℤ × ℤ → L) {m i : ℤ} {p : ℤ × ℤ}
    (hp : InStep m (i + 1) p) : after e m i p = stepVector e (i + 1) p := by
  obtain ⟨σ, x⟩ := p
  simp only [InStep] at hp
  rw [after, afterData, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), value, one_smul, stepVector]
  dsimp only
  congr 2
  omega

/-- A centre of a step is negated by it. -/
theorem after_succ_of_inStep (e : ℤ × ℤ → L) {m i : ℤ} {p : ℤ × ℤ}
    (hp : InStep m (i + 1) p) : after e m (i + 1) p = -stepVector e (i + 1) p := by
  obtain ⟨σ, x⟩ := p
  simp only [InStep] at hp
  rw [after, afterData, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), value, neg_one_smul, stepVector]

section Form

variable (ω : L →+ L →+ ℤ) (e : ℤ × ℤ → L) (m : ℤ)

/-- The form `ω` pairs the vectors `e` as the quiver of two `m`-triangulated triangles glued
along an edge does, at every inner vertex: twice the number of arrows. -/
def IsQuadSeed : Prop :=
  ∀ u v, IsInner m u → InQuad m v → ω (e u) (e v) = 2 * pairing u v

variable {ω e m}

/-- The pairing of the vector of a centre with a signed segment inside the quadrilateral. -/
theorem form_stepVector_value (h : IsQuadSeed ω e m) {i : ℤ} (hi : 1 ≤ i) {k : ℤ × ℤ}
    (hk : InStep m i k) (σ : ℤ) (d : ℤ × ℤ × ℕ)
    (hd : ∀ t < d.2.2, InQuad m (σ, d.2.1 + t)) :
    ω (stepVector e i k) (value e σ d) = 2 * (d.1 *
      ∑ t ∈ Finset.range d.2.2, rowPairing k.1 ((k.2 - i + 1) / 2) i (σ, d.2.1 + t)) := by
  obtain ⟨s, x⟩ := k
  simp only [InStep] at hk
  have hin : ∀ t < i.toNat, IsInner m (s, (x - i + 1) / 2 + t) := fun t ht => by
    simp only [IsInner]; omega
  simp only [stepVector, value, segment, map_zsmul, map_sum, AddMonoidHom.finsetSum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [← Finset.mul_sum,
    Finset.sum_congr rfl fun u hu => h _ _ (hin u (Finset.mem_range.1 hu)) (hd t ht),
    ← Finset.mul_sum, sum_pairing _ _ _ (by omega) (by omega)]
  rw [Int.toNat_of_nonneg (by omega)]
  ring

/-- The segments of a seed along the flip stay inside the quadrilateral. -/
theorem inQuad_afterData {m i : ℤ} (hi : 0 ≤ i) (him : i ≤ m - 1) {p : ℤ × ℤ}
    (hp : InQuad m p) {t : ℕ} (ht : t < (afterData m i p).2.2) :
    InQuad m (p.1, (afterData m i p).2.1 + t) := by
  obtain ⟨σ, x⟩ := p
  simp only [InQuad, afterData] at hp ht ⊢
  split_ifs at ht ⊢ <;> simp only at ht ⊢ <;> omega

/-- The pairing of the segment `a ≤ t < a + n` of the line `σ` with the segment
`a' ≤ t < a' + n'` of the line `τ`. -/
def segmentPairing (σ a n τ a' n' : ℤ) : ℤ :=
  ind (τ = σ ∧ a' ≤ a - 1 ∧ a - 1 < a' + n') + ind (τ = σ ∧ a' ≤ a ∧ a < a' + n')
    + ind (τ = σ ∧ a' ≤ a + n - 1 ∧ a + n - 1 < a' + n')
    + ind (τ = σ ∧ a' ≤ a + n ∧ a + n < a' + n')
    - 2 * ind (τ = σ ∧ a' ≤ 0 ∧ 0 < a' + n')
    + ind (τ = σ + 2 ∧ a' ≤ 0 ∧ 0 < a' + n') - ind (τ = σ + 2 ∧ a' ≤ a ∧ a < a' + n')
    - ind (τ = σ + 2 ∧ a' ≤ a + n ∧ a + n < a' + n')
    + ind (τ = σ - 2 ∧ a' ≤ 0 ∧ 0 < a' + n') - ind (τ = σ - 2 ∧ a' ≤ a - 1 ∧ a - 1 < a' + n')
    - ind (τ = σ - 2 ∧ a' ≤ a + n - 1 ∧ a + n - 1 < a' + n')

/-- On the line of a centre of the next step, its arrows go to its two neighbours. -/
theorem segmentPairing_same {m i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ x y : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (σ, x)) :
    max 0 (2 * ((afterData m i (σ, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) σ
      (afterData m i (σ, x)).2.1 (afterData m i (σ, x)).2.2)) / 2 =
      ind (x = y - 1 ∨ x = y + 1) := by
  simp only [InQuad, InStep, afterData] at hk hp ⊢
  generalize hd : (if i < x ∨ x < -i then _ else _ : ℤ × ℤ × ℕ) = d
  split_ifs at hd
  all_goals subst hd
  all_goals simp only [segmentPairing, ind, true_and]
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- No arrows go from a centre of the next step to the line above. -/
theorem segmentPairing_add_two {m i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ x y : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (σ + 2, x)) :
    (afterData m i (σ + 2, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) (σ + 2)
      (afterData m i (σ + 2, x)).2.1 (afterData m i (σ + 2, x)).2.2 ≤ 0 := by
  simp only [InQuad, InStep, afterData] at hk hp ⊢
  generalize hd : (if i < x ∨ x < -i then _ else _ : ℤ × ℤ × ℕ) = d
  split_ifs at hd
  all_goals subst hd
  all_goals simp only [segmentPairing, ind, true_and]
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- No arrows go from a centre of the next step to the line below. -/
theorem segmentPairing_sub_two {m i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ x y : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (σ - 2, x)) :
    (afterData m i (σ - 2, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) (σ - 2)
      (afterData m i (σ - 2, x)).2.1 (afterData m i (σ - 2, x)).2.2 ≤ 0 := by
  simp only [InQuad, InStep, afterData] at hk hp ⊢
  generalize hd : (if i < x ∨ x < -i then _ else _ : ℤ × ℤ × ℕ) = d
  split_ifs at hd
  all_goals subst hd
  all_goals simp only [segmentPairing, ind, true_and]
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- The arrows from a centre of the next step in the current seed go to its two neighbours on the
same line. -/
theorem arrows_after (h : IsQuadSeed ω e m) {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1)
    {k p : ℤ × ℤ} (hk : InStep m (i + 1) k) (hp : InQuad m p) :
    max 0 (ω (stepVector e (i + 1) k) (after e m i p)) / 2 =
      ind (p.1 = k.1 ∧ (p.2 = k.2 - 1 ∨ p.2 = k.2 + 1)) := by
  rw [after, form_stepVector_value h (by omega) hk _ _ fun t ht =>
    inQuad_afterData hi (by omega) hp ht]
  have hsum : ∑ t ∈ Finset.range (afterData m i p).2.2,
      rowPairing k.1 ((k.2 - (i + 1) + 1) / 2) (i + 1) (p.1, (afterData m i p).2.1 + t) =
      segmentPairing k.1 ((k.2 - i) / 2) (i + 1) p.1 (afterData m i p).2.1
        (afterData m i p).2.2 := by
    rw [show (k.2 - (i + 1) + 1) = k.2 - i by ring]
    have key : ∀ (b c τ : ℤ) (n : ℕ), ∑ t ∈ Finset.range n, ind (p.1 = τ ∧ b + (t : ℤ) = c) =
        ind (p.1 = τ ∧ b ≤ c ∧ c < b + n) := fun b c τ n => sum_range_ind _ b c n
    simp only [rowPairing, segmentPairing, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, key]
  rw [hsum]
  obtain ⟨τ, x⟩ := p
  obtain ⟨σ, y⟩ := k
  dsimp only
  rcases (by omega : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2 ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with rfl | rfl | rfl | ⟨h1, h2, h3⟩
  · simp only [segmentPairing_same hi him hk hp, ind, true_and]
  · have := segmentPairing_add_two hi him hk hp
    rw [ind, if_neg (by omega), max_eq_left (by omega), Int.zero_ediv]
  · have := segmentPairing_sub_two hi him hk hp
    rw [ind, if_neg (by omega), max_eq_left (by omega), Int.zero_ediv]
  · simp [segmentPairing, ind, h1, h2, h3]

/-- The coefficient at `u` of a signed segment. -/
def coefficient (d : ℤ × ℤ × ℕ) (u : ℤ) : ℤ :=
  d.1 * ind (d.2.1 ≤ u ∧ u < d.2.1 + d.2.2)

-- The case analysis over the regions of the quadrilateral is large.
set_option maxHeartbeats 4000000 in
/-- The coefficients after a step at a vertex are those before it plus those of the segments of
its neighbouring centres. -/
theorem coefficient_afterData {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ x : ℤ}
    (hp : InQuad m (σ, x))
    (hn : ¬InStep m (i + 1) (σ, x)) (u : ℤ) :
    coefficient (afterData m (i + 1) (σ, x)) u = coefficient (afterData m i (σ, x)) u +
      (ind (InStep m (i + 1) (σ, x - 1)) *
          coefficient (1, (x - 1 - (i + 1) + 1) / 2, (i + 1).toNat) u +
        ind (InStep m (i + 1) (σ, x + 1)) *
          coefficient (1, (x + 1 - (i + 1) + 1) / 2, (i + 1).toNat) u) := by
  by_cases h1 : InStep m (i + 1) (σ, x - 1) <;> by_cases h2 : InStep m (i + 1) (σ, x + 1)
  all_goals simp only [coefficient, afterData, ind, h1, h2, if_true, if_false, zero_mul, one_mul,
    add_zero, zero_add]
  all_goals simp only [InQuad, InStep] at hp hn h1 h2
  all_goals rcases (by omega : (i + 1 < x ∨ x < -(i + 1)) ∨ x = i + 1 ∨ x = -(i + 1) ∨
      (x ≤ i ∧ -i ≤ x ∧ (σ = m ∨ σ = -m ∨ 2 * x - σ = m ∨ 2 * x - σ = -m)) ∨
      (x ≤ i ∧ -i ≤ x ∧ σ < m ∧ -m < σ ∧ 2 * x - σ < m ∧ -m < 2 * x - σ ∧
        m - 1 - i < σ - x) ∨
      (x ≤ i ∧ -i ≤ x ∧ σ < m ∧ -m < σ ∧ 2 * x - σ < m ∧ -m < 2 * x - σ ∧
        σ - x < i + 1 - m) ∨
      (x ≤ i ∧ -i ≤ x ∧ σ < m ∧ -m < σ ∧ 2 * x - σ < m ∧ -m < 2 * x - σ ∧
        σ - x = m - 1 - i) ∨
      (x ≤ i ∧ -i ≤ x ∧ σ < m ∧ -m < σ ∧ 2 * x - σ < m ∧ -m < 2 * x - σ ∧
        σ - x = i + 1 - m) ∨
      (x ≤ i ∧ -i ≤ x ∧ σ < m ∧ -m < σ ∧ 2 * x - σ < m ∧ -m < 2 * x - σ ∧
        σ - x < m - 1 - i ∧ i + 1 - m < σ - x ∧ (x - i) % 2 = 1))
    with h | h | h | h | h | h | h | h | h
  all_goals (try simp (disch := omega) only [if_pos, if_neg, one_mul])
  all_goals (try split_ifs)
  all_goals (try dsimp only at *)
  all_goals omega

/-- The centres of the next step next to a vertex on its line carry it to the seed after the
step. -/
theorem after_succ {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {p : ℤ × ℤ} (hp : InQuad m p)
    (hn : ¬InStep m (i + 1) p) :
    after e m (i + 1) p = after e m i p +
      (ind (InStep m (i + 1) (p.1, p.2 - 1)) • stepVector e (i + 1) (p.1, p.2 - 1) +
        ind (InStep m (i + 1) (p.1, p.2 + 1)) • stepVector e (i + 1) (p.1, p.2 + 1)) := by
  obtain ⟨σ, x⟩ := p
  have hv : ∀ (d : ℤ × ℤ × ℕ), (∀ t < d.2.2, -m ≤ d.2.1 + (t : ℤ) ∧ d.2.1 + (t : ℤ) ≤ m) →
      value e σ d = ∑ u ∈ Finset.Icc (-m) m, coefficient d u • e (σ, u) := fun d hd => by
    simp only [value, segment_eq_sum e σ d.2.1 m _ hd, Finset.smul_sum, smul_smul, coefficient]
  have hs : ∀ y, y = x - 1 ∨ y = x + 1 → ind (InStep m (i + 1) (σ, y)) • stepVector e (i + 1)
      (σ, y) = ∑ u ∈ Finset.Icc (-m) m, (ind (InStep m (i + 1) (σ, y)) *
        coefficient (1, (y - (i + 1) + 1) / 2, (i + 1).toNat) u) • e (σ, u) := fun y _ => by
    by_cases hy : InStep m (i + 1) (σ, y)
    · simp only [ind, hy, if_true, one_smul, one_mul]
      rw [← hv _ fun t ht => by simp only [InStep] at hy ⊢; simp only at ht; omega]
      simp [value, stepVector]
    · simp [ind, hy]
  simp only [after]
  rw [hv _ fun t ht => by
      have := inQuad_afterData (by omega) (by omega) hp ht
      simp only [InQuad] at this; omega,
    hv _ fun t ht => by
      have := inQuad_afterData hi (by omega) hp ht
      simp only [InQuad] at this; omega,
    hs _ (Or.inl rfl), hs _ (Or.inr rfl)]
  simp only [← Finset.sum_add_distrib, ← add_smul]
  exact Finset.sum_congr rfl fun u _ => by rw [coefficient_afterData hi him hp hn u]

end Form

end FlipSeed

end Cluster
