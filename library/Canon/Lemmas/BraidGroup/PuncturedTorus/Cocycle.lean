/-
The cocycle of small motions of points on a torus, closed or once-punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Moves
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The cocycle of small motions of points on a torus

A configuration is given by the coordinates `a : Fin (m + 1) → ℝ × ℝ` of its points in the square
`[0, 1)²`, a nearby one by coordinates `b` near `a`, which may be negative. The points of the
first are put in the lexicographic order of `a`, those of the second in that of
`(b.1, Int.fract b.2)`. `MoveRel.motion a b` is the product of elementary moves belonging to the
change of order, to the points with negative `b.2` and to the number of points with negative
`b.1`. `MoveRel.motion_mul` is its cocycle identity, under the conditions `IsSquare` and `Close`
that hold for all small motions. On the punctured torus, where `hole` holds, no point is the
corner of the square.
-/

open Garside.Perm Finset

namespace PuncturedTorusBraid

/-- The place of `i` in the increasing order of the keys `κ`. -/
def rank {n : ℕ} {α : Type*} [LinearOrder α] (κ : Fin n → α) : Equiv.Perm (Fin n) :=
  (Tuple.sort κ)⁻¹

section Rank

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β] {κ : Fin n → α}

/-- A smaller key has a smaller place. -/
theorem rank_lt {i j : Fin n} (h : κ i < κ j) : rank κ i < rank κ j := by
  by_contra hcon
  have h1 := Tuple.monotone_sort κ (not_lt.1 hcon)
  simp only [Function.comp_apply, rank, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
  exact absurd h (not_lt.2 h1)

variable (hκ : Function.Injective κ)
include hκ

/-- The order of the places is that of the keys. -/
theorem rank_lt_iff {i j : Fin n} : rank κ i < rank κ j ↔ κ i < κ j := by
  refine ⟨fun h => ?_, rank_lt⟩
  rcases lt_trichotomy (κ i) (κ j) with h' | h' | h'
  · exact h'
  · exact absurd h (by rw [hκ h']; exact lt_irrefl _)
  · exact absurd h (lt_asymm (rank_lt h'))

/-- The place is the number of smaller keys. -/
theorem rank_val (i : Fin n) : (rank κ i : ℕ) = Finset.card {j | κ j < κ i} := by
  have e : ({j | κ j < κ i} : Finset (Fin n)) =
      (Iio (rank κ i)).map (rank κ).symm.toEmbedding := by
    ext j
    simp [Finset.mem_map_equiv, rank_lt_iff hκ]
  rw [e, Finset.card_map, Fin.card_Iio]

/-- Keys composed with a permutation of the indices. -/
theorem rank_comp (σ : Equiv.Perm (Fin n)) : rank (κ ∘ σ) = rank κ * σ := by
  ext i
  rw [rank_val (hκ.comp σ.injective), Equiv.Perm.mul_apply, rank_val hκ]
  refine (Finset.card_bij (fun j _ => σ j) (by simp) (fun _ _ _ _ h => σ.injective h)
    fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)

end Rank

/-- Two orders that differ by moving a block from the beginning to the end differ by a shift of
the places. -/
theorem rank_eq_shift {m : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {κ : Fin (m + 1) → α} {κ' : Fin (m + 1) → β} (hκ : Function.Injective κ)
    (hκ' : Function.Injective κ') (W : Finset (Fin (m + 1)))
    (h1 : ∀ i ∈ W, ∀ j ∉ W, κ i < κ j) (h2 : ∀ i ∈ W, ∀ j ∉ W, κ' j < κ' i)
    (h3 : ∀ i j, (i ∈ W ↔ j ∈ W) → κ i < κ j → κ' i < κ' j) :
    rank κ = shift (Finset.card W) * rank κ' ∧
      ∀ i, (rank κ' i : ℕ) + (Finset.card W) < m + 1 ↔ i ∉ W := by
  have h3' : ∀ i j, (i ∈ W ↔ j ∈ W) → (κ i < κ j ↔ κ' i < κ' j) := fun i j hij =>
    ⟨h3 i j hij, fun h => by
      rcases lt_trichotomy (κ i) (κ j) with h' | h' | h'
      · exact h'
      · exact absurd h (by rw [hκ h']; exact lt_irrefl _)
      · exact absurd h (lt_asymm (h3 j i hij.symm h'))⟩
  have hWc : (Finset.card W) + (Finset.card Wᶜ) = m + 1 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hin : ∀ i ∈ W, (rank κ i : ℕ) < Finset.card W ∧
      (rank κ' i : ℕ) = rank κ i + Finset.card Wᶜ := by
    intro i hi
    have e : ({j | κ j < κ i} : Finset _) = W.filter fun j => κ' j < κ' i := by
      ext j
      by_cases hj : j ∈ W
      · simp [hj, h3' j i (by simp [hi, hj])]
      · simp [hj, (h1 i hi j hj).not_gt]
    have e' : ({j | κ' j < κ' i} : Finset _) = (W.filter fun j => κ' j < κ' i) ∪ Wᶜ := by
      ext j
      by_cases hj : j ∈ W
      · simp [hj]
      · simp [hj, h2 i hi j hj]
    rw [rank_val hκ, rank_val hκ', e, e', Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; simp +contextual)]
    refine ⟨Finset.card_lt_card ?_, rfl⟩
    exact Finset.filter_ssubset.2 ⟨i, hi, lt_irrefl _⟩
  have hout : ∀ i ∉ W, (rank κ i : ℕ) = rank κ' i + (Finset.card W) := by
    intro i hi
    have e : ({j | κ j < κ i} : Finset _) = (Wᶜ.filter fun j => κ' j < κ' i) ∪ W := by
      ext j
      by_cases hj : j ∈ W
      · simp [hj, h1 j hj i hi]
      · simp [hj, h3' j i (by simp [hi, hj])]
    have e' : ({j | κ' j < κ' i} : Finset _) = Wᶜ.filter fun j => κ' j < κ' i := by
      ext j
      by_cases hj : j ∈ W
      · simp [hj, (h2 j hj i hi).not_gt]
      · simp [hj]
    rw [rank_val hκ, rank_val hκ', e, e', Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; simp +contextual)]
  have hk : (Finset.card W) ≤ m + 1 := by omega
  refine ⟨Equiv.ext fun i => Fin.ext ?_, fun i => ?_⟩
  · rw [Equiv.Perm.mul_apply, shift_val_eq hk]
    have := (rank κ i).isLt
    by_cases hi : i ∈ W
    · have := hin i hi
      split_ifs <;> omega
    · have := hout i hi
      split_ifs <;> omega
  · have := (rank κ i).isLt
    by_cases hi : i ∈ W
    · have := hin i hi
      simp only [hi, not_true, iff_false]
      omega
    · have := hout i hi
      simp only [hi, not_false_iff, iff_true]
      omega

variable {m : ℕ} {hole : Prop} {a b c : Fin (m + 1) → ℝ × ℝ}

/-- Coordinates in the square of distinct points, other than the corner if `hole` holds. -/
structure IsSquare (hole : Prop) (a : Fin (m + 1) → ℝ × ℝ) : Prop where
  /-- The first coordinate lies in `[0, 1)`. -/
  mem_x : ∀ i, 0 ≤ (a i).1 ∧ (a i).1 < 1
  /-- The second coordinate lies in `[0, 1)`. -/
  mem_y : ∀ i, 0 ≤ (a i).2 ∧ (a i).2 < 1
  /-- On the punctured torus no point is the corner. -/
  ne_corner : hole → ∀ i, (a i).1 = 0 → (a i).2 = 0 → False
  /-- The points are distinct. -/
  injective : Function.Injective a

/-- Coordinates `b` are close to coordinates `a` in the square: strict inequalities between
coordinates are kept, positive coordinates stay positive, and all stay in a range shorter
than `1`. -/
structure Close (a b : Fin (m + 1) → ℝ × ℝ) : Prop where
  /-- The order of first coordinates is kept. -/
  lt_x : ∀ i j, (a i).1 < (a j).1 → (b i).1 < (b j).1
  /-- The order of second coordinates is kept. -/
  lt_y : ∀ i j, (a i).2 < (a j).2 → (b i).2 < (b j).2
  /-- First coordinates stay in `(-1, 1)`. -/
  mem_x : ∀ i, -1 < (b i).1 ∧ (b i).1 < 1
  /-- Second coordinates stay in `(-1, 1)`. -/
  mem_y : ∀ i, -1 < (b i).2 ∧ (b i).2 < 1
  /-- Positive first coordinates stay positive. -/
  pos_x : ∀ i, (a i).1 ≠ 0 → 0 < (b i).1
  /-- Positive second coordinates stay positive. -/
  pos_y : ∀ i, (a i).2 ≠ 0 → 0 < (b i).2
  /-- First coordinates differ by less than `1`. -/
  span_x : ∀ i j, (b j).1 < (b i).1 + 1
  /-- Second coordinates differ by less than `1`. -/
  span_y : ∀ i j, (b j).2 < (b i).2 + 1

/-- The fractional part of a number in `(-1, 1)`. -/
theorem fract_eq_ite {r : ℝ} (h : -1 < r ∧ r < 1) : Int.fract r = if r < 0 then r + 1 else r := by
  split_ifs with h0
  · exact Int.fract_eq_iff.2 ⟨by linarith [h.1], by linarith, -1, by simp⟩
  · exact Int.fract_eq_self.2 ⟨not_lt.1 h0, h.2⟩

/-- The coordinates in the square of nearby coordinates. -/
noncomputable def wrap (b : Fin (m + 1) → ℝ × ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => (Int.fract (b i).1, Int.fract (b i).2)

/-- The coordinates `c`, which are near `b`, moved to be near `wrap b`. -/
noncomputable def rebase (b c : Fin (m + 1) → ℝ × ℝ) : Fin (m + 1) → ℝ × ℝ :=
  fun i => ((c i).1 + if (b i).1 < 0 then 1 else 0, (c i).2 + if (b i).2 < 0 then 1 else 0)

/-- The keys by which nearby points are ordered. -/
noncomputable def nearKey (b : Fin (m + 1) → ℝ × ℝ) (i : Fin (m + 1)) : ℝ ×ₗ ℝ :=
  toLex ((b i).1, Int.fract (b i).2)

/-- The points that have crossed the left side. -/
noncomputable def crossedLeft (b : Fin (m + 1) → ℝ × ℝ) : Finset (Fin (m + 1)) :=
  {i | (b i).1 < 0}

/-- The points that have crossed the bottom. -/
noncomputable def crossedBottom (b : Fin (m + 1) → ℝ × ℝ) : Finset (Fin (m + 1)) :=
  {i | (b i).2 < 0}

/-- In the square the keys are the coordinates. -/
theorem nearKey_eq (ha : IsSquare hole a) : nearKey a = fun i => toLex (a i) :=
  funext fun i => by rw [nearKey, Int.fract_eq_self.2 (ha.mem_y i)]

/-- Nearby coordinates of distinct points have distinct keys. -/
theorem Close.nearKey_injective (ha : IsSquare hole a) (hb : Close a b) :
    Function.Injective (nearKey b) := by
  intro i j h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (toLex_inj.1 h)
  simp only [fract_eq_ite (hb.mem_y i), fract_eq_ite (hb.mem_y j)] at h1 h2
  apply ha.injective
  refine Prod.ext ?_ ?_
  · rcases lt_trichotomy (a i).1 (a j).1 with h' | h' | h'
    · exact absurd h1 (hb.lt_x i j h').ne
    · exact h'
    · exact absurd h1 (hb.lt_x j i h').ne'
  · have s1 := hb.span_y i j
    have s2 := hb.span_y j i
    rcases lt_trichotomy (a i).2 (a j).2 with h' | h' | h'
    · have := hb.lt_y i j h'; split_ifs at h2 <;> linarith
    · exact h'
    · have := hb.lt_y j i h'; split_ifs at h2 <;> linarith

/-- Nearby coordinates, moved into the square, are coordinates in the square. -/
theorem Close.isSquare_wrap (ha : IsSquare hole a) (hb : Close a b) : IsSquare hole (wrap b) where
  mem_x i := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  mem_y i := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  ne_corner hp i h1 h2 := by
    simp only [wrap, fract_eq_ite (hb.mem_x i), fract_eq_ite (hb.mem_y i)] at h1 h2
    have p1 := hb.mem_x i
    have p2 := hb.mem_y i
    refine ha.ne_corner hp i ?_ ?_ <;> by_contra hne
    · have := hb.pos_x i hne; split_ifs at h1 <;> linarith
    · have := hb.pos_y i hne; split_ifs at h2 <;> linarith
  injective i j h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine hb.nearKey_injective ha (congrArg toLex (Prod.ext ?_ h2))
    simp only [wrap, fract_eq_ite (hb.mem_x i), fract_eq_ite (hb.mem_x j)] at h1
    have s1 := hb.span_x i j
    have s2 := hb.span_x j i
    show (b i).1 = (b j).1
    split_ifs at h1 <;> linarith

/-- Close coordinates keep the order of first coordinates through a wrap. -/
theorem lt_x_of_close_rebase (hb : Close a b) (hc : Close a c)
    (hd : Close (wrap b) (rebase b c)) {i j : Fin (m + 1)} (h : (b i).1 < (b j).1) :
    (c i).1 < (c j).1 := by
  have s := hd.span_x j i
  have h' := hd.lt_x i j
  have hs := hb.span_x i j
  have hs' := hc.span_x i j
  simp only [wrap, rebase, fract_eq_ite (hb.mem_x i), fract_eq_ite (hb.mem_x j)] at s h'
  by_cases hi : (b i).1 < 0 <;> by_cases hj : (b j).1 < 0 <;>
    simp only [hi, hj, if_true, if_false] at s h'
  · linarith [h' (by linarith)]
  · linarith
  · linarith
  · linarith [h' h]

/-- The points that have crossed a side: those that crossed it first, and those that crossed it
afterwards, in one coordinate. -/
theorem crossed_iff {bi ci : ℝ} (hb : -1 < bi ∧ bi < 1)
    (hd : (ci + if bi < 0 then 1 else 0) < 1)
    (hpos : Int.fract bi ≠ 0 → 0 < ci + if bi < 0 then 1 else 0) :
    (ci < 0 ↔ bi < 0 ∨ (ci + if bi < 0 then 1 else 0) < 0) ∧
      ¬ (bi < 0 ∧ (ci + if bi < 0 then 1 else 0) < 0) := by
  rw [fract_eq_ite hb] at hpos
  split_ifs at hd hpos ⊢ with h
  · have := hpos (by linarith)
    exact ⟨⟨fun _ => Or.inl h, fun _ => by linarith⟩, fun hh => by linarith [hh.2]⟩
  · simp [h]

namespace MoveRel

variable {G : Type*} [Group G] {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}
  (hM : MoveRel hole T P H)
include hM

/-- The product of elementary moves of a small motion from `a` to `b`. -/
noncomputable def motion (a b : Fin (m + 1) → ℝ × ℝ) : G :=
  hM.moveWord (rank (fun i => toLex (a i)) * (rank (nearKey b))⁻¹)
    ((crossedBottom b).map (rank (nearKey b)).toEmbedding) (Finset.card (crossedLeft b))

/-- Nothing moves from `a` to `a`. -/
theorem motion_self {q : Prop} (ha : IsSquare q a) : hM.motion a a = 1 := by
  have h1 : crossedLeft a = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (ha.mem_x i).1
  have h2 : crossedBottom a = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ => not_lt.2 (ha.mem_y i).1
  rw [motion, h1, h2, nearKey_eq ha, mul_inv_cancel, Finset.map_empty, Finset.card_empty,
    moveWord_one]

/-- Renumbering the points changes nothing. -/
theorem motion_comp {q : Prop} (ha : IsSquare q a) (hb : Close a b)
    (σ : Equiv.Perm (Fin (m + 1))) :
    hM.motion (a ∘ σ) (b ∘ σ) = hM.motion a b := by
  have e1 : (fun i => toLex ((a ∘ σ) i)) = (fun i => toLex (a i)) ∘ σ := rfl
  have e2 : nearKey (b ∘ σ) = nearKey b ∘ σ := rfl
  have e3 : crossedLeft (b ∘ σ) = (crossedLeft b).map σ.symm.toEmbedding := by
    ext i; simp [crossedLeft, Finset.mem_map_equiv]
  have e4 : crossedBottom (b ∘ σ) = (crossedBottom b).map σ.symm.toEmbedding := by
    ext i; simp [crossedBottom, Finset.mem_map_equiv]
  have hinj : Function.Injective fun i => toLex (a i) :=
    fun i j h => ha.injective (toLex_inj.1 h)
  rw [motion, motion, e1, e2, e3, e4, rank_comp hinj, rank_comp (hb.nearKey_injective ha),
    Finset.card_map, Finset.map_map]
  congr 1
  · group
  · congr 1; ext i; simp

/-- The cocycle identity of small motions. -/
theorem motion_mul (ha : IsSquare hole a) (hb : Close a b) (hc : Close a c)
    (hd : Close (wrap b) (rebase b c)) :
    hM.motion a b * hM.motion (wrap b) (rebase b c) = hM.motion a c := by
  set d := rebase b c with hd_def
  have hwb := hb.isSquare_wrap ha
  set Q := rank (nearKey b) with hQ
  set B := rank (fun i => toLex (wrap b i)) with hB
  set R := rank (nearKey c) with hR
  set D := rank (nearKey d) with hD
  set W := crossedLeft b with hW
  have mW : ∀ i, i ∈ W ↔ (b i).1 < 0 := fun i => by simp [hW, crossedLeft]
  have hfy : ∀ i, Int.fract (d i).2 = Int.fract (c i).2 := fun i => by
    show Int.fract ((c i).2 + if (b i).2 < 0 then 1 else 0) = _
    split_ifs
    · exact Int.fract_add_one _
    · rw [add_zero]
  have hdx : ∀ i, (d i).1 = (c i).1 + if (b i).1 < 0 then 1 else 0 := fun i => rfl
  have hQB : Q = shift (Finset.card W) * B ∧ ∀ i, (B i : ℕ) + (Finset.card W) < m + 1 ↔ i ∉ W := by
    refine rank_eq_shift (hb.nearKey_injective ha)
      (fun i j h => hwb.injective (toLex_inj.1 h)) W ?_ ?_ ?_
    · intro i hi j hj
      rw [mW] at hi hj
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by linarith))
    · intro i hi j hj
      rw [mW] at hi hj
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
      simp only [wrap, fract_eq_ite (hb.mem_x i), fract_eq_ite (hb.mem_x j), hi, hj, if_true,
        if_false]
      exact hb.span_x i j
    · intro i j hij h
      rw [mW, mW] at hij
      rcases Prod.Lex.toLex_lt_toLex.1 h with h1 | ⟨h1, h2⟩
      · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        simp only [wrap, fract_eq_ite (hb.mem_x i), fract_eq_ite (hb.mem_x j), hij]
        split_ifs <;> linarith
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨congrArg Int.fract h1, h2⟩)
  have hRD : R = shift (Finset.card W) * D ∧ ∀ i, (D i : ℕ) + (Finset.card W) < m + 1 ↔ i ∉ W := by
    refine rank_eq_shift (hc.nearKey_injective ha) (hd.nearKey_injective hwb) W ?_ ?_ ?_
    · intro i hi j hj
      rw [mW] at hi hj
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (lt_x_of_close_rebase hb hc hd (by linarith)))
    · intro i hi j hj
      rw [mW] at hi hj
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
      rw [hdx, hdx, if_pos hi, if_neg hj, add_zero]
      exact hc.span_x i j
    · intro i j hij h
      rw [mW, mW] at hij
      simp only [nearKey, hfy, hdx, hij]
      rcases Prod.Lex.toLex_lt_toLex.1 h with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by linarith))
      · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by simp only at h1 ⊢; rw [h1], h2⟩)
  set v := Q * R⁻¹ with hv
  have hvQ : ∀ i, v⁻¹ (Q i) = R i := fun i => by simp [hv]
  have hinv : ∀ p q, p < q → v⁻¹ q < v⁻¹ p →
      (p ∉ (crossedBottom b).map Q.toEmbedding ∧ q ∉ (crossedBottom b).map Q.toEmbedding ∧
        (rank (fun i => toLex (a i)) * Q⁻¹) p < (rank (fun i => toLex (a i)) * Q⁻¹) q) ∨
      (p ∉ (crossedBottom b).map Q.toEmbedding ∧ q ∈ (crossedBottom b).map Q.toEmbedding ∧
        (rank (fun i => toLex (a i)) * Q⁻¹) q < (rank (fun i => toLex (a i)) * Q⁻¹) p) := by
    intro p q hpq hqp
    obtain ⟨u, rfl⟩ := Q.surjective p
    obtain ⟨w, rfl⟩ := Q.surjective q
    rw [hvQ, hvQ, rank_lt_iff (hc.nearKey_injective ha)] at hqp
    rw [rank_lt_iff (hb.nearKey_injective ha)] at hpq
    simp only [Finset.mem_map_equiv, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, crossedBottom, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hx : (b u).1 = (b w).1 ∧ Int.fract (b u).2 < Int.fract (b w).2 := by
      rcases Prod.Lex.toLex_lt_toLex.1 hpq with h1 | h1
      · exfalso
        have := lt_x_of_close_rebase hb hc hd h1
        rcases Prod.Lex.toLex_lt_toLex.1 hqp with h2 | ⟨h2, -⟩ <;> simp only at h2 <;> linarith
      · exact h1
    have hax : (a u).1 = (a w).1 := by
      rcases lt_trichotomy (a u).1 (a w).1 with h | h | h
      · exact absurd hx.1 (hb.lt_x u w h).ne
      · exact h
      · exact absurd hx.1 (hb.lt_x w u h).ne'
    have hne : (a u).2 ≠ (a w).2 := fun h => by
      have := ha.injective (Prod.ext hax h)
      exact absurd hx.2 (by rw [this]; exact lt_irrefl _)
    have hf := hx.2
    rw [fract_eq_ite (hb.mem_y u), fract_eq_ite (hb.mem_y w)] at hf
    have s1 := hb.span_y u w
    have hu : ¬ (b u).2 < 0 := by
      intro hu
      by_cases hw : (b w).2 < 0
      · apply hne
        rw [not_ne_iff.1 fun h => lt_asymm hu (hb.pos_y u h),
          not_ne_iff.1 fun h => lt_asymm hw (hb.pos_y w h)]
      · rw [if_pos hu, if_neg hw] at hf; linarith
    by_cases hw : (b w).2 < 0
    · refine Or.inr ⟨hu, hw, rank_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hax.symm, ?_⟩))⟩
      have : (a w).2 = 0 := not_ne_iff.1 fun h => lt_asymm hw (hb.pos_y w h)
      rw [this] at hne ⊢
      exact lt_of_le_of_ne (ha.mem_y u).1 (Ne.symm hne)
    · refine Or.inl ⟨hu, hw, rank_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hax, ?_⟩))⟩
      rw [if_neg hu, if_neg hw] at hf
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · linarith [hb.lt_y w u h]
  have hblock : ∀ p : Fin (m + 1),
      (p : ℕ) + (Finset.card W) < m + 1 ↔ ((B * D⁻¹) p : ℕ) + (Finset.card W) < m + 1 := by
    intro p
    obtain ⟨i, rfl⟩ := D.surjective p
    simp [hQB.2, hRD.2]
  have hJ' : hole → ∀ q ∈ (crossedBottom d).map D.toEmbedding,
      (q : ℕ) + Finset.card W < m + 1 := by
    intro hpun q hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hp
    simp only [crossedBottom, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine (hRD.2 i).2 fun hiW => ?_
    rw [mW] at hiW
    have h0 : Int.fract (b i).2 = 0 := not_ne_iff.1 fun h => lt_asymm hi (hd.pos_y i h)
    rw [fract_eq_ite (hb.mem_y i)] at h0
    refine ha.ne_corner hpun i (not_ne_iff.1 fun h => lt_asymm hiW (hb.pos_x i h))
      (not_ne_iff.1 fun h => ?_)
    have := hb.pos_y i h
    have := hb.mem_y i
    split_ifs at h0 <;> linarith
  have hdis : ∀ i, ((c i).2 < 0 ↔ (b i).2 < 0 ∨ (d i).2 < 0) ∧ ¬ ((b i).2 < 0 ∧ (d i).2 < 0) :=
    fun i => crossed_iff (hb.mem_y i) (hd.mem_y i).2 (hd.pos_y i)
  have hdisx : ∀ i, ((c i).1 < 0 ↔ (b i).1 < 0 ∨ (d i).1 < 0) ∧ ¬ ((b i).1 < 0 ∧ (d i).1 < 0) :=
    fun i => crossed_iff (hb.mem_x i) (hd.mem_x i).2 (hd.pos_x i)
  have hk : (Finset.card (crossedLeft c)) = (Finset.card W) + (Finset.card (crossedLeft d)) := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simpa [crossedLeft, hW] using (hdisx i).1
    · rw [Finset.disjoint_left]
      intro i hi hi'
      exact (hdisx i).2 ⟨by simpa [crossedLeft, hW] using hi, by simpa [crossedLeft] using hi'⟩
  have hmapv : ((crossedBottom b).map Q.toEmbedding).map v⁻¹.toEmbedding =
      (crossedBottom b).map R.toEmbedding := by
    rw [Finset.map_map]; congr 1; ext i; simp [hv]
  have hmaps : ((crossedBottom d).map D.toEmbedding).map (shift (Finset.card W)).toEmbedding =
      (crossedBottom d).map R.toEmbedding := by
    rw [Finset.map_map]; congr 1; ext i; simp [hRD.1]
  have hdisj : Disjoint ((crossedBottom b).map R.toEmbedding)
      ((crossedBottom d).map R.toEmbedding) := by
    rw [Finset.disjoint_map, Finset.disjoint_left]
    intro i hi hi'
    exact (hdis i).2 ⟨by simpa [crossedBottom] using hi, by simpa [crossedBottom] using hi'⟩
  have hunion : crossedBottom c = crossedBottom b ∪ crossedBottom d := by
    ext i
    simpa [crossedBottom] using (hdis i).1
  have key := hM.moveWord_mul (π := rank (fun i => toLex (a i)) * Q⁻¹) (π' := B * D⁻¹) (v := v)
    (J := (crossedBottom b).map Q.toEmbedding) (J' := (crossedBottom d).map D.toEmbedding)
    (k := (Finset.card W)) (k' := (Finset.card (crossedLeft d)))
    (le_trans (Finset.card_le_univ _) (by simp)) (by rw [hv, hQB.1, hRD.1]; group) hblock hinv hJ'
    (by rw [hmapv, hmaps]; exact hdisj)
  rw [motion, motion, motion, ← hW, ← hQ, ← hB, ← hR, ← hD, key, hk, hmapv, hmaps, hunion,
    Finset.map_union]
  congr 1
  rw [hv]; group

end MoveRel

end PuncturedTorusBraid
