import Canon.JonesRep.PathModel
import Canon.Lemmas.JonesRep.PathModel
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the path model

Walks: examples, sequences that are not walks, the numbers of walks for `r = 4` and `r = 5` (powers
of two and Fibonacci numbers), their recursion and the walks of Mathlib's path graph. The matrices
`tl`: the four cases of the defining formula, the values for `r = 4`, symmetry and the
Temperley–Lieb relations. The number `A`, the braid matrices (unitarity, braid relations, the two
eigenvalues; for `r = 4` their values on two strands, two that do not commute and a sixteenth power
that is the identity) and the renormalisation `N = d^n sin(π/r)`, with its values for one strand
and for `r = 2` and `r = 3` and its growth for `r ≥ 4`.
-/

namespace JonesRep

section Walks

/-- Example. For `r = 4` the sequence `1, 2, 1` is a walk of two steps from `1` to `1`. -/
theorem isPath_one_two_one : IsPath 4 2 1 ![1, 2, 1] := by decide

/-- Example. For `r = 4` the sequence `1, 2, 3` is a walk of two steps from `1` to `3`. -/
theorem isPath_one_two_three : IsPath 4 2 3 ![1, 2, 3] := by decide

/-- Non-example. A walk cannot stay at a vertex. -/
theorem not_isPath_one_one_one : ¬ IsPath 4 2 1 ![1, 1, 1] := by decide

/-- Non-example. A walk cannot visit the vertex `0`. -/
theorem not_isPath_one_zero_one : ¬ IsPath 4 2 1 ![1, 0, 1] := by decide

/-- Non-example. A walk starts at the vertex `1`. -/
theorem not_isPath_two_one_two : ¬ IsPath 4 2 2 ![2, 1, 2] := by decide

/-- Non-example. A walk to `ℓ` ends at `ℓ`. -/
theorem not_isPath_wrong_end : ¬ IsPath 4 2 1 ![1, 2, 3] := by decide

/-- Non-example. A walk cannot jump over a vertex. -/
theorem not_isPath_jump : ¬ IsPath 4 1 3 ![1, 3] := by decide

/-- Value. For `r = 4` there is one walk of two steps from `1` to `1`. -/
theorem card_path_four_two_one : Fintype.card (Path 4 2 1) = 1 := by decide

/-- Value. For `r = 4` there is one walk of two steps from `1` to `3`. -/
theorem card_path_four_two_three : Fintype.card (Path 4 2 3) = 1 := by decide

/-- Value. For `r = 4` there are two walks of three steps from `1` to `2`. -/
theorem card_path_four_three_two : Fintype.card (Path 4 3 2) = 2 := by decide

/-- Value. For `r = 3` the only vertices are `1` and `2`, and there is one walk of three steps
from `1` to `2`. -/
theorem card_path_three_three_two : Fintype.card (Path 3 3 2) = 1 := by decide

/-- Value. For `r = 5` the numbers of walks are Fibonacci numbers: two walks of three steps from
`1` to `2`. -/
theorem card_path_five_three_two : Fintype.card (Path 5 3 2) = 2 := by decide

set_option maxRecDepth 100000 in
/-- Value. For `r = 5` there are two walks of four steps from `1` to `1`. -/
theorem card_path_five_four_one : Fintype.card (Path 5 4 1) = 2 := by decide

set_option maxRecDepth 100000 in
/-- Value. For `r = 5` there are three walks of four steps from `1` to `3`. -/
theorem card_path_five_four_three : Fintype.card (Path 5 4 3) = 3 := by decide

/-- Non-example. The parity of the endpoint is that of the number of steps plus one: no walk of
two steps ends at `2`. -/
theorem card_path_four_two_two : Fintype.card (Path 4 2 2) = 0 := by decide

/-- Non-example. For `r = 2` the graph is a single vertex and there is no walk of one step. -/
theorem card_path_two_one_two : Fintype.card (Path 2 1 2) = 0 := by decide

/-- Non-example. No walk ends at the vertex `0`. -/
theorem isEmpty_path_zero (r n : ℕ) : IsEmpty (Path r n 0) :=
  Fintype.card_eq_zero_iff.mp (card_path_end_zero r n)

/-- Non-example. No walk ends at a vertex `ℓ ≥ r`. -/
theorem isEmpty_path_of_le {r ℓ : ℕ} (n : ℕ) (h : r ≤ ℓ) : IsEmpty (Path r n ℓ) :=
  Fintype.card_eq_zero_iff.mp (card_path_of_le n h)

/-- Value. With no step, the only walk is the one that stays at the vertex `1`. -/
theorem card_path_no_step (r ℓ : ℕ) :
    Fintype.card (Path r 0 ℓ) = if ℓ = 1 ∧ 1 < r then 1 else 0 :=
  card_path_zero r ℓ

/-- Property. The recursion of the source for the numbers of walks:
`|P_{n+1,ℓ}| = |P_{n,ℓ-1}| + |P_{n,ℓ+1}|` for `0 < ℓ < r`. -/
theorem card_path_recursion (r n ℓ : ℕ) (h0 : 0 < ℓ) (hr : ℓ < r) :
    Fintype.card (Path r (n + 1) ℓ) =
      Fintype.card (Path r n (ℓ - 1)) + Fintype.card (Path r n (ℓ + 1)) :=
  card_path_succ r n ℓ h0 hr

/-- Value. When `r` is large the numbers of walks are ballot numbers: for `r = 9` there are five
walks of six steps from `1` to `1` (the Catalan number `C_3`). -/
theorem card_path_nine_six_one : Fintype.card (Path 9 6 1) = 5 := by
  simp [card_path_succ, card_path_zero, card_path_end_zero]

/-- Property. The vertex of a walk after `j ≤ n` steps is the value of its sequence, and it is
one of `1, …, r - 1`. -/
theorem vertex_mem {r n ℓ : ℕ} (p : Path r n ℓ) {j : ℕ} (h : j < n + 1) :
    p.vertex j = (p.1 ⟨j, h⟩ : ℕ) ∧ 0 < p.vertex j ∧ p.vertex j < r := by
  rw [p.vertex_eq h]
  exact ⟨rfl, Nat.pos_of_ne_zero (p.val_ne_zero _), p.val_lt _⟩

/-- Property. A walk starts at `1` and ends at `ℓ`. -/
theorem vertex_zero_and_last {r n ℓ : ℕ} (p : Path r n ℓ) : p.vertex 0 = 1 ∧ p.vertex n = ℓ := by
  rw [p.vertex_eq (Nat.succ_pos n), p.vertex_eq (Nat.lt_succ_self n)]
  exact ⟨p.2.1, p.2.2.1⟩

/-- Property. Consecutive vertices of a walk differ by exactly one. -/
theorem vertex_step {r n ℓ : ℕ} (p : Path r n ℓ) {j : ℕ} (h : j < n) :
    p.vertex j + 1 = p.vertex (j + 1) ∨ p.vertex (j + 1) + 1 = p.vertex j := by
  rw [p.vertex_eq (by omega : j < n + 1), p.vertex_eq (by omega : j + 1 < n + 1)]
  exact p.step h

/-- Junk value. Beyond the last step the vertex is `0`. -/
theorem vertex_of_lt {r n ℓ : ℕ} (p : Path r n ℓ) {j : ℕ} (h : n < j) : p.vertex j = 0 := by
  unfold Path.vertex
  rw [dif_neg (by omega)]

/-- Property. The walks are those of Mathlib's path graph on the vertices `0, …, r - 1`, moved up by
one: its walks of `n` steps from `0` to `ℓ` correspond to the walks from `1` to `ℓ + 1`. -/
theorem exists_equiv_walk (r n : ℕ) [NeZero r] (ℓ : Fin r) :
    ∃ e : {w : (SimpleGraph.pathGraph r).Walk 0 ℓ // w.length = n} ≃ Path (r + 1) n (ℓ + 1),
      ∀ w j, (e w).1 j = (w.1.getVert j).succ := by
  have key (m : ℕ) : ∀ v : ℕ → Fin r, (∀ j < m, (SimpleGraph.pathGraph r).Adj (v j) (v (j + 1))) →
      ∃ w : (SimpleGraph.pathGraph r).Walk (v 0) (v m), w.length = m ∧
        ∀ j ≤ m, w.getVert j = v j := by
    induction m with
    | zero => exact fun v _ => ⟨.nil, rfl, fun j hj => by rw [Nat.le_zero.1 hj]; rfl⟩
    | succ m ih =>
      intro v h
      obtain ⟨w, hw, hv⟩ := ih (fun j => v (j + 1)) fun j hj => h (j + 1) (by omega)
      refine ⟨.cons (h 0 (by omega)) w, congrArg (· + 1) hw, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact hv j (by omega)
  have hr := NeZero.pos r
  refine ⟨Equiv.ofBijective (fun w => ⟨fun j => (w.1.getVert j).succ, ?_, ?_, fun j => ?_,
    fun j => ?_⟩) ⟨fun w w' h => ?_, fun p => ?_⟩, fun _ _ => rfl⟩
  · simp [hr]
  · simp [← w.2]
  · exact Nat.succ_ne_zero _
  · simpa using SimpleGraph.pathGraph_adj.1 (w.1.adj_getVert_succ (i := j) (by omega))
  · exact Subtype.ext (SimpleGraph.Walk.ext_getVert_le_length (w.2.trans w'.2.symm) fun k hk =>
      Fin.succ_injective _ (congrFun (congrArg Subtype.val h) ⟨k, by omega⟩))
  · have hlt (j : ℕ) : p.vertex j - 1 < r := by
      by_cases h : j < n + 1
      · have := vertex_mem p h
        omega
      · rw [vertex_of_lt p (by omega)]
        omega
    obtain ⟨w, hw, hv⟩ := key n (fun j => ⟨p.vertex j - 1, hlt j⟩) fun j hj => by
      have h1 := vertex_mem p (show j < n + 1 by omega)
      have h2 := vertex_mem p (show j + 1 < n + 1 by omega)
      have h3 := vertex_step p hj
      rw [SimpleGraph.pathGraph_adj]
      dsimp only
      omega
    refine ⟨⟨w.copy (Fin.ext ?_) (Fin.ext ?_), by rw [SimpleGraph.Walk.length_copy, hw]⟩,
      Subtype.ext (funext fun j => Fin.ext ?_)⟩
    · simp [(vertex_zero_and_last p).1]
    · simp [(vertex_zero_and_last p).2]
    · have h := vertex_mem p j.2
      rw [Fin.val_succ, SimpleGraph.Walk.getVert_copy, hv j (by omega)]
      exact (Nat.sub_add_cancel h.2.1).trans h.1

end Walks


section Weights

/-- Value. For `r = 4` the weights of the vertices `1, 2, 3` are `√2/2, 1, √2/2`. -/
theorem weight_four :
    weight 4 1 = Real.sqrt 2 / 2 ∧ weight 4 2 = 1 ∧ weight 4 3 = Real.sqrt 2 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weight
    rw [show Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring]
    exact Real.sin_pi_div_four
  · unfold weight
    rw [show Real.pi * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  · unfold weight
    rw [show Real.pi * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.sin_pi_sub]
    exact Real.sin_pi_div_four

/-- Value. For `r = 6` the weight of the vertex `1` is `1/2`, and that of `3` is `1`. -/
theorem weight_six : weight 6 1 = 1 / 2 ∧ weight 6 3 = 1 := by
  refine ⟨?_, ?_⟩
  · unfold weight
    rw [show Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring]
    exact Real.sin_pi_div_six
  · unfold weight
    rw [show Real.pi * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring]
    exact Real.sin_pi_div_two

/-- Property. The weights vanish at the two ends `0` and `r`, the convention of the source for
the vertices outside `1, …, r - 1`. -/
theorem weight_ends (r : ℕ) : weight r 0 = 0 ∧ weight r r = 0 :=
  ⟨weight_zero r, weight_self r⟩

/-- Property. The weights of the vertices `1, …, r - 1` are positive. -/
theorem weight_pos_of_mem {r j : ℕ} (h0 : j ≠ 0) (h : j < r) : 0 < weight r j :=
  weight_pos h0 h

/-- Property. The weights form an eigenvector of the line graph for the eigenvalue
`d = 2 cos(π/r)`: `λ_j + λ_{j+2} = d λ_{j+1}`. -/
theorem weight_eigenvector (r j : ℕ) :
    weight r j + weight r (j + 2) = 2 * Real.cos (Real.pi / r) * weight r (j + 1) :=
  weight_add r j

/-- Property. The weights are symmetric under the reflection of the line graph. -/
theorem weight_reflect {r j : ℕ} (h : j ≤ r) : weight r (r - j) = weight r j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [weight]
  · have hr' : (r : ℝ) ≠ 0 := by positivity
    unfold weight
    rw [Nat.cast_sub h,
      show Real.pi * ((r : ℝ) - j) / r = Real.pi - Real.pi * j / r by field_simp,
      Real.sin_pi_sub]

end Weights

section TemperleyLiebB

variable {r n ℓ : ℕ}

/-- Value (the strings `00` and `11` of the source). The column of a walk that does not return
to the same vertex after the steps `i + 1`, `i + 2` is zero. -/
theorem tl_apply_of_vertex_ne (i : Fin (n - 1)) (p q : Path r n ℓ)
    (h : q.vertex i ≠ q.vertex (i + 2)) : tl r n ℓ i p q = 0 := by
  unfold tl
  rw [if_neg fun hh => h hh.2]

/-- Value. The entry between two walks that differ away from the position `i + 1` is zero. -/
theorem tl_apply_of_differ (i : Fin (n - 1)) (p q : Path r n ℓ) (j : Fin (n + 1))
    (hj : (j : ℕ) ≠ i + 1) (h : p.1 j ≠ q.1 j) : tl r n ℓ i p q = 0 := by
  unfold tl
  rw [if_neg fun hh => h (hh.1 j hj)]

/-- Value (the diagonal coefficients `λ_{z-1}/λ_z` and `λ_{z+1}/λ_z` of the source). For a walk
`q` that is at the vertex `z` after `i` and after `i + 2` steps and at `b` in between, the
diagonal entry is `λ_b / λ_z`. -/
theorem tl_apply_self (i : Fin (n - 1)) (q : Path r n ℓ) (h : q.vertex i = q.vertex (i + 2)) :
    tl r n ℓ i q q = weight r (q.vertex (i + 1)) / weight r (q.vertex i) := by
  have hi : (i : ℕ) + 1 < n + 1 := by omega
  unfold tl
  rw [if_pos ⟨fun _ _ => rfl, h⟩, Real.sqrt_mul_self]
  rw [q.vertex_eq hi]
  exact weight_nonneg (q.val_lt _).le

/-- Value (the off-diagonal coefficient `√(λ_{z+1} λ_{z-1}) / λ_z` of the source). For two
different walks that agree away from the position `i + 1`, the second of which is at the vertex
`z` after `i` and after `i + 2` steps, the entry is `√(λ_{z-1} λ_{z+1}) / λ_z`. -/
theorem tl_apply_of_ne (i : Fin (n - 1)) (p q : Path r n ℓ) (hpq : p ≠ q)
    (hagree : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j)
    (h : q.vertex i = q.vertex (i + 2)) :
    tl r n ℓ i p q =
      Real.sqrt (weight r (q.vertex i - 1) * weight r (q.vertex i + 1)) /
        weight r (q.vertex i) := by
  have hi : (i : ℕ) + 1 < n + 1 := by omega
  have hi0 : (i : ℕ) < n + 1 := by omega
  have hin : (i : ℕ) < n := by omega
  unfold tl
  rw [if_pos ⟨hagree, h⟩]
  have hne : p.1 ⟨i + 1, hi⟩ ≠ q.1 ⟨i + 1, hi⟩ := by
    intro he
    apply hpq
    apply Subtype.ext
    funext j
    by_cases hj : (j : ℕ) = i + 1
    · have : j = ⟨i + 1, hi⟩ := Fin.ext hj
      rw [this, he]
    · exact hagree j hj
  have hne' : (p.1 ⟨i + 1, hi⟩ : ℕ) ≠ q.1 ⟨i + 1, hi⟩ := fun he => hne (Fin.ext he)
  have hp0 : p.1 ⟨i, hi0⟩ = q.1 ⟨i, hi0⟩ := hagree _ (by simp)
  have hp : (p.1 ⟨i, hi0⟩ : ℕ) + 1 = (p.1 ⟨i + 1, hi⟩ : ℕ) ∨
      (p.1 ⟨i + 1, hi⟩ : ℕ) + 1 = (p.1 ⟨i, hi0⟩ : ℕ) := p.step hin
  have hq : (q.1 ⟨i, hi0⟩ : ℕ) + 1 = (q.1 ⟨i + 1, hi⟩ : ℕ) ∨
      (q.1 ⟨i + 1, hi⟩ : ℕ) + 1 = (q.1 ⟨i, hi0⟩ : ℕ) := q.step hin
  rw [hp0] at hp
  have hz := q.val_ne_zero ⟨i, hi0⟩
  rw [p.vertex_eq hi, q.vertex_eq hi, q.vertex_eq hi0]
  congr 2
  have key : ((p.1 ⟨i + 1, hi⟩ : ℕ) = (q.1 ⟨i, hi0⟩ : ℕ) - 1 ∧
      (q.1 ⟨i + 1, hi⟩ : ℕ) = (q.1 ⟨i, hi0⟩ : ℕ) + 1) ∨
      ((p.1 ⟨i + 1, hi⟩ : ℕ) = (q.1 ⟨i, hi0⟩ : ℕ) + 1 ∧
      (q.1 ⟨i + 1, hi⟩ : ℕ) = (q.1 ⟨i, hi0⟩ : ℕ) - 1) := by omega
  rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2, mul_comm]

/-- Property. On three vertices `z`, `b`, `z` of a walk, the middle one is a neighbour. For
`r = 4` a walk of two steps from `1` to `1` passes through `2`. -/
theorem vertex_one_of_path_four_two_one (q : Path 4 2 1) : q.vertex 1 = 2 := by
  have h := vertex_step q (j := 0) (by norm_num)
  have h0 := (vertex_zero_and_last q).1
  have h1 := (vertex_mem q (j := 1) (by norm_num)).2.1
  rw [Nat.zero_add] at h
  omega

/-- Value. For `r = 4` and two strands the generator acts on the sector of total charge `1` by
the number `d = √2`. -/
theorem tl_four_two_one (p q : Path 4 2 1) : tl 4 2 1 0 p q = Real.sqrt 2 := by
  have hs : Subsingleton (Path 4 2 1) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_path_four_two_one])
  obtain rfl : p = q := Subsingleton.elim _ _
  have e0 : ((0 : Fin (2 - 1)) : ℕ) = 0 := rfl
  have h := vertex_zero_and_last p
  rw [tl_apply_self _ _ (by rw [e0, h.1, h.2]), e0, h.1, vertex_one_of_path_four_two_one,
    weight_four.1, weight_four.2.1]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- Value. For `r = 4` and two strands the generator vanishes on the sector of total charge
`3`. -/
theorem tl_four_two_three (p q : Path 4 2 3) : tl 4 2 3 0 p q = 0 := by
  apply tl_apply_of_vertex_ne
  have h := vertex_zero_and_last q
  have e0 : ((0 : Fin (2 - 1)) : ℕ) = 0 := rfl
  rw [e0, h.1, h.2]
  omega

end TemperleyLiebB

section TemperleyLiebRelations

variable {r n ℓ : ℕ}

/-- Property. A walk is determined by its vertices. -/
theorem path_ext_vertex {p q : Path r n ℓ} (h : ∀ j, j < n + 1 → p.vertex j = q.vertex j) :
    p = q := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  have := h j j.isLt
  rwa [p.vertex_eq j.isLt, q.vertex_eq j.isLt] at this

/-- Value. The defining formula in terms of the vertices of the two walks: the entry at `p`, `q`
is `√(λ_a λ_b) / λ_z` when the walks have the same vertices away from the position `i + 1` and
`q` is at the same vertex `z` after `i` and `i + 2` steps, where `a`, `b` are the vertices of
`p`, `q` after `i + 1` steps; otherwise it is zero. -/
theorem tl_apply_vertex (i : Fin (n - 1)) (p q : Path r n ℓ) :
    tl r n ℓ i p q =
      if (∀ j, j < n + 1 → j ≠ i + 1 → p.vertex j = q.vertex j) ∧
          q.vertex i = q.vertex (i + 2) then
        Real.sqrt (weight r (p.vertex (i + 1)) * weight r (q.vertex (i + 1))) /
          weight r (q.vertex i)
      else 0 := by
  unfold tl
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj hne => ?_, h2⟩
    rw [p.vertex_eq hj, q.vertex_eq hj, h1 ⟨j, hj⟩ hne]
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hne => ?_, h2⟩
    apply Fin.ext
    have := h1 j j.isLt hne
    rwa [p.vertex_eq j.isLt, q.vertex_eq j.isLt] at this

/-- Value. For `r = 4`, three strands and total charge `2` there are two walks, `1, 2, 1, 2` and
`1, 2, 3, 2`, and the second generator has all its four entries equal to `√2 / 2`: it is `d = √2`
times the projection onto the vector `(1, 1) / √2`. -/
theorem tl_four_three_two_one (p q : Path 4 3 2) : tl 4 3 2 1 p q = Real.sqrt 2 / 2 := by
  have e1 : ((1 : Fin (3 - 1)) : ℕ) = 1 := rfl
  have key : ∀ s : Path 4 3 2, s.vertex 0 = 1 ∧ s.vertex 1 = 2 ∧
      (s.vertex 2 = 1 ∨ s.vertex 2 = 3) ∧ s.vertex 3 = 2 := by
    intro s
    have h0 := (vertex_zero_and_last s).1
    have h3 := (vertex_zero_and_last s).2
    have s0 := vertex_step s (j := 0) (by norm_num)
    have s1 := vertex_step s (j := 1) (by norm_num)
    have m1 := (vertex_mem s (j := 1) (by norm_num)).2.1
    have m2 := (vertex_mem s (j := 2) (by norm_num)).2.1
    rw [Nat.zero_add] at s0
    have e : 1 + 1 = 2 := rfl
    rw [e] at s1
    omega
  obtain ⟨p0, p1, p2, p3⟩ := key p
  obtain ⟨q0, q1, q2, q3⟩ := key q
  rw [tl_apply_vertex, e1, if_pos]
  · have e : 1 + 1 = 2 := rfl
    have hw : ∀ s : Path 4 3 2, weight 4 (s.vertex 2) = Real.sqrt 2 / 2 := by
      intro s
      rcases (key s).2.2.1 with h | h
      · rw [h, weight_four.1]
      · rw [h, weight_four.2.2]
    rw [e, hw p, hw q, q1, weight_four.2.1, div_one, Real.sqrt_mul_self]
    positivity
  · refine ⟨fun j hj hne => ?_, ?_⟩
    · have : j = 0 ∨ j = 1 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [p0, q0]
      · rw [p1, q1]
      · rw [p3, q3]
    · rw [q1, q3]

/-- Non-example. The generator is not zero: for `r = 4` it has the entry `√2` on the walk
`1, 2, 1`. -/
theorem tl_four_two_one_ne_zero : tl 4 2 1 0 ≠ 0 := by
  intro h
  have h1 := tl_four_two_one ⟨![1, 2, 1], isPath_one_two_one⟩ ⟨![1, 2, 1], isPath_one_two_one⟩
  rw [h] at h1
  have : Real.sqrt 2 ≠ 0 := by positivity
  exact this h1.symm

/-- Property. The matrices are symmetric: the generators act by Hermitian matrices. -/
theorem tl_symmetric (i : Fin (n - 1)) : (tl r n ℓ i).transpose = tl r n ℓ i :=
  tl_transpose i

/-- Property. The first Temperley–Lieb relation `E_i² = d E_i` with `d = 2 cos(π/r)`. -/
theorem tl_sq (i : Fin (n - 1)) :
    tl r n ℓ i * tl r n ℓ i = (2 * Real.cos (Real.pi / r)) • tl r n ℓ i :=
  tl_mul_self i

/-- Property. The second Temperley–Lieb relation `E_i E_{i+1} E_i = E_i` and
`E_{i+1} E_i E_{i+1} = E_{i+1}`. -/
theorem tl_adjacent {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    tl r n ℓ i * tl r n ℓ j * tl r n ℓ i = tl r n ℓ i ∧
      tl r n ℓ j * tl r n ℓ i * tl r n ℓ j = tl r n ℓ j :=
  ⟨tl_mul_mul_self h, tl_mul_mul_self' h⟩

/-- Property. The third Temperley–Lieb relation: generators that are not neighbours commute. -/
theorem tl_far_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    tl r n ℓ i * tl r n ℓ j = tl r n ℓ j * tl r n ℓ i :=
  tl_comm_of_add_two_le h

end TemperleyLiebRelations

section KauffmanA

/-- Value. `A = 1` for `r = 1`. -/
theorem kauffmanA_one : kauffmanA 1 = 1 := by
  unfold kauffmanA
  rw [show (-((Real.pi / (2 * ((1 : ℕ) : ℝ)) : ℝ) : ℂ)) * Complex.I =
    -((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Value. `A² = i` for `r = 2`, so that `A = e^{πi/4}` up to sign. -/
theorem kauffmanA_two_sq : kauffmanA 2 ^ 2 = Complex.I := by
  unfold kauffmanA
  rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (-((Real.pi / (2 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
    ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- Value. The real and imaginary parts: `A = sin(π/(2r)) + i cos(π/(2r))`, which for `r ≥ 1`
lies in the closed first quadrant; this tells `A` from the other three fourth roots of
`e^{-2πi/r}`. -/
theorem kauffmanA_eq_sin_add_cos (r : ℕ) :
    kauffmanA r =
      (Real.sin (Real.pi / (2 * r)) : ℂ) + (Real.cos (Real.pi / (2 * r)) : ℂ) * Complex.I := by
  unfold kauffmanA
  rw [show -((Real.pi / (2 * (r : ℝ)) : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi / (2 * (r : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Junk value. At `r = 0`, outside the range of the source, the quotient `π/(2r)` is zero and
`A = i`. -/
theorem kauffmanA_zero : kauffmanA 0 = Complex.I := by
  simp [kauffmanA]

/-- Property. `A⁻⁴ = e^{2πi/r}`, the point `t` at which the Jones polynomial is evaluated. -/
theorem kauffmanA_inv_pow_four_eq_exp (r : ℕ) :
    (kauffmanA r)⁻¹ ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r) := by
  unfold kauffmanA
  rw [mul_inv, Complex.inv_I, ← Complex.exp_neg, mul_pow, ← Complex.exp_nat_mul]
  have : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num
  rw [this, one_mul]
  congr 1
  push_cast
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    ring

/-- Property. `A⁻² = -e^{πi/r}`, the square root of `t` of the source. -/
theorem kauffmanA_inv_sq (r : ℕ) :
    (kauffmanA r)⁻¹ ^ 2 = -Complex.exp (Real.pi * Complex.I / r) := by
  unfold kauffmanA
  rw [mul_inv, Complex.inv_I, ← Complex.exp_neg, mul_pow, ← Complex.exp_nat_mul, neg_sq,
    Complex.I_sq, neg_one_mul]
  congr 2
  push_cast
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

/-- Property. The loop value: `-A² - A⁻² = 2 cos(π/r)`. -/
theorem kauffmanA_loop (r : ℕ) :
    -kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2 = ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
  have := kauffmanA_sq_add_inv_sq r
  linear_combination -this

/-- Property. `A` has modulus one. -/
theorem norm_kauffmanA (r : ℕ) : ‖kauffmanA r‖ = 1 := by
  unfold kauffmanA
  rw [norm_mul, Complex.norm_I, one_mul,
    show -((Real.pi / (2 * (r : ℝ)) : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi / (2 * (r : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Non-example. For `r = 2` the number `A` is not its own inverse (it is a primitive eighth
root of unity), so the two mirror conventions `A` and `A⁻¹` differ. -/
theorem kauffmanA_two_ne_inv : kauffmanA 2 ≠ (kauffmanA 2)⁻¹ := by
  intro h
  have h2 : kauffmanA 2 ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ (kauffmanA_ne_zero 2)
  rw [kauffmanA_two_sq] at h2
  have := congrArg Complex.im h2
  simp at this

end KauffmanA

section BraidMatrix

variable {r n ℓ : ℕ}

/-- Property. The braid matrices are unitary. -/
theorem braidMatrix_unitary (i : Fin (n - 1)) :
    braidMatrix r n ℓ i ∈ Matrix.unitaryGroup (Path r n ℓ) ℂ :=
  braidMatrix_mem_unitaryGroup i

/-- Property. Neighbouring braid matrices satisfy the braid relation. -/
theorem braidMatrix_braid_relation {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    braidMatrix r n ℓ i * braidMatrix r n ℓ j * braidMatrix r n ℓ i =
      braidMatrix r n ℓ j * braidMatrix r n ℓ i * braidMatrix r n ℓ j :=
  braidMatrix_braid h

/-- Property. Braid matrices that are not neighbours commute. -/
theorem braidMatrix_far_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    braidMatrix r n ℓ i * braidMatrix r n ℓ j = braidMatrix r n ℓ j * braidMatrix r n ℓ i :=
  braidMatrix_comm_of_add_two_le h

/-- Property. The inverse of the braid matrix `A Φ + A⁻¹` is `A⁻¹ Φ + A`, the matrix of the
inverse crossing. -/
theorem braidMatrix_mul_inverse (i : Fin (n - 1)) :
    braidMatrix r n ℓ i *
      ((kauffmanA r)⁻¹ • (tl r n ℓ i).map Complex.ofReal + kauffmanA r • 1) = 1 := by
  rw [← star_braidMatrix]
  exact braidMatrix_mul_star i

/-- Property. The skein relation of the Kauffman bracket:
`A σ⁻¹ - A⁻¹ σ = (A² - A⁻²)` on the braid matrices. -/
theorem braidMatrix_skein (i : Fin (n - 1)) :
    kauffmanA r • star (braidMatrix r n ℓ i) - (kauffmanA r)⁻¹ • braidMatrix r n ℓ i =
      (kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) := by
  rw [star_braidMatrix]
  unfold braidMatrix
  have hA := kauffmanA_ne_zero r
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hA, inv_mul_cancel₀ hA, sub_smul, pow_two]
  abel

/-- Property. The braid matrices have the two eigenvalues `A⁻¹` and `-A³`:
`(σ - A⁻¹)(σ + A³) = 0`. -/
theorem braidMatrix_quadratic (i : Fin (n - 1)) :
    (braidMatrix r n ℓ i - (kauffmanA r)⁻¹ • 1) * (braidMatrix r n ℓ i + kauffmanA r ^ 3 • 1) =
      0 := by
  have hA := kauffmanA_ne_zero r
  have hd := kauffmanA_sq_add_inv_sq r
  have hE := tl_map_mul_self (r := r) (n := n) (ℓ := ℓ) i
  unfold braidMatrix
  rw [add_sub_cancel_right, add_assoc, ← add_smul, mul_add, smul_mul_smul_comm, hE,
    smul_mul_smul_comm, mul_one, smul_smul, ← add_smul]
  have : kauffmanA r * kauffmanA r * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) +
      kauffmanA r * ((kauffmanA r)⁻¹ + kauffmanA r ^ 3) = 0 := by
    have h2 : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) =
        -(kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2) := by
      rw [hd, neg_neg]
    rw [h2]
    field_simp
    ring
  rw [this, zero_smul]

/-- Value. For `r = 4` and two strands the braid generator acts on the sector of total charge
`1` (the two particles fuse to the vacuum) by the number `-A³`. -/
theorem braidMatrix_four_two_one (p q : Path 4 2 1) :
    braidMatrix 4 2 1 0 p q = -kauffmanA 4 ^ 3 := by
  have hs : Subsingleton (Path 4 2 1) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_path_four_two_one])
  obtain rfl : p = q := Subsingleton.elim _ _
  have hA := kauffmanA_ne_zero 4
  have hd := kauffmanA_sq_add_inv_sq 4
  have hc : ((2 * Real.cos (Real.pi / ((4 : ℕ) : ℝ)) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    congr 1
    rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four]
    ring
  rw [hc] at hd
  unfold braidMatrix
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, tl_four_two_one,
    Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) = -(kauffmanA 4 ^ 2 + (kauffmanA 4)⁻¹ ^ 2) := by
    rw [hd, neg_neg]
  rw [h2]
  field_simp
  ring

/-- Value. For `r = 4` and two strands the braid generator acts on the sector of total charge
`3` (the two particles fuse to spin `1`) by the number `A⁻¹`. -/
theorem braidMatrix_four_two_three (p q : Path 4 2 3) :
    braidMatrix 4 2 3 0 p q = (kauffmanA 4)⁻¹ := by
  have hs : Subsingleton (Path 4 2 3) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_path_four_two_three])
  obtain rfl : p = q := Subsingleton.elim _ _
  unfold braidMatrix
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    tl_four_two_three, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one,
    Complex.ofReal_zero, mul_zero, zero_add]

/-- Property. The braid matrices do not commute in general: for `r = 4` the two braid matrices
on the walks of three steps from `1` to `2` do not commute. -/
theorem braidMatrix_four_three_not_commute :
    braidMatrix 4 3 2 0 * braidMatrix 4 3 2 1 ≠ braidMatrix 4 3 2 1 * braidMatrix 4 3 2 0 :=
  braidMatrix_four_three_two_not_commute

/-- Value. For `r = 4` and two strands the sixteenth power of the braid matrix is the identity
on the walks to every vertex: there the braid `σ₁¹⁶` acts trivially. -/
theorem braidMatrix_four_two_pow_sixteen_eq_one (ℓ : ℕ) : braidMatrix 4 2 ℓ 0 ^ 16 = 1 :=
  braidMatrix_four_two_pow_sixteen ℓ

end BraidMatrix

section NormFactor

/-- Property. The renormalisation is `N = d^n sin(π/r)` with `d = 2 cos(π/r)`. -/
theorem normFactor_closed_form (r n : ℕ) :
    normFactor r n = (2 * Real.cos (Real.pi / r)) ^ n * Real.sin (Real.pi / r) :=
  normFactor_eq r n

/-- Value. With no strand the only walk is the trivial one and `N = λ_1 = sin(π/r)`. -/
theorem normFactor_zero (r : ℕ) : normFactor r 0 = Real.sin (Real.pi / r) := by
  rw [normFactor_eq, pow_zero, one_mul]

/-- Value. For `r = 4` and two strands there are two sectors of dimension one with weights
`√2 / 2`, and `N = √2`. -/
theorem normFactor_four_two : normFactor 4 2 = Real.sqrt 2 := by
  rw [normFactor_eq, show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 2 / 2) * h

/-- Property. Adding a strand multiplies the renormalisation by `d`. -/
theorem normFactor_succ (r n : ℕ) :
    normFactor r (n + 1) = 2 * Real.cos (Real.pi / r) * normFactor r n := by
  rw [normFactor_eq, normFactor_eq]
  ring

/-- Property. The renormalisation is positive for `r ≥ 3`. -/
theorem normFactor_pos {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : 0 < normFactor r n := by
  rw [normFactor_eq]
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  have h1 : 0 < Real.pi / r := div_pos Real.pi_pos hpos
  have h2 : Real.pi / r ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hr'
  have hc : 0 < Real.cos (Real.pi / r) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs : 0 < Real.sin (Real.pi / r) :=
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  positivity

/-- Value. With one strand `N = sin(2π/r)`: for `r ≥ 3` the only walk ends at the vertex `2`,
of weight `λ_2 = sin(2π/r)`. -/
theorem normFactor_one (r : ℕ) : normFactor r 1 = Real.sin (2 * (Real.pi / r)) := by
  rw [normFactor_eq, pow_one, Real.sin_two_mul]
  ring

/-- Value. For `r = 3` we have `d = 1` and the renormalisation is `sin(π/3) = √3 / 2` for
every number of strands. -/
theorem normFactor_three (n : ℕ) : normFactor 3 n = Real.sqrt 3 / 2 := by
  rw [normFactor_eq, show Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  norm_num

/-- Value. For `r = 2` the graph has the single vertex `1` and no walk of positive length:
the renormalisation vanishes as soon as there is a strand. -/
theorem normFactor_two_succ (n : ℕ) : normFactor 2 (n + 1) = 0 := by
  rw [normFactor_eq, show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
    Real.cos_pi_div_two]
  simp

/-- Property. For `r ≥ 4` we have `d > 1`, and the renormalisation grows strictly with the
number of strands. -/
theorem normFactor_lt_succ {r : ℕ} (hr : 4 ≤ r) (n : ℕ) :
    normFactor r n < normFactor r (n + 1) := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  have h1 : 0 < Real.pi / r := div_pos Real.pi_pos hpos
  have h2 : Real.pi / r < Real.pi / 3 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hc : Real.cos (Real.pi / 3) < Real.cos (Real.pi / r) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi h1.le (by linarith [Real.pi_pos]) h2
  rw [Real.cos_pi_div_three] at hc
  have hN : 0 < normFactor r n := normFactor_pos (by omega) n
  rw [normFactor_succ]
  nlinarith

end NormFactor

end JonesRep
